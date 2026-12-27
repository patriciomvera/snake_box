import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 6198790635083801870468))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 112709673787525)) (.fork (leaf 6346382602072256233604) (leaf 7527046286980976582794)))) (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416425328771) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 117108257235077) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)))) (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 47830433718291))) (.fork (.fork (leaf 47830836387863) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119307280507029) (leaf 119307817394327))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 50029859676187))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 120409073868947))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (.fork (leaf 51129505521677) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326807) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 122606218043535) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 53328528793625) (leaf 53328528793617))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53328528744465) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 8264866511433774596240))))) (.fork (.fork (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 1351717)))) (.fork (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 125905424130211) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 57727112224777))) (.fork (.fork (leaf 57727649128457) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678565896))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716168335525) (.fork (leaf 101716705222823) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 58826892337187) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147))) (.fork (.fork (leaf 103915460059301) (leaf 130304812884139)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 97318524510375) (leaf 131403519221927)) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 132503030833321) (leaf 106114751733905))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 132504104607889))) (.fork (.fork (leaf 1466419) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 31339638579221) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 134702859493557)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 100617327796375) (leaf 135801968320663))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 103916399583387) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 33538661785629)) (.fork (leaf 106115557187765) (leaf 106115557187757))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139101174472891) (.fork (leaf 69823216607263) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 106115557105825) (leaf 9445602264933327044768))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018)))) (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 42336231399437) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 1712209))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))))) (.fork (.fork (.fork (leaf 8855446076609906966672) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785989) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187708924056))) (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 53332555767837) (leaf 53332555702301))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103053717709) (leaf 9298167940976811344028)))) (.fork (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (leaf 1843297))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70925010313249) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212065)))) (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 125909316706469))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642343) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 9150666052579048063176) (.fork (leaf 9150634525732254580904) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (leaf 59930565189677)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 59930162339885)) (.fork (leaf 132507057873125) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104127590605)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 132507192090855)))) (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 70926084186217)))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107241) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (leaf 70926621139049) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018534075) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 70926621089889) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490067) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3473689) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3277083)) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3522847)) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3244331))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3408175))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3178833) (leaf 3244369)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3408215) (leaf 3359067)) (.fork (leaf 3277149) (leaf 3277151))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (leaf 3539301) (.fork (leaf 3408231) (leaf 3457387))) (.fork (.fork (leaf 3539307) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3416479))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 10201653272))) (.fork (.fork (leaf 11678048302) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 14228217940) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 85772107743256) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 138548666662936))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 138548935098396))) (.fork (.fork (leaf 138549069316126) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 123156980039726))) (.fork (.fork (leaf 138550143057966) (leaf 123157382692916)) (.fork (leaf 138550545711156) (leaf 14227767375))))) (.fork (.fork (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956428636256) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 47 0 [45, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.upC 59 0 [58, 63, 51] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 1 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 52 5 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,151735020720139,310099059052556,327691245096973,362875617185806,327692318838800,362876690927633,362878838411282,433247582588947,433251877556244,59379802542102,332092513292311,340888606314520,464033908625433,340889143185434,393665701318683,464034445496348,393666775060509,464035519238174,94568470122527,367281180872736,376077273894945,376077810765858,499223113076771,499224186818596,57720213542,62015180839,53959954472,62015639593,57718050858,62013018155,178140481753133,195732667797550,230917039886383,160547220000816,230919187501105,230921334984754,230917037920307,459649822396468,477242008440885,512426380529718,442056560644151,477244156055608,512428528144441,512430675628090,477242006474811,512426378563644,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,239715280654406,178141553659975,169343313154120,459650896138313,486040249208906,459650894303307,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,21745864787,25503961173,32174977212080062009430,490440443531351,477245765029976,490439906529369,472846644777050,490439904563291,543216462696540,204533591281757,490441517404254,486042931925087,490440980271200,490440978436193,481642737930338,34536448719079703908451,244119770468452,525629111111781,512434432610406,525628574109799,543222907768936,525628572143721,525630184984682,552018464051307,521231599505516,525629647851629,552019000922222,525629646016623,516831405510768,31947657329,33021399154,31409672307,31408623732,33021464693,31947067510,31946543223,31945494648,33020809337,33020285050,33019236475,26577834108,26576785533,22281818238,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,266113224183951,266113223659664,266113222611089,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,538822176313498,538822175264923,538817880297628,279308438048925,266113761120414,266113760596127,279307900653728,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220758712488,543216463745193,279308974526634,279308974002347,556420267085997,560818315169966,560818314645679,560818313597104,552017925607601,552013630640306,3723878398533908715133967536308,35421856273850892062905,295012731564574974149791931,3367337155829698736959615799484,1851340786573205404646491160354512563736765,251482546378130106297258175,23909610725211147210946,10469216451,36780085445,38390698183,40538181833,44833149131,3490025677,7248122063,11543089361,37853958355,38390829269,41612054743,45907022041,116561923903706,116561923379419,402469848453340,411266478346461,402469311058142,402469310533855,411265403556064,391704363136410020340699361,391706724319651455163306210,33650680691584670011619,31289353326164871090404,394124871286943072905269477,33945864629959086248166,191337842970855,200133935993064,186939257491689,472847183614186,481643276636395,468448598135020,481642737668333,226526510551278,235322603573487,508035851194608,516831944216817,503637265715442,516831405248756,101210296566,2476177510334501902959153615095,37635807919851809476857,2079965361398734984301899256059,111947714812,3050432971794649084212494340350,3733767402735228284338795843839,114094936320,473913975381508598435877121,494455678061052546466844931,24339961177119318538449310005235973,2535534551182010454857556201734,22068380863841420033864592079065351,2060145022143449308805405741320,2139382855178826834701491671305,113021456650,82956423435,696982703006230876627884922821027457634576,301056917940763964056211730,24989077512599129068293972283920659,2416744296976998214624686018837,85080409585215455019622469322819801372,291385511383846930658562334,36750364204313750999328,20771653705709708026163038458679585,228513546299462681098326307,85080409585223917500413821525277937956,278084965896596592349352230,2387025268239992790898769662248,291386101679666085457367338,102823137580,113023684909,297423793991242605182685487,309521760167592166357209392,308311653576219430940381490,28042366043830084112692,229723062631056051436032309,2535609505025548435034754519353,484784271504135513069195579,2535534551181992440463342178621,3819501137640591679,112486027584,301050571450086497807700290,308304126367774272855937347,2525627403204806843238224007492,2198811231504886504404969623877,113022505286,2535609513438380717716632736071,37783417958417406103881,2535592580064073812629827588428,2535592580064073830226040197453,470287788290532664729211215,20771653705709708188292620749050195,470277161668759962972721492,67797605706495997883648211980384342360,309522645683378482124132697,309522645683378482929439066,301055294375075096216506717,299846663739403247293075806,2535602259293131225968621687135,2139382857244862184151906390368,2416744297419774144189433155937,309521760131563359674536291,24015571433298488652639064568369508,233350725533615477018628454,27009186215327559356775,302266581756288517379789160,105505788265,3723877189608053071708579172715,309521760077484981921517933,309521760077451992008266094,170161387157184808187556202357419348339,309522645521242299274334581,309522645521242297663721850,111948763515,301056475002715806500065662,309522645683343297752043903,309522645611327497235796353,2535602251470738833650763174274,20771653702081897369456455469699465,37783526058004213338507,37192671763905632932238,2535592586410618522293267632527,309522645737421677652578704,2535534550296548722723844034961,2535602259293131203978389131666,3525797111177821447951515521427,37634727005355653271956,114095002005,3723878399419406515654096589206,2357267556681259363553881133463,1881880445346907620353327534488,101211345306,308304126367774272855413147,302259054529800367040696734,2535609513438380752900200042912,20771713129248264249400481673580963,297430878405763610013012388,3050428136091370625695795515813,2535609513438380695726400180647,2535609513438380695724521132456,24339961177118580650671964993720745,2436495720376259463441191571882,2466273982050450724810612576683,36749283289814641971630,309522645611292299977789872,308303240906033336071000497,1822452069906183584195434549682,114094805427,101209903540,2535609513438380711117683921333,302266581756288516842918328,309522645611314291016176057,2535609513438380717717438042554,33650104160455031427516,101212262846,696982703330798953933988280747377105998275,99062550980,356638134624984820550341062,70456386216624323759461067773664432586,23041728506159402222755218484400587,309521760131547963826409932,111946928589,372358007887384040822149583,2535602259293131199580342620624,115170382289,297423351269384840449135060,461828554846790351815905750,3367340786149004507199608328663,3050356800613450062417428124120,3050356800613450082208637424089,30992789678531565930422283925426650,3783298311641415349487571767771,30992789678531565876414272769593820,1938453072505124126963317885601132298506718,30506011840789780536677421177147872,30551285380640944296417,2436528362258832773967503987171,301058541254246842370396646,297423793991242607867564520,479958604479581744309408234,70457359891139638563532955323616924141,115168023022,3060294170850303987673679401456,116242682353,23204007592447390939370031166296562,1938453072505124126963317885607733932200435,10304662541229516724192954207572476,308312981777792938081489405,30506011848043778176258149627236862,22716853388290009239183816462176767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 121454778252289398527310633253896501154799057611244530292629081255550671340481349738334980388931524720514909661021856999627334595641832078239140874895522301810985862971908093273266672849669045959772508858203259107613701950932515924988627097983925704483500630676315908308827923839961528673595338862428875347691826875266364039130030524379020183473113394286860000871502500058198727056964549750720438707770120944478346921010614088180073493476304454874245242900543927350249776959141488571088334579186888908186298463160744823255272177009993002072389387272931808739247874080632793519597814748874675370629118743207401717667122128532089454366745405977958474735402129144028360174781455948149442907909438086185831030077028331945693109272207398220987564531670590874222900514495500890564999227359384653563279039628781532715058970093924925207337971767632271105496514920990480128585425668384867933121363161964520508099376612573619708238573261777702317581632311071539340026026929557444325519348658330500647712889549293326531052393370707533794096380871726788153248906776836639239119667325089101331713427129719740423334017569819549900403674043608313552429430205193500067067225707801085833888129070308942130276050676889487441265574001709602240071716449282386549817091997818327868865437949552057364758333807827197833167226207120329817144781670298961199350013399385120828592816135932635884732598149446484973804918587379902418138349574953467491926767218827746300269598594031404855570579213607580044775656207979372375997783476197132426828311627469082560601301546810683066542603389410951104545687742725435600500034890476943792345681565558991740359732489894001325690039014639617886868693616366084883766435027421956237295540521073354494870998262758317872261971058345415978679708151380787190212753568591370708988401519689879312135056485977557815205301637502186629823992887186824267814819377477510608778327334151058750367204194573357276097245425247159307011642842606996242557813741585703485683142437418139997737570059922792104729415527645373470389648200835027311591492862151520521044068953705949665780528831278494200595625436555523896498919746109380148375695301440445137677830165035210857091928831803412645686384749741077456901282931156871269033296010648800614773802781237808696200843447836337036340866839543717421014345303141288012081311395797128911668683894321941481013915801897745917857165494914403954728772561858380780734736088490209361528889130363131910496590739454009334852605811293517442539255761671118990911418142785413347587358486824929578246355778416219847960193950995254170093807469952315729371676923884498456056362051722404624999301485834483283496209750548095545029317036778891743587668409627520456513326293786231876355089017098930624609121159853890681334607879211257734233397429644733985925087118411899055195050308988082676555822561030251634953603838192736231244100831623799301319450027720182083415888641758545751579205522541328244399034183792239842965873796386067093961390430286080332900331219159216051924793585262392582864112341300659954796565897181686054757669063152283441907172742084784406297123120385155752620817082850670931800015635087064966635109183226606791454827243852865424970750665502202147831562846245008684866311033687084587810490940663222924092287539816935598696550790370170507545016056314651081921072442403708413855128034928265087654760828133025078623191390973162149437949237057152458207249887976530396479171478724817787179032732977591092404947350775659563161738179296284946182157345663539682539337460556114742297369629277984449960787796781537553353618169340627437871428557894491687614061626107616086519753019933989616065965713777409615270943401667165914502370221042901879548196819962236148462746277846435518604778346604224209937506221664377369850041264828384905110920129505540948846705090677266539443072877736175433418763668359142159390499180588620163502627664268401678155806480721460690976961732013168563336556753056401145005109679473844183938759954308390416770771039072808440056234972468530671005839571470919134058485960801332068356373876074640069585128363433786576098076098496109721750261320071078196718357410133357649963966631577329641521159837920111898374544474455018664994607643080871845164908110043070333832998150420444442293689994881060923043764961049029255862524053677925546662117853355962207821685440688614778809091074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22716853402797709424417319644860928,22717170333583424789525594194350593,3783299521304960605267365433859,114097164804,115168154119,4129908222390964493305439719946,4129879201086446822857483096588,3723877189608053071699988222477,101209379342,3723878398533908723922275439120,3723878398533908688737902826002,309522055369566930322854419,22717170333583424735482398665904660,82955506198,2436495720376259463445486866967,115169989144,3367345621852282965716307153435,301050571432061101766021660,111947452958,309521760167611944681116192,113021063713,301050571450086497807176226,36749337333016075899429,4209121870120538982411681272358,2476177510334501825987165655591,114094019112,113020539433,110873252394,28558900526089675536221329599468075,30506011840789780320504639868670509,249922448552422044946299815446302036529,3723878399419406482655862362677,372367305118461386107785783,2466199027616526871086307971641,116241764922,36749283289818937463357,23041728506159402222755220095013438,10973278924680788437394341763046194839050654273,34831632655246777520707,111949288004,3733767407458171298338078069321,285340734711801393967174219,189424401348636873194902144500269453905,691534197289090745499707799550777822417495,301057360662648111433388632,23204334447303388507430738125689434,3733733552221550857218802979419,32470161148251430589021,454574999821002989960434271,29856974723800339718409370964759136,304682955638110932312691297,3783299521304906568672933286498,2228553227175809090343743525475,116241961572,114096771696,2436495720376259463439580762737,302267467254038449236808307,29856974733472189105270564448539252,85080409535713575534448343484636205685,20284846164662158320711406885868152,23909718829193849737850,37192743608169986167419,32321614270791040504445,4120019207563023184390914052734,297431911243254763545629311,2436488466673677744489534001792,37191554706249824998018,32026394321216353145476,470287197922664710911758982,30506011840789780536690616122512007,304684728561435151883965064,2416724951802412891149093474953,165507547441354644490765859588331672202,168830049533276940273080370056816104076,168830130712432956451177276841786217101,168831428945128099163313685054346891918,168831428945123257999726918724046688911,168831347765967241821630011939076575888,159526751795472830711303362517114163857,20203726376568340754582877054571154,20690504207055980844757611085435539,18661936430520442461970312588038804,159525534603277172715781620466978787989,148891629596503202179523264152610935446,160190878965997856623136046239725785751,165507790949137520114751274480847164056,168830130712437795253580801741558780569,11419337388782131768578852618687876898802766490,148890493642899188324542327505633022619,159525534603277171682691890335616733852,152878826756484472554185478461829550749,11419337388782131857702072376166108534522385054,11419337386787721639638310264482749159730713247,165507547441378823597490066094341100193,3644650234838908650420291539619,30108185147923100734116,32173968282603196322469,33945143970446965805734,34535439789602838221479,29517817271173190390440,31583672463447323906729,24795162540335207420586,29517817253581004346028,25385530408289024742061,30108185147923906335406,36750039967126250623663,406215605132538870822867632,340930363831959589640278705,360275538129070279925764786,355439244482743809409618611,423142632912737698654917300,285340291935918021595534005,253902021312832249476518582,406215605402765844656951991,308303240906033340366492344,279289906697023172663087801,3723878398533908715125376586426,3723878398533908730530352501435,493256788495342665231176380,4120007117861997082942353642173,4120007120223468589941995541182,4278468280955347790035913347775,4090301392622498481251604566721,4209143638755366494641562391235,4248709354123799555275068379845,113023029958,475123491568991181428036296,484794898125908214825685707,18986494603095829599380787716559564,18986494603095829599380785569075917,18986494603095829599380781810979534,18986494603095829599380789864043215,18986494603095829599380783958463184,18986494603095829599380784495334097,18986494603095829599380792011526866,20446986567810363258725472457855700,30255578934535570723541,34682797512225863111382,1911607935235998296452471067353,1911607935235710035289993777884,1911607935235998265666145489631,37783417951811477476065,36602663928806581244643,1361289658968427483038927966724900039561959,454574852247070182097588969,1252372048728524242587135164198878468510442,166173459780896683451945461498086232811,291385954105665107338072812,140913827445406534054744458985176961777,2060145022143449308805405610738,3819512132756706036,419653483228870525880994187362463234820791510679146908694066631415,2416739461273719756116578145016,18986355940512655289128349717107449,308312981777792936201655034,37192960029468036305660,167502525477800362327216208234809529087,302267467019816075650634497,99064255234,2416739461273719753907621892869,27156778182317086839559,268409573888093161519682313,3733809719270985422684650345228,80271872781,2436525944407211570107343934222,34978161647371867460367,2416739461273719729718365950736,165507547520611821815032862204583875346,411048357058066173695496981,160190797717480926928280161294508757785,304675872664871556519203614,2535592580064181918812093322015,277153449070441320806481346283101098787,91546620710,279811905220486822755186768686405522216,696978715322273223973710376501422668944170,24015403004543045831202720606360365,148891629596506828956982108040135054126,277153449228916991009379161167478526768,291384330143556117121471286,2228549600398350246456219407159,24015571418791378763220315990954809,24989077562165678022353925388538682,2535534550296548722721964987195,279289906678997778231399230,148891629626213763122372390750189916991,37191933081186291553089,163513705180270131314024230653755331394,17769470778161000238398614088028996,32173968282603196486469,82955899722,61149356139072222536005628373580256076,34535493832798366831437,36306615475246240863055,71783180105351551290357731702549910353,82955768658,33649887725956128478036,2535573237251068082550569997141,10304672454427731070294098092790614,2535534551181992440460926030679,80426732138609165279380033112810230622,3060328028448395935792596390752,37783526057994817868642,3050424501049698372588841571176,22717170333585195676965467746669417,3724005349912121789189585638251,3733781917667456045622029194092,154873642315726341958004615903876879214,2436553755900015493231129432943,1252388666025691821964004801761128637928304,1252388666025820576191161550526044885095281,148891629596477814146979454010664031090,2228535091960079097015898346356,166172485690398457189837095243128574837,37045314008291889779575,696982703006230876627884922818824138953592,295012731672674566862410617,2535592584787124932802786136954,32911838036754411623291,295010370201160965587342204,85080409585200949090504828480282989445,3050356800613450062417428779910,2297893588806168727225953850247,309522645467177112707240840,309522645467177110828192649,1361255759516408360197053730528824851633035,9724235716490818579913227649950737809249538956,128285836947058910618815334846490874767,24096770406033785638477357816877972,36455018197933184127894,86238945400686714621380224777270949255283147150232,696978714185903634628921937929201616294809,20041001625821285019057580932993947,34831632655242214118301,2436495720228595419067758449566,89892744090035923056325637579112764226354628400037,1252381353324494736996179059157894088758185,2357267556533577324573147829162,24989077512599129068293971209982891,20447154954256206821151155791467438,2535592586705766480249178592175,25714123101295973877070237177899863084182332897270429345059781,85080409585228759254296400410623382473,34978918342278345528267,2228552017806835285577062618060,766340952180204689318463973796980363659709506481755088,295009779833293012843762641,37192905966481298559955,10385811996363685016678019982037973,22067737067318784428360186361942998,7356864646146765486852375785961847528991180199388343571418,2416720116099134423836301366235,285340734711810198651147228,285340291485461300493063133,259947093583189105867264991,2436561009897618968197820126177,276876482852898333780480994,24015403004543931401038843736167395,309518217906306064357266405,30992789678531565876414268742538214,3783299521304960611864435200999,31288488311733822854121,93547479465173179813201703349839792069370068210671,2228552018249989541686609056753,2693894148418124077380078539764,2287990063768852693607158780918,29856964820279730287453196325000184,28883300220580402643788181124977657,34536448719079704204282,229723062631075845329589243,93547211899800236585814331865325078569393816736766,299846663739398846291907583]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 74145290885619761886109574284250706018039158965393685628153248534097274556897942792172752796344538488863337356029049848627577474022415621867366633006376306557524072131764313252362537083027759104551871852010161133797449056293085322716803794129859904509046979459145916977361868035199752008761104862829956051820888159956171695110502698019602817532008352078078990628466911059795277068657944816225470595514336096964401540350101467593290717024484885826100666256459150995884099408617627656169871509870506797586010251952170812063758696587938452466823602260703078591018166133918442502341455813415491364407967054274030073218497365940966223158771921482168049342026803766944479481781106123899065973210197309534205350498959213614622761673488774712022218638541170254149052764071134863987058680966454224807388602907623463545092483582952032517568982943568830096940692833735859676296651514114578834654261557879579127034928292112543081579670359642208314876952316828706324818927512245931857871984034597986365653524939604528445673233820614116456846381098769399305100943565444732987496399253980015731795533868054098608835698698868043117456888869564507082198287576492721703501093403204449370314977367607806289346208974089497034621249673990280279406235698100445381634634698646740824866550255194103984380523536168533990577547556364428963772985909645922802006365192312394254549477826612211804382947156173295013477880231054517548785411735737674679420029361867659450357271869382528478514988082988551671128230200952502173098799511454020781691527421880026782849320453020977793681161988066535024893122083522561517676579449851345442657086514725424823750606518639709576507581303054017552986170129535780195547093521717743254113601796291088972639169152934929758048144890082106663244358139081762867261875140667580876491408439950612056010003214788279603498629449347944190476157918924677866244495415210514689465835121471802292318870800019735340021871041501176775543617342415265526010489355512924439373835258507599975480099891040055200240795463014662392773222677083324294537225724611033488489728714045272010083340314029659036393434254469910378466795733680406335529559390328428935551315300934104778790216025264086183669743894137840868467635316735496630176593525452698266013626749746630814700253399374734361241907494371116378604338519758889353181637508783087104504610116352910122984171299730919354650260327855977116573572940013030220404532915529828792205067274013737176940138163679397919785931556831153915508136185751813125268324342153506974875175909363948647379516035188796991429723927100419364668320483260289415861370412945244254375455622773461929798660189102318779049731663685928093500748677540030720252223971195925987954953194587396441204588269377349803559643038069825280056784366206620364613395460649658466256391462488579710893117938653095909816433096620868124066821384687313854797683640635996341672636135633937226852070998577245013986637190261535942602779158593718081725518297123435095557563190143228672462493230152650281125346558828318184013431247761648258106918059084492567971120601397985682216044097821937407333911101396079364612700443859692511681501120742499453241529022345440746699043549475407954888430059896966845784690818756883074951330094072764148612431854777749094526631265078227159153157364082643271465295769414831588754928274263002202678019771524566964447584280988213454456300283023381855158374707117539983524564404826573025683329706216774707170370246404237396353658397439832208407414086014356092893347038133601579547197088552841131730679847371342612224335774835831544012937172443340345614434354935920334174321100874104970630338779929187615780924107263870227948181482680757560415478382774899439305900564645643015735508638992644490476015940678467801676224475872234320841184442803147058843109145202883761544145529458728653060951544287896438827262219273915376917805076440330670730775134970657824846188934569339125159810928334129678765611562442322967632413363585134483968276942883839776392768)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36602375944750834127872,34093618750726335108098,309522645232919560387007492,11419337388782861707530317780763545200091862023,4143813095423579145,461828407020607583086941194,3050424501049698372593137062924,24988522910625383073479552463049741,148891629596499575402064420265086817294,3050424501049698372587767829521,18243686561005654557808087485114705637470835734,309521760167550372834743327,3423140386208715809,37193104124839399691298,309521759915285021760066596,85080571794990405781694210867874370601,152879475833205870664771213570642678826,165508440025858918225337009589660292140,309521759573011450078991405,455773889440793453876876334,10304662541230549831941871387677745,261155133526676654541411379,222466703393909317098968117,1355839822481570925042163565730363722306614,31288920883831541240888,23204334450932379557535878146888762,2495990589688613428991400743996,2535609513438380730910772794429,67798741600669224645452894423341995071,2486030248237422958730123547713,24339485793635942417321298967958594,24339485792427016597706669793252419,2227012519653604516969650643044061765899332,85080409446566169586263853060223276103,36602664199304428950602,295009779797257610433041484,577178715886279451109385750502753301632079,309522645683402684265075792,37634781048553328579665,170161873994446090742926733858180764757,36749337333015270102102,2466267935355065087440246281304,128285836947058910028357394901199885402,2416735833167915194939288622172,20528215254729396253992505972135005,261151591625707115130426462,2535609513438380717724418380895,297423351251352848142472288,309521760131583148199023715,3050406367162404153156858975332,90989450219102953293348271307022768244991935255654,671437375683057604647930438034640251926948766224063353494144980076,2535609513438380717715827430509,20771713134087214659384079620969585,3050387024349290319090063152243,11151712112846314364934975364545932863846323318,37635789863667294770298,4209198039530868558936199533691,36306507388855183971453,11419337390112333567604288557778938056029377664,23041778062448813709110373809427585,23041728506159402168703226862933123,166173459731331928607828339608989144198,2436557382677474330519436203143,3819512132757787784,10437935796064415783075042183326360066599031947,297423794045288006176937100,483583610546485832255607949,2476149696628070683185024570511,302264220284781517201020049,2535609513438380704521687897234,10225109599637741990550980380364518357369782053277582628001,2228552017806835285576793920675,2099763938661282206735015777445,11419337388781563633315684073838433361872164013,196734912025631659155565027779706819758,24016680558664473913482539632366767,8600751901146032489903186796156081,229719520423821910183744691,2228552017807249618943145874612,2476144861367676229619079419061,272040631477986096472167609,2466271569364566459110237279419,31288416254140858668220,165507790800559327367961855542140212414,302267762492004611255801023,301057360662648111432373440,168831347765970868599088855826600694977,256318840042486368486102210,84046380532783832847402446928508804088403922392260,296215310875440560202355911,295010370201167567222084808,11419337388782131738859828604769602144206460107,309521760131528181208061132,3723878398533872664338930373838,67797524626382444011397843746247808209,3367337155682124784364033807571,89162127075863596990073749336168036950413779277012,2436545286334863663240038782165,34978125583382422361302,2971342630513169611492443690200,27585225986602111447124855753577690,1911583752734730963988171494619,89161814849089287120806805234770945589602129155292,149555675508627120747522684244203803871,2525695103493445145635467236576,33832128924828120125821589575046369,277153205770623905612335743204943074531,24988770503469386293974805406061797,90989360972564022038671329571200339939774670181606,2436499348039234091454317663463,19797899940475415060339222150616300,10385851600772502340019491095221488,159526751795428099865645746895674283254,2268149173217337386396398392567,2268149173217337386396398687480,243021246520722781740602620,2047364698541441415172483304642159219184894,4090301392622498481252409873663,20447125186869404013493914814944514,3783299521305122776650427077892,76513318149,2060165573882382757501375747334,24339961177119318538453712347698439,3138913080782296884302281876512461060319730860338083730738,50623747196780858246380424309584034130813994568089450231272881,153191100055306980150850646993061488409932758180261285720930329022041650471022034210657731,64489218758269371291161916442132707468641179236100024527059494013543473737669260899105940430057826193959339365846,523359004220475679847905859615581777213940074897211498508459139478020269334003318531740430816215892765975712450811391]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 78404640532531869930206720650693757754827732303835027655647953521083222806344106316684584254294630125709257493266136451838289853093459028592528749008601405646066377457542692085680057420411685755270665365067320313434121595241279668414060747378622320447351693715278796479789251169012362436327109099246486885013226379717060109387684175467499106696924140885111495140090474667721540930650102671306781989674861159239021146433470204587202762040687569865832138750879923918163876532704616655090457854832440128817263998014830025640404882534699901246407966587887071024153213355003578321199817217367093597448702829566415593622999551460566232274814682347030209631549819578682209205742564974444249161280821375900997090686926137081407059923581521912670042991968371543873458715062283356324503782573768522981292782734634556681731787327785552885201926235697876952619097609889570147098449705212975284193057283619552670234961958620458678939947274088731969893196327696953432345607628673653787482472747235619571379773377618554452027112621033784552033975718634706687494968542024105863283991771696428636854784215252432174773355668192085382707633195087417190004821337704750787666129635102255597590084490539762092154096323098279480654416790857863994081224020772816253472134421533319372414463613776990698384115295037759151229829103588596351666152113237603842285628127648287397033469766719645876336220477549911494117520716083467277271954779684298051787752613913838621683532679690586733335735761856004651814044104842802924444583536573534934674788580937935241760702923402161622515188444265935207895618594486900114327926305819424312374415170030520524465231674304669014917928856057823660225496731726464050631673387467649040614187746773775670461007334900195886278101983290216170541354359496962425595814608049333299196871059107357499230691667755564295201936292883165016067852249443791591969983411301476037830253015633230672386566383578955731979639863473153856996148848841823766126260039888586998107123700640486398010696432208243290495952769951526354895165796396323830868063846754284970701342194337944780973690749128317327792367460181141442990207194899157406448532703939414795337899893851576146499815744352836167161316271707282567518888244261403515633222329548810130761044769951580525999223879589486935465795877456508263130990136643365366094171905633681382327478805764878284183651838834375133934124619311370469984349338344615171709013497440557603529840598098075440722645278090267570222867694926912410574032908428794532966785324823095402369487812844133000465503027137835799739121168328600998152832931642911170714919696485715557964774331833777568155017455088384749208788493271500270030736486723869613626726597385584984458795396375930316671460018628609879408866652652937579530370708164459231438865959754807455340322063030244995896222824154035406800416451036173327081951247756782245798102114996681492894173678424032512710269026869965222185491085842077231954606199305543876268841834963626180970763511524193180610038635421716211734308024263301158293003866915100451533175548552902077215042938679698314017309523194008047520714361696021102226814165934049455190776362894325589645190817368524089517699231294082507977751793042213214751368700880489421707642825523330635327635512471386731428993532072078489013551944044173331653)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533818590357076350518,2535534551182010439466004026936,170161630040958856334480626059168978489,37192869922289237235260,2060165573882382757501375616573,251485055405562098671294014,766340951867907114341741581423445863716611753663927878,766339856098572719737013273027568493343384515680572999,299845630667687509874742856,20284826335851861729320266833139273,168831428945123257999726918723241383498,9902581786388643486213077733120642404142945867,32616690140372225660493,3050406367162404153155515979342,33945143977044304172831,11419370059213156107085099946985442276607399761,3060255481682175350000681490274,1393966070950651350560617412925486209570675,11419370053227735863792577698625182305694947188,93547479220146613653372418283306147258087532566500,528179382817435567519021724065371517655014,33945143970446965315559,326708294928299440483630191592222973532136,163513705180270131314024230651876186093,11419293806716704555684149613175411348932270066,4017553956854798325,763344507868349599215585528865909857196368216596551675,9991713973825936247377720835440564184969713663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 70584200524778600332756419032976314226088599258298373161506523009175845015467389191786318742585467494915899357591627514900471630654716986818453226566677964583333536143227472549434093167277067210173922365037147221601808118121719248524821118501790276725181628854330441923490477077514025589682639262902459508115475583648900134958145368476949755905588137529989216044189017428572726528373152845135611696052255580267735043153123292533301246732072733425726086508779503389857500884813295114573048196818405109314362206332037212045264158001423661469607770367493118887456824978566837364295257219848116155029702674788779282089013730298628690695988524778714487886551079826575126370374724622184601480754226553970795994836335500611193635701123285587572518468125264634765505816037459479206163641088610286934312024110355899295322465734500596885728808989775150586235622408934505603967665481221533983608067834909041344776605242031338808391730934035667062345301716018951944779272605062534418232120387206316498338811642824886703561596796176469695934419942515400432879098997084983760271108881052707867673399025929113685627728774329811601672023708752044211633721991392565580806229181556759108543811349523211698315683020442941298634967986347319487794805053139457598647150553133583278492080229045403728438516856599574979108416966141043652555972483598280386733914476612779609130861258892936620718043034882033483395523262488690569713060358099791941840158793070969731402327571880981180674042163214561113096280352228821456472968855670666698958704824670077078435847285536500332895500377192324978394007169552541575162497271827802895206129035490163101192579631833000404494338253209459693943349765516101695379350418230832219684501614367415177640271399177445607778726017586640752853854228467183961342350638454150979842243429858829700912148838666453003647467119196389030140626889394356981570318179990520143571821737417278981151234750429687875981436844962609290911632879174246519983014412138444538556240022040981466651113229359051499764330701072239886806592426753027970713692185710553237360162020123788420286176801039730605120319223387873574529976773079539635776395381034727080275511224516725625325398136044100432398900411132247202076437801298161906181772059294431261248768603679662760002980698630668190208322063211466746296325410482723601359928085871262091056587464915088515613383014982923646169026784459446651960435378439754145689190558348025033392349975969157578944573295846329468450112122437037993787343118959486587093523766657638191331855019800055496552420935726372409155696550311189575577476850049439383880530064210142818099827428374715396480529689957693080133769986655145542372894052916264560215639526830088212123109332610549936642038042759487608906725562432954921290430833088072966631039464751797380478860017905591004982223196440040794270216454222591222661062542409947076723075986277213916397902651547793620654957962724607114427286574072060)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393966067137518728574403801493075026942023,303470489286794794766309449,4594082886394812490,18905483822641029969181567224780876,37783417916627104864333,37783417958408547637326,169496124033038840359908734616171583568,19554570462066564673334431769827411,1339511587485447807296014859680469028313172,297430878387744801109088341,272040041290279719398938710,372357417537512892522469463,272040041236183747312162904,309522645611327484350404697,297424236767143568129857626,279289021235282238562310236,233347625940143951204358237,1393962083347991709469889524453162931329122,301055737187024657055357027,264782796915679820830972004,251485055405562098671163493,2971186666095715317053902723174,2931588307957733810748174932071,2486073775323033812326495164520,2169124850849731419436969728105,1257893376615922043660958734446,1393962083591657923282509494719913427605615,2535609513437822187798076266608,1049896472307865294177635113073,8921348997653296067996389265675967936331651188,2268167311384726566704895465589,3050387024349236258299932612727,23122858178429835316226752189700216,33831970449157917228006705197619321,10385792185696870026159227760056442,11419370051901022926415014332425675033051797627,20284846158609854566378692655388796,10385792168770284373316627180755070,24015492190628864643006710911539327,10385792185695836269885367168309377,19960169089388443691848181800867971,70456386216586847059251190246918002821,51227231791569055676588494636759436280965746003255393777490055,3138931042638668686165800436755354380098185255366554753161,29856974723800044516414816594991243,696978714916070380360382073191302124804248,28485195987986680092906,2535602251470612715264715299051,84415795537755828520043403888373799150,152215024064888144069902791347672062191,2535592584787124932802786138352,10036386256915050928280132561664701093961799921,297424236695074984881854708,309521760131528175302449398,20609295332015788829547493075065081,89161859385244806255049948667796369800594458548476,9679574333738560967920291785288638420437833983,308311653576219420471171329,308304569071606643158718722,268410017024282097609382149,2535609513438380704520614156550,285340734711847580704872711,3050356800170584100455439964424,64474454409112587928727811650118031626,309522645611292308568742155,24339485790008722218605243905120524,24502408684908899866776931010025742,11107056168630158108064251487397344235224963343,3367308141019678070733075486994,631635859755516942799583328910709858900243,37634727007558166059284,163512407106055497606972960848680130837,24502408684908899884795727566805270,291385954105731089848113434,11419337390112333092230477473712474816323131677,309521760077484977357625630,309521760077484977357625631,2535609513438380717723344640288,2535592584787088904016773519649,11419337388782131857728669334529476129160304931,696973397761173743999870707913754303011112,1355845140529606680952472286009100484778283,304684285785520993186748716,11419370059213156107085099946985442277144271154,275663572050117828310866227,3050424501049698372592063322421,279811905220486822755186775288039217470,2525699947904541684425098729791,1339504275514120314093336072836346551310657,309521760077504764539869507,11419370059877770530833767396088551876100757832,1393966070950651350560617394880301374511433,2535534551181866324276317559114,28485177982376474941771,2535602259293131190792571590988,22067737067318341706502417332705613,11107039825769029027851344753275111806049589585,9902581786388643486213077880784666986366769490,28558900518836120726630940724336980,3367314186239072009213235206486,2693850619857224027070871640408,309521759915375181712628058,301050571432061099081242971,3723878398533872686337485445475,3050387024349236269293706844517,3050356800613450073412544403814,295010370147117773816502632,19797969284462789789188843414657386,3723878398533530359980925163883,4120007120223468589942800849260,297424236767143569740568941,233349692191672781339007344,2436499347153718307328715692401,93547434880024315058628619220412175450171009538418,22717170368644487329777069427562867,70525884701108372618136756490354319908910678546807,258550505072371583196903322058892646776,266525873047081078434326164420574714233,266525873047081078435623359462261528954,258550505072371583198200517100579461499,271842785030220741925941392661696092540,1224313083715950137508758898010170846310290947173456253,70525884701108372942694924230628474671222176749950,1224313083715950137508758898059737395264381680965851520,686214172418086948659537380985963384023473296287619083015559453057,70525884701108372618126859015555263237723149965699,295009779797226828402891141,28558900526089675608294316799990151,577748047471496136664924827668843826829230796840311177,411048357058066157857315213,233349840089919732853709224,3723877189608089100496201882025,10304662521891426120983331533134250,297429254335577019732662699,2466273990020326920764349258156,32616690140372225726893,2386991416988733892787251747247,411052931922660649335396784,2416724952245188803124070226361,5709649632595450639765904421608069172983699898,10385792160306032874743317551552956,3367314185206000234111855008189,309522645683327902709422526,5640161338799407433919856762944535344163232921557604899264,2129479336930903436314551294402,29856974723800339790458168908749253,31879288760580645820871,31436620943808122165705,302264663042668083249224138,152879475833230049771495420076652108235,78929697532653565719632302055686629350144057678284,11107056167299712959724353915483453324078750158,49418004195220655452980714804287538788740195597615462932584919,745385574812032828288367284106863950610129481633765851,37635645818847963879903,304682955638128525574445536,11419337380806601623715747925379874594830031329,70525929313529680971231558556777344390641192147433,304675872881105928195971564,736386742829721067097037091301699567524716049826978288,11419370059209261844824699274752758789879765498,11419370053230332051838344812011177882605722107,50021979107758333401225229717720511681265360920544356731853311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 95697291838491091730803002093235009177153860806110661101723462522753326909613485062719335333858955487498702484779525162193852928199105582676778507835939681355966885583373362267064694557943797959062326899071365628267960131592978863972881479930256971002713652935077477998402740248344396948495369979330784102245158243559272690502071117254625977359402902610675145018489563229156597157319209970839373829071704305808993319401120805070256361938346485398808091223565836394634216243172448735621101815122016606853501783333788316039567631044168751799750487988924366432203140436996070413725785563556536496061154692958350711627277370293851078720492132982267931299264469912430057829347514252195402853155048257755592883469419540855439112163947891953459871660526790582115258458777319035427077669377533248198886928576499204278460521087961126247627970465234152215857599690764927731544947144743137812093092154383802199720387839347579524158784742097589768478028888516348552062482137827619921420897780410027888166168329959497350878896899657378652374356085453879856995157276524402421232563734930231582692509674831505715892634618531461312708477047540797516643617491412971219780935634759145213129916970441971402473758574047582946113507980537275153296622451192886075825881108376949025318164974260489611119403455954439675883078739087189136255647703364723147894876117080766437835427666194637202849591535055378377223448441900480923356006037794985989947963810266609578636066793564050677162370437890787283078487708751344050465021567233818502151486937218128179330572984820729413931489572932515820252798304108994520325707709472830151095864186000224070478112552821325294876361766818815661050633395058095100180363467036351491166090337814836784700802070945132408408580741121039283615764330967861664056136917012126218810611135558453063649425706965081019992055212210480804965892389573190924455534716235274565586394254559019861910379822797798108051903886775629196506977452702174180827974136028941203444407396794589012529830063556089544641339899899843806904499473831657130543731003362986555964226585306211136578215501648692391950049070021773324820484993703058449845386224418152154335034177291527588283026163488767698883880385680798492446231042966854704176167054541184983958439403925931170428692709173316823532465136786651268514923956392443572899282155630640498322766033732418135486025567668901720571866895898713540028939988825480885577988433621656180943577299007145489071866293686675418101603001620032895925763701547255937246390299738603696231100228970029020533363968605966036241112870172234863648534557773623405765872654236010229293960458307633622830324276885387231221446817343193233839127330791619840327093001194979134820349491147801400697554195828662513618037520275126452997877582062623968527158885052079535800132842049246984080274075083765004471220845223009122248274657515442447669954125165529579803641276543620215995449482974065612220383122351862655055427413916176392533313069185150656525392170814938483479569100646356175607311050902820039540999801754189902124728599328651485382199895446039874133715026096106905974057096186546537489040568150288343941191522801257246001720317887079961834414773469686374438774648011077339644162743913429484480648451158243520408315482448850964437167915181319732066383267232381011832777257168167400625672587596606346836816612106527934200817321858012936667320670748741715022055102698976378067635961707197109743549117069719578606707427621574215737642850343404941138216368317861400063038041583947946889336220465484757910512861037987198)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [502931884887518183662230025,2307781390870665064049204206095,30992789678531565876379096182626832,84046380532783832847650042190363555717724843678226,270831410996936424983108117,309521760167611957566511638,10750244244123223187535024707622684356578777630,302259054529800367040469539,2931607644130073821478550379046,2228552017807249618943146269223,37783526016212301486633,1393966071680818096292077530157796388903466,138255939232536870584416698647126874670,2535592584787088897419703753263,1125519959678420549609092000493950363319481901222992441,35126762546024131369530,36749967916137334839867,309521760077484979773545020,28485069849815329577533,264782354121709476276443710,309522645052762382226627135,2535602256193159359715667909184,372356974671531139325008449,11419370059213156107085099946967397092309211714,1393962083591568830289144205875180191226435,309513495017302269079624260,454574852247034997724977733,259946060457416992473520710,309513494891216874286914120,1257883702847082958498436782665,10884016038237891388555901936986861547655404106,10259502601916390150475419687393471504920222283,149452280727044694520112152033369889168046113888844,85080409535653122159773757137777597006,71786750255154611560057517348058438223,165508440006055502898292060618570373712,658861771611115532760543810088627452713554,6032471215236896417600184912632752572281932439289575807571,1393962083348110551713660920957366840466004,165508034357877938450656665691922242134,1393966071762423160502168871592840535087703,1225150123988847057968001827669449532906073,1257893376614931234149139487323,11106930919460634979302863422183762550306249309,38772015144030178112026314296865852850183596388018648881764960,2268149173217337386396398951020,31288488529444641348206,29856974740725743986920746115439216,28883300218163141336404689796864625,308312391463996776758844018,766340586537148298597101183440631900264022870358628981,295011108070930515604150902,85080409486188720408187519901994621565,22717259503954093552173531802114687,93547479530511382513946423754837070624792076229248,2535592580064181916615486478977,47410410663440937753481592338762964101416251497946047661873803,3723878398533872721526152501901,19229883518339649644468159026961040,685510774841808809528443176665060972090694131882269332,11419337386785125451592543299175179714004130462,577748047471806508748190865933357144502844461850434207,2535573241235889101223127456416,304684285605361614123309730,1990845768713845480738013846179,1990830050464581201713596865188,51025923141399394032307986313486695459880584322681981372340909,10884026937243897532080031589239174628882160304,164843095772086630362388716330688977585,259947093583189105867463346,222469359995307095705197237,419651273272110123481983284365233196153499493952908604564683233983,309521760131525973862292161,10884010593718641281322756867841995961274342110,20771574454571847336573745136376543,24795018356953785473767,1851340784626054464984206805778353072544488,2297888753102674166295080213225,166168672528053819742415013560416148202,257528356446190116398078727,2535592586410618522291388586760,2386991415807944093889389042441,2535592580064181918811824888586,93547211785431461767685868060219442965760532421396,2416730996874286876269943757589,199393368086580535796344335724540631830,2535592584786602444881293974295,4732912004886362449072593463683566661259312046491725601560,2416739461273719729719708130073,5709682303027043301730011855023843929941482349,84415146381855834886761147115072166769,309522645683363088960822132,89161814849089287526454997307804354002576188775307,1225144806752325553978677460729766480845713,304675872592813978587798424,37634672962157171809191,2387028896198043255503705381801,721435948328655769939633115810143261609885516722740146,19797741476890780271250157168892855,1393924860745111030644043437274969895508932,20447154954256502023191889649474502,20447115340175244891023092877499335,304683104022825814059785161,1388515571635441323568243107755661367057354,307104351142116666948590539,3723878398533872699523302988748,164844069377282134536930393012661525455,11419337386787721639638310264446671989300403153,29856974723799011120373950611495890,167502525319324692124102191981284432853,303468865865216715614100438,276877220794718876200475608,297423793991242609478179801,2525699947904433569438148828122,1388480342874376015229071985291855906348001,763338295861915632140537215637925179849800632401533929,309522645521136743473454058,11240904201946239534567874542024647284098210797,167501714032847692705944928267563572207,19229834001948184766542715505777650,85080409535653122159773757138315385843,160191203484556350753141287922377300980,93547479481515376328076045036039020106202008656885,11419370053894378251205459957285081965433592822,51227182784640842117094718964620464943329870353096746857274366,11419370053894378251205459957285081975634140159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 60491508695082500162507566093677024886075276559627229974951626855721430685063305236763057759644441178175209909760070545253206630445921462338786643776146066048183727033029194765440668992187062939706618497972503516149384260097264491641438862639632608822284685593692488731835952781217542607450767252333106707422064400366073287941549585877967596244768033840190719978187239418484450128511124435865383035754635494325907764225408111923058322996019405119179935821384498959205502543067252526251624760937888504921436809680676195814162763957082347217980951149374472628782916504323575387935176483070034862330339386196168261576428818381672770018453901589579415660174322249545382954380448608833056349027858098353242408967038443411173855815451272257853091729960524341368301583756486526982170394525460834039222412591795871152088085929790798718634667815158032694113653100030851885110852841276753489848967095188079870166246310838415285391094436184887265325876739340603397512304027767487404256122032411434571471683738886505113619604968007658856792823966540497326973262265381470125626563337224868063590294271558963557975715189880879805635826280837337951298949492650278901658049897482789975700201400418514047529906285914427605309243348671222381964808959168613193914482969644363796378155977932431622390151867842972714836372923998925173346627929612718992010543067701025675057713100148768816538471562695196695991113497108122642425026481704088374445597884734680126267072120069771572178801765925228810253450967218619211173458347759429129748085964356940154660829561385746167855416418277273832176392732962309286409199023106321352208609391313565592606408226359192422203530372804741564776510562861302504107376991223208830128976048385880619697183665588791556679302135282575134521015965441576485150658704085090267473711615162061536428666460621700319899864581312891488354370726796999372516877296534898853519075548378969443171743000947456313885796271795273083971667099854345592092484688785435117265251976259111773466113534302958842476360623611520878152474152862076537920010399053654261580894909812817404381376850635306072646509507473836883332376979886118585083495172996309018493013209885090739294143047917432419632433789337957324381810844455182707233639485658551224922979298655562102064887052056568709404753952438638066931125409616318255443259648739093193203823090086042507439918013782883797462306647437465076854594989686609394750370246044964350814987654739464239057270915216398722768672523916939607172025405748877499075422461796147347018817733696974125260664169393550451400716255058730859137288173450668892564640033133712291478283070492940468013959580863791032921109632004239214647571600334563982718628873547263005941066294967133422679115318101409112085785164613573723306578297104705721936222860497788511823117437221587534355641302297953213184107344808157372110573924829508947758701219704660785571176623504856479231591229826471211119374826763939822349550160416005526715954501288248548874083956487971141750088610542027215811606113485069616420477988397268130165195398609431318320757507847966670584928867866561223336946063793387497126345619191458247934511572099676581814217782143107434042615846204856618875699108682467423310125489213391139027243666436864484076091552230383146520197572031298958443070740283372698838519838964086823033035520243011308145137896431761126893287321033383679560144440914780056664616801189456254676167909038885169960531405862163829355592987520392646631053973616426437090385433834327026824154713760468960)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [31140950614475461434589,10973240797101630572086985925557503430237101309,11419370053895270568284461175171790787231259972,309522645521136743473454405,577748047471479780511759277514908347524802315118845260,308304569089632041884654925,148226853299694445740031996704690412878,2139393737577238715814478749007,11419370021990634573931811013401056142023335256,2535592584787088871020418604377,279289906697023172663287131,279290349526967332749221212,2287946543324916370087401495906,37783526022810445782372,309518217960358054099688808,297431910666723633908620649,2505867516734332337680407633258,259947536305046874896702827,760349160485685477295128453324521735094337053592001900,2268149173217463502580470619502,10750238799605352452519609293628965448287395183,10750206122528836865173670641942065663887416688,1393966071680818096292077548187587255868786,226096285172231957805473139,309521760077513567076326773,295012731564574960190135671,19960000754931576289883107172818299,2292222449743672630152914331697530260069758,304684728399063645894778240,2228553227175538874366638169474,1990840932863155212413169180037,132938459470697041916951163132259999114,34156647478486546852604745595624843,51426750328292577811568396290643062008588618654862758636854673,274454203418564650863271314,233350578031751258307173809,766340951867928892413143372034814367123519705162620400,11240882419886910318116922281253894154395688434,307104351141907758397038068,822206614276554843688099780712669268024821,125340270204347653728005526457583087663719679172171597838694997567198560472766804549049855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1651690930672800492551382764320445038152885720944991496246270636198258251187649937024075423262229035427586653605176896582732019142668577569124861465499631980218155958718128186575564131751268980443997427311214346771502439135664496380757196329783066327266761924575113117624985773724863635544455255286367147145259430118433117152896588582911048289835876818759863497240917078891201759652210162289181373155611710329432397831931919382801330676616783024827333066993552122136089684672686967798421509847707149877480486345133197246538715540834106857678248089241214158543539498208065097861813245281043120706445099820872438265435049646863041923627492389927672081124301172835113984748796982721299362397944850564807403198665073947427889094321380112280138532568891945343422722899805776820032405624885984921772836906725948260251945145277497830504844203842014350775240131263066917385362811179769395247258917123952410539371833678103402103221012513016967462949511706117026290559902953959755857591124650814785104260531007009385438270217462531374317355407419485254485965382970026027318464298589993741446882926161741984171034868419996996424776480474319354568933999976907088715666766805235192359727332697769066983080116013704705690055919505786485517349530710716697106973969028760667468320470202990670483041288703688688528859085735095693322222679990025754563814062707703132095979816165831928805465565946610679847722611213667322886450411052786342898712598405231940380009644715118832313806335686851254578061584020933689646957772218556159934246665843374163907977943061629062633575689864997297631956472318920428589402021346890418063436520806160331177162341273740274976703936222775493035776353722266758196419229310796561104019241998230448949942544445317393033534160807685209163906386251704535972077515882337942593903879973346370322325208269207070311105048168306395466046138813873957209295127139345815266268634456298276349182804685435698254800847674707240548014494098785774729128556530663028840914615694757328014807291828988090936022858940822060192857621094441074827239394694124571156501292657199312012955534867267831919106036713302955775354218255471591942347529235965085574750572356773173913979497923349679022324123303240498037124770117225153899334576623733160694480531733028096743566365763643015285085284174487417961054900087764063120641449709662536093195198477796604133331568000961770486464608216630600976895947014058226118753948095266396429159320778042917311165983109586347432639796110505032720253505877851386185793875660657090980389900783452412750897627073126237018801458928929984990290977397037851031941031269692149714595085052892425534713436750311102552531418549561458004493879265752639649371871560279063550022098525447672812726502558805657925127236188672127358461524964877412112843961257862359920175248789565378544927421418720061507049863659343178931285563705203919861774121848106962904037335078888473136331024551252298718946691088833688308578869221942460048269857120824314043418800668962808)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421297380431233845605856854051205279707998242664953586561209245289,281709381649680333206658666,33502710378242754944634,373576822332854843019665034,170161873984474865270028995375220530831,85080409535713575534448354480558087825,20771653702077174606656817006419606,30107896884559181422231,33650104151658129170072,34535439787401395216026,275661653156333624854224539,32534896612192514457315205617688225,37192960029468032147107,2486073775323033812324343783076,37192905966481294401191,83766378469004754475041184202388108401302892613234751344615081,11151712112846314364934975364545932863573761707,47410410663440937753481592338762964101416251425881845545737900,34978161645170424454829,34977837320018503048878,19797741476888418943878138688872111,304684285785520993182588593,309521760167550375250665138,10259502601916390150475424114666092390741057212,15659694097567212688447393966235330,6277862084911159010993681465872320002526569882040625700550,1050917576269930193098437029588092919619273,32210378058534087730681601434328778,8609116784803268181481309122299588782678515406,1050917576269930193098289653877454026186448,70525884701108374159867304387876416781233334820562,8609116784803511748685312683416061574357950164,8609116784803268023008059427642403136427138774,34535439787402737393367,59462985317066074347617486136873309208864776545308309569347293,2495977296375096620244014636766,297424236713100378507419359,149553809418008490328086599807335800544,30586943388243852857990029369286375,256320758936283761515044584,309513494891214673652784873,8609116784803267963586941231725290456197766890,5675490061373899049574839044120045869378591154993967037016905930809067,85080409535653122159773765935213780731,754362849154555783563392076801682969056319349674385164,11419337380806195876488471749140971465562005265,10884026937243816481697589070641883358520155932,1393962083347793634227605365132918500761373,88066045449350499463876583234994190910954198146847,295012731564574978445975330,5823988620149351288827555438376359794874119971098757044186279558913834,1050917576269930197935616425998038103105324,307095643360098187390885677,2535602258554342601146195549999,2535592586705766480248910159664,11419337386787721847617072862925061036019949366,11419337386787721897134674434340272031984918330,165507141812969612085923454043889999675,1393962083347793634227605365168102872850259,37783454024602115383124,143572851384055723412567124454508994391,1393962083347793634227605365168102872850274,3783299521305050683868794789731,24339891873029890508270741239013221,31879811257309774585706,31436548934596890369899,276876482852898336198139756,301058836402119036642303853,280504588657459513487662958,11419337376151301485313216168208663047342792560,1257893374253747957525649825649,10385792173607021534202577307344754,34156647478486546852598143961931635,4300346259356952653089405051281268,577748047471496136665736351860550833460175946812530549,760349160084070614566436898069171300800387505117339510,279812310759717196690323006113727815543,1372178029771351357195844559624349263765369,10973240797101630611707111811769702385456684922,9220415136223874209261204767796820756197782377593748365179,39881383658228796870613430416479362940,291380788206617160766234499,3050356800170584100454366060421,309521759789248006552526727,309521759915375184396984206,11419293824663554613981815890931409766259236755,20690266514104481376711972817018776,10259431823184151744724105893568823380603183003,1911607935235782097279125430172,33832178438796863478068328027955101,1248216308191489494965743169215048842376232312106688421,20284846164661568042922043758976934,17525913505489836576761310844559271,1257883702847082989287178280881,3451190793743341956565961133350518220010236871941145956117896617303986,28485069834420552441779,309521760131561158234906548,170161387176930189171688992230809018295,2297893588806168727223001063352,28485177982376476286905,307104351286267039396536250,307104351286231855024447421,1524632500164478726214872552871754740670399,11419337390776704127111054375274216567612383170,11419337386788614451940479583725704714811875268,309521760077478384851754950,2278068411928764948970985103305,36454819997761696735180,309520579377813059704037326,309520579377813059704201168,23041659202071154784197365249482705,305892030851352330064142290,2476149696628160755177571721171,2466275192452190033518417289174,2446411331277012331427927039960,18986494603095829599380785300643802,1344937492512992106602347112327793625407460,19067376635367806142737281919623141,309521760077504773130821606,23041778044314926414897535674621927,16308968923225959355039567047172074,309521759915375186545483755,564482393819662004519558530739029746836025579206645117295314721969329432049309599635450175512953191047157,3329954962509209542363173611987269484727147989756100713420391577985023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4791155484158386261476189866607573417881111538308685815114470848102671812198151518685320108488335735757160199889271956443097387096991215934711188941958476065790689461239184819266285584789539741546657777649486159868686945825402545981001141159826461568673107362531894762890841100036951799000066525479518580188459860707207895783692162039099999195260597507942094670831028646690752849162700803388548205075334259944436894584614802339323279921842826615653437268800743262619609477638482890745223014604623605211076311722529034374036914290107873751635108082743469664413758603058505358444757829627010282343509647695270344578600789652690581647271929240756042167791002573034107682083536340892530840240327887898985762001075252437322491842831960437968894822811066807827082009878269343601831603960656788477419599398725467786213972825238180232320176767376375877365961038184111844194253499841838669591728018837502219020900142909512746900740951204994732618345058476207831387891905394231115760279660757510274586178688015153596866410778212007086808930245245830907433454726981583459701425759259230792184676536917686193793928358874839386372201535242934461341149130382223773552839618084049133047558000398326516123216365173439068782813924380702342836971491761152739928970549820312792036912550342355144386572998513594036734769552827281566189890934686981501873302089997325858795685446469399760452302603919843079939638624695625803207534242470640493418984562264736269529287776475856839604520371945933235232602817238071524255729137792454140881151121059855532964628885792708628480295599768644083647726903417283710571431726229396880428402299660090618813304833807260484939437005029570403025300065895126891470222501833548424449168516827101584668978317365982324363833885187766380057738837956822775918364684586248088460431659784235797946112492543728312450049110948391355320236188921277085860802106924973218597085640823827468891946007973319882674090093742549117403254270579791789224784832442636558688436418471118661160120727071869904479300815512304833599895424235769867896075105074193374992517644980724810056248185749275266634545672858368688687431826497035745707645680151822645604780361946798906157846885609879368666269848330462164318978557134053795913206278040787212403582299082829442620056309675597996660266801391529639779638847081956456165443206991590266927301396656213915315675186165357527918279138320630440877584857147413769955259464150098069172215478293479990595141499838066776629478256541397843301262602277153527777642478842126647808328260923599729131103128551649154428616675222858621923071912392503221506004944713796617523975727768477657158001819885951800303582426700508966426099461625856792393953045692956475658282101158992048370162017547369607467478669446200866514682071856913198440257117669150907210371838165178767638605628031370495727211623490964736648278786661051546729283127059371623716714356659016137542541891643000916231628242031629759095817297827097324139112650717123773660563384936241685925183201285733811370049355575830654016967835464718218704326146411333368585174841551452093371295653320119285057188174263537834900286468472473505231040147159326155156656272075390148575385249359006813535141804091014831689548682026008584167937448729128278535442878096659033351722852892981257132386630136926479287600152665830856951631090789148174009211523942094198144500109533571602015587012306677911315775013076874770579883881650131597256)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2317687329479471386643161554998,20203666995344106228678834178105408,233350578031689685655101507,23041659202071155018391145358696518,85080896392775852466333774888106893386,1248216308191489494965094092523873877280856332101918799,168166328010933110013830747399317758033,20203558037277688427427986583461975,8609116784808136653128130226208179083282358362,20203587762345888685882723935330401,1053681672501796772566582421399801113493728165551317095,20203558037274736876314191843958888,93547434880021656278118495730239641052894428274795,19554471391804572695708851207872625,18175247745013814934936298658340980,10170054561317456021059702313187381294245257334,20771713123201864696419969221959811,19554550636892048813030594152636548,2535592584787124932811644510341,51428197159738561332754233716138761789972247934592758064652425,721436679079534323094639605528901431413836979493052568,19554590269110882660295567371804826,421299791328806577570481658576296023351562098852139456102646849694,421287938689372797432368302410951931123852581854857303315939106978,170161387008612657560837492749985783973,500954137036049498683407419134532070318252,297423793991242603572076720,11419370059876472100092402522601905657021866163,9545807976831171804194962908844075811606503604,6228804270864520306926371223978261695676169196230002778293,18662045389798590059996999520755894,17282524590246458983315734947307704,5709682305021290874227668095783899157750390970,290170681885493378407735483,3050424504739119251528302043327,5983569060981107731087508896215630347283164599776420733122,276876482798848541182435523,9655496677275328908412272786710730,10259431823184151744724105893568823377113522379,18905473890105905683509522447474896,2297888752659952308526050975954,1344938158749622383852116517543897320005845,1393962083591568830285897506856210393866455,2535602258554342601150491009286,93547345677040861750056965676847406249913777299753,11419337386787721639638310264482694181462385132,20771653668227251747527987142992365,233350578031689685655101939,170161387127440394222398623590205235700,170161387157184805088196959796622926325,304674987437328797353288183,174613632955052598216829364568358406682966143659175839110081669962938494624255]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 147089915615213813628435458331997145782868760499372737760932774587163548498896024490861478471823979600823682717240154314755571289060144610454606235408907241032199506050276237508521397912140282702637852488077519221318683879041043872115126583460885657261021350468865796414814366919565828144644611125221780117939179753891406431349108282462172060688279883943206656776437922371116534536627417833770840921748743383568187726453301690648953943891028101794639720458890597391281949838146950218020252086112557650497276309372703127830884047679424292833476285516070151185768965796498042915227213847190759349277337610704315304098666320413541107896187487635139376004926146930165585562100534445534173484561451230845356164044093889952421611388046127320533795085486675755644071010804655110135217958329798144884352133619718917430127955641580548159395738402852816747769050754277330840225458441076673308895779147223190693706396645470862549835914626268552249339303145189295665754903081114881374328298291647570904361532232348779929329656523799100250662555793936252303013903440782159788005135830349981160811614018755324249939074117583059842958263953121301062392848003734539174536304745132226955419632825643163729302777308670200701536605947355679957174613930150161207054614387584222457956708314528318177164080985502553862460794142307336075518655240453446893015180922547602291996699703812297489264372311140893858041539556588579082986687162085562492986539166230450784415199668563908032194175408705010232357729617420871388808490266877320786800598568782090844552272157563759158441740530229171516789090569123044949343386865438037049036440133360120515083759316359312756507559363757324782610035795287211664761146563574455371714423624902583564627252507443121255591774084288639344062679949881071125986984521981675661690987378297830534152961443772174566469483375007831916048367687610664198954955379355973515275366904428186313275383651462601546226721334389456056703813654876797460660472364416622585936496162469256947941767208470284507515440615313006135485271223779687223031730564474888944790470417911287971795306087809794804847491231938751587596895395561377908724729638773826729549098684061176589576596113587296386583313463381143223332406626967971594664567680437951326982904923859337711560735850267019968456626789216888711110630429245237936287744243113948940460934764662761882165151080142262918791148698534381797132713305457078245346289801637190817074408793258573618827860998921909189528450231464381671162694853587279619667801288510709956182309997512442249117705300658639135359723906936835670776070652074465458899684129838563014598353338351024092496896081888703366381794962906173944320533797580416225320953121864626913287053969757952232167092682841640751011607885874433692892235689895059272875935388784394672339554574174590454773494049129268816782515152157809844151737377011964160988530317728437067743745050536719589218587090613445485690194774969267699439637473402594660443974116770978678430400543384359922888818378773521402639180150551523096290309065810777480170128382147826706262117149107278901572856568462112893969105854023823052015145656624838073367670366304318538236)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [35049261689694742664409618054455957,2416744297419774144188091245303,2109704938332592719011907379961,142907669439083910963441446118544515836,1252372048728524242587135218242073460089597,8609116784803268022986296844157704983474742014,51428197016056507553020750710411432804528889716069325547676513,766339856142918302507541184774119499979180966881436529,90988736513562909061239551989488004645299364438900,8921348997653296067997598929077099744037053303,1260188929604504254331422019287238267805431634127135616,1393962079453531373826785090060895848407937,170161387008612657560837492746227688323,275661653156300639505392516,8609116784808136653128128602750572211405202314,168831347765967241821630011925654446989,168831347726308429718840234106391405454,158861732109729487638653202209263100815,148890493642899188324542327500263957392,1393954771863798629099557003023639507379089,1295952120962572566706232212276229982135186,1246922878235265615638267310146566309290899,1393954772188554867245526522819576159806356,1393954772188317182757983729806795527955349,1393953442635802844183684099216579227034518,1911607935236052377026294195095,20690425021205870266932035971457944,20690425016370166988473519272633241,1911607935236052363832154661787,15659892205453741072698361242985372,18905196591537105758327945043649437,16958085269586545397576232362058655,18256238722054763457894998087312288,18256238712382766569046449988314017,299847992139194518105269154,1911607935236052311055596528547,149553809418008484719789962054556197796,37192905946661630944165,2486064103472998382193293566886,766339856098420260608642194273697365792922848848159655,19067733166935119046914294597297064,1393966067137518728574551861893798089499561,36602447894566155887530,1285058432436388985455777275330342730343339,11419206704400956567098746895725884461192586156,5068891270001184464282535143868537137720628839991611899429459198747565,93547434852800394367438600806982708798576118997934,1393924860826260480938523972642189667214255,307104350853677382245065649,11419206686454512523469348593337267514349462450,8965950487385580948149686773775905873372652467,1094476377854685184006675486036925359858612,11419266602071928992083837893884291897903031221,1393966067137518728574404035739629280338870,11419370045916981886975540397654232475815551927,11419206704399982932204773102368429550616454072,170161873429872891671680193329546929081,1372174041925074999341590952521887437464506,307104349142298527922693052,760345504679705808399486695318415196958224264895964093,421295170302908782475896755881842750446841599956640805995794572222,1393946128717581954836458160679302878208959,754357367096146320570453447789089530103036104645452736,6277862072853101458878374868615976119359587598910830846913,2495973667679122206547114369986,1393952778021804951725747647313049086862275,1393952778021804951725747647302053970584516,1393924860745111031856511374104505808856005,307104351286022946472633286,51428197090892333784781920042254667627950896382421359396168647,8965950487385581027391148800599924044090319816,19229992473988068232537145978921929,1393946131070608871162830575589281456726986,706469440677736961501511801168314108294480885034951627,1393966068679199743153285900480116933698508,18905325337301191437876534552568781,93547434831019664428506969313580926308822392775630,93547345628035547885062048197878471207729529005007,10348596689694479662174826699739146211875627984,249915310332793356762895686434809455569,1393946128717591860775066966907329709614034,8609116784808055543304010540879992022176900051,4129911850349087022102288147412,18905473915493938227295473259520982,10884010601695794345776368990694590293919409111,1267796896192209237516976694232,93547479388929326264428549860956802192267067958259,304677791720868928502244340,28485177982376476287990,421300394003989270925440688742789865380762821221913541240331609083,50624580865373430576207191462409471121166248092354085208761343]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12913593195142525835570859014223381080392318214215371621906351304508942584374172373383003333749543600872981483101895293316915905691265303591041932868210063320281208863500473131825080115524113130978928504685113002141418181010826998256425683911051084932059852378730649877336421861622945111066217475931863928332286108066165552184659110878365639798454809896139039520111175883105387671865038605925317922464329208050650441986966447437814189280817345009764251406238496003438743373188948141048280619664317370725433954096055907392491080257758832069725212573000676800760317974160014876149128099250936595642640682749760583036615839906127324942190228181563257126111607563818280102462740290350239496650590804091060917906629089484378102895477783272263191961019179593209784917337567681172196236497219908688644817960519402983152465518511274542659746007758973848004921463326478338705352735118289942923545879128772441367417798745884204551909434707725588949153975917996463488616989243697713086439031481054280801603628268817618760121133521721881532268315388874468423713025966453921759390481877558002760069179178793530508880518275953296580079953767437800006244098996733639806540923452722581166885848673336807632811884890205324954535743723588905900606807524059277769361578047967627240139431585571618056156929680313836675224985839551678387876510003430229343428196534998241015769178530564287434527258920155475014849945684620511389905779128784941270270554746386004544024962752984415814646552937015857094594035636114206833138189854897342560730030658758893373567784338517597326123528508936586156009242445082602465338755937697033492980642001534339531892064422975458824659978494148910407381597807029047444488624724149536519438545569636024582391375359875892631178660417411562295978983315524557473738415643263772802288020614690164030571736323858273679842613471893288895386540982181802744650542454001152215782871884593161710374751545268584987673082678749505677311366899468297363467949811595069267930086658637907743430164289573693510207262001479192538131362110213513334658767046737951726346321485828164593426826119546662469110851363138651505247552758256600860646468907793117544940037865941506036267624391311596095237715658958214379819031864336506534238813231623157790532102348400093180402583732873249974117813678041262843084268897054541509278029578179453395480904225474694245943275669750585667590654653813354164708697776990762092390055408459932465079579101955014341797467109370042630860432416711708350125756903539876255298602311634401128656596587632169731050091713036558549838381874595580287039846871786246894559446666547243458434310409448799586841120372971950526576254183590569826027491328596993840257489612096469109013977720748845157130783619732009984862563370127119614692704808907133415227090519324055807808324475226852338811552976561338463075661738043718294797376286042664384861014538773011625495763111496857973650737793542716354029239270030424963502712072284481281221157200515434238045805904820983744600698252133403379485133924366650288825543130940484168539010734489969570916805974477993640479796292829511941231341197768759802750450453750108468426491333525249277798206649192832122779511151532942122498949593)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10884010597707948059530710901487608738296112146,154873723593942949311475730640984220691,411425558658719561752570075459949920071517200451049406621313049622,1393966067137518728574403855595644183290904,4278474325141597772667568858137,249915310332720821361346822058496762907,297423794045288006177465373,8921348997653296067997598929527523478448514081,499305107032317927720133669,128285836947084300422462726852409041962,10973055669537131685253248878293515964086363179,90623584133484831650118129389414521756776901649452,766339855072482532978071125419136204919955502579229745,1393946130908349594333617212197703446438963,6277856092753776915602207299934511592184682977016315028533,307095643360098187390886966,153831656445862335733816164460969630965622641697851,10385792179645156513637660393415833,1372138147575891581291698630330717784188071,33502422119275002504478,170161873429872891671680151548102878542,170156843352674686357861349485503227215,5709682301697815305945095982120036869661140308,11107018031746566739549510046083278275497305429,84777309866315851961218341218468970218320903447895,24339693802623604847426757379138904,51428197016056507553020752040856501952537772864494846183122348,1350395305665283495510594019418558080525777,84044953268757573275563966674733267308566768657891,51428246232511442694293975341332956740297642084431537552926195,11419353688436941219435271618797886322408596986,37222684198515558790568457725490537979,25680462072491843954173,8609116784807487546680453513660720323323405822,91354736338338607228028522424538185434934183110143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1604151754017527535044077423963530289612084380143875985661212788875686561182602553932282416989667081748152635653213169217390706243809040295725778252245009501355427627126766937117656107364816187460656510134682009156649012288820605091018475919352410279058286843699101858092927162158284373511296804424790491166840549977506971493895909332781846326533872775149764673542786965806781505153961802231504779881512759561634137670666281403584814402453101185421963821681322333698487000772543894233226877797578828874281736789854637469567369131578483159450383228026651281038258442017524149363261954310714818077410236797188816349217880483303267098429655499694683719140893191832015085483358169994736132760665601843821090767102338494831438964008976472903476412779945902169564431327332832664821315813659619577587071777083445087643980838269548486059051858499945074396691856475091084132735846717930783951291189953315632308848789399188503706601357667105926649371232771137540921425154220018420408007564094650458035301672536187455548184218827449961447983635275605585124770829361907975398084023788430682948448081670705432921781446686980118841508749647448766280050018689800725540746606067888148595588955115654158345165811385865422892089717927858246078616849593768072799052307659309979301900837689446608825560178124414241102766194282343680286577569590553909440843287537023820412776516011184935699020609747333731022995453421979862951686469107424936003596557210060880926281291477709966159056540864071707997207087625407881305610693732442132266112516767944771910473208723517039647516445278290605151987640561006340214007494684534367359230828561242921558753764381230774382206400153579547866850296162835575507902885241603079786968399170096898543121114589885450608410955201203982284721196624357162472784829198061058981598016280818832221831910473419993882768449261222468317436023517346547828038995152425247773819279134220088084978034989678676377016336883863413965893881483444297449635066279736811495839533034352203118084348644660195785392590846741746700080758150034003390212073365669024054416226059595577712542766936915644612672496670333097527271789765278162008049618508968058047261034904211113853249933070191855450580723419174066346206347242958755113117996982332816242350885621932690863189190773468952900737144035102973410085165037793402389477776540606663150035100848200798608341090007417785686752931478933842280962264445503275333515436506553664417931387425182480072067986639725175239012668568467685416435750213258656666986980208371755124290527955741021207215201886978811805331036123634467296454112063081807449933013893972203245175389539945529066121694320518752326948594136135775967909036529878325239737767625063354405788929589598793467928415397662750163734251314008836279613272610331637960614891924206239923377522084829527568969922219112147504939794340990563021223076920636081273026917471006322965725000541905291888087367435262060423647679516865940227690736423403278376275948)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [408134146558921002546830727075546516615343233688996906012352357902,36602375751213969352208,51426750328292577811568396290399643353760780481663468535850521,141578441443298995090663757445653734940,11107110622448847450652787462319160567697122845,766339856143108863291635200803415869031637451483293214,730416876068536361852440436189326673976633653718427167,233350578031698481748256288,1393924860745111030644043437321167369054030,103778035282953331142024659126694773513859112544104,3451291182177005515620424526094873660191137750743135411172371117680639]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 348439924796811556687096520581651576213651450309096395522740297956982705458881580177288172231266791361410224702991802634369494113544944716249634414606999842825742017275456729009478335843969047060280401957625594789030105964677911064440418463092282263115524594356884663049274955251335554284863918678837805621082967967685255982272363723497768066323323332571474787923519743559804270411378813652990627906904918357471767526248244869392444537994671093041499923680617447001469854646626123313549921020500269855858017303625749855474787961776443762977081232868060615220951744228289617863179110576886664894713077074766440592520855606668564712028786735248166238880224445534503203735525917936059169504488219516515493702000291411790224668856173888593416467886028603452374011485475859251648110872569267754377414075231966663250445123256194974264596498831466034419606826360592142173307292974341511629798586983385609111800313523622077078305371095179611796242165935465261988986084162425480778469892414344451969167567911415632360767495414956051020228510257034993740232513820114695050409528468601866208352574012813711220621176263868528232978292445664602998649513075159942402471664202891388594611459537462626836817176109810183261084652542912472872925861264373359881172590437982807527522826310378730889422270478775461973264662852741189417936570699763290319950574552356248246806696430677963481316169811192066681362343821178180536172282380220427331576762999570005519287433190163733334535047171760177527511093115473416442753015369168841861990181826500365170179481591737399812397273039253926422997250975649746321828061181960176418432193855353338157508715462491326649102823474478069408309045093351755202322041865634151169780255792738412506080888339980092332306906155411122911422460967788349805827842333101331511526573503178284559430424937638994912434915960020303922506372552733218144338203804261873307379388644176829555227301988598901890883494894328925838763656855412619099237049778597693245258471902001641922766908542877581411030603045221020430720726528587977595107670790705403192872283330037924946401637003362533912359351253392488031357328255980835404597666207202296372966978509385438536142565028214282326174138143177184659895063844695154046396508076798870668657283390488858743425651605193573531077959544758688135127620395763088971544476141164256060788346437843602187577380283015244008182369228864674726830901604979599466949790224785443382504343991861659750926574602618000252212050139853172316170856334814224988552919521106495928358450023853582478571386619109573487922168218328940667917643963370693925769313682186454328136241996634833417961734777445431084517423584685014373917295859945074017122920045790904226573863184525045480056273947273403137513168340834551544732740208499791638603517927479879170788436)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [233350578031751258307176521,1393924860745111030646257046605614468737103,11419168574829336228911145624532093774842996816,93546096573944304754717809429562964139980096972881,93545650559040334142254972669978099279244935211090,1393924860745111030643600499286218179520595,6277787246893165486456913088907189669602730062043550230612,11419184908382948433957391866513257096786913365,93545784363511525325993821884287735169413971093590,93546408784377748959738600896312293661639964010583,766325604807097691780537636903881465009586324186245209,11419184908382948433957391866513261494833424477,9545769862547377229069868549869191003326916707,18986563948292720065238672240158820,164176940004027356762981790043974019173,11419353688436941219435272356667649270790662246,372361697308262978403543144,1089031860065099617675488150522103143999593,1246940825003966461280384435208323377670250,766338757518990508541310545044784284519035129086519403,3644650234838746474654217840748,85508194516678407676800296032884164339603865086063,10304662541236600490123030164842608,696982702843971594964000974377687752779890,11419282909704621664234871532225674466454579318,9367379064068630347862985428875250733088908733143460522104,93546096737296456713552866385975740443901979699322,158861732109729487638653202210068768893,90257941071642281581298129242438798076913535854719,522274697893261446858844288,11419032459223949563032372781053097590488737921,11419032459223949563032372781053172370164328578,11419032459223949563032372337844811475526264963,11419032459223949563032372336908036363680000132,11419032459223949563032372336944091545756739717,11419032459223949563032372336908036363680262278,11419032459223949563032372337736725083395565703,11419032459223949563032372336908027567050172552,1143478889656815228010618338485748380341834802773010570,76737569292850219809693576633427213356857889464329982545668235,57454312761742336503190031525252102744966051126119101685508236,9367379064068630347862985428885157880475600366025926158478,766318296317645576768398932561001482577189530241640592,5069049242455247674216815197063994881860453047982929154575582224197784,256944621485902964992992215566435582781812181321054735641215772338228252158108,766335105504573100112385828798732262260555932090509469,11419277486456427241399851566585463499895875743,421294367201760421538744081482114889521867445900735249140441065632,6277775274271797111302229320712431037737102184901395261602,6670186912144665957152294661060904119249936189682761345188,766339855072482533642847570792786026521105899812464806,3451190793743341956564863713679314479511558063968064574888718222928050,38772015144030543487321301512350434818544314174437571980732597,139947390891218758010881158552526125520327178758329,6277679483434152564886724055539697547133651866005319231677,304685907207265508742703300,28485069869609223137477,1252388664078471554035546641935518872250569,7405784771760292609164301234093069452643841763676864948427,1170699628126124848906698056325518724049127,766318296362257958861929824971891121498751664739756401,93544713911408442243877997640194509557084011276682,766339856142918303172317481586504045635290965480483239,28272950394574334885563895860182471942289852962442205308270120318447036856,3451287885542724991890503975382061711373819445091770833565598664796659,8609122230655478842175601825721333967920605690,766333642263259850381096822238305424443159147938490877,6277775275732718847587543763398716162467922480586783369727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 353701226914207483885190257805570101822780169023675166751129968443369782962631091603898391950102087222325564716552547627466301974643154482265042025119261106016133609971228431146650657343343259247027758822109199396548272069079655979935689069179860965620297439492236374202236258686094176539179822964879796020258555354971984268046536371837102471970461067026654476498146776014607630830150820013125456899356242040689426787255699590300757683709354495531610634078097382560515141729179081189031303327037688744540251191497887107451771153353322437539688190734478404383116578526117750187160862542795369853555254200036747267529446925846976570634732126439573809813545776515329528961617797943069430625151251370091221276875135400203116978422797724402558664333135684446719557659103778471585436616257520759196783057583243038234473851579713781462357126378295227432448545033953788135476022342554123375209738605975847093123817711967919513103176814813046405356713158906049972813557014338852915190924812043900437127107825516572840320551731778960852854552831673871459608016983470903762718511667604915055808212893942641665644279414076438984703377697379167902184601163196101814742563329003849936225965985807859135707464993791258407044194655884046857619019219775893563735257180456940780376220067463287988878233506000451265367533853179645939246622706525264325912311804968992419140761785514716433028755300739419471791976266353117868891170998057080579714143936296268273754663957948746263432769490799666785392014104789946337743776740178278994829460399609059236189392866448879373945263728892715795727566136478718648933982351528082482466966856541390924885800361527470268506656414452763681262152572515924106460415640488734518586020301514359832363867539887347635293764076388302034166841485424038394752975037257129999168568915528792478280273885819756231818477995168724399878993125940498965231550370179966353725145187262252263796267940259705524786998831015562902336013424263596513007391770819984567475720378487090877712549245214565545982846284047976413632349644897468451129003050586175844350007003029966998224016009532263307328421830976368251564480286826366433248867865539317468427665667431931892503294171533686494477433868154567968906185478894439845074891138902584248624562208894164484264708673140356096695878768208301285652442922165481034100147688757336693026219196173876751451726840463291305475038798068441493500220222002734217815678730114573186053517177314777577303023795355446509017666263964936835356026774272032919302804189947567453865863913911091703887359245892834175458022041757631796690286390546137355543864521515828057386667330619792810365741731101016269681726268403665449273142788376379051501256874269676497895674587382008495173853232050562864225925094894753861646773890702145662666686044489899225611638752668193998537506938220475523985757401804353861952542277212098429269171174723363355995101476503558594317553363045259211823100268009276521412064277596939281511604710355859796025043139320066916323311388776532173917890294291472061329381017372987897717419719608131813155047192536645649453894718812776135676169230921286257194148907055572585309666952737388759644679348479659130669841996783934410848)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393924860745111030645519176800863437892443,1393946128717581954836310244376154498575342,10304662521886703556315689467554799,1053700302677617359378710169525526994679594912052063216,28485177982376476290033,9168649468946111891971136491301875,56670333086801044550113875953541510838126425948654825328707181617887789485283250339307472047249693357110475893759]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 423442491300960767841100952505723223581883922147898731093942444092751967574261209983534377964828995894044010850732111261559591131152192176909530801597613601195415819806419303682835601953921061100269190470628143760832628556300901214209644522724629286219125060560342440515037255723741759399155327241511265241026452193194012613774104657634741016104276845098076221167022437357134200225752476442381895555608060446840915055810573395657086427870856553140009636411507599196151879692182369944225874674844103328485384808531067167107082434118300619548152566506114737034454067535626040529267757396345936667245850082536529728060170545332242459309818346974620701467648131449660519690552573632136126788847504169154637274214146046607955754486706565787554660742663842244372433152580643955321600410105394294071656274827163451803920369218374710919537936840545588575664990579742226120631857031428846099548721950445421407902547098892299549710121340314383707478178444481322940177852318677335239702252820108157880133592512003086218306190017351222523177544373363297677670039888089939704071355757463901012260567380359903557239978092512637741419778204932917806698477801724692064163641953241252974787601259557768222889103116592223517708100722424427072620985091658238412017978064937886741859745209516757226677038608789737994183975957365468925706892533658354183835453156013132552717671055251007932465487326684818315196635042097013396291314021985142777157076766195810397910403224269687614239347830046681572850616119667468040183155263567418716131372536658960362012992130312740552682549631146245785743265568731113354823319331525519092886749686778458439058417569484371867422700634096499257303541167518921287526658357937073662538163127449536071000399007456784612593265290272095334338983470801676592886739875820366532141900135042255998201843725171656121077185029625240500773052445011188601054754586600188637468415094067512715632732608880515608903591902607103118197344824799650204811996832226033614871293959897614582641298934296610979999243320246713524110779545987447651989790909789378826490323336617188768333633906183065935954327705645025495686028868652180769042056345548579285609492642398555406199846693568370557397307363760960748987105667536247942224669030014544295217091508859557989517625771856625472315290112917098157905755464529508825246711059414593298315230695668781683509986668132232915612800958286112933177826872560938616816816938366296859939314966432258914611222662953417316632586805166127056862869529533035887165053899589951848937093516919038998058325323731775486008475983847920348779791273113574700014780115970398039875345708254105337715669116932047396702431801012658675090748531129405824299999104088324686186164739677693853143477132677012488969188516006457584680192653836015048767887409062260)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20771099042074546674543621223918837]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 246 s14 11264 (Replay.Compact.unpack 246 11264 600805522532600578152727130848865193123624252201332339762375378641662516670453180730287489251852034608580720978872070051455138649543181840817315321436425473698561007661239681646885679945740325891824212989660556520913559222074375348516104917881738117881802038441078323735578846546263993799803088100219578711042466481398268429725471606754234431081990807485674763715508250845124295636530443644710722711432658473942909571359923332953162388519728454551334084535031815620197654939792437560684889350826593564522259888892699533215048144845706009910476074422660523397191227025427785104604952950142814989499911467109734062922038835004611555130345627127873830343931951356323161965207455398941886162089526840601501473225578460727594598515136709182998502817744547208207648831938494409284766311083509625074417911211252443544645005627637566027158206057782895225739162594158776556647846697297146836451116716254978598945276670869880057326690549222799649047582422418855709946231186987095376896101899925807740099392277623864398395590345761133792601804160471090606511873821098924903141236138745628852857984708634191627676719696007303927144282507830059013131173879732763123322529696194832389491520995681787976089899297794021956648467191336547456631600773002380005230223294706206636315269467686124541891482213)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437118245590033709213512221465969586178658466484893526261760 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11509
  rw [show get s15 11509 = 115792089237316195437118245590033709213512221465969586178658466484893526261760 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195437118245590033709213512221465969586178658466484893526261760 : Nat).testBit i → i=45 ∨ i=124 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437118245590033709213512221465969586178658466484893526261760 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437118245590033709213512221465969586178658466484893526261760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437118245590033709213512221465969586178658466484893526261760 : Nat).testBit i.val → i.val=45 ∨ i.val=124 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
