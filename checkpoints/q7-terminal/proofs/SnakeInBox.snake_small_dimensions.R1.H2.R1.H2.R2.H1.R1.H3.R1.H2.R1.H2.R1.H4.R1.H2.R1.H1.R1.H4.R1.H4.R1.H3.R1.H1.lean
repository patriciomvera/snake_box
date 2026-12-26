import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 84122371432581))) (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 26940249612301)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316511015049)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 31338296188949)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84122774184073)) (.fork (leaf 101715631349911) (leaf 119309428007063))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85231410240267290920763402)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))) (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165851) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014166282395) (leaf 122606218076311)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 87046201075363972919820304)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 106113677910173)))))) (.fork (.fork (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123705863905425) (leaf 123708011454617))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 28040029822979) (leaf 54428308889603)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528894275619) (leaf 55528894275589)))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 56628003266595) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 129205167022243)) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304007577741)))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 131404458762415) (leaf 131403519221903))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 8855301943827497287824)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283)))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 31339638464533)) (.fork (leaf 33538661720085) (leaf 64324987297813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015777091751) (leaf 101717107859607))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))) (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136901614280857))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 103916399583387)) (.fork (leaf 105015911276699) (leaf 105015911211163))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026805))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723839311925) (leaf 106115557187765)))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 103916399665325) (leaf 103916399665309))) (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021037) (.fork (leaf 139100906021021) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 139100905906333)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405471)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 1581121))) (.fork (.fork (leaf 35738356228129) (leaf 35738356162593)) (.fork (leaf 35737953509409) (.fork (leaf 70922862469153) (leaf 96718788228421268288241712)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5302231115) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 6107553867)) (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))))) (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 59928820162635))))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 121509793849541)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103972048137830297584074776))) (.fork (.fork (leaf 123709622509781) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150562459341049888920)))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 67626072629275) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660))))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (.fork (leaf 53332690051105) (leaf 53332689952801)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (leaf 141302345474265))) (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 141302345441441) (.fork (leaf 141302345375905) (leaf 8302034753247350751392)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 55531981545509)) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229092)))))) (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 8855486620552901755048)))) (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 1925227)) (.fork (leaf 59930564976683) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 132507057873069) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773485231) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 70926084202545) (leaf 62129856716849)))))) (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (.fork (leaf 141303419347177) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 141303419314353) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759)))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068411)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751841) (leaf 141304224686305)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 9482770506747171700928) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3293455)))) (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3227925))) (.fork (.fork (leaf 3162395) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3359007)))))) (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3211553) (leaf 3178789))) (.fork (.fork (leaf 3227941) (leaf 3309861)) (.fork (leaf 3211559) (.fork (leaf 3326247) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3211569)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))) (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3211601))))) (.fork (.fork (.fork (leaf 3244369) (leaf 3375445)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3277145)) (.fork (leaf 3178845) (.fork (leaf 3277149) (leaf 3211615)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3359079) (leaf 3457387)) (.fork (leaf 3285391) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 67)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1138823) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10604306462) (leaf 11274616839)))) (.fork (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12885426183)))))) (.fork (.fork (.fork (.fork (leaf 12886007872) (leaf 647175)) (.fork (leaf 1695751) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12483387450)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 105562780467216) (.fork (leaf 116557896908816) (leaf 125353990062096)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 125354526933016))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 94568603549726)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 105563719991326))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 125354929586206) (leaf 136350046027806)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 102265856147496)) (.fork (leaf 105564391079976) (.fork (leaf 11274936360) (leaf 13892911144)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 125355600674856)) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 102266124582956) (leaf 105564659515436))))) (.fork (.fork (.fork (leaf 11543371820) (leaf 116559775957036)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 116559910174766)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 139649654702126) (leaf 102266661453876))) (.fork (.fork (leaf 105565196386356) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 125356405981236) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 105565599039546) (leaf 116560715481146))) (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 12885549120)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 125357211287616)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 15301640271)) (.fork (leaf 16643981391) (.fork (leaf 17046683727) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),⟨(m.upC 31 0 [23, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [36, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 47, 31] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 6 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 15 1 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 2 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46182978195470,81367350284303,81369497767952,151742536912913,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,59379265671196,332092513292317,340888606314526,340889143185439,464034445496352,464035519238177,94567933251619,112160119296036,217713235562533,217714846175270,367281180872743,376077273894952,376077810765865,19596021802,23354118187,27649085484,57720213550,62015180847,62015639600,62013018161,195732667797555,230917039886388,195734815412277,230919187501110,230921334984759,230917037920312,459649822396473,442056560644155,459649820430396,21208928317,24430153790,28725121087,24430219328,28725579841,398961164933269543421546563,58794086468,63089053765,55033827398,63089512519,63086891080,34536232497912903700554,178141555494987,239715280654412,178141553659981,204529834561614,169343313154127,239718501879888,239714204815441,459650896138322,521224621297747,486039175204948,450852653797461,521227842523222,486039173369943,21745864793,25503961179,29798928477,21206896735,59867893857,55570829411,32174977212080062009444,208931102888037,195736424386662,477245765029991,490439906529384,472846644777065,543218612277354,490439904563307,543216462696556,208932176760941,204533591281774,270505364787311,208931637792880,200133397287025,270504288948338,486042931925107,490440980271220,490440978436213,481642737930358,34536448719079703908471,525629111111800,543221297156217,512434432610426,525628574109819,508035312357500,543222907768957,525628572143742,239722258862207,525630184984704,521231599505537,525629647851650,525629646016643,31947657348,33021399173,31410196614,31409672327,31408623752,33021464713,31947067530,31946543243,31945494668,33020809357,33020285070,33019236495,26577834128,26576785553,3664450022650534889795930886290,66311590035,67385331860,65774129301,65773605014,65772556439,67385397400,66311000217,66310475930,66309427355,67384742044,67384217757,67383169182,60941766815,60940718240,56645750945,302267762492004626020765858,274910391472291,266113224183972,266113223659685,266113222611110,274909317206183,274909316681896,274909315633321,257312835670186,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,547622563254448,556418657849521,556418657325234,556418656276659,538822176313524,538822175264949,538817880297654,279308438048951,266113761120440,266113760596153,279307900653754,279307900129467,560817778692284,547623101239485,547623100190910,560817241297087,560817240772800,560817239724225,543220758712514,543216463745219,279309511921860,274910926442693,279308974526662,279308974002375,279308972953800,270508584964297,270504289997002,560818852565195,556420268658892,556420268134605,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,4107749085576597717,30507002302834934255472677865918678,379611858025047785011482840,3723878398533908715133967536346,275659881476161254932615387,275657520292919820109484252,295012731564574974149791966,2505885644570463920013420826848,2525699939344351588941450088674,25962752021863400147132925538177251,2476109802223759511185823535334,27451673835331179581673,394127675786517427570020588,295005647204103767823323384,25962752021863695240977312612389113,311907879299243541086212347,23909610725211147211004,4026765566,10469216511,36780085505,38390698243,40538181893,44833149191,3490025737,4026896651,7248122125,11543089423,37853958417,38390829331,41612054805,45907022103,129756600832280,116561923903769,116561923379482,129756063437083,129756062912796,402469848453405,411265941475614,398071264547103,398071264022816,411266478346529,402469311058210,402469310533923,411265404080420,411265403556133,391704363136410020340699430,391706724319651455163306279,31289353326164871090472,33650536567599693697321,394124871286943072905269546,33945864629959086248235,191337842970924,200133935993133,186939257491758,472847183614255,481643276636464,468448598135089,472846644646194,481642737668403,226526510551348,235322603573557,222127925072182,508035851194679,516831944216888,503637265715513,508035312226618,25962752060549764190503219527389500,2525699939344351588937154597182,4120019211105194389698636419391,2357267556681259372349974155584,2337514919485463383937099796803,101210296645,110874169670,86178107719,257527913381994995692802377,2079954478262363281442927645002,276870726549865660946780492,111947714893,111411237198,110337102160,111947911505,110876397906,139587144321126226558567657786004550357399794487636,25475964284228668315065503156441431,473913975381508598435877208,494455678061052546466845018,2525699944067294602927847412060,115708039517,2060145022143449308805405741406,2476152119350389026202514690399,113021456736,102822875489,1911609144309572047243131523426,116243075427,301056917940763964056211813,291385511383846930658562409,461828554846805749273661803,85080409585223917500413821525277938028,3060342529211794655077981491565,85080896343200216257398988732896514417,110339330418,102823137651,110339461494,102286266756,2347411191115543865528536076687,113023685008,422939870606495302618522219812842833296061878536220766333135393279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 812420578331611040956195830680824180905998784573422148470983764360073893496642765672576558247121701690348172055601356405374631671651894101340862124992247920419814558407762882351218322891695804938623232536004138310766357584492437410853315644353912805526288221937034247949303412665347152126182574921465335754130278345157167752785745751536500894142407858252341863420840530995783750869315518762041440099518701091563952389429856528193315855095583761404474015354426593863717612599039667098673243361535422919053939841060346736605944958869673781539650226655035919110405371428670916117893087758364192669835620145708653579611763560390122600920865322574732140573920468870992669415823565602021897326297729757234512788225756808762588495310543514673286359039495157840547669319902058061672162812853539023447910114674633904763851625351608108363614135383039203080237934168146930623184732861214231222174707982279607348973796011589129241509218983116855346354067635175100834811331282673361366459687391447801433046599626610380179481012363362854877116126599530550983466507416614066266038965169980747685913883991597572038724129153202135536701921222430464790517649823243021009700188202679662674903977856223120224079824817378393962777924437264873328630471681221479197640984331786795017307136540740342769009202779571263390755936086821497353176435583463935672368521875303976643055461174873746356016427440549714891072165809387686281509510998753701099813058983509055868499255621352705726664231413801930234973074040416830176139658740979798805384160864823234952154286284339643465412264616655098667096027959301326678855849849726129600510592408357574262546489416519636986839475833834671796458319934868862355504198888106173802263247983564690576151571967344871576271594500759201318266016401992130303131798345380645894694578432098390608963735811312723711059062621564540731889824038537584874636660500401742343218518838207178738986494361659373105004666639042001625139534451213257779165782966762803849817663706188441316134192890373527226380151280765760898112606165992584161840718000625741457907498901214236235446755089568525630975376441500993877604745565441413823789522630324384320480434850768293506329117661739887599443954031125969122877757018961322134038485491045009896490271870514794598009966400332943089909305318597774178183088823368644715495186619650715288653884610632079600655223441663752120862286597514653802942953819064538801429038463172328114027010742903538512043781997232042067934553574420803021897563319092532855457675589627801545460025431586604139640604564209078153928216943412151445224565709965662863562765449683392425420630208808662405498965397900370794383139924788698709338073590783841296392131415094764476979509109369448535542076201127541713232733723525297899839176275036585900495139696848596200520665501349830607724570877812870760438080595944778608574314198973287283794155188075641705611892747694628300376601473502236583214640702003093596048278190710992642730511585954514666851876006754902142904248590379803250612309991849395831712100826393966728104190867003101786759939233530340244032702348715617437892268640457133959768801422575167117143067395556743823349038676201666533467909275858786854863380875838986994863852977228129540344629973044906032826652631193862406422023749095653482229812912447091102731300959159963558880632878752698934677455233371566301334341070863792222737469807405502303158763555108632788694228945357081557456008239216426714515003574870114108329934527988864093899311393700888032180647726157349535153800213719381194958822079641773837474955457335251029427145418661818062189657687882702377840325898017324721342646776460122056491246193694514482261270263384435048879790981615695241470329824950675903208032420582511410752845677426182780661276891622511931468515174564841509550377516190434571257927380381665664735584122410934500491300567513629284857794941691307875564489377379623727230674417574447831152937580320464155924364668884627886360632929880568784715033096018359297852938891914108096874680342644892770037418473344109045680050393128135180820848017773254945253910442099605506)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102284235266,2436495720376259463441191375461,297423793991242605182685798,696981374102803172644007211920283954680428,4149729772638447439435330884206,1065687547938263875885362972726173970798508691433919093,172140299316438347488411480975499989632,28042366043830084113040,229723062631056051436032657,102284432083,3773395991840173693419877044948,696981374102783336584288512231770890441429,20690286317518332159677916271907547,110337495832,696979375635865440794415236090395668845338,66464969889521584183671066191439467299,83086161844304760700203810415336297254,478750269027835068952154919,13954733603313787967396737288639276,304682514663746579754259245,114317177678348970356490996404742918960,23446762641284667271572897463931705,21012873488846466820699227309609792,272040926355635695628194625,272040926283578101590135618,21013150787415266745880804713435979,27894305572710896178000,272040926715923665818489684,466650384209916075448603477,22473206980309387091223429402202972,308304126367774272855938003,184103351417151874744508335306725004253,272040926499750894441731038,113022505951,769323143416285507662860923836263169137258130460546030,27747218134252147839984,184103351278502590344545744518023091190,2991065041759606170366186558455,3783299521305122794240196154360,90989450219100958315668395847585992328857545544699,70456386216624325235380744253666890751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 92062830476619855026535938341051852622186825606548628533687081859536405271398261784833270289578946311479170872805492288141771977426631264205222773866417475197877995093247894454624467227687610144050680271427822992065537367237486711740658050591544484224206224137158259216320441167181553617458212164142610895522220349675819401464790120652210529565188841299457500122004255206475197428800232011381121741390839834203921949626489443772816101320411104495889461963939555174890567922049567277847748797648061284735828736505916697663650439115266957672372352430253932701808722800702039213107014021498077676417447779936278206831558179641393161526730321149527045751868767600835155902202092669920024718035194956365329069913312805455105728692353442323423178755686494039051783119619554260833480960566395617437116549018628983006932021423223675318213487051882283159623394969585170035499414344833384448263998970981681063277356861621021510563459482227511189637032765068199387529467445699010248130588707069480593502836178642537610751390401876828118407007472887774023439676215153560193015132546765635234019960487555853395518742267782624943530667541407832400574188861770430777703888936201143448123908150459744877067313222915706723454826407591343328726275042097637403994323475494300400899359904356245315164492769272563953200760168045753456095125641038823981475014818819385030728315608284475116733911536750665235500594318945300322707335258448381470285653181955514540463201379953707423635600820827457653692376959111737492298439939755279584373700147028751502888692126321265924863021453053110911007303578871648297355172114101681854575574658998332333281319774976189560853118999246178373042202345668583200065306564240854922219281017311257040293236420441838600688296478275586727362297231538056073623603444743132371385197685811196939186234573138794503361949656584937881552052964265789664411985605524506364839118830330524117810314644405120148073781619204885798668592232973443665531135878840454430750868465756111719005927949754186778105003070411298896433880443306423033503417188416278770989230197900954575810139294019559894905768667073306399988552252226072831671660548194453768435427118940437985914681873246081579193495178336891619251274282523747941298373866527933340001978585782643923878199508475266486060269507620480603886045932420333284881479789872033595569193617064935202946530885631034701838373410477173112507945942113580237445053027080223600855891488145159357733952358978467255034664008423315609602467887168491379831910149115577173178043182310513307403193266338557638725525064784695071361317360652148872527809183070416301480612035882985308272435064572152507450253495560936049219147337417589034551054748223482984020061341780217741107802182153347704419025527807007489395091263989354516516789445844824765994847497824144683173100906126908618754304046659376182025853193091353250890544693418927509634847796506409038548771452700945886927542555322374956754708043795024)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8600633083084024076584563507336192,205711372743580707847408334577608870718306482636275181772261692429,111667889633042525326676414486530135060,470287788290532664729211926,1812540086078109516275227169815,105505985560,470277161668759962972722201,67797605706495997883648211980384343069,301055294375075096216507424,2139382857244862184151906391073,233350725533615477018629155,1176139493212037335280343292601167121290279,3763492480381354750471275680808,111948764203,302259497323744320362976300,301056475002715806500066350,3050424501049752422387882791985,102286005299,111950074946,4129922732009881355041239864387,3793203041324257920268678075460,102284039237,3773381483992414502928971338822,3525797111177821447951515522124,37634727005355653272653,301050276302176920407774286,114095002703,102820713553,284125610047548079492994131,1137445807864614400811235408148923300370689235968201826,3723878399419406515654096589963,10385831768338971542009828030420143,1881880445346907620353327535318,33208120860027728303322,3367340786149004507199609902389,3179184781248341435960600040850,769331548924044432113598328399300659068648720758642077,51628402203575999518983271662998350513406929610649282460161507,2079960525695456527984223688164,2525695103050705262467712062955,2555311346526290777814625031660,769323143416285507663916292483390887529531417572054510,11106996247692989702980251951702158553689888242,3120251252065842531697537843594787355440340705259494110289017877503382555736610303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 79365255928447779237439041499684651137753484746683036237522198669257464044292604696459689792267912655207895181004602930647972488342859990901238015957786717042460936663064304298774091930931493949330884562187312133052146916916090024626024726488723959041266797731301744033245448430784918226664785796025574068164603881504526297937323624669768708685925322071015810379125859421075391486672243397968876347430926412204074916843960206156424811781116046603668610881219677528192898045076287765981389415927999094454570146428523574236325262877719739103589590169076106705586429507625998082584158438386760957759110178964668222573498917942921591124332749973769216185128824333693293025301978317798429533369678592787411598320918856027115676787161693554375005801005215916138472635997273941331353215556564201879549877911857274600047627127613170183038415057704205538722190648669890506219108307279208027354360667950205209786581432451493756472645206996944992686295380233398439585355577605345840714740073751693835387223405990161844615802047945336049421945531667448636149671895222130828568945045421489314865965859827306229569571899887614729031686687931925966767777029542436260005268749977419312482367415972415829347388243087786200399476190261238491054420951163275511849969935678180339827682855699815928121388949430436268390106555224171374237308259379789848575827731449517437053149481451806066321003042682717400287990236807954556426516709240182264857311702152931362963226859310060920775070948907340761189851492103029409614729934250129604965205606243445777310101404028410823726724979184695971357631340084646180982371648237306625557184937224094397227047226497231863736049904165895965114607213866611633887530307900152198007469134249723341676187384883283411889255367448052236979572357989959054036618057037545722391293076406041434681133680213942722454807188967663144323700262256992525882612260272110382483881243661896512243901810664090126597291115216971511354545896667638604950833057731672821340580574133069665712799691982911784488014585351137985194400957079846609426411206432067424604191051170035108430694510771064315956988757529191188650008272552502098609040829127332124375695462676189905504194681639259225241777498918856686913917832695577246788163897487215708198273092821681768111110730969794496567158981212963070826211007375788976011029863478884046012623913358709452570472295513937531915620348263641741797932993328922561580624148668057587592361509532122399844024874726458232290235875411002508127697165911869017164023901983138701653428210921702231361972436954080165879063963495402138606577634822533487056488017437744116104949023960039436946595086134897478199818727664210421693924667334097451450588372109968898091170837230853562896542983020615372983242543880609986526971764453275621985539971233738121808962256400326425124640640521924258454240014244740621866529567663317894634661750971863287258578951650899743375716408845962293174769592265283595354108544435236)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696982703330274003277621201394617241900594,302259054529800367040698009,34536232493505190303388,2466237713242430244858865784560,2436495720376259463441191573285,2466273982050450724810612578086,36749283289814641973033,93911516530308289509626577616731271818035667048284,308303240906033336071001949,37634654943360616011615,696981374102783336584288512231770889918305,3763492480381408740881655830370,302266581756288516842919779,2476152119350389026202514790244,29856974740725743986936144111048550,3793203039553154298817187157863,308312391481982579375970152,301058836456188620449814378,24989077542822864908519858592585579,70456386216624323759461067773664434031,372358007887384040822151025,461828554846790351815907187,59818018515166774244110451217749120887,30992789678531565876414272769595256,30992789678531565930457468298041209,1938453072505124126963317885601132298508155,479948568225676996370372478,30506011848043778176238361639556993,70452816175774495827795735522111002500,101210691461,479958604479581744309409671,70457359891139638563532955323616925578,110873778059,86177716108,696975387951878086046353748768250269407117,116242683790,3773381483992360453135567296399,1911609144309554032844085172113,3119763659362643182769737045906,696982703574227489305465605738508566009747,308312981777792938081490836,1911609144309572047243131656085,461828407164757958756636570,302259497341767518455142299,3783299521304960605267365435293,19797899912666431536179420566296479,114097166241,37635771961429442107299,253228318989209752806616308309103351722,2436488466673677722497690834859,691534197451419366315262964140858274224046,195868859424670205243168687,303466651661380148934580144,3723878398533908688737902827442,116242880435,1911606725867618993227567110068,1911609144309554043844301952949,29856974740725743914825768682166199,3763492480676610742045980366777,2416716485631858351272060950459,115169990588,84567300030,379621450313938518376617919,37635645825446913349569,85080734083956028483959120700346537923,25962752021863695313052498836363204,25962752060549764298615999131785157,102821304262,31289353326164871649224,213351479155282403686396023352931915728,30506011840789780536712618435155921,3763492480381408776077034002386,36749337333016075900885,3109852885197285618142229108694,67798417171261757632956485501488142298,257527913670278155382724573,1709744115144786616921276141870430174124001,3050424501787622185336264857570,33650104151658132510692,305885979580639835958941669,114094020582,110873253863,10304662483201962970547870919432169,302259497341767517918795754,2476107384224474260752938899435,305885979634683029876971501,302259202175810550217938927,461828554846790343225612272,2416716485041508486718147041265,1822468994867658184605565196274,4169536812676645655884194387956,227301225972649727527655413,2436488466673677744486849550326,372366714822651027402135543,67797605706496000835523644320311875579,305895129976429694563031037,34831632655246777522175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1225997120197080159136412070447323041579049948225315166534739142396748777056669015117272398658210265797745058696408205393891774424536230127469416630687423658681931403910250283461157582415109815171609359033772749307000438193000541386066522629032388506178086377955397850187461259970844322555496433868905800581195605792436159856894519287305909487877034852465788908173134134708844016938852305811846706373074713743205337860025266917481893966115803010375075614122855453235179759557400922817761388366203458544564848241762457604084103652302215064895640906635957140888107836145372987914404127177929817365424525415090893324437413945219499757770141129663987389381562896796944788562650523767602471372664223495127664376932468028455745162781662849022441388131113957269679046110847089338381860091514776508669720274927944762140009345262498723727626587969118115431409289651315938574250399967664911454108115904916724969457565552857187615654202814953441279270505883242462771684350974722671847489162395127874901138358740981137833850159880087510850295111846254983667594694969509652608166740139200710819521905182975970626393883835641729837238103801711059617523861636252949074381421843936523080021417056126053881755678901222553110228313587982250349879382257904222755447489592094279076885940296762670573009261440771540676853448213227666761534102567325003897984089440663200356118913730000495505064310439099207859246123323555859697317855808096325649027156754491254433900712785508146846754338411442287568858394303821535280342243323355954124521023526893707096724111743083441144779110474881246742853803896933884431289856002459790845759911800422005126111244682008253113363963991987146388013621545562708548625698816325973446636233558351196017818043847354449133550494760570223292003093185695805322004654994407299046206857337522811393667729169727561369165969480188996840053586300029933402895310851510702217552516942098219012383038479178141974006418110677310700731906613125743431088280944018976731653468033276647552737554862029814066377912090775292708861184284874084052902388342967107712162659839164535922699519293764695516740216899682352512118950641803065141986277003592788942909991022772512277883375897732770100235561707236097938939379830729269358968931154693290331528678591110948180946273426880767432007134078003287058247269606221772481642224226157683446640472235283468119520014625675843915939124860579772947876670426883642606287743552579318481218807964728745023774347623381913394513201117826719731770295273365780066258436678284808266276396184418486677960549276923987280612960656534819829757328846447110277926557551995747137587835433517675136144038615551242483632942095414129018294079440099289775594638658109209892875744303575758419445760109888907075719197323983197129828432726212888229707574511422211012600748854912877551571825507025380947356616706715950913607804088992430381633910885292382582995768661953490303499266458066328595681921260664794554713097286535274507045953827636940253113046520300778052134724675458417254600968330465463698415286647607633100849822974918303768308424771047974812415019705481003725085936089585220854085157473025208195908856234300896446019313181682958829)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1328621887211119427156409596727208405374979,3050424501049698372594478258181,111949289478,2466271563903663596975080740871,297428516934256594264889362,696981374102783355927101626065837685217300,83086648750900355681845256572353124374,2347400303698572666690706479128,84415795448678549124482310457865508893,70456386216624325530816945786311743521,9317956058027188911068416241286539404453251273538647955493,32470161148251430590503,30992789678531565876407676504610856,84415795448678549124518348053125011498,454574999821002989960435756,379620269776376397172643885,26043881735241000870702729293338676,3793203040733890052314860623925,696981374102783361978372380764608531011639,2179007819572186580172700784696,116241963065,2436495720376259463439580764218,19959772940113096557003625862895676,2436495720228595412469614745661,23909826915584906827839,28337117550869238257729,33649779844097590302789,20284846164662158320711406885869640,23909718829193849739338,2476109802223759500190170060875,4540129834176256078,23909772878986988361807,32321614270791040505937,3783299521305050712447506159703,83086648750900355681845256565642008665,25962752021863695313034906650056794,32026394321216353146972,459410703171527897864083550,295010370147117757173962847,276872497779647279658539107,15659872394787220599591808007346281,2466254643221563339705142220906,2515763782460643896209788115052,2515784337298990773601278629997,2377097571032919162774279690350,2515784337298918592861938391151,2377133843235266624495679707248,278084522940468074709784689,2466258271770738309985568299123,2228553225847157128276899797108,32174472690159508330613,33945143970446965807222,29517817271173190391927,31583672463447323908216,29517817253581004347513,308303831273912288226482300,302259202175839138057459837,360275537912893099765471358,340930363327552033328273535,442485446296811935570008192,355439244482730615270086785,423138205676134613663029378,308303831273901293110204547,308303831273901288814712965,305885389230775280165755014,406213243949297436000262279,257528946796054668970465416,297422908529495076428683401,297423793973223807016081547,1267801729533547841065361479820,1257893369531489613829794568333,30911660032861337989466484223645838,35049271596843900279592537636477071,493256788495342665231177872,493257378863210619048630417,4090296559280619463344416561299,4209126711137056274081923864725,4209143638755366494641562392727,113023031448,475123491568991181428037786,106578483355,106579531932,484794307758040261008234654,484794898125908214825687200,108725246113,489619974782594029768022179,109799381156,109798987941,109799905446,282920816586794549789333671,282920816586794547641850024,282920816586794543883753641,282920816586794551936817322,282920816586794546031237291,282920816586794546568108204,282920816586801150348761261,282920816586794544420624558,2515777080644479513137025128624,2317687329479237153246808381617,2456355958758781259940256553138,2317687329479453326032143390899,2317687329479020945277100759220,30255578934535570725045,34682797512225863112886,4863953572553267385,4863988756925356220,25680894517037350787263,24795270626727871912130,25680894486251025209541,32470161148247404026055,37339633152164432025801,3179184781248341367782288169165,19797969280834683930549271726266575,1723415658132555312354313902292,24795342688717003561178,285340734711818994744170715,388084079742198385351596252,302264220284781501363099869,302264663006639271734515935,3819512132756707556,26043881732822558899625518589286638,308312981777792936201656559,3169321156518168458377012189424,1350389988104768387311612549246911767124212,30831778316589461103425851427264759,155537688445777277236064237862169876743,25962752021863400147115333083207944,460619628919076135833966857,302267467019816075650636043,2416735833167915194939288754448,4169536812676645655884195436817,268409573888093161519683859,2476164203885642158507327035677,2179039251643550627919248628001,308313128739137215874210083,308309292086678227889592612,308312391481982578569746725,32764300128355721910567,2476167837747515523384649095469,37635879973039207881089,2278068413256480047951896648132,264782796933714012697237958,455783778066684812883106247,2060145019929785945975989377494,11151717557364347468128461730913900002324781528,2179001772729533281170834889177,411048357058066173695498716,696981374102783355927101626065837685742045,218840368692951995351570912,2228558066273847025726294825441,769327895348585746166276299514477556873141674862451174,1274163412085754137366683136715713838062061,67134046473138351511050577483606923759,2179022327420179975438831589873,3763624267462900293251893172723,279811905220486822755186768686405523957,9813362470711518444406053105688374265420978678,31583672470044662274551,84416120135610193865603353880189966840,2228558062140731386156382820857,2228558059927122110506181630459,593522904539841064509327857251793105983996,5709682307679990462751960078178052320597383678,203121971115918910366685695]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3964628753155607867130240855505527982309687345281487431674809560300587346037223301251537305014301912921631113183312198222720044755066708752995924264236866147236654916385496842141136764342941111758116700626721875075698402294037235032769202626299715462513329796806426335635842196284279040486650296148832524937155727079517327625555970527234938926468344280629218758181570661097091650677818558818974890601608717166385477446506832411772344009181455815865836574844305543349195484047555898500641973259717475936819595836646543623033907023838237770634964644199618090700882840795134519473281822343558811753729367403711294315938501523556168129192518555366886657240937658687474515177408816725204523574345089084227950896010323052283217180698177694876182365348992494570945872491050879431077770796408405233369073896153843602211023643178196901576117608603430737702438570226440247145877968208408810349911197291176209727566058636722445088901051363850259830894746166277621941731740879961461325892848698409312083205901224360045228550983498739513301943690761290661566288257621296350137814611185569287316538700561828076537027040254536058449063197780427881202993077941175073367457323456404928825564355470861238546523489636473626977110060747109914530299211421944548409287414854750590067720979664882266367073748888773945247940800611087223583295188693992726317432488880804304387054165350553992462880629698284451580561922078935738114473829596964100137885258003272911569596731504849086852158690651321410272546871588733629473995662572883310773291393870203291098310573361558384924116916355286779678265852636875702252581024486985447420699504438962089805499090206512686083120398196288712905166014423513851698393830286742860013261375726929583006261621194573405003811795923425764147982773524001778037708916518485085488883527972186184976835700543121481134529251929401610369485197416225553884281833599608582462177269379826332348359409261330254008271016758587631388824220941952131223498604567447782299136042074036168197598195449238018024621585697191243501745117797332874973420340663396886732829023580102631118641622645964575755539853300781531054139914676577667007730155358871071992562526161559915705826489844754095117631445273468526419782088375575662010749354570844171305341274359165903063835854992842319745417636090558825722178849377442610408561098469760822755200737899412803198553191203730565043193296406260131520823280117981032577279625249777502747099722919999883014393829083695684831502903537779520815201597722348404221942244726950694987474115297172053951731665220816453205028142360952751625084117956630091475888771326110427098796368095512235449007389054171388782168896299069857495593452286820750418046272031238602404167170697582861800139664630495248948774351630658296154450532251156641921183741982283576598588918286666573219923290190392441020672595827828293170336578564394518148967242222153613758987364001762010896947676004759970329473090376828561519332894514486413314043283990340775875707193148203612809717970157550613355016997056790904235897292551661400149731151959914396147518049385681057676475851303944175067630574994068713685208387370074481449573118164029789441322866843648081307709809905802622303604630534091864871410659476246856817814329136156078109425937140823814319636466246951424267303590879166395469173951023590605429763077186250370841330107485558148623070206634583944277058937052789106900962178738075661640865508692736540598191885423612576692556588654606399805069479315177941273626949731203816885969544070784048057271181616815745155489568593131431232935995901962370072715046)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2436545287220307378776486648321,279289906678997778231400963,1852175931837223747287237532169,1812561850580091578490465557004,163513705180270131314024230653755333133,277153449228916991009307096971806906898,36306615475246240864788,3723985993964926174641591163413,2228553227175809090344280791576,3109858921414632362678089488921,317309547632615659758158690172641915485339541842369054,4040787420632753455921579235875,2287986436843855914930518727204,9612937585880030404177053209725538007038655396531092527659,117291216067217618419757989511375169434893341104703,155537525879453838332747405843781392960,1197920223394308377715358438469511811439169,287759176754980183470414403,4107742508908419652,213351479155282403243602101392794982982,2228552016921805903403476982346,85080896432399607344587011642351163980,45677323562231731524274072920384882694458347559501,158193547872934926567921933926792436302,37045314008291889781328,19554590255808861361433132164979282,295012731672674566862412371,2228558065830944903022669634133,32911838036754411625046,25475914766627096899847911732517463,2337507670653596706381431478873,1388516896887678726222996641882120607734365,299849025210844260129282654,1350402617231220314772453588674158735268447,20365995605281247586097345128962658,1350403942564537833399225782042702287706735,276876482852898336196401785,302259054529806964110563962,164178806342230369147496859491783416444,164844069486232948137899918192171686526,15172906370813698856760166757702275,2317670399204721928679705549446,298634195532335740548815496,27451889966313866500746,34831632655242214120076,275662537915365662125955725,35126023839124121131686,297428959638095568348846764,696982703574217583366856150860193460918957,10304662541236600580203819610643119,46773628212527706754082531005969578700744889146033,696981374102832883207163850541287111137982,3109856503562993133419739552447,308303683537808117436684992,10225193418219527299371861103900852836386578946086748232404,28042438110221288938202,2337443590648406740186889231067,25962752079892577412441265270201055,31879811277092125317857,1285060426603059688532028642188305506769634,2476152119645536931389383809763,85080734133492979066594167933251492588,19230042004891512724051655501552365,264782796933714014039349999,19959772940112653781115855713049328,259947093583189105867266802,2436561009897618968197820127988,276876482852898333780482805,30992789678531565876414268742540022,3060338901991577922423774583544,3050424501049752422387882269433,291386101481408735602809595,20690514167402745472228194331532028,34481304692310739782954165007096574,301058541308287839143500544,691536856231969060364920366684918390987522,268414002169590742817282822,1782836780018253565551082478343,2228556853214911784722152954632,461828407020607583086942985,4050661917871631396599383661323,3050424501049698372587767831308,388084079850297963568536337,37634727000958949563155,3423140386208717592,37193104124854432078619,85080571794990405781694210867874372384,2278081712621087464774601808680,1911609144161998110052523809589,17525824341162468728607610947967800,261155133526676654541413178,222466703393909317098969916,2515784337298990637261568351037,23909772878988867476286,493260478438632557954407232,27599482034482358164289,32617663014660034665282,35273309543754053524291,257528946742000473762339653,303470489178662211870268231,1023693656958577937670197859300049675361098,2227012519653604516969650643044061765901133,299847253152285948957170511,85080895838114635599865756829499792209,369472147037012,37634781048553328581461,3050435381382074904257051630422,3050464403865959064571037162327,1663987281658921707677504772953,305885979526585640750291802,10304702164991035805212681543064417,44214974365894249751705042562472903095274088569700,17039446328262478808116511819330506884757199717,4120019202840080170391631829862,1355848464654430051047490749235955831675751,3050387024349290319090063022952,203121970107112593835694953,37635789863667294772077,36306507388855183973231,297423794045288006176938864,90473405297,2466271568626570575564973415282,302264220284781517201021811,2228552017807249618943145876341,2003805897119490486601946643012169627081592,2466202654393805274084086127482,25680714304861597834108,1285061755019650143322313994743478297566077,305893063778893483495562111,218841106670827709916257152,209168962189961583211584385,2337443590648406740186889231234,30830500685096632955841576960924547,1252388662049933446952602922602210836880261,295005647204103770776640390,295010370201167567222086535,17687925161664587275744380991052681,36749301299813494135694,284125314881608709078588303,2337449635720280714297320446864,257528356446190115056556945,33797732162838648167318,3723878398533872664338930375576,67797524626382444011397843746247809946,124297260395041990661473296509381647260,459410703171492704633396126,264782501767774641478081440,2268154009510857614275298368418,20609275568500769162006658383354788,24501794604991983818438259325311910,149555675508627120747522684244203805609,307104349142302925967629226,2525695103493445145635467238315,1355847134777367443422545482879348780571564,1260165177169609706096111527340017896493736958324054958,13630789516704225927292148277975984,2545513031981398008878019091380,1274166737914488045995417130778059708046262,2377133843234203761789212302264,2317695794468569520117130730426,36601078573765005843388,30506011840789780536712614140746685,475123491568997776618757055,297423793973217213431913408,3723878398533818590357076351938,3723878398533872664346716019652,10883814573794600609773286360042929405946895307,2228525421439308221874971843532,5575845161403293275908102450942037030537993181,33797822254624552360927,295005647150023189973277665,10142403264407387631154403240319973,20284826335851861729320266833140710,85080734083975374691255843334925360103,30506001937269170547213320898517992,37487243005998113790954,855683116393609116998064443354664909272677360538594118431596403653720687809900458413867524967863631027199]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 104266073522020188640220048583656162123303435892044418303170274540809223625161277958545207428605097085659792294609145407681403889308845245302901971744259329057411401976745942251678798358042329094893929504076756892148299394476580005286949748782626450634767732816757156526209755178837444545827809618575663737857201397014050531748043190253734558156151970054973141322304934897319755734512283474568935373310280439123807238134169810927493812570485645246853298088336138862871103638551969795683028645092019284479974894032255631116025958797366536226781481713696092471874934763561399957777318582500453587985541060422845781064662993965945026220452652266421126712859833844420117515590450539527331549614534958736310315198444313748267243535464411746003618087989606161950917538632617149441919312682348473373822973902860872751141481949378436453597186175664825798302105078139467296319318013410319057775511892934468106439656888995132528066757535838696129183508944081326544815717646536479622878712821179542408199848351283944765425380297711465819143399243855991976022557801927269224019323603918919602940331573257847103901889089201006376029944668161230460231387505764788760120875179579489878888025805750121664651534912792651496985262507172427171306775882020947120302620900023324517915396565470408791613101831104800014146414518138308354411925586434588233223194859195152343930824311635959831189312096773174669433204244647824408796586162145011458582530686066225732775495938762491488662873170125486178875258589910390923794235528607674071686605003984306977074046358995236542022062419674634426167235198259595353096756361661807393508717055847614130858456216362053896657310053515700041631336943090595191635111101151489234236973489161668259306836136010678658621591972340427652640631024708787698651939432201167457205472702115553399800589802988862848875962041737840746757330168932151262939891759657253199371583235610875594689403438738226560646421112621632254353595374533817273390092562235291565081344155934807141143551296300838215646368077883274113307396017214155444094432559818041630678938225342179468667246966240292242199198618174446921551301021109285085109786961557965239638230789711006856450354280438310110467350565004158636857634530706310734595426769606086133260354524356947321792330311285706331859821735396202571421785538674720598140901669245518376941986541478644344432581885128714569207157855586937854888441408469598368239106449654440662768964294671278437710706459430504850600803114519280988464930202300403790365832752443938213542286529011188531169733242976589639821298832549476956634103423547039363624359538746035124402617262646629129070506596435247624143545064416559153182945787403043722995056091202516274215162811026762114607395487319545227061751312913353329877662648944121428341421521486696177788639290023669174104850887860109401628141760504675643868400552868293814322962734759631189395780709026518165983345123124758666911980296087549203059148313083528946941400808133875003863824776667184853483931463756581162868734994809650784885922575473373807901159280971577695378139305015399794072235866767774455062038159243783152611695672441534223331755258927628691938941570845770591875447894584602615968606877604810294249968493024798138710937478680012586203373023370945683766723255247041288433208997234540125142793349212811880594332668154922617987750754788614835478046358203644861193907333243455603797687021665439249045714464136535680013550793061226834414339559149583411696005170558816031483962796393491128825537881069630471399669629370710319078556832916064201089423514633705863763111291880097711238)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51025800463924218477693782187730500614971327295507450649418770,19148456740462739556785849406528535,290177469963011560450563099,33945143977044304174108,37488324131611509562404,23319422840687685049382,307103759657210868664343593,232138551969911445382241322,226095547032158442370636843,221259843753699925671812140,4594082886394813485,3927605124642085934,35126834603619243170863,37340461887071689808944,1663987280330666062377869646897,27156868263103848160306,37634745028553745964083,272039746358481350119562292,20041358196073042928672510986951733,233350725605710460357811254,272041074776381591135362103,276872497851709278186282041,459410703171527889005485116,302264662988605082016062526,454574999820965605759786053,411053227052551430178741320,2436495720228649453464509324361,4209143639198070324804252408906,2525696320241621097392370752587,124297260395039572367040145290895301708,3783298311641415384663353433165,155537931874327154052174940522367163470,165508034338067274143306388834926992463,3723878398533908750318340185168,2990941722028486155076035451985,3763488853161210071018967538770,8600633083084024112648552952437843,10304702164991035805239073043881044,10304702164991478743359784409111637,33832128924828120053757393903426646,83086648750910034172654521025814076503,84416120135610193864954839932163857496,169496691514600756586147933799960255577,84416120006802767036113277992681086042,59819560017913150879960194246011722845,1328590646215161207247715620122427906006110,14317775398827192630992840816747663542198672479,5575817938813371564616359048522071755047771232,1248192555934793988723529972610682611881254232887860321,60664682252001687756168255950697324383790985523155014730849387,305890702577699229794442348,1383067065512405376094352912977562283809904,2416735833167915199338140572785,308312981777799533271424152,1911609143571648241102979341530,93911516568429885275618396517619270033872306052326,1743228743095197694121862143211,37488323869906533653743,10437973916995080602892347307661307155924131056,37488251812312495725809,461847149182795861154798835,3773395998924552176819246734580,253897638971610222615902247089513700598,10259567954076958505613068772217239139932970232,272038565226472660842093817,10304702164991035156725125017771259,305895277099907959672282365,430393531643407235837730047,305894244640800547561446657,25962752021863695295038106232691970,13631383816187213599537913625058563,379621450422038109479050504,4169562199379942833079845461257,80390975988276670066457851955124010836098901417232,28337333719248204766483,17201266186720526109506817352965396,2505892903733876423708277284117,28336937351888429030679,296213834703536110908841241,253901135869125508853243164,3783299521305050719057461845278,2505855422014891020492617424159,85080896392779479686604555134277328162,36601583168240442187045,2505873560772323853564369968423,299849025319003227543575848,3109892780634776616443053677865,308308849382854663074553130,276871169560024181851692331,305885389230764286928854318,165508034357877941549331317120837098799,142243623358559037671174720148808670514,383169560621908991149091840032848311675872798493056308,37634727007558166060341,25962752096817538851017276697386294,3050424501787622185336264334648,2505877187107096868479346941242,155536227815159650196889953791322103100,203123447468130090729348414,36601799402618561011009,299841940489869561345350978,299841940706286436114242883,1377619885372417418260748162715385016360264,2337458098201018029895682923849,20528145879304637138533734583377251,93912765600721787571318067687835371620531621338531,11463971552268267805682233635134552687288524212,168166571043275677435132425755858050489,960886183444192815376462908570501727940156205025598911,7847032729453533069947170818610820992260121967387372133828,93912765600721786841151321956523026483788943465933,422945496777864328504668820478334923066111150427571967264027844060,15421772401218661854879188115916866807804015603198903484260030791017354263706589208063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 539532871499097318510118611026640118045144481898546911857177897202732264703984965808664821914978155356929159362870328245995136574151519593961428112866448677001998980652741963466647802631467394975200279567522472157106155160011486181981576345813419212591339901389495528807738217578907192433257549282195102675005828144884191273256602789423489978856453674146011927559012533501618550148634092231470982432764220461159407818432857975272540014753067165359770035105345619551326355487398280437987387172203508624272159500125927539809890742833014546395575700793929958783360005050005649656479732120152454774442013262967625962931350353611039574417709629839190162381037836170461594634662823058681484008099575196751624796442753161782136577154469114106711351874358171663670894590608823289396612589804970954468016429199663431516433818888723522958299966362885814102313189691745250219706833432955217062956098376579986372780479650840888227509890909726886861107880428749785576397169389380966091192789756908935748467724899481922839115692102686159871139758803282825302780848963336861846168378843727563606261357392234923978435054841835388304811270767752341370701942779650503911100496662559825614653375874685256039166975097779116169832849950733423336963063286986195608696655592507433083412186391372082332393562094897703885060227059197300348488818724686632036629142761076835924185890799069912855030917330663504398121050127388431855352780122213425677631927990048684355747084377501059355402082619350751007593987883219689024220025781681220549830198046098085418006045894876268860705889872880019918846858426902460892859926802558329752564847258727260888004975843359819140349421568453108365707955546331338986669966594183724562962313427609199636469674576090605391990396215380604458331705695404498288905690452213620057489652103194297013526961942734212110217955658900261274817915181954519224191847641441425839685286008290476725077893901769629306532598377211634563616160448801069482821720149022258409855091341317691051545311865270266220107269872170054962895116667495070731819575112996080188313978613667207143115259706307243213769050207975089516288336944413484642812653212184900443897325844597464107092863200416008247608925527403479626607876037207212735912421667192005893695849815914970875380327071346886375604665147395531418953185311573833840367152647342047246036903783614526577093110219586623879327302654401101064724709871638127141170693034134362313971557176554824794506714590517486328210425296526556979837396820977067422785740018069299148651448258929024128076106056873236996570130509444032552258975545366515592809336089552674289002739001277165855320957684345533383341964848439661574514495550496595045836727820478429015018066092567182936295804975641398743429603205897162266587401671398969193495582556510473321728959215705638915620900417356022014430845515154777813873311466871000154905227162624697818868396049969407135895546814464789865623062318009850477322974871261662309214658653656245483025842179449708103062949325880764176643016134235628056932237979467197712756623702695116240589594526270184243759085397083159951121797118361078912739762208690345552707717985667383555432722142484807136834035311210938115749725695538201619235363238602059242362983755423651242200536235130208605906887371629763671789473380907447295852213900651790376030219999215502044)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1852161422218433069928047451740,11463960644619358834389412559550187669866946260,11463960651933195777092376167821857879691108294,210377887072750523273977799,163512407106055497606972960848680132552,51629088887309467802706539576077009734048992985291781435564031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1364901785124340919585272029316673546559696807083060042074545645609569276721183111301894987389607973214664555474654167631145223722471980863872927528866919836405908890729697784875586534100077088889534149066450606420636959575535604287453503937262941256224556373193438657374334859152776330822057131084942060012952363296667245684523837306586077884139740405426601788341272637224076667352101950753648397480898270203188825921644912550115478627982755579675237336069368006285840695693147568815012134567369927196086284155085092140431298338831318845499820980690778223525193020766274915504905773698783588363922056080886053794238905337075147367911570733174823208541899104170358503246973357165937597489452916828944349093753596623456755166518957043291256042594953494719137742132115196604652740705048662452985084264763731192627305319673944302552837077183483061198531555958769069173849512615857912519978955715401771571730441041061801560405666807225691426004259361985798441991585436732667611412010905753080183910099352101452509029213191176438509187507558481888379607464915243655718263711844808368313281069780648105588714503383884535898011866829609790399742977043124099669572521467735618897797396382584321773429568336443822159783661714070683153282672834630819802427941490780170416737193417777770099545876222075036448407479257075733645681817587587334714168037332207173512835451574993596700842881081470596342234401244433612774126481642346475534500086283648118513952065601071209988865669829033091394070435269438999555935623630108635151911552686049778381135900693531272648858769944956171212339591016969374594852533464130043074912368589631670118625706697667919748532653853961314314924131901586894002832440739012187242523585545847995353749169160987283942423682631287984883884861526038648654991850245789255003964282508234905963350046071610499443086989675595735434865894310630270808923300929859635330192343786950776610046087175424425189742129063499819675763034506983651754750070337030163589833615129810507762606306527974626126403636247238833334797715746938595394510208550404051445885866304728243952118387462114903487188288308668020525625447783118194813331419208893102596450065944796564177240926449669388078521771417210457830766139475937422781104046309347576414132051760672586575203998985039497880329534215571949557455112149040034771679630139952359256994023211951354789469489180181930263792704689631053410293749492767315186915759107782115950747135576268856261943468854227117796973634111080890793284282411102376772054480962238100256441340548459876093381211574576098709717876213638362755940302192903422800377115302126757649733821743958403696776693820595416906352494354051753532965017180808056853862853992517295566675831346596365512044543816936435775997792391256499087333726125881162085890867292773074457714462984462002602035912549)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1399409258376386576463551337835711165636631,307100808394204299137097752,20203696714369596246749858442813467,5709671387402847277358333035455413774404755488,696982702843971547809843369277776825294885,1225140818581421700112811201651046920495148,18498547963760391418614599689314350,305885241656822690489344047,169491823686778277580633139152470417460,301050276284162521898819637,1388511583788788598091681290216613275246648,296214573077765996479422523,3842681952546502449131768651836,6032620893468080045755205312399306941917209204108198944832,11106805688902250942440939296285006051182649412,10385851610444942238925406371913797,2228539928253725423486414692425,473913089847716669783810122,2347411190672011276258861391949,163513705180270131314024237252435714129,19229903343511213503241068321841234,302259202175839142352953432,149553322580739953627034129837921149021,89890692171015211837090724381054326789811535913063,2179039251643928925887216885865,17850382531872038398223483368841324,299838398426794626219516020,5149955419768897306565936656694865632169223111099943736785201308836024,203120790380200595991830715,1355806588373983865661022135537610396016828,301049538324314381729177789,914749455099658364286264472475621459632319,3109815400085126236027799544000,10972968550603923992478006673278454491239424200,165508034338052766885897060695154106570,3525789855851890215112350802125,1812555803146926324958976581838,2466271568626570575566047322320,11330085400677624840964939063112227640493482193,37339579100177643249874,10527193208743018388245039242128516786049786071,233349692191672781339009248,1911606725719900918852208074978,2436495720228649482054496198884,284124281611710407660216550,1350402613336522241442871705946624800071915,914746799889189085788320324952079732973808,4011128832725897981094921380082,4040839403409636916887861600499,3921997159638240410497545674996,3971514761209655621493510643957,3852672517438259115103194718454,3892286598695391283899966693623,3931900670211633643501377429752,4119665323395141866926994967670210981923143610673255358713,117293000143173036007795390736507029612106801684730,10225313145530185088350671089631660221757669095337778946299,61388644585836735936119379333132408897312267641086,33102556415704730955210029360488703,1260179792498220670494075963246922185181702298794139905,18243686595566799392792119281109381603924320514,914749458669699214114196137807873013063939,502894314320985675898584382754634147465663934210646277,3892286598695391290495157412102,914749459643373729428114477731924622385415,7493731031867593488504720590343246193558233354,4119731183408131160258385900820063933878846633236068770059,302264220284781502168408332,232140471368281353145557262,2337449635572706761707644035343,2436487257009934314915255263504,56377825827973983314193,86967956467186822784029574054430406364298178666831,295005647258153567938290000,218841106670827722264289618,305886717522460378378936659,2505873560772269786176901357910,168167463518815840860728007307545551195,1399409259269188932796167592092959555985757,3050387024349344368883466543454,27009276309283224035679,308312980876996044913451360,2109703727635435256167126376803,25962752079892577376419072032874853,25962752096824622490822376517247335,2139382853850607218198875578728,2466273990020326920764349260137,111663265045577650314176588846922342763,25962682755250377395123677681918320,513810151120622790387409265,365111831775401148487541107,18243686595565582448212272960703207926042665333,1017734208349350511941552503373588402169571861363630456,155537525938874960218427644640429875577,80391199164530645116385744460405023591776860250492,1911609143719132115099280384381,5575817906910601542046142820508365289637421438,2525669716493504679048043241856,11374730451209068443040179237335901094324183432,308310915688428876219195785,302264663042668083249226122,7493731031867593726221853705652942959599100299,93911516530308289509626603007272987146775057146252,2179031998088632935745348805005,422942885062189679648526198517394587066266646256191524590698373519,233350430349677102063460753,696981374102753636903678039636835883295124,90989450219105611668418170603328744805164268134809,85080734054256348316244412332999451037,7493731026547841769927169545913301027237601694,156864482116617381428104144986404594080,516750302233213014652623783033191873798468671423727560474990158252,1733325223961614385396864786861,696981374102753636903678039636835883819438,222469064811362123680358831,1306841153458589642932355227561362897936816,257528208872226530263998898,90624074787994814455689503248164587532471642137016,230706942142551908165227491465608262311036829256707002725202109084149910610367,297428959638095574791594433,61388644613059327155904885710241736028193162469848,419653483081768914717445147124613398390021804113515836587120009695,2337507670653596706383847399904,11062394782554262628856728822785037283293798881,310731571052479183106351586,914762088851024615104745554880051960127972,37635645818847963881957,6253324196961058895541874769814921550373063159772947423727,1881890116753464543982989550065,33748837854495123748565454516054371875551390487213957733556735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1422742616453562827043415065036268314865329032305911476180465516914614299128644970707216348173813316317691045905308380462096710682462291455784837265940539616430678773010414242283633836418800054494770538948057789079357986993317562230026076966227805581051839814076071938020758837155710332621747292680467125941526047213254819211460233571428244754616471506579204118346318540424185725161018488069451616417801436117155432322105263448018149562954578509003943232107711441814197677036739989097124287726683539135775628306379620360924104880202142158138850545985243858371906183177514765874311426616016239894537291553759288629964795367574306607979676428946913447231094020168807644738574494816391624409398987314270694982390659398420431683892991999128891712312697003357192788556958818027183105300431236147977166205470245845700885198242552560327770130729155617694567164003595660470730849037229849128812553986869696193156861935815562387770475890763412853419133551351633120835330943980401460839419095114143258668171432480616668313840748080024327089166997733515445462572369189230663154595164157194105882286368388195749768322131683311476109016703982122633444576900339708149926310623969626343969311413994848689709717911988545783004928004212422118602605187948945650025129919249633661717236919507362453277252533235440728320287194932094381089348508104248712901064305232230204830410841362124515896235557383335682922989158952300125716085387240222998511280404475576228239222152904653690545522580831944995785402876301520755498322129991916307019017531453423676050124070424959393681729957015051354851933458512465022320182911511429414167255147083740626780230877732138695039394611245016340313367607517905202388942429834380715707735556089214403489779791328444205728506113855700302125277113424577043447463376309738597608833841448107466991424192380677665401460712508970290499716952853569065082425015617033296550340886569607908880873582723313144970207123573840710202969432775231582047901289724617478252928065424322422014906058147512173482804590273438147549427769135343169369040951080583604815558238761180141680414878472496690673999222519762820012343454585564123368986556669974484044559407651512377440847133551669198397384693538658191474658068788181588667922316933021579909948770053074011105583896275600513056533189416274072307593549221214749743706669797428963765836610033452110759852752033721935888877427861601097459527820001737164115589700272525930562050828729456540308428114393106453576253967017803749767314162461296494258373793489243392255992123996292790491927484309848847359902603417008696096841969779341914039185102094971978554450449524909745331075934391970288372815718458264369451403195426740320386858718844462497210452866782945817906065388870272892933754168888629557258705638293756104137875188348164114982133301990259486901972423103943479540443255869822864714688183347246808696869060433331553100879151052948111226039477810894120723843803522267459941214904199843505278249985706253141883727040740511052636207984816074927708377280400530552470325260812467057170529988770452536349976654715529435405861425328706947220781051464918908195852444387070510510002843202406553074983355242232162642644834959422013031293295999865250840815692267948834361109956135170072039266467046349377393924127770238480722354041962464859518469957771265480113804190958436298328161104018875715836234565824689265655497786588048192130116950488202229764019741349)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [7493747368080310999535146712302139119518917125,33797912324418076844550,2525695111019770718121760629255,20284291498607521620078488072299017,2179031998088632940144200622602,2337464144601003534117673411083,3297028567968915980,37193103907133142901479,8163025644957882919705423701346663777994580764,1881890116605854540605524747037,422945898267200051954871181319845636176703815677397497796078347041,3763492480381408787072150283101,232516966640322184354841299030619133648490803524331703852854473659040757195710,422945898267200051954871219434794531497879986051424927623062758336,1904778990717519334234256290040265948449965730100840662649428776123202511484232702,1285061754857252193026790021506973912278015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 20670157287274305171951404279966791788752439590154382550944209543921909555989849991753030399303106805668309266326430187517179436659244244870589322719713845567270788234367143222503859441899421070024321520913317110191984179876651674143314978589846106829375306046619731796317736362840638477746789092246638018892884078136191723335084886800008983404118915574159164610687968204895939292836372293919095956999326130082699682294435262367317965175513925470516289484088527474918493207407068017921030907925796234880583927881545175427090156323473592805053743850871765523589884944925376353879999061933838967319324824472986808982197936232703329532237056668507173795318708775551843593437904815972695082806657696564653318806399548361235559646333931219568605644724527640476621246579531145391923916720968542935713784078022046481079675906739458474022916153481844828692053063810678272154031745868216493877112801861837809731369089972616184850291388329970990429663495833993631342826664173479351803177931230874782870577093521277784942364358534984023776475476445589839233214806020952496036180853273891356204408196815473198808624521418929537711332316311505971671728734372303889743259285123128057289532064037148303098835447999916575199104170803122371238793726853392628472157593740331778087227218198655341429129284038430587554432727643937789301761611353589010863135264201408921127013486257953477230887292225300252296438159627944262103168320450033388143386023464243595506754600242999458788734400834161241018533945864381668535126725916800271573584349484277280381671038605655894585271629271206925161735813097856287043278736646729461718837308160288100713013956080703412278587674845373514914581136018166796901124388503440246966603059203509868477345429813632895992141983295608754885681816632341389320794731733147173129598981102262760543643050753244128208964514421832253737655235823892279910164635974376030586696987452703457478898582429105831250806345816015723714161716071635560131361124453641724575045714367672976740894006368945722043504254055594041028886140389460831808389664652042110930356636581354506529049099307441144758102617692211016478402338942957510410545948729284627284984274099854301742812500141717302072007003033060619443841209248771443657650132188799266066451688361787985195154279300523226941040506642680945313539541269391866575385592954172682078658130815216423064763975757327128213627075737936661194280984978910099163622205330192983724010407536009647096155222406048418837279770868039233032908102379703511894240854846682637990688186654308124419538361590620729210598769191833021033576025671526686554456037771747984377188413198218261331917195703725480291725987888771750972263162157674571508015011972649111079091938285461952570419158595117107594364226779431516251056698231690355390434430204231670492881681491866054633289597208960582437923429719532633421751986927452082062923734817856296418805837725)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11062411080211254139453978545289241812091937821,299838398426777032959730741,299840169602647393511416886,1034570063735885040519894489866705799750715,2456305178265898500045543842877,217631442692999842339497028,1742361375101885261485782379924036588151878,769334107221220714481880679740871776042156513473864775,169496042437884194769226539557216068685,1023684351551221920175456370655305166759003,2228544761005146494850167874652,233349839945800144047219806,4119731184140978553899396773884080788617564937750646563939,221260138991747494505653349,296214868171627981108356198,745385576194875056501696617860861653152293105684915308,83681005096227188211800777489461198452366740038770,18256080250012371000543558459434234,36749301304219057399035,1911601890016640474734555735338,3050424501049752415786249102635,15416453767772203485967539201746225,209168962190062738281342267,769328626411614844396515088225032192339442640088212798,11062182414451612461508530449647300686847944010,69428821705722841103953421721856345960000026584395,502896873064084267548001137559416000839960894753678757,1355806588455182844435192727189669236975018,6302340107563948805296251602788983745561905187121886668262,232515751825118778318262144768581828132062760653138392615900631167260872156651,296214425431733818237036012,2118568778308740388885074758029679251257344222202900543803498169811815179496284425854007771977851781473619332274804276226508131083775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 670826325368539288421237368182532873016320190286409621103575916598650551130952874623857319464293844588877721688194094929491112329208733059441787843034500603881147545881957851122356837784415757914874010505429498190081536341095571005721984743943797867997464285968430515475888491535685289962610293743614738987856748960130916478809684576617718588480816454331173774729009947540584464966446640106734896130365712449034753012988297267886166656834632104550198503532470989778098300141524098837761379169409648357346034613515445761672090729504606745264765999891376772038485071848169809642900421065369922565666526572855715051255619100550022235969173355609422739852130499426213020789375426162378576202058215750952121850242612140004197863592570191833313221438573990884539157779576188715398214389419211267723102358739892950793688670207561832825869634389656856752625142390345672106149884720593815108928722402215602159954894847117424461216785514931803066985190669819994584627036420058827443016272454331833057108865321652935612714997934880125309538413979598733543623535400273252768175550834030446408852404619893981364225986131778376479945571563406579561936039550045606139594461079342243263896670534138194967037589537380040134573835264258070259833993274775180347702097398891466628586197993652542593248051241784345381593860863823569477201506626639376175323008131526261800266203191813818456017713311232083919049042770436229012772758150961004820995395710369427540946677746026666855492866957331541362211730521367202201430644345669556753716375777254179530596147033667877271567086660142524468639510203643213053201982497137790921279792418592148018958855394930425102186822159868627706588103139984513400484775919653373383131385220924915231128251898881603857707295700546818127710929615499546615234211036294536907117809293987641462764638507745710903955527568424702851743058452178957942813086204541763662326514123939104310484616021714597383069516055321927972279726239320564029508235562191077608776698540199069188956749267249037934086731705166714644562234790577982415648635423706954569179487216686749317911737153885520213797345970257544165365488655626791052403162541642114425459328422070176041728576417611698438070223789028329576507654856525878761997123523452382672671173647875409329514263093087120450269314780186013966590177076537275827643190710750237904566870101581489592486223584138629539929374655471454470934317300765443462252546315687898203907937968570153368604339748074032543544839227297862862144776419858043362828370847163168274237213130727656199091732464950602472499800973742944763106379868286134125588676075792806319165293120594473282777930170526640353996918572531221155349008826433778037341420791532093136390911579774343083238369338488259915527611285893167012708597723156522267322013152802947059588515047868248270181654781450681820942819385453260318681450191983591667929664606883093362043359209297002360927102691745036735207252947139124478311757924123720276931693336351760708)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10304702164991035156720726702827149,742366476020520766150239118078627884783344986801579663,301050276284162521898297013,51629113488055508224150192223560910749763798528588421946156963,31436548934595548850092,299844891680750355571582894,279288873571240062810695599,4107749086650345393,1355806588373983868078873846835461120862135,61388733837794928350556124047962795258679612614584,4107678717906167738,2436488466673497512512098412476,18256020822844232620487564674213827,204718312676478827893492979559597647813,31436548886215157983175,2337507670653596726175056701384,3783299521305122723869572933579,297423793973223808626894796,10437935793404823728946753104966368243311978446,2436554964677522463775326414799,2337507665930563710560560654289,47811139731701543231092030664868399692663496796535859325118420,2179001773910124906287098079190,233350430385732287898363865,11463868087815231721532442994836072828037769178,37635303532075701675997,1862055270683437321935680579550,152369039439114706044654116160754972966050112677855,1399409258376564839829208432595296639526880,1399409259674837124869201000571904581707745,1399409258701281463893920820222436519978978,1399409259188059294381560910397170550843363,11463960644621873853180265366682807706561292260,33207976850400554952677,28485141944798668761062,232140323704228159727871975,37340155633507915409384,37339507038180726319081,37339525052583531096042,299840169602456078488184811,37339687186570310461420,299841940706286436114245613,28485033816619727235054,299841940490078469628372975,20689909975282433071356830071138288,17363723554511601278219570327594993,301054999191141112865400818,233349692371847553833805811,20528254824074199179693123840518132,1257898213499882300444222695413,169496042942964940166221211500536932342,10142413177600879592782470374500343,10304702149267915897954249730959352,10385831787685474004658636735686649,7493747368076821949682910582361219975742695419,84415389889574636852173257515528235004,83086648671663730686843616574586759165,83086648671663730686843616574586234878,7493731031867593646961045618871921380646135807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2996334950770636326555098857720515959396501567704125967750935707198836476878656042507160081149568516982980205795043029483945819881102483439064309488132494213691794867433653974598979951234452059549942848423095440425263054033151223653033873789318911540656640983265619583870844124795209170599507628453773313649287164451169000888873654159253917208637083964500027633940143891007021130104660845522027811363790368708154297099950066950886770355103416980227108439344419791445012692421283669093467216729086277289825907747960705820256487033804315769695181093018573333418748921071992584930675264125473315201861905694392217096587863378339740615080428819830589139324470856055698201099589722841052613977796043182789660484433750075856861044684679943294577707634310421840379208174847987290032491960469468515389844642090970495196437204554200703999925278209097677841103369855111899691468591568161863099277246522265431426435670731896196609694819227384709571042916774966691633732487939018768577621851606714167076269991970252275039334563131580555193291941650822314685507657905209723094968798418694204182795974678117772053598868614054937888984327264819536597809613695151243647491358748981380467065888806876757454812631527246000544682332012763302534595196110274774315053468467975485563881769853381234134650398529529906512327684579519980463190483928647159979337424776122605007795796878468843650897999536572973501285743208417737355664978128118401085950373868759395130474422253042287370076298949943574827121291390101050927061451315003113310161832276898958834669604769849318097586261674115061650351012451172671214309093078595268841096545527370387348408089006949594681791352084621824160197130505384465854677289134944822998159395709933588972569710807515680661935671906329448280782119022668856995231112925708927719084305344047423508014035648938445796004709151297128167938852218429233285650619531127561350831582267810847276163836902170928333576568222757536931810745694291967534938733656342046841514643812301120793508878893385874134393388132591581598386723402938204038896395334561307244096678299985606704213651830439090457808621555187041081195208432754089634797096253612745779175414598444980708475546597837103532439139127430019919017995643960017885390927500531925150897664071069704887713390450011862054770679672282779924222803987671692311323651259149216845360658153281152134693419356176516243737597019422837440509365912542135832499309382190524133975135342014193631942235651794162375428074332155300089056682697832361573805250793891728615628397534152451873105667134216005467835204222479364153158602523244553637518847564971122554841874614627488327213955964498202045420832051401662091731846362315949606557609106990483210229297415972415717849165331726002073484764336831701940173127273802893470972477486680440131984014352152338681160524637566152870909919802709856303514273743477250948036942714903864727408243836537177981971673349123195441565574726006394297941365120140859307882299213703792755101774523096601508003126632592117064975711834852356037110877433536875045642434486783235914257062914800642337398628472882496541)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [124235132778921410630245824107710448027714759895040,502896872974625385773728737751551676124745500197070849,736403917659438176521336197250978241394789821671811074,1257893376615147437720800995344,11463808170203648621780591187411242316282996753,2466261898843615275038140540947,37635591797640520968212,1257893375286981864413713475605,19797543378680824523145540501350425,164844069010805937675897599639363528730,302264220266747311642552347,295005499630151183516182556,138253992101407879395327774729839061148,308311063262366074879846558,51628966287653044659973736384943672626671856912796214176786684,2545513032424336043826134100221,155536227834943719758981676160710355318,1274163414519811667784113693526209504487800,6302295194520634081606219340649731622918252033386933922169,28337441763843861490044,3464771154907880986210307880814547705609321616636376125880239769528820,2466273990020326973540907395573,51629113407224967785304138786663947061511775384388433087834616,422945697596071008756821487759812157126552791858037056643938920954,422945697596071008756821487759812157126552791858037058842962176511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1974823145348904948562896162863143780266044290623322788304369855563046214328884249534436470676680754696279209300763575539390719451955249791435397406801799318014643757216689086339163431162982471100204545342841505446527999706006640234684776348526436272752869529049738041882924503293347948752361491117822621981697877106611330107762142487286631059184093188501396089976027604283833071433068045120448614797357489662928509069877340298237560346134731079257171159957840237981815132213213827826703250462059860169700401652477168545819432098078567934200451737324030419547822163585534424103432830264812029057744367382282279725823263009253510269836633732767637592008794646970332042070213944479230796290187409540740218868941177138997192338105698397588255759052185155676631630972765771177153075200868951895985893986631063643317266243056702749657367224947717065354572396975602346980351591653829549061253746662846340804246653604481641780519650768922965738081409077023748429547955755970210347873559236562074596549847903842416584215999037445049313554725944811849364658999696791274063237395318763359813293911911182908428154419065660007603578426208121453914135811861929469739627980981041319789990896701072106980602184692315382683052665064748438421453539090157508443575461107185102779138577099274865138941835164885723981849923724453792491373834774448189323526062109991049568262608207515508780174687126842854729790863722816001884315704655472573210874062725908774573293887925481019751697853440332199251410743552544677417681549159385186355893194643424565772698436491958105421164734766964726424846352502745206040953241861872696398712787315194376286978083084382637987571902697854328483431749787765813404914745919813095716707005435137583219322319544390463115818116366696538785340239742094829355721472267147667199909693128202179708540838969675214713670894737428558458404673781459826877961832475587515500131373939135025342051201273813853405113201180245884922953162647992441253802871318751533845809121728293486207858652158760569553413639813633909790798100565065561745492474028285849369550282076152015474886520306038018981952084943663373856056993281354343069688257960768808981596298483198317800162670864879561852011573045341781953375057106245840739630501933095649656260530185351717602683759153876053709814678622977538263479947721259276753261141910958200469965020173564405042220303500041482537620252380434765183640068020476191151424623340882171518118923640063248956803924809992039542631915787947247617063361063539052511415453762048192653679169493852656479369968137696860174163437600694303497972344991503741627048616963838424015450536447279963310606227731397447513225857748525345714770662151645121509883077112837547770977949226109428748185898623481722178044409227578716356007234367029916216989216172160247495951033893537311308239118729992881032074719807882056779243793159651424326747449794475693133371346836536985058)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [13470880679266367778733855908855084480144550548,1267801731894731082500184091358,157532098346906628035911611149226093469,18986355933256738845934364793252766,11463808170204054378967011843592150090700303264,696982703330828668123036808334367241251746,20690415101969077589014306567629732,11463808170204054378967011844078538850456316883,93912765600725775255305422435749447165853417352158,93911516530311613472497761020935033360810517998587,502894314454855488615457825189377334976211629818194943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2507871815190965444458868606553301665252740495915575071023455395046580294000622667577654402708256678358431390843426545839784002468109718707605079287668192708690419633595854328950838582137612662051806394198112787434135366450914204531069673647334501162856240683432010741884548800165528235711744961851318448317312004237264110773851145752064665766187570717493371591110068669536494732137065417719161444844777428456534090870064497923884194344715589923680575149132659979764578369887278187132153218028867275450950437186340246662832273983824488030422811386001754977461347509592079138735008009228941648526697484392936220796783204921592810997720810377095088605505340761386091819235059228970519857147790306060934253944111082229470689739706157566595885537803326011590644654537089980884531414116796570453102801810865326931916066901534343832009898722034341335615718546402552861956503671491344162002137048721908069154663603996447212354780411791985188358162281152722616188046915789924125513146000723731821658434465866253980151951625760559987480709646130637868874965649204594691508708087417427671689659760273517936537010432207649650982723680279357856712040574547601820868923629949512956136357178557679192564242499812415748396289735365683269784880296505786702568583422724154423906977387393754574884217785607968251204827691443000222060083722985383488579797574415653763783120949781951070139339968194656423358473142681171807097985045507101263982254387930042611175060392834804809061025070200505367910924292313936756345030685404748438449710546546305642967189068440925435728772897241565713499359736947268468768657162574311064434029257776299490307852755302288296718290889810462507020513838301906763265145409010906764908714225437595512711829980955111718016482492525439391766052964144136397515712336702007094420445879364887496633167537797834931118197012163952350490369344925727984050143410036451946499633879317475786058034423073921056610444940902942853374230811362696619471930259590194314317048678635187188071525539476319266218258920440822788069833534084102100439990242176664991192999725104274969825228864914956461798068998027381896468625089486762980562822730500677704308391337635759627219419742319363938344436873227928473935819195635781164170110132422795422581916038398443399624857215472364853742383197306704973739739354794339706037392150093408704186578716104906206011560702934990517466303453956036299732626834752640432308372234835734831738065347403916482510701504377976125860327929495954152597514811587100947703432329530890661338111444566803823428665749817637553307584139585280408805175720916888843444592177612281426516935789192138059545139235266532408368221637605005248337167124403617317566715236633999497895074978861028131252396686986080052727734238924326721140563946664280836145792099106091775249674982104701863851998576672436576687522034989345490252560680580824376152313174959452353720322186300304839643345950867526838777996273745097697257)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3723878398533872721526152506377,3783299521305122776650426035211,11374741344233143026665970424520516869722549264,11463971533654775766061962183883945390428662912,169491742517507646206013409467498245256,32026880723170248699017,279289906697023172663291021,3109856503562993133414639053969,680607938782371800951978289745087764769952,370281917629002884968490368550660267308409695957223112715124845733,139587411930068609250613388788700570530978890493107,2179031998089119331102979894452,2060145019929785963570591345845,6302295190866210878781473040582755209105344228062925040825,1388518230497209830032462206716756895018170,379621450331966111025310919,1399409258701281463893182752204328988323016,1399409258376386576462813269817603633982666,20689909975281695003380498881064139,170824053439552316690099710751828880588,228514579263063391565262029,1399409259269188932795429524074852024331476,1399409258376346944246044737308552290643157,20689919883639926498508397926952157,286549217377131292467145950,276870726603950612681075935,228514579497274761444338912,218840368746951182229187809,19148456733208446805330909457558754,19148456740462296943034234454682851,19067346923597937600145199618862308,15254115247063554687426646894718181,218840368747017152926854374,276868808088453382615084263,233348806801969623220890856,284125167019403718386003177,233348806928120990322142442,286550103253192394753191148,305886127100516207978360045,228513693819347853506784496,233350577689427087616912625,247854588273604686532324594,203122709346136952289897715,226094956790470441883151604,226094366440605892532776181,203122709418212138513870071,276868808088519353312750841,284122805782108092918672634,155537525879447792523003648965841530108,1197920223394308371669548694712633871576317,489639750088610593395322113,149555999710235486053937102767277747460,2227012523872900316502944248182297559084293,2357321966164777686268879580423,152213238955315223087158707235792891145,203123889198989209928740106,2268127411224274621349735181579,156863184002782620949396927685250526476,146230333572347556178152107916022525197,1822466578196682600645664189710,128285918037106216067928978149145324816,2505813108578330964297600216337,2505816735651063825149159812370,20284271691566893090029452901231891,2525681811507373230873046691092,149554782963742972308994135752835345685,111663751843220015171663143612746706198,15659832769823417049201929880874263,20528254824074199089377036222082329,2227012523872751763697787226648340811296026,14929646208588257314742667519995163,14848516570173650633046878514851100,156867484368849013069857356745461214494,156867484051891632757474265091821284639,157532098346906628035911600120823819552,19148506250810018094452110972431652,1388493635803380880063771487801190965849381,13630769658884433292774821008125222,13630789516704225927292148277980456,111663752279013595069138603671012060457,493266528664461552213306666,479968344648700631291538732,493266528736527943417998639,478759418901152393321524528,484804047999225539195055409,475132641442308505797406003,61387797048615543051446435951649986379897501199669,2270475617633979093232008626146389154606391,9612937585881814501907884798376034389366322904086359190841,111665293969911143559262611762645839164,4040839406213956415430910553405,13630829135621776633729820454432062,13630829150130953333196330930285887,111665294049197338349845262081811328321,7493747368075767234672960195606130459246079299,111665537477668631150650133732850969925,1851247739477774659249869348140098597301575,914763418403063533928632399718323059961161,111665294049197340711028503516633935179,7493709243161313066086611978406011708136566093,914764083017061426386568851604257792568655,15879045343442654701397004835046213583249157456,407432794354815809515302225,696982703574217583366856853408537700707668,297422908529495077502528854,2139382857244862179753859853655,19797493857452180266993867310771544,301058836402119036642307420,3644649025913053013596536548702,4120018002179320646104241581407,169496042437884194769226539555337022816,34156647478486546852598143961935201,19960010633063415109118804873719138,169495231141500048554565373486557310311,301058836456188620181384552,19878613591136661402304095750204777,30505942512520507894598563736071530,301055737060904061247466860,169491823686778276842655289813031464301,10214966463680302749065745340443648791373032819,1911609144161980080254408764791,61388778450205602311549302610643403261761012346233,2476144861367694263810945625466,3801447146244124028,3783299521305122719464814521726,2109652950389792153916683857279,218840368692960791444598145,33945864616756353707396,3050435381382128947448821460363,34536232493505190309260,218840368746979769531510160,93912765600722452185395188309466895613354866650521,1663987281954069628226398072218,2317690958323325808568800914846,939912169387854602805142567680942666622063462081244577,1399409258376693585592556044125778616790436,3109815400085126236027799711142,17282435451309190182627788065090983,3644650234838872595242509938089,1101542558775769702946098979681918778529720987456122284,516722179665055727370187987345667817154742785804021505279667350961,914762087633971090495356992094604950252978,1125487801601826444264051550917427077841342075304684979,146230739418619706903670261487248879028,295005499576070600296902073,36749301304219056876986,2268139501810870539154642709948,301056917940763953852591550,914762087633971100167206270869406571834816,307100070974950872037207491,32470161148235592412613,302259497341767511475596742,282921849910707452722294216,2317695794026532282062182034889,162181475358154523714864031138149838283,769323143639390978254267609795624679231615420725472716,297423793991242603572080077,301056475146855187855191502,142243623358560248810873879190975032783,2525680601992122576211744665043,257525994920620128942173653,10036337252264988634854039911206729518101442010,1197935509516190573559887107194034698071517,152212022010759555725848704698176253408,27009258270715322576354,203123447504174285474508260,2317695794469416295806075678181,92448364626950307265896610951514881633497807859177,5068986695604156985610293319291882385590838188529034312401874422902260,10437973894395851548577904697377637932608007670,10214901094901950101826106956627067516956716538,166169159345508062112373721164206583294,6302295201828365346501421091951615594951513750497410690559]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 685848574658690265149709136132825451217240302839621824485820406424034987661706728335065724357022755447327530033994371420928249113016171887096534829228412400732040238334861733376280930860100433982535662396309935906195845037070539441417472164980055574582352473596321830653217064890313422830721605293191160871033450913242085997522807189025718583736304015791675657772020298725637681289156613193013672585812728781612219296547335462777006976285624583958848492806757879623506652147832885487630550967718356126569128768217372393714785103473460310437714852062459506285134771092712687905013704383034769266080715484367763031128902211336217530449595384504482541741087392497862722284623458520515938690860175036188742924156533153066135881661401756084887622394437659530842128252468463933832146839997249330213898809299627535050127215019299710655564597281649248767150420210388116436770500870267609045494771217758892940861971486840905669719006625067897352977929393680578824348348736631302135665476821720989621419641302751115017053417647661231401471309257002778361373601938105992774983335595089044567849950417230434804856738639964583315905835185682211356384404054023669746643340338722998603242456904270762701260314221861462658413791222490670053806588387273293501542438596084814423348445480600494133368301727495870512582156584023918698868114751522758270600342129850539425702787583646740430566637992351597495413397830368516213614103486376402280428475301399119085592396669399724835283353200098124429767630768511367127659593044146817648715342775934824397159090412263924925222226783060432066679536112302686760261484298785371493094744313006100101382438645229229082278724088847714188870735085115774428494041084642420434647021032856266629225886553252406711281134545318800520527679514652187767101999030408768514748296185496718667489387179242637086826793464885076321436387289488914220368834780087071747509553843794534129251419326935074418453953354908625299628742182019410684702871394824575019986806335812195066428733400879342244259568585306596989401352914387494536354353045738592209850936279355327208595232559633873898158126323400371622067426501965617500596078790633779223364809574280093139616661049105929387473543091855937300749843272828127846437106933653137543627187818723808537642446268602782345898524991403393510705486182808858645258218260707529965434903664287860602759358177546832158421689647100761826642492531653659335210321239373819096050860696821800870246550017442827850553476461141368424926370994599051475184835598853759862511259419008648693226744391845988051301004679382003025860767488297127381854014693735253866578540437209656704186353068779706796598803865106289972196782839620312388194686097465986338142310792650219167760367289083985172296222215829390909135424365476123296525784845951575646056798089273366233830054405380857132194063071577582919074417452550216179320944131460698342471897709800657064498124645307536323930965545959386174344470412251000789245816857440484196719727674166798462119069849919429393405712061171063719243382535577935258394812965552893349514238197496067183374336464628193845060451208877690299514842605248625579568896899868398978835942539133885757122718775643228782151985041440994221702829565129486997270425461194270213859927827405352976328194545316856862296247701323383661135908466980732153018800627618069450404061884881731994317362952470746486984254403883777543289293681583766114254344125807978192828943109636400519694210710229121163294148737835060635339145951312113859080163352051892461298083462281717975490098174680963838037200953147600650772538034130640834253245624848752329900302721047911074655802509721518750197673388153102964259669952893044796892197505802633424614677767417608434179363758599464553662)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769323144754439129211599254388624950321373526260723200,37193104124863022018050,76534544089014533186448514584782549412085209761008377706065425,3763492480381408793662777601555,14848516570172617543277176276921878,93911516584765433378854225036081909406834151927321,628656664166467805796717901976845740108389454964015636347439820314,93911516748123566944928692246215488985003218710043,152211778522794601653155834187643891236,132938216032259358608152706859912146473,165507466361258009233949879826811989549,2317695794469326124853992107566,257525994920628925035195951,2525699944805182400079638375986,233350282811779697685081651,2515783127043924585400241499703,310731423965091309408529977,232139881090491989483892282,288958509060575424232566331,736403550098517699391115895621224468506566339419450940,20203696699860567391509100359102013,169495961308245780162544843755862896190,169491823686779487982192268678192705087,164844069446611613178221938290722385472,308308849310788272138169921,2466197818395379167677514001989,2159214074619077254012575428166,51629064367368756336865910784902774600448756864498432814100186,769323143416285507663835242156558366482835516171759504,36750094003724708786065,10884048715314893733949463017086788677452181396,502905641984688963877002289896702949987432577534766999,2466248593722326672720104009624,18499786119015039226695445775527833,149555999908319190966443651832145522586,10526997206099185090432429297826153314536140701,304684285785520989963595678,218840368692951995351576480,10884010601031585976279825414739042883012407208,163511271291118902777154615176695394217,10036386242955966214781985984271140564464054189,3723869935610359491758892265390,3464772800613820607178325808799156959686854808234724964476688883003315,93912854803718532754397466858892255017153556918271]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 30388403587452900826062332605068683978450937478297298316702893223303763815971075238563177713814474760755192502851297408876931027372256374940514200149795291434788525618689795901183039621841388033782143076437476387294102338549887455306476209363891458049311179855986380798177754813232527351913676180934192978861437699417778482649328886047245918380848319112031645738058725635004484843507817116957012989335838375010646469951213609239639315751667438271634915268404855440355812032947171008647944176244975790182574162791379690164973190972963338985685816265015143317189649006254698671734908656219504355436505671849117182777012452609222677399299700519745013928965110794332969696687128872853214063881716999499706659210203284762669125478990174351421441165317853976075143588319011851318807719520874729207960806931249465497276000571719285857662344977477987033120058302470230431349605413552965616223112196815838481716073627447389942541042723246651274873270392626826760958820999251338624415566777176198261242372190633172591374521614181457039762847969973972445345487466046387472284742548527478814520555683044232675559268983447103664523240995082299255793825080471695686054551667643795817782119493426432427343987009598402717346309779363084982404577734447205580743137119486999686923620370782949881725353188171497763570404904682541394719048298918713834882836870088446789591410100902353111791251364711500260760662065512341868742580704000708499916464178053366520029976608000114963954086713618685442436414032683975514485263605730846825046140304915762440383743553083655134357186501260446809697081291936314814333038252303424387152662649988087794549822261743366169048698933127759906721587670422883140691024712139084434560409474400509653296056071817912293171995018270288011633683252410960676029965531689337763768621721913427655047205146288527211669711472000024927508616385006325052018207527473897827008400965592877582557267552131629622455301336043976931866137291541343812119535576485818961566866330971224097583680024429519909716425330551508670922735045569595849915729391636508420566558775308161560122061152834754081505823126146556320465573730268363903933386461825162580763542039763406582377694633762876022517158259057250941187259674887058873868514352997192397929589164849487257855085642554524521353295091824360612850441433936542193584931178528379608289911351518656105303583696640311203317718020775241763447567686839524102525114138232742475249803345455020787382161780984551054401683411964276325199026691649307475712771671817020955481146596105590936954332247960082555941690538633652299163409677277299949628658757569603671596700177260514117783625096415221288567880283033110776554154865724451606537815738179053198880602282815292917953523883660539972902833542216973854127836855641519762703365269479878361744130148519846317283116061454302554942876880195557862169275654405163296204775875021473428590579218791946358197683358651008519868532799909913924670826871567266190858940460258302866073878853067954995224)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10437973916995080622712688924292369066182848770,1399390646101479695668770413765702886633795,11463808170203648621780591187447251321018626374,5709682301696273456530777796160423772669620556,146230333572349974472567255756885471565,11463933422029680492186521417270452081264963995,11463971533654775637294429315226484439304647068,11463808170203648621793896455048785135710515614,769323143416285507666106792745975071690800524055294395,92816460966779966715573738451006712357288360030662,18553619822472311416547175723394608267955275089990287944237386699664601547,165508845634450211284591971273148740045,18553619825763923231035899544474761803788570364820746323878033626805973477,3464771154305377398113987551452151460562052641236057891655076992528887,126335038123611242063573872686872824932976045122268780532174404522210119827700015682564607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 625912327756318117607350903800291803870704172628499828317108839423353038293595366478739405222396363465894396783217920001428898180280141447841339693112305805143560105122295279511161598870694658282185146131655363073398620356948850006041223016041754776101783989955105666769722376375013836153894992276380678135858842424050313329493596792304811837733703185312786708177400856919830835894163599752703087802882293276052452745122593138174167803603105013441859455619348163500981180788591386716276200816633872103783103646767909695379100825949111982698328397223240505638167978969511366114249212555841978504869336811433720492720086975982569737025277359346825495904256638253572617055223160208296959664599503228137784916044105608275749553975255504462366502243786896275241787818549266059930566922311983472773852817565587322136195728645603167475970039602914851227957153298892807118735429989262667322320263194028271310052501288846936391987827313770866746269961814065359998093744781014771354874354177361129536089768427189404348542533437798045440829267522215486447403666455596361756496554174925967611934368374725783577287312807383499184972867056799294433105705378895351922709824004027286910548550705995909581507089503023770049277592409256819047040562167250526676939813441470688543726526093468595432752299496569977144799621856131034404922748693065202802280136798054285355273987549211674679946715070679012474729563844511377385430855921191040179371082979288005137205182009755942970541326414686900027769561117993177671457602059606265780684204522469409488987181687024347748177329965675093873511872606974498563797620314513367991211871949633094822693866636359565731846192020720289201284272274242409545097491919397470144066424557804626916477349805758992623391480622837092187811725688612898614860365857201359946558176868737195119101669693907520597860682741723666375721943783010607484713654703907125766482618413203423428191635089213046541656917105545354075875677623451562315446036527110416965428787153648980501571976159018773572522614769464117769830140972806250714758172465466036230852950827965815069743584795018499073542663158644750030253934314486793087696100107377117141709232444160376742848412504545627868323300224247214140206169493777610434725553200003717774567303093369826584021903347763015810267417917750403968187216861992901281440115196435650501728856749186849197033207477287892432426120204652709100943910574481158276246495271905941862860725987503235811058551959955110090183660114989938614893513738031021280270307229483385402938996992128537637918576235304505480177298738904665345424007566420666020407788285061331619016319369605711576138274489845213091666930417866125855419360594044974575063309998249177317261139382133397687630130378485963537092168934459335171998894371690370340823159338996385810324246634402644473114058205196677057398799621284700252301389940591756688846577973461474)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1399390645776812575900951072664441813480276,1399390645776931431449400603563215547544405,1812547340222764378915024941911,149552998042373208319221595647071499106,51628402314341383118224104635845491914222075806467643892052837,1225144805048306002971274129537517642593130,1399390645776872010327515445847528790307691,170824053439552316394159020304380146540,146230739418619707641702171640172131181,2268139501663296586564966298568,11463960644619034296022668432437347400593716169,18580569091898567515016465663407050,17850432033756836072482155514835915,1285058431949640880032500034388262533739468,310727143257440757153543117,310731128745005373267162062,19797543378680824523152105892230095,34092880057020468802512,11463933422029680492186521417270465275404497914,11463808170203648621780590892227295145771676667,11463808170203648621780595024297961058567304188,11463808170203648621797523233048144541402805245,11463808170203648621797523232471613420355204094,11463808170203648621780588530773822332895474687]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2529253749798721649020894490490320155918239572012433431431942885734489189655003180500614621623429161783776841453104943616589931894269087131906660049406851656114134076596515890452624558168686835729661878622875482477846378522354588509576296782240144553673528306724947834275626171417924176207967480727108338884072177110067020702888374859256817321119631585003905552607990925314946226040475117813668877964318368924496970646578647278928709059035892433062787765281855368876023545352945483423637154369764405066752122202456015927899248779276809083132902892224941467620198731787515500683576716934193114097275992538957636942823348236100138333416426649389943504514028559626411015280392968075569228665193765553132742864191114183920958902992592711996842012919441592718386870332113220020271406308698514820681566680332484987275442097363719339212342463062282900809512260804339382607753767338839228704470885961203621787755968511401423290257865061441183645838951775687148642598925402521433075284249932387418247221891358991429305677523790823486115345622328313948118039535899781262945443088666508528241249607297634471587428623262626261625285409100856071746437391824647255460408409547005328916474678225018396629183063872030840046617912450500338015179520900597289693722651539360526564361804398122060393203906197041940376366512874368344871135863417084458560032534790597861316042734639113583218021405327111643639413761891207042043317948776629515063486227851260275103751866099681294146571828726461858028673345430611427163642576468577965256469853375390356867168630600619703007961122384638984753244591218367141288382494194486866617641418777504028046234545486212768206201368036778448403428505634897890095730237239614060631815089571880080002837059131414868483785457385399200548892779578924320282836486183616144541876345011879284528207456709686588214602749450081328772866653166965485830271418386797586145867818601611235612618354916894977428583171340195473605131567475157869814544914137364632880891986459452834497607150637277682756480911838346315832565350224651802280348440096865566672078705772864730346550854200581328232966572728606097539894657143517026642198738244194798419490443659170357842630852410732893539885998791067579693353367392716563993213304129409122092481948392651780996126414839006956590019008570658593793761702384206918427127693769828973058747994121397536138565111836489649464085017599093790352622560812401762981190399226496871444824817371942593956244396808445045736522813849582822156873913141119133406438861045295158587301321846974501788167292021035554828615674028396753314707855412698102420722727458593971000283960313356976881689259234752983012277913430447251843890453316818895642628597228569143294702726295177177144162913125494645952337298047483612406231179487093424986221516431561043544064852234959256358088786322938932409871986509056637388299749215828088604910302131462558203910039782632959205283567731765415264)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20852545585882851122333864783263078]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 359 s18 13312 (Replay.Compact.unpack 359 13312 30110916517613976710909928939282349770384982118780572629452189282434508691293144422743596083167785341787966680428026702916499327472335430620187738943823480989410146913170066591436410990417463505728367607019691560755042621825883224311451932547657180335491685727823111905899532792956757415299111283600650911046795991822996198385479852131420100861872762583686172284282040197439832226356266558210113763780591828939528447266385422765133184011732556457305881032879953187895405145725337975780100302923315359740587241452440838295908012665898838204758362850835497931377020186639706825745017206624668140207879913168702938298254237112161420904480470819795760022657460398448204039918472833323534204086685214805738899348477415076540399238755264932252357333468628602574323440175335830904780723813675350627027429992527301187799194990844068226609946052340470707884733341787777686617663685514384655460172575403708278755530714081424571090155098852015830480363511763079139108758856897412464879929579626960173516456875363653204355298156293383884333997094210718154123833024487083662777127922514864550075133626076802843625093584583819072714826040153114214068442056439955338585008496289896237079241404844768582911758628661191633009619796954432111865939274879963042908112965876265457887840986042360014887132291253121560872178558303743581597865704001147706656403783135882389291929229713007671567687129649606780582845636189192445724986323409832398333424755032927502018081052924767810489572959316828142374193796069318662947963994469916770683360178604662560013313388339382969192734421558364090812779288272935424793577101477355026279556815006516561058775237306795559255116581161785929799972108182576017154321901733295449653698490609109478764127369650039425737189640760112476378262660453870058419973622940956774927112510171668583257132215035572599692447725611438473733043648700589403515125251557333444991355452354283031146613199252559933372750224745810389647786906950093320703293116081374509779182796593959338738546639393685523948201210908150973899743859990336687538)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284181455509945363879852823617764285114246578508380071027277824 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13670
  rw [show get s19 13670 = 231584178528552284181455509945363879852823617764285114246578508380071027277824 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284181455509945363879852823617764285114246578508380071027277824 : Nat).testBit i → i=40 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284181455509945363879852823617764285114246578508380071027277824 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284181455509945363879852823617764285114246578508380071027277824 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284181455509945363879852823617764285114246578508380071027277824 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
