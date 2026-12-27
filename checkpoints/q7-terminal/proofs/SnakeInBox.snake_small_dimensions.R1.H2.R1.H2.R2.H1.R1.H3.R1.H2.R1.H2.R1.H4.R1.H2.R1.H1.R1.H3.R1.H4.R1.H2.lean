import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341837570051))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 42333143965709) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 86321394720901) (leaf 6346382602072256233604)) (.fork (leaf 7527046286980775231620) (leaf 25840603766799))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 83023128322179))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547))) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 117108525703317)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (leaf 7822230220957683957892) (.fork (leaf 1237015) (leaf 100615582834835))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 31337759285257))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 50029859676187))) (.fork (leaf 87421711769747) (.fork (leaf 120409073885339) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877)))) (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736230924) (leaf 103914654638235))) (.fork (leaf 103914386186389) (.fork (leaf 121508719730843) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 122606352326807) (leaf 122606218076311))) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))))) (.fork (.fork (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (leaf 53328528777241) (.fork (leaf 53328528744465) (leaf 88521357631641)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938201) (leaf 123708011454621))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 91820295217283) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528894275619))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 125905424130211) (leaf 125906229436579))) (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (leaf 8412526040113757855906) (.fork (leaf 8412490009117514285188) (leaf 8412526040113556504708))) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 88859811120682653817520134))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005875314855))) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 26940786647049))) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))) (.fork (leaf 128104984289447) (.fork (leaf 128104447402121) (leaf 128104984289445)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 102816082665643)) (.fork (leaf 129205167055019) (leaf 129205167022243))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 103915728511147) (leaf 130304812884139))) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 97318524510375) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (leaf 26941189333009) (.fork (leaf 62125695688721) (leaf 91882494649641645491191824)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 106114751733905) (leaf 132504104607913))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133603213631667))) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))))) (.fork (.fork (.fork (leaf 31339638579221) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 9002839869819446395028) (leaf 1499191))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 66524279021593) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 136901614182553) (.fork (leaf 9224227823600260169882) (leaf 1548349))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810909) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 139101174472885)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 69823216607263))) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (leaf 140200551866551) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 1581121))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557171361) (.fork (leaf 106115557105825) (leaf 106115288670369))) (.fork (leaf 9445602264933327044768) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57729796874311))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921869) (leaf 59929625469003))) (.fork (.fork (leaf 130306155323595) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 130305886871693))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192721) (leaf 123709085556937))) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 63227757764691) (leaf 63227623530515))) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 65426915254343) (leaf 119311441748167))) (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 138003676356811) (leaf 122610245001371))) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725718605853))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057693))) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (leaf 123710025179345) (.fork (leaf 123710025179297) (leaf 123710025113761))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 57731139018789))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 108203214782563847118798886)))) (.fork (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 135805726941383))))) (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 1925227) (leaf 131407546245323))) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 9224444023324234498218))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (leaf 68727060930661) (.fork (leaf 68727060930637) (leaf 68726792429645)))) (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324327) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507057660081) (leaf 9445818464107210014928))) (.fork (leaf 9445818464107210014896) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))) (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896947))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (leaf 134706483601589) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 140204444672243))) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 69827377979507)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139104127525053) (.fork (leaf 9445872513900345131228) (leaf 2089087))) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 140204578824415))) (.fork (leaf 140204310388959) (.fork (leaf 140203773386943) (leaf 9445881521099734106302)))) (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3244301))) (.fork (leaf 3440913) (.fork (leaf 3457297) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3178789))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326247) (.fork (leaf 3424553) (leaf 3457321))) (.fork (leaf 3506473) (.fork (leaf 3457327) (leaf 3178801)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3162439) (leaf 3211591))) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3391829))) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178841) (.fork (leaf 3277145) (leaf 3408225))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3408231))) (.fork (leaf 3285391) (.fork (leaf 3408241) (leaf 3457393))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481))) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (leaf 3473791) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 17046757502))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 16912572540)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 98966247473176) (.fork (leaf 136349643374616) (leaf 94568469331996))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 94568603549726))) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543371820))) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 136351522422836)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 139652204838996) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 138553766936676) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨(m.upC 13 0 [9, 5, 29] (by decide)),⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 0 [9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)),⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩⟩,⟨(m.upC 62 1 [58, 54, 46] (by decide)),⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨(m.bitC 7 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 23 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374273,39464439811,43759407108,43759538182,43759800327,28589718409225,81367350284298,310099059052555,327691245096972,362875617185805,433244361363470,362878838411279,433247582588944,433251877556241,332092513292307,340888606314516,340889143185429,393666775060502,367281180872727,499222576205848,376077810765849,57720213531,62015180828,53959954461,62015639582,230919187501089,459649822396451,477242008440868,512426380529701,442056560644134,477244156055591,459649820430376,512430675628073,512426378563626,398961164933269543421546540,58794086445,63089053742,55033827375,63089512496,63086891057,178141553659956,239718501879861,521224621297718,521223547293751,521227842523192,521223545458745,208931102887994,261707661021243,477245766996028,490440443531325,477245765029950,490439906529343,543218612277312,490439904563265,490441517404226,552014705430595,490440978436164,525629111111749,543221297156166,512434432610375,508035312357449,525628572143691,525630184984652,521231599505485,525629646016590,31409672272,33021464658,31945494612,33020809301,33020285014,33019236439,26576785496,22281818201,66311589978,67385331803,65774129244,65773604957,65772556382,67385397343,66311000160,66310475873,66309427298,67383169123,60941766756,60940718181,56645750886,302267762492004626020765799,274910391472232,266113224183913,266113223659626,266113222611051,274909317206124,274909316681837,274909315633262,257312835670127,257312834621552,257308539654257,556419732115570,547622564827251,547622564302964,547622563254389,556418657849462,556418657325175,538822176313464,538817880297593,279308438048890,266113761120379,266113760596092,279307900653693,560817778692222,547623101763711,547623101239424,547623100190849,560817239724164,543220758712453,543216463745158,279309511921799,556420268658824,556420268134537,560818314645643,560818313597068,552017925607565,552013630640270,295012731564574974149791888,3367337155829698736959615799441,311907879299243541086212244,23909610725211147210901,10469216406,36780085400,38390698138,40538181788,44833149086,3490025632,37853958306,38390829220,41612054694,45907021992,116561923903657,116561923379370,402469848453291,411265941475500,398071264546989,411266478346414,402469311058095,402469310533808,33650536567599693697202,394124871286943072905269427,33945864629959086248116,191337842970805,186939257491638,472847183614135,481643276636344,468448598134969,508035851194554,516831944216763,503637265715388,37635807919851809476800,111947714755,110876397764,473913975381508598435877061,2476177510334555939557612818630,2535607095586705494856107430087,295012731600610359648587977,2476152119350389026210031046859,2139382855178826834701491671244,113021456589,116241895630,301056917940763964056211664,24989077512599129068293972283920593,291385511383846930658562261,36750364204313750999255,85080409585223917500413821525277937880,278084965896596592349352154,291386101679666085457367260,102823137502,2416750342639168027681126224096,102286266593,113023684834,297423793991242605182685412,28042366043830084112614,66464969889521584183671066191439466733,478750269027835068952154350,2535534551181992440463342178544,267197991683150166724317426,102285480180,3819501137640591606,233350577761484703129800951,309522350427382525748711672,3773396000105323967912179667193,2535602251470738818255721337082,308304126367774272855937276,2525627403204806843238224007421,113022505214,102285086975,2535609513438380717716632736000,37783417958417406103810,2535592580064073812629827588358,470287788290532664729211146,20771653705709708188292620749050127,67797605706495997883648211980384342291,20771653687573164220604610439745816,2535534551181848309879687385369,233350725533615477018628379,27009186215327559356700,2535602258555153365631918969117,170161387157184808187556202357419348261,309522645521242299274334503,461828407236833154376339754,309522645521242297663721778,10304702164991478401066422056653107,111948763444,309522645683343297752043832,2535602251470738833650763174201,10304702166201142054406405964435773,3773395998924588214412358717761,111950074178,4129922732009881355041239863619,102284038469,2535534550296548722723844034886,3525801946881099906468214346055,2535534548968130914852006564168,37634727005355653271882,114095001931,3723878399419406515654096589132,302259054529800367040696656,2535609513438380752900200042834,297430878405763610013012307,2535609513438380695726400180564,2535609513438380695724521132373,2436495720376259463441191571798,2466273982050450724810612576599,36749283289814641971546,308303240906033336071000411,114094805340,309522645683349892941975901,3763492480381408740881655828832,302266581756288516842918241,309522645611314291016175970,33650104160455031427428,70456386216624323759461067773664432489,309521760131547963826409834,372358007887384040822149484,2535602259293131199580342620525,115170382190,2436495720376259463445487063407,3050356800613450062417428124018,30992789678531565876414272769593715,30992789678531565930457468298039668,30830520495764186554687255288385910,1938453072505124126963317885601132298506616,30551285380640941674873,479948568225676996370370939,3050483746679072892039956402556,297423793991242607867564414,70457359891139638563532955323616924033,115168022914,116242682243,3773381483992360453135567294852,1938453072505124126963317885607733932200325,696982703574227489305465605738508566008198,22716853402797709424417319644860808,3783299521304960605267365433738,114097164683,115168153996,253228318989209752806616308309103350163,27585315141253940271372237661835669,101209379222,3723878398533908723922275439000,3723878398533908688737902825883,30586745259800272914017127693324703,459410555597551108461859235,3763492480676610742045980365220,2436495720376259463445486866853,115169989030,3773381488715303467134850044328,5709671416650001142840271284790201343992959403,30506011840789780536692826153062828,3763492480381408725488492253615,113021063601,3763492480381408776077034000818,36749337333016075899317,114094018998,309522350517430315079471543,113020539320,241814238730091270764695993,461828554846790343225610682,1822468994867658184605565194683,1328613907380509462449221802106374469063100,3723878399419406482655862362557,116241764798,36749283289818937463233,67797605706496000835523644320311873989,10973278924680788437394341763046194839048032712,34831632655246777520586,696981373615926283982748220930853237166540,111949287885,287123632921345234632269049637967237584,189424401348636873194902144500269453782,301057360662648111433388503,2436545287220325404174139560408,3723878399124258614864468775387,32470161148251430588893,2228553225847625515833628430815,454574999821002989960434145,304682956502802060767793635,696981374102783361978372380764608531010021,3763492480381354750475570647526,114096771559,302267467254038449236808169,288967363785980987213877739,4540129834176254445,32321614270791040504303,34240472037204135481842,470287197922664710911758836,10304702164986902995967419068748280,3773396000105323967916474634745,2416724952245188739340851319291,165507547441354644490765859588329050620,28558900523671824005096054224491005,18986494603095829599380783150535166,168830049533276940273080370056813482495]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 901381382667576122896203883833936202614738858540870544347880521802829162548611061257392362849254810931067354854805564054871348918838493593015594058958665354716907578320728000775914680914811607245935905612477337311106978165606389699155159585115442472361796108208575085223171828072178305009635212810849127063633605793348992726822583586091213682739912896610764370019564174621524918888471763206882541364889084110145794564447917466780867877917084323473067106698885105134309810407440764257014325121163174608387910047021898020674493259418414117057997504959357219387125301550961711640959412971608068535652416814562622005587423355181003564883309453952978083197233138346376090496320111646379286489980804877302950727991330099213618716639239281981111401476644671712034787627046502477719009486814487037935501785915009086153942520441916595560703224087074158124216411679839097675600665699027202094965892960549068149381645664027550830259810967832667236049303051706104371430831049646276861182712273724562600565772226576778362694610039006044652639395324738490286095199658598452314753620114719919933044106291035059359014071593834181919453165143021398378910378260852164617912580169241794265383339522483815411726012105002023244105938517934558927786794805074075370651431198452798466261744452104868176002012051718485454208512478183191873946932527677986376970778805316446074648305446590366636568392523292146616616213417738261589298813998609666195849508564381716541246425258349662752989812722941125951093550092230750555081103428692621673923844732541753055399270843163801700847479464947242505783695194287743656927889435959085172430953124335921914459681298034232222396537728351711866930171219709017638087033061951003541767398430264948835817514230769638043223805668411413723700904968151802090219805947285001635753605262769734171056902444168992124367108453680774978368822531178268143509488834840347367186445885753252507947448453519786941887545848720199180260458896664289255614613145614893542106399208339185543745391563275986745010180396349713361708956703715114923582730257141023266468414562658236605006664826434051841968043611908008385057278175588461993388904803554123390802210072082354754879721298702566532470844989182028082240480438446631601157553598001808980176144800277465476485762279196725178380555346711913258154879821265719000360602091287328976980212317785062231354004701052714428428018563185661464749131990660020232229900157343513698010116323508281123712056610228495625389950248968867192689265043831901526274211233187987905636843522695859573755665333639728592342228415560504825004662340627889935130550462647046348146510640234397996404745587053947190818884317985060381315390629171396914888350425014206278108834150440489739165462137412167211270413719410421055712728778355182567681071518865811124875711141279139432116201625055898524710229671120338894034344306062369415061803653245337518596190094116210393212062227702056642833944367881015888896180504528542025203657529039114566938425693795360612511595623385337110542870655708939612182764794629778556207444020818438988724293654796216751432219260180373960578058915642963870728917072117890641175638645003561011824458554137044275543328843359768126363107094595053056183700531130648913229616989322738230219945136542560798198309250247500536043741187434751678803505934764779551853172467698752334595786442746197295602515762948584414223175985567585281102895348126947690753552142542010206649710212715719219088147476567732080611432349134880618309625685776573013824710623023976856928348863716905116817188530567172368987704204306654926723765104308802087423512406725456758734479005845552302550983879865184243288159635627106741983059654679765575610282789837673829814067722686713483708480426416353396550444683460095751051465253512880693195482401801200975330675009117141533119279573337699649289712204349929361728896341333144709053354977554330003045381698881036922155218801393255390357167169583988844593622035254469353269665317379246539201111106600334964761298223515676023947317267060377624634745967976510103946015741209316216728803084955856189704627718855944022223074112504987027510944002269857121180879039054293666774115016176952248249482210890086035322901441380258812760824373401942180149619135377942136954740773811620115785940888209113915737001616630590694491138)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [168831347765967241821630011939073954305,159526751795472830711303362517111542274,20203726376568340754582877051949571,20690504207055980844757611082813956,18661936430520442461970312585417221,148891629596503202179523264152608313862,160190878965997856623136046239723164167,165507790949137520114751274480844542472,168830130712437795253580801741556158985,152878826756484472554185478461826929162,11419337378811461238906254353579205944847766027,11419337388782131857702072376166108534519763468,160190878817419663876346627301016211983,165507547441378823597490066094338478609,3763492480381408751883483222547,30108185147923100733972,32173968282603196322325,33945143970446965805590,34535439789602838221335,29517817271173190390296,31583672463447323906585,29517529023204852634138,25385530408289024741916,309522350535479910311268893,324003336069786156507730463,308303240906033340366492192,279289906697023172663087649,1257898213499540007081870234146,1257898213499503969488221245987,3763491271455481050856539722276,696981374102595161235098419262847787504168,454574852247050402700890666,4120007120223468589941995541035,475112864947218479671546414,484794307758040261008233010,18986494603095829599380787713937971,18986494603095829599380789861421620,18986494603095829599380784492712502,167501713963502495815479070374715855415,18986494603095829599380792277340728,30255578934535570723385,34682797512225863111226,1911607935235998296452468445757,1911607935235710035289991156288,1911607935235998265666142868035,32470161148247404024389,1361289658968427483038927966724900036940361,272040779628483008852365898,37192960029468036305490,2416739461273719753907621892693,15659892205453002968697656848028249,2436525944407211570107343934042,2436488466673677744489534296669,165507547520611821815032862204581253727,411048357058066173695496802,2535592580064181918812093321828,277153449070441320806481346283101098600,2069153403604909313644324564816465576989289,279811905220486822755186768686405522027,3763492480676610673863373525612,102285611629,13203092067130057774983161646336515643766772338,291384330143556117121471098,10304702164988673919436088834691715,2416730997464582686614689026692,1248192556024252897750059400435963356154521565572305548,460609592719251970575700621,307092543226093552830648975,4159633292952730481638818845329,2436545287220307378776486646419,279289906678997778231399061,163513705180270131314024230653755331222,32173968282603196486295,5174273840196140618334971227265175119138001560,61149356139072222536005628373580255899,24795162489736195117724,34535493832798366831261,275660472618516385813926561,2535573237251068082550569996962,3060328028448395935792596390564,37783526057994817868454,3050424501049698372588841570984,22717170333585195676965467746669225,154873642315726341958004615903874257584,2436553755900015493231129432753,1252388666025820576191161550526044882473651,295012731672674566862410421,11017853186503886705135004603262307445215990460,128285836947058910618815334846488253126,86238945400686714621380224777270949255283144528584,20041001625821285019057580930372299,2436495720228595419067758449356,277154422952952319775224271699652514510,297428959638095568348844753,309522645611320887280112338,29518339723916216668883,114321721037147482059984202967483028182,13955308070362652726132898336477911,86238945400686714621578300019555450860099740242648,2476152119645536931389383807705,37192905966481298559707,85080734133492979066594167933251490532,22067737067318784428360186361942762,93547434858238931523607815326805473341295971144429,736385646435851453441022134830014390995975022057886452,3060342538067312797528396534517,259947093583189105867264759,2476177510334664067738701992696,2535592586705766442870347633401,30992789678531565876414268742537978,304684728399169195787817728,2228552018249989541686609056514,9367738265731277411833979673708073549715410738048250155780,11419277465186750929219456708563799119718912773,694490240901569877057886616277269814963501963133981448,35421784130496021435146,229723062631075845329589003,3892234614885201898028365320978,11419337388782861707530317780763545200089240341,3050424501049698372587767829270,24989077562165678022353925388407575,309521760167550372834743065,3423140386208715547,2069153403604909319688953662889611450520348,1238086335987229873867779773214,304682366206947704148235040,309521759915285021760066338,23041728536384761700718761183351587,3763488853161210035830299431717,152879475833205870664771213570640057126,165508440025858918225337009589657670440,309521759573011450078991145,309521759789204022328333099,261155133526676654541411117,222466703393909317098967855,1393962083753798357867951461539125321405236,1393962083753639901542922932899122605593401,309521760167585557207356218,11419337390775405626993057883212158350799541053,309513494747086293048267582,24989127097901136677734560738087743,89162350121429202207177877943363141008656499610432,10750244244123791095025688209479507938016367428,295010812923025336249750341,309522645683402684265075527,37634781048553328579400,170161873994446090742926733858180764492,36749337333015270101837,309522350427382521722147662,128285836947058910028357394901197263696,44214974365898902536844484252674918008472383722322,2387032521352242679496432882516,2416735833167915194939288621913,2535609513438380717724418380634,6253282286939526779176036806905077173701830563566022169443,2535609513438380717715827430244,20771713134087214659384079620969320,297423794045288006176936814,2476149696628070683185024570224,302264220284781517201019762,238184952586128548187149171,2228552017806835285576793920373,2099763938661282206735015777143,93547211899800235287740117231618171471954103899002,11419337388781563633315684073838433361869542268,2228552017807249618943145874301,165507790800559327367961855542137590655,165508926803664017832883398372876489600,301057360662648111432373121,35049241881443712377145271124759426,168831347765970868599088855826598073219,2228552016921805903403476587397,18093820976810673037814203313165190,296215310875440560202355593,11419337388782131738859828604769602144203838348,309521760131528181208060813,24014927624686742370886763183379343,85080896432399606901774991719746802579,3723878398533872664338930373525,37783490022612004639640,67797524626382444011397843746247807898,2436545286334863663240038781851,34978125583382422360988,1312287666956358570700849014279553299125149,6277823172065448006045042508194661138053703009220020278178,3723878398533602450560311923619,2525695103493445145635467236260,33059375901157869917094,90989360972564022038671329571200339939774667559847,2436499348039234091454317663144,19797899940475415060339222150615981,159526751795428099865645746895671661487,1268657744615401997963577037040381385511858,2535573237250959996159244407731,3723878398533872664346716017597,2535534551182010439466004026303,10142403258360396845410267945538510,85080734133465167279417053318921098197,11240925980015937236298761280795681217827967968,3050424500459348492647939052514,1372183347169914213415376132909627977634787,168831428945123257999726918723238761444,22717170333583424771511195684869094,3882326258719940343936451810280,37192960029470452225002,766340221161689957232165057875706832325198534910809076,28272990808164455305923286937687380316934762954994526954734118457438508031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 19622471733893442846542276646946495508307509112893173988603356335052328518695949299810708868133980507754522867936428811829860283837860390299391667186916380057540352794445563927394127830923512193368941428926832739895921224224493502955355737322709236275585264168805446978263973759809110416141270090944865945003464343079120953023692288323623233694956673242330903087039248306214694989389227445123007862928497051517810780771642627606878833952737147554827423747917282714470257419721661225765844152910192567957364715546032128978812530140758883484484523337058432724141907491014764961884049799235955021600412581888788357360411418459494760799146415894498695009642345828075902832938430086707958735850771309041444388964824152986376614953038482343782308764582516903782387827758093770229879284463389729456115156055324136010902881137765620709466505901248986939167178600163220193283004637915893085073163497725047159943582336127225776621101234443068333452456955008481858427647016277768307971102244055006360508447471117962691184824605251454067800498848218160838821494187737069234789574552969726276819587361777130725979939071471313905153422460329873422669680338675552556435233167690937809020333582864005523620652923436815573423393192220134410246599522443645834600102095692315321089775396168123631185157874341267980802793305341780338254318611998886768085361313185409487366499288484413393855260153942315066441426403704655480946561429382678392516716169163013022639032810841477849907824808249198567361777380101847327412329834353206115714541520147494863420924188580208283147162002992828445879114114283930049408612562975318243451627104521711391607786732571162476569604408297173395462913429876870516597693765320431353228156630861390107586607886217433651796310706949720003111990383382514792112680676587465979083620368776824048743079221162258655018360032833502493647236002380841586505932424461442125125395817323782430999804819459001882763033670026380796883505866502943948998763021193900607186745686085085625212720505168921737403418919715844292786499770557055445882489452510055252699091862288777876604538332892221964347105234659705504479895632199701605697538152588102042596313551260018863402285496280796375814816527656870105795233802226458589166054631133595484332246848013630733924146305124119291902465433421594627269170064388353723478863988999864939391787256798554229512416327099345974778474005396114592614972690775932852374971163465111728650777248864151855825334486038839384306755826560237294744489503034939491585104284034899884986042492773457307254665449323449393451168173436568444039478979435855465110155144120985051151775526123649970737691054778428595677989195455095255974243462506832955318709761455901259351939000029543968985732442260352037019010900579191000397420710209575051289752361405920049456926912623217942423732197953297528098358481034540176333552771013384947632106779787518383212729418136577170540813486182471695567731555906636793575502930919002155632289870552399170456027396371096456433469466759011163105737882449618634675986982579550771945573714852692587387374730469616921184500957941698651451725418398265207808327748035950953162979625648436615422412545071234078284694211218746450256011722096451720541106087057961528519429891371472694563714183838272108927947989322824466721362797920090532994736823650592189376369764758607301418537797210575887968589380625755575520932906003242811388418044113743899778413400011346773358692692873711633229420898278216115648129854690359822448904919925003049560039300683826290100049200930943654115864186213392408857955851478930108537864672466605732439645434561043517359780171416964302789398190321060068941339250052960562554472340374591404309159762384442613161249438749872889047467029440298120328373439496304701979574222595309146473185563161930959662724559183284809079462890176822)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33945143977044304172266,11419370059213156107085099946985442276604777766,170161873895343182441481617788751975751,20771713065170030721640636249150886,154873723475100705540079224241270429095,307104349916928658944431528,3549205980934084009,18905483822641029969181567222158763,29518339688731844580780,290175846667452898950387117,37783417916627104863662,37783417958408547636655,19554570462066564673334431767205298,1339511587485447807296014859680469025691059,1344952781555650232560425366578374007723444,297430878387744801109087669,272041074776381591135360438,272040041290279719398938039,291385954105702490733385146,272040041236183747312162235,309522645611327484350404028,297424236767143568129856957,308312390563164690628416958,1393962082617824963738429389191061882410431,279289021235282238562309568,1393962083347991709469889524453162928707013,454574999820965605759784390,1393954768699554556789484461494603038987719,11419364606718619441992635358538611087983908296,3050430545678742395942117086665,8921348997653296067996389265675967936329029068,3783298311641415384663353431501,2268167311384726566704895464910,11107056167300686723364091794448449807926564303,1238086335249071865143640233424,11419293825992863719570299857767782223279691217,33831970449157917228006705197618642,33832327020622881016240913838642643,13955288212542417243650415401244116,84776640735054916633042799838533912959411857790421,10304702164991035931339861804750294,10385831803401509677656611004126679,19960169089388443691848181800867288,252582202588480234453816423091140695513,252582202588486279082914496237014226394,1611705574600837048521209724707844070872539,500954137036049498684588010755249750545884,680641838234351290371258127511000225191391,1393956763190456577578779753760967287248352,1017711189074136231503312633237279306549221937459172838,1339509593156676298223720826505895191123432,696982703573979861394791368157268372231663,152367255374054307590207914121640978149123480032752,3783433726238307566280238634482,90988022693711254035408451914064306717644333389299,152215024064888144069902791347669439988,10616205632076847060635420660265914162973382133,1350389322679107626046644106750268573062653,309521760131528175302448639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 57365769915303156049642831742284573882839772668682797191180320758087205078535176929197007934637594551007702918880878597481786694305629282870848264761944975259222480483149582646534910416148089571926500790428240175539929514658603919271420808351643226921783740517213031463951612843460835040219641941994850973386479140480475306143186403688806004331364271218722803177810480735857607688487199896113322928011454564639741255041357784761696342232880415579220679904837545141878283286942530554594160088070125479232122720131931463719658605040960877639356002344609608447378252623052943128696521771614781528420009575581727020319276997141230615500803738659687394751503134660320517853680435946066478994113835437743872944099190235982766770675423223166888416842305628026035672265202232946750596359109278006262155088490499521993493872420402235079307192333862008358046230756036180789613054418723367250409639984741243882490130610801477082239234767612425290666354154519628340476434542163455031363573488607161231081479782379308917285319642508416231664467465975668545836583207671587897803196187338531977138015060892328503007955092832205347492052415829288361885349282905900392780849051038042604178865394979999289211220765088931935881445993593970427750607894453822195537950378201802634728649605700035170499529854268596995173098235006968883586039919434061842884709599731854929680637054225709769487533637825566873970758056518368132859590223387158326108538159358087181921107307343705354391044682279462130752285561634082467643258420300049311520662560467681482163357285851152196326621755005286956834752115309937811339629883431105658779272881455109700282641982006818066217574608716968154470895702572027145929325143382930296207206101984474474610383814375789315749191931611743117616127730572018975857710033484184016802774934293641236460121925167533071053494852767957229762702036306518890516822611070165110733889433288027123778986375026869650627200727043949675301547387948299166712285377103656194884672416116710142346912990660529922916675729517788312074724292650722947822268867543876624763178151568433571265418543362897746947408429292205698067149048796791731129058506477197527566809281021387282236147652066658686638235178247825776308710020107303649350683824253623342890437462489830960869098953827708526201074629373361961936031170113504646452144592156244361980580907863729254427253508619369159582216610239352347961618237710864902464545373464247989832163748565229760302609958472794975988412249695110840993943195750016557720870820390619807905381675834272549961985475895363135202064126573146491739873721235506092493608439965093900027807310969473374449942512628858093354647271743697593563165266356112043576501846119530535157791409175976331284286473704597336859915180108572777048357954050026544641682890428726089566227932761855590168878646151157406930854459429303921231280147441855828204019787588431995160050648325770919214473132062076273640790693027783506752645121350008884218595787716796900698131454106722917430647778219787515067286358536633300880875163073503778906520254800401389645164727584)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20609295332015788829547493072442885,141578441443298994795569902057822754312,308304569071606643158717961,170161386850117646315749270678008108571,34831632655246773360156,61151628056158386069895997406646703645,309522645611292308568741406,3367308141019678070733075486242,37634727007558166058535,163512407106055497606972960848680130088,1822452069906255648387078723122,3050424501049698372592063321668,309518216843190438537500238,151133585647605209121986127,309521760077504764539868753,309521760167611957567559251,3763488853161210035821708482132,170161873895343182441481615585970624085,2535573237251068067155528160855,22067737067318341706502417332704860,168166896057047666931555251033889707618,309521759915375181712627304,3723878398533872686337485444716,3050387024349236269293706843758,2931723701008756825879321253487,3050356800613450073412544403056,295010370147117773816501874,4152149407089258390665065336929096192740667190344760196098543900104311,297424236767143569740568184,233349692191672781339006587,2436499347153718307328715691644,93547434880024315058628619220412175450171006916221,70525884701093749812029672361844218200743980701313,263202803057618786096744438432416536195,258550505072371580541581113721435330180,263867417055511234882602343125900990085,559510321504354076471561201368120009557465642045873560485250668171,28558900526089675608294316799989391,577748047471496128023239093036430953729769755962971793,32911838045551578388114,577748047471463454934407562369878726030245232455653020,2292226439374860453044721189430931254843046,297423351251339651318584999,23041778053986333115929757148321454,162184315222353895374032518914072778415,88065019419049448198991178728317421644719651690161,3549170796561995442,302264663042668083249223350,152879475833230049771495420076649486010,78929697532653565719632302055686629350144055056060,10527198670543530514911233689068452789286737614,11419337380806601623715747925379874594827409107,36601583203448168158993,4732912004886407050564984366923523478104188529852060669729,10385831793732464303987615941826338,706468344373102989772701662842624586809980528650229540,10304702155319186526508251350570792,2535573237251068084749593450281,33751187470226217976700370389505837,10527215014066434016058005868921325108350818094,10304702135968403554446448228341553,2069085621009909281963020679366527894296376,766340952269407668779869856508670356300674975277651788,10750244244123223187535024707622684356576155469,297422760919513692418053977,2601945891306686163725332462914581165178070384428140283028821283903335,88066000847861432279861282146268455627743517087592,162183666145628870042725544627421124459,38772015144030543621261901601606336616394495271565693049575276,1393966071680818096292077530157796386281325,30830500685095894815801069962925937,11017880413748459270133955052251862563605059442,766335836433792293934360906953011344708516219683477366,2535592584787088897419703752567,2535573237251068084749593450360,5640221203002643348082990300229016552567945465461709608827,2387020434898185766802401925004,35126762546024131368847,309521760077484979773544336,28485069849815329576849,1393966071681293470103161614620043586705298,372358007833314454061356947,1165259762796773901879267915150118853416852,1355841817297328242153851796323663464503189,10348711027228383378055772443201389752254601110,1267801733813660833923711408023,88066000847861432279861271265936079096080944732057,8276074915343750101992632363325338,745366208889482134626480600247014124331961385399752603,4732912004886540958501292389388627807663241492327534106524,17039816640556232254009918674562183241630750621,83766378469004753493813836662085072256705508567730017928419230,1225150123988847057968001827669449530283936,11106930919460634979302863422183762550303627170,10142324030199653918879105344378788,10304702135972683325216325318252454,7552715773434571757446862155894509262723752919252466866088,11419337388782862024447803836301370635566061484,745385576194880503680457332647050259000276963175045041,2476177510334555939558418126770,301051014171944261736044468,696982703330828668123036808334367241246646,696978713942792017952130642326770531473335,2535602251470612717463739013048,170161386652042404031590031799048607673,170161387008573971344277910680723920828,93547479530511382513946423754837070624792073607101,2535592580064181916615486478270,766335836166161570157359370092216780232381248216373186,1285060426521840917223159052494453521684424,47410410663440937753481592338762964101416251497946047659251660,11062220536047459592783522047306869945058858957,207960036136065215682189263,11419337390111116464571744429024828227784677328,11419337386785125451592543299175179714001508307,13738522287426650065607944265915730605126227927,165508926803707539752721403761309128664,154206675261193696308501428277889603545,157530394208530304626563638535693735900,2367221859996695764190116354014,51025923141399394032307986313486695459880584322681981369718759,207957674394377424649623528,10884026937243897532080031589239174628882159595,259947093583189105867462636,222469359995307095705196525,2297839181240535336194228262894,3367348036162021218834153347056,70000501385798120684407051605052571117439946930009303310116748492502722875251895266911288884054071295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4744784326076344134539719695521683768559114608947751714229365892584432133326675134922431392335468098775376363880188034017512741034211574457886883783824172811518273919252255690895899726975026923231407440398497775001000637094519265028826347583740944896607214119100216748083963344786686643563578546970175086178785990308226326018732362032949324644375032706912346468937569655488869007134716631673967534243537510045659655609499806907226564766253816211452417105529926922186844914830508715863385883456993443524872907630969419506805273038124170811643934161602322662069105344586567954170257331982024727779819251036978075714151916449198381986957865956279902696251330043468987438021835085338108473805456351952547588536594056075264147358029320500296640068488077831334511098425926578970817765189931380563829155082758614629896896544726437226012672059605916846884287424993794923495478352009720953812317889298592806037978352639077895697723300355769750055068869899768446392337934835139362648601521372763817802165379725900147890924852822898703785591627616037573366403320980058938443867170454482755601276408282884497854978676126338554233607909468801965813395913323358969511213394240460435157277106564294741496675962902495383123086666563738533031969182758860110563816690216102522842070041053070738474139490148193799748105144409650938346392728996493562692974265640120496762494405399711596779276115271184780255433871311500098017211532714286698654277734566802412261315694655490975372210454250917271765590034282176033064780534517563633235166950964169248894803659801536202511980830512116037206594973941900529323260139125955433823623136501875323830606998197555559130245550838799618016570558249604701279732728654776788511931597590484072544311498254171234339185616559054994041415318773062887558481414808274722505357228985237155569265775064808059706197763674358092622271821730042314020985594846733777153110854933213985615785183598127527977861504206310039651672209124803060640044029624998459106625742952539349435202872766249196569810096077185240253733019596363016608526784306923678957908077460577455291158550639312078287421529718892033008163322042769525202541515928769507701461891986534143335711974602419306546247570755244987644466354438697626831892668972018847956391765094581864877488237478405444001716956494364897796460595991995398456403319192962186963037262563611594936767845602992383548979334867186091872425327515485046099172482783924801674127409274011696327396889570666078126209910022028960547350739882306709771705134099124031495408480147547167174723329172171162129369042445776505761051020280592841129227795290413211814593118321238433732311432548925225541928347703137908022604630984127469843341283635631365259068896139423976386133043598062088087009188419652281567969159046943473574307477634673206580347206896361090832268983930176393914974842085904322473487205161720820987215781248337959241431676674361289260629539723412052160769196924727544990526826022486189225125454661416337959140150725628099200291164722229119392937933300072727417358689219320887055723741718210210614175912784735736036579618501626233424391537197679948403000201251882472972034313909905673002766792464417882499379927119798204184921005940851939301400732658473051299071963773994635269621549865636584734023815235123037899400050170664239245214043591272499009193198033085353267970234868865349320446388392069767781198403794020607687826321183520131886755062766210577070803875564580556155703830169428044467785316727758918441869713037339324412904200833134698492711858311678184171607842098703692347223126432582394557850548324566987417641603496080397913606406950146)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [207958264762254175902242902,290167877674017455007471769,20771574454571847336573745136375962,2535592580064181918811824888049,93547211785431461767685868060219442965760529799419,11419337388781563633315684073856447760379025660,11419337381471134491969791255150082335962437885,152212265409578321778800365136329972014,1225144806752325553978677460729766478223708,20771099042074546674550200308472159,2069076316738061162920179743847679442426208,2139403409131531717223161469281,3724005336778148101696511547746,388386084154908162076521209896956677150035669130899666826943666531,11419370053892917808771646802442196908401629543,309522350373323932762282345,280497946928776286155479403,921962374686837406634664555878248871252834697742686576,61871847615976014111767829946269721253672612135796640588765567,155537931864413962774435203004182698368,297423793991242609478179201,696981374102832860234769138515367879940483,745385575525656674641347224636006935442950246739876232,396614008676025257034686529880867794749233956403909112401615001994,10973240797101630572086985925557503430237100433,11419370053894783790453973535099689837148903838,1393966071032078092166210362582073963583905,19797890041791246993900453969009058,10750206122527782061027200985185116915668228517,3723877190198438969443599292839,11718122546526874439580493810152475119020981761728911748323267108757580493279226632636,170161873429872891671698225332051384769,1393966067137528634513160524096808607422917,279289906697023172663286215,17363624512054903728274786174638538,2287946543324916370087401494990,11240817058419798593919717604547203984755399123,37783526022810445781461,93547211899800235287740117231618117428758575454678,10304702164989264791711600574503386,168166328030740147690845718008061893084,93547479481516705231711737454512224252975212009955,11419255708385593407770148964045456179048356329,93546542790319365528134845945595228613197987977708,309522645485116743621515757,3437804625620120052185601982715344673768066849767788199537599576807922,15543241082742380044667217007166845272733830040203015833118225022149322929873546156543]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 259135593992510312824361955405834090157945772081412983252909994723299211420069596919791164536840917977239906600174536135454596941848954404500137269402718941976908451341717848135879538978759046703729929868391103729693540744915186000012228431411494892280359710890870905229995335982997374732121318112129404797828489232576945410701215516568561972789674043784564218649414201210355630165812754205073347697064544033363869272482074012508672070764029122727817670896503571691433564749875493653960555117045158334870627468811763506190142936717013636119353636782557454154316846809937593639829938016121429215053040574211905883637237169138994842454252811163771913938107983668263444431626488247660517226007607040909653408022077191742598630801292013802593906877005665769033046320672838253592300442580169293347517178453556529479099684072398107978747939441045819244624151129673744158542568788064557058765755248089532395515304039872135175380709043178765320181556432329921479248970060113756108636284696461806072766526706526857344553282016406081587523104441282222072805421860430816064835623666797207750552411350634357998604296398035639101309210224708517053938788033941829579768274723900356894070842225037419811337839803322357358489530418554770659948501322228634787871581749010112937838557714610003254545820441078476173775697875915808737634775703748767163613275125962443935932243277191191511432987973575808062906529697825001226522773700784626040501832055942867361855514915387547931857899080442577300546035248775898489362926477562696675622696966304398543152948962290284416603531437259504303636634740574741997172255531100485607464213095622812839490407179470977601625928238795158851070893140338402340683834227253090699807998130290114150166192867675611607768474256244817271165136510626827778829037670185238507282916844382951026109085993591866085141918161440438015506315172647110019801816214277479415125578366842226767635973415640458754156511242394398397936082870572478238323366012445223342875680642587160465463934817335376181889088678483398847483070477852874784363961564997874353984284935750929429909009127299748370758820356398924540030218683966769425012229206947443048044169503278775027843298420118029149290225194692138398772022537977569445045794626919500152129138999527546265477795856732716702810278815929110413028786940882480617466923459951748367337302503696641978175905171765504245659679590653540475548805730128621846129181611244848632249931530468751484523646426280660393025207565306156721966681958336394088336197371903566035591905163773110497001589344559539064792783768482533937857372141570047070131552750575971733012586426033615191455626202304336096536443050308915885057745301398979922299151363836186853819997241671535635988851703874915883464625043424239544233928018072197994465380907835077949859748853411094365687182261397356964810381241651424889215543889587175955141832919618474286106167886393199669391173827890437008044552415033157873064685418314012064152758008524224154750477894659805428802646068409960202202043491358285752173800)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10214939238432493171575910780427902996482235060,754358462285410863608223731032501879248114205735656119,170161873746790377727235982598881024698,1393962082049719419593898458028885744688042,15659892205454626588478092554410924,1393962082049719419593898458035483888196525,3451269787403957924962550201151656843310796205324299462955982151621553,421299791328806577570481674912508253807455006053111505339402296259,421299188506312715269378351613822720572325804164745391886688459775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11843244238389026349871618290445511186069090453148490443021590272402300650786953851970893274705538586770278193150715439936532988647819006241433796914917911942901458043558847016264975231693847689586477748685423116431094041729432571525707086771574219046784050665426978842198320116392815351378243203266798280581239321304342882107115722752192441366765077224965147015854388078607483805524084360987472825043170584071621912868979904845175325800772395710225977701056616669418232677348204278803786605823168256663379512575040395446403065167738540723627815096320424595128576325890154825443506902450452152647972065174470527547842981697357251383791263387862773914734704416010248828562047180867215978459708848758325466746401598592909534110279515565834610285649170037749010505006628456517154102483898576491086880445999271985921124637952784687714394581852828544964462138296339386243223486085504728065185644532211204648995100366382088465193192332194017125450027993991190183883046585976472602834398837285908626748969249352486133193302273223963332430857032246855845118411944962343933299752512588206129877977269922920699790298290958227026379936684434453457095138787464005312762019151562611808613470848039808795907162035892097315853361238564742610099655126254674131234770419854163238324197459704041963689093424151798822124193949093801011666064861470871446782602292823396751995632333905903707392072415278559886958808686405161779595224781769097251205340113901855416110916200793337857657059555007321668295291901726840466723683948197092464721940694900111730623938237281314991725543733617384398071646618462684410740680701061777895976367480702484494973358708423199559952700438366776749258533908505536736534733151292800619448769225937208452574349777788339130830619487139596351165474672586598015018764626649162006598310833044091682468972746540123107019976614546750891260063343653526330249275058020137331410787964155260972799631298552723164259350267146341488376412925554519294110286318624113601277853205309152749178535405637886348641293031904650500712076354885075353462938641031472517406324545644940648825443419760598357817708191841671756159335457884873441189683532855371248412782076539587384255311648465488883397123575032162160665877439945201352397746827832580665067184930370242299103428977813981164756495449952980938644350723227582330188517698922663025046636343776706754455524496606698144990825356807178789524840572104913703421360876724001927621123878193232585610774946869802482412546478700065529720473195722457501717008347109921006119608411651139153499597468528791460258963494832168773687742739731715679056225700739438117889111109090057805389137469889421141084726813422508257324112874749807094866396911278562905912666454918779827536181084547633181750646245405284182778063176911625316058790395622808571568380126073688292148537290)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170161386968959890087145807864850160675,4169663750920885000660196269424,170159439540720453471229313074400206193,51428221679671234851810863023959503076678451722518680707669365,748376904314270159540007064347318330169448930053856633,1897367392822359159259340365699672299302741458008265192456316351337575978722696703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11608527677416709626476382971022493330702049503173202375187428547004548808674835954644590498351981751811877221506343574720375437163590727353944021226266934163397774979816987788454681697009091510163324655379069535123713085300230980411643722700597966853185943205676111265524270552007986178825422345513700158498053780777479263949470849890215291938378294699759371045185796132189618643371676423778893492413389511229495706832536123481516090176283611054935767267656504122879841421755960187868316740624084179485342567776791978195872868425327531344217756035535571346316449114944819216955515177785648109613440453593204157136951847821522109097774472716542418752975588547834474856526776409471303014437556971928905321786141518626005986496837027715237594187222100530257545884672745830162947092226343642898939610786944720894339111933566041036213261971271835349985251578489689959941733891985224268895685642182473700989803721801536896096840962606321340108357101457741396698857447733342369564966698135536900803737473228681556574949061657738421577912932227801113464592708388072787222207350059001655896624532478028123917981397191816130181175625722883793580573606284089610202729052751318493841395552258809455399792208197421987805317344241224095149234215638286490258618624182496336473639907886792198477877461279621467638513582496933495500850359905190686560934680300521197499622662438701478041925572144602601705064657055467861192908281986574736778599303333578667447202352814778043816296404742956488724504579047510367422969128467885547748281983042662227617205346381630410012944299727873978515155390557192967123834308268930135652698866468951383662323956958420509880190972707589132945536058714355995898474636829536910978964461435217121776293469877187990132130858582926553446566239169430724198359054921347798646586705593647139493058356391433034581394343819906776785115490776903273576266528931846109073490770500508965922985377519961516349153559253890575367446344978754106390368811741874896784075894056457919059996489333279479470863619363102539275940721887775744576433584189361561746831541631436660484183500257051490296608407125130652002048488556021372354818941628452645596395243032759780605807565670651536596013245189001805846728197443689547493395883296552005998533057242547650694298564062828202201596044242571442172255838416338627369984207351824556160516690975411635060580374173307452912557245673385934746810536874186142477727066760395504420691431743762698620913873143951909485973029975323763254528270864287950516864648983430074696731980979491764982969087460068281138646305869695148771967434660269644643060272903855138327871822138242381598919712057133823349248352978182169752070790798599365736387011954771001680362858732464661472662823221973320795883915752519473723192939754386810604443078381199585472494779831737802059792323315112)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11419293820008335605189892856222860973624925706,696978715322273208254870365990496103865992,2535573241531253205581731503952,1125519958964693249438847489228015298879767760984219552,93546855022530214086801665207252200633551065325567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 621940531892259249451089765823666249468874375950966889469891100531093495365438286860979727242599641364584487315754741358809271435500638379646452370050744148686198975813834855897953511263373760657746127715877744635494027580987141862705590375963266943399422979308866196488189487778892051865003363441372711923988052253258763378666675442408235613144088874598580460220958092688036511073525433814776964814788165991380286978442395991667607311702844944701184726064520204322936426731680848846665388397892823302219035814585834455277959511224742549162102614261157919659734629630902863149682956286242538242848603867928835009147994094937654919088865789618664204313387872493273875057216019846566703557994093935997379123435927261541799348163947591893468562062235312551939490987956916502380895720726879324083074729439748659798403409844784700147120693631945736234996317376734538532504785068877350715248062352899100114070019903396411360095602384560165303030274721977231159114405192177201159239445608325177483772900918142919979736137440910809971740634638377370169009661263602687916458122109448705985742896423400175032135809410117214348342338793145959952248553973297565070695349646499078291077609895842483375297003220760641605061957147051928999700696407817083169513608290687042883099129083399330314173897211465886991133651086333045679407173839107174268686101298557290053545740689327091279033421408453791649705546331620912039824365146852973967922067844742814088405830117538853610092930993119854954321200688371182881214203603753935118129098541874350826290318067972702746848087902005961184053557984199784617024864031961100064146548579953082649894097131226416763011940649703459896371720947778634823428006039614184229504002992693531683098334880507249043683854634780457080239235263676868726903293992748781590991671568420036582305806707273486065406325545995124077866244323983166454078707286288082160228525588865745261478218780110404912050759667835026460043611654903827430859386530827694528452413742887433846456718178056670167619748375155279731687868163571170379397819333908064984470004102581129175424615280924734892050896300881285551146688806222280630101783377213455222610085155898123079910598048920688469183595539272151526599586857961464345505120017467041127153346058727111950626397451864767853951114319762141298063455029022280776725201123842376370548406834398400775587719246562139087614411893596563196884353017239680913521517970584826161530871879517482596268110018807665163487530799977983416114114403763034001457659495251961995035852451606825676807963036431427629320430377323227148099444646729370265157976849870699039709186820188347269832996793092712313369436202492782967978494211519400225905597349016326745219256852920447536560491081869362232098405520335525249674293993592063592)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11419206686454431374019057064569248435760669169,11419206686454431374019057064569246236737413631]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1225098538783845929068163186966543603197852348876364828289326886078543823907048555495613441977996573120852905423041317760420403001415021978270248410931603921834837506203567181991313196118241479988322841782041856718747170692448481670511678024157664065635574213008073246828824068349575924359914587113946614208668689572709389100814662119943876559827180213930077493489699139689674600887327321306621054368586278691143020725399673541342295590210310051940646723935289129851594407478011225096706522644635722824099586578494735210241627499924498270502789603455996103594987924300563031008389467025510844364816624509499529460354184776107522716265239702795849512711427470330085894523282426018573092468246448306104835499729317729731675164325998647162931517622675891561060523797713969190576526602837317087753851319549081732031605262144320953862701417685964024833117866550144354765884853438423906874850677261064494731944626638725127455306007235739011399915299470536826093484131628626155736354241647349326716400838419287684730466828929004163858231949693848298002361975008489408068399846398537699157748249562987556753555345071704964536882920206117057605902693692123665845977644458176904683550088969123280844021723475499588174000826549645769573670425340063000836979690976305052357326644752033546892492692391321353854153440865477420262440227524209598622821505185269069480474686561469675012548571371404922324908433296469935520193220202384114712922860084088252677359785227509976804816685042343368487825115909214760953657552126960853572563446017579515262885105814397402763975274592009999019724190979684682236961297911229907191567379890423174568784362568641659088441780816206444040696123596145905349909244680645171609966405213999899984337000120779204473065683193962288102448734121383625673016920167237052807036343396147474075144723116537462879055010394686504620796730968768675604921380747397150973153599342233220470135512038359153625773063249726084660959284720707886782446937815995024308306062913208326252527152491964252133383107714471289276898656041442428196193100243936778813214111455862191002192827230926822967623650778786310470441766394135697976052750737893066241591811285647703937846236059442382189906598703525792729216765985542863468221306452798743973743690224473569210803112984921134713601418955497603233310080672613761992903396363697650065713889182891575064558153886638459385465561703346807276361859544233980704142077027749453976139133547393896558995264880326315198263740845198038911119801658971462913236585383210218896204425567566660319013976223005350604695837588387914865761656533464876019219072887683282860111148785001020985448604546519253187516864523237244310001863781133106269676793147690809585351634924735013439292072163386726059497949889958724056241579572506014990586378280)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309513494999327461038498618]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 315 s9 8704 (Replay.Compact.unpack 315 8704 443809863598376885419361179933569965665924270754681836060549124590265989844144676059877390088466711719890680311809987427944348589174707749223899898869181776333544967052294053685596837041315585071211702402036025195950114491968391693960090055697969337125056281067555776227907311966846765052216975975825090575143440860644898883728837779712717954150271483586113463273489485183931831110855631950073628189531481421540941236796313331616396182896027046015806031771368090820021256319677209210644441557351752543443130485643915871220309673325355226035488071733072510594072463148189941417625347646036089186511558879406678020947548450883087586325850759895874268031365180558071519647909318519493601578197994775122912374554908520648380109160231387261761132260974351588702854324957237158589891602245376808591784199925698097139308939713680334357141927425367113974512583590741667119228715835200227348621659839244198736535419488346458344534767926499155525945576982017400950429068848071817613521359496011855744134709338473069180317042381823870734799257317716712361876232094838781907427830816224467179716128173396828847518410533249022396222038230014129122700200813729679235843935475621377919944266091815509140597722679441741918866008259631954383293250249148480472747303646611274109381938421117526573857354146904427685386516152408657927752529179886080757042408738812603898707780408345618338047236682932864819349270725011777320402362441645229220678735309919992339680075618094998063483921683008669452503009349774059361690774916787954281788847356129075971869815839308382633488976203348818622017155710119005603182166326936717385419046120326981206646162219529776459306375454286899690188896554262369821032220612)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437118245589942365361157772385649297222647237865608358920192 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 9018
  rw [show get s10 9018 = 115792089237316195437118245589942365361157772385649297222647237865608358920192 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437118245589942365361157772385649297222647237865608358920192 : Nat).testBit i → i=44 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437118245589942365361157772385649297222647237865608358920192 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437118245589942365361157772385649297222647237865608358920192 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437118245589942365361157772385649297222647237865608358920192 : Nat).testBit i.val → i.val=44 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
