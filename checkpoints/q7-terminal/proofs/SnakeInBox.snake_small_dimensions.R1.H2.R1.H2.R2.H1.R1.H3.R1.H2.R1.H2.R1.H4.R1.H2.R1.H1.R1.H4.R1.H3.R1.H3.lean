import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39034206347267) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666230281))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 95117487743109))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 114908697043081) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957683957892) (leaf 1237015)))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 102815008776339) (leaf 120407194820755)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 51129237069845))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (.fork (leaf 52231030431771) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798350) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357582479) (.fork (leaf 122606218076311) (leaf 122606218043535))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 88521357598865) (leaf 106113677910169)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 23641983311875) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)))) (.fork (.fork (leaf 1368103) (.fork (leaf 56628003266595) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 97318121824393) (leaf 97318121808009))) (.fork (.fork (leaf 101716168319113) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 130304007577771) (leaf 103915460059301))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884139) (.fork (leaf 130304007577765) (leaf 130304812884133))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 61026184060971)))) (.fork (.fork (leaf 61026184060967) (.fork (leaf 91276186993368266130636814) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221931) (leaf 97318524477583)) (.fork (leaf 96218744414351) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131404458746023) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 26941055115281) (leaf 91882494649641645491159056))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783081) (leaf 106114751783057))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849681) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 31339638464533))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 1499191) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 101717107875993) (leaf 136901614297257))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 106115288604825)))) (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))) (.fork (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064504365) (leaf 33539064504349)))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 106115557138605)) (.fork (leaf 139101174472885) (leaf 139100905971885)))) (.fork (.fork (leaf 9298010295745849426076) (.fork (leaf 1564735) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 105015911243935)) (.fork (leaf 105015642808479) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 106115691421873)) (.fork (leaf 141300197744829) (leaf 141300197744825))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 106115557105825))) (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 7121298999747529801888) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 117111747322053))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 114912455614661))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855378520966094717072)))) (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 52232641372183))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 141302345490653) (leaf 141302345490649))) (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 63228831637603) (leaf 63229100073059))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132901) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 128108608659625)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))) (.fork (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 141303419363565))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260759)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 70926621024313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358953199) (.fork (leaf 141304358887615) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023808609) (leaf 70926889590881)))) (.fork (.fork (leaf 141304359002305) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457297) (.fork (leaf 3277079) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3457315) (leaf 3408169)) (.fork (leaf 3457321) (leaf 3326251))))) (.fork (.fork (.fork (leaf 3375405) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3326257) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3178841) (leaf 3178845)))) (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3514795))) (.fork (.fork (leaf 3424613) (leaf 3408231)) (.fork (leaf 3309929) (leaf 3359083))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3178861) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 10201653272))) (.fork (.fork (leaf 10604306462) (leaf 11275395112)) (.fork (leaf 11543830572) (leaf 12483354682)))) (.fork (.fork (leaf 14228185172) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 10201686040) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 12483387450) (leaf 14228217940))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 98965710602256))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 85772107743256) (leaf 86871619387416))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568469331996))) (.fork (.fork (leaf 98966515908636) (leaf 102265050841116)) (.fork (leaf 131951865233436) (leaf 136349911810076))))) (.fork (.fork (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 92369580261406))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 102265856147496)) (.fork (leaf 13892911144) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 102266124582956) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (.fork (leaf 102266661453876) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 131953878499386) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 139652204838996)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 3 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 23 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46182978195466,151736094461963,81369497767948,310099059052557,327691245096974,362875617185807,433244361363472,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,59379265671191,332092513292312,340888606314521,340889143185434,94567933251611,367281180872732,376077273894941,376077810765854,393669996810271,57720213537,62015180834,53959954467,62015639588,62013018149,230917039886375,230921334984744,459649822396457,477242008440874,512426380529707,442056560644140,512428528144429,512430675628078,477242006474799,512426378563632,398961164933269543421546546,58794086451,63089053748,55033827381,63089512502,63086891063,34536232497912903700537,169343313154106,239718501879867,459650896138300,521224621297725,459650894303294,486039175204927,521223547293760,450852653797441,521227842523202,486039173369923,521223545458756,25503961158,29798928456,208931102888009,208930563919946,543217001664587,477245765029964,472846644777037,543216462696526,208932176760911,204533591281744,486042931925073,490440978436178,481642737930323,552013629591636,244119770468437,525629111111766,543221297156183,512434432610392,525628574109785,508035312357466,543222907768923,525628572143708,244120844341341,239722258862174,244120305373279,521231601340512,552018464051297,521231599505506,552019000922211,525629646016612,552017925083237,31947657318,33021399143,31409672296,33021464682,31946543212,31945494637,33020285038,33019236463,26577834096,26576785521,22281818226,66311590003,67385331828,65774129269,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113223659652,266113222611077,274909317206150,274909316681863,274909315633288,257312835670153,257312834621578,257308539654283,547622564827276,547622563254413,556418657849486,556418656276623,538822176313488,538822175264913,538817880297618,279308438048915,266113761120404,266113760596117,279307900129430,547623100190873,560817239724186,543220758712475,543216463745180,279309511921821,274910928015518,274910927491231,274910926442656,279308974526625,279308972953762,556420267085987,560818313597092,552017925607589,552013630640294,379611858025047785011482792,290175846595386509626740906,35421892403824187412653,2416744296976998188237481873583,295012731564574974149791921,27451673835331179581620,394127675786517427570020535,295005647204103767823323322,311907879299243541086212284,23909610725211147210941,6174249150,36780085440,38390698178,40538181828,44833149126,3490025672,11543089354,37853958348,38390829262,41612054736,45907022034,129756600832211,116561923903700,116561923379413,129756063437014,129756062912727,402469848453336,411265941475545,398071264547034,398071264022747,411266478346460,402469311058141,402469310533854,411265404080351,411265403556064,31289353326164871090401,33650536567599693697250,394124871286943072905269475,33945864629959086248164,191337842970853,200133935993062,186939257491687,472847183614184,481643276636393,468448598135018,472846644646123,226526510551276,235322603573485,222127925072110,508035851194607,516831944216816,503637265715441,2357267556681259372349974155506,101210296564,110874169589,257527913381994995692802295,2079965361398734984301899256057,2416740668871139603660973150458,111947714811,111947911421,110876397822,3733767402735228284338795843839,20203726429766389912307142815322373,295012141304800008190693638,114094936327,4209126706414113260082641113352,3783414369405650210799482769673,473913975381508598435877133,2476177510334555939557612818702,494455678061052546466844944,2297839181240535331792960917777,295012731600610359648588051,2060145022143449308805405741332,2476152119350389026210031046934,2139382855178826834701491671319,113021456664,116241895705,1911609144309409902263651832091,1911606725867492890238977347869,2337464144601039569515252420894,24989077512599129068293972283920671,291385511383846930658562339,295010370147117758516138277,85080409585223917500413821525277937958,278084965896596592349352232,3268312835528038054057002471722,102286266668,113023684909,2436495720376259463441191375151,297423793991242605182685488,28042366043830084112690,229723062631056051436032307,478750269027835068952154422,484784271504135513069195576,3819501137640591674,3773396000105323967912179667259,308304126367774272855937344,2198811231504886504404969623873,113022505282,27747218134252147839300,3783299521305122794240196153669,470287788290532664729211209,470277161668759962972721483,67797605706495997883648211980384342351,84567036241,233348806621753069284561235,28484961770008722477397,2416744297419774144189433155926,233350725533615477018628440,27009186215327559356761,461828407236833154376339806,3763492480381354750471275680097,10304702164991478401066422056653154,10304702166201142054406405964435816,3050424501049752422387882791273,111950074218,4129922732009881355041239863659,3793203041324257920268678074732,3773381483992414502928971338094,4119932157671932372313973199216,3525797111177821447951515521395,1911609144309572040648746340724,114095001973,284125610047548079492993399,295012731672674566863458680,3723878399419406515654096589177,10385831768338971542009828030419323,1881880445346907620353327534460,101211345277,308304126367774272855413118,302259054529800367040696705,34536232493505190302083,297430878405763610013012356,3050428136091370625695795515781,3773381483992360453135567819142,2436495720376259463441191571847,36749283289814641971595,302259202175839138057359757,308303240906033336071000462,37634654943360616010128,114094805393,295011697718145550341771666,3763492480381408740881655828883,23204007592449161808782309384982935,3109780340941191454815375233432,70456386216624323759461067773664432541,23041728506159402222755218484400542,111946928543,372358007887384040822149537,2436495720376259463445487063458,297423351269384840449135012,3050356800613450062417428124069,30992789678531565930422283925426598,479948568225676996370370984,301058541254246842370396587,297423793991242607867564461,24989077512599129068293976579412398,479958604479581744309408176,400169500385016218778800561,70457359891139638563532955323616924084,24339961175909507221069350174233014,116242682295,3773381483992360453135567294904,25475914766627096899847914417197497,696982703574227489305465605738508566008251,302259497341767518455140796,19797899912666431536179420566294974,115168154048,3119720129029576518541408604610,253228318989209752806616308309103350217,2416716485631858346873209000394,195868859424670205243167179,227305210955793596409876940,3723877189608053071699988222413,27585315141253940271372237661835727,101209379280,276871759909884336914338258,3723878398533908723922275439060,3723878398533908688737902825943,116242878936,25475914766626949163759140548284889,295006385145928715806052827,1911609144309554043844301951452,37930559510461097185757,3109858930269051490465220039135,2416692306967892101700038824416,3763492480676610742045980365281,2466271564641623431916009689570,84566512100,102283252197,3773352469772257303686535320038,3773352469772257303688145932775,2436495720376259463445486866920,115169989097,84567298539,379621450313938518376616428,85080734083956028483959120700346536430,24989077542822864962569651996103151,301050571432061101766021616,3783299521305122734857977958897,3763492480381408725488492253682,2466271570988042082564615311859,31289353326164871647732,3109780340941191465814249509365,4129840511328094432420354724343,257527470516024240295743992,305885979580639835958940153,114094019066,24015403004543193405159708329284091,302259497341767517918794236,2416716485041508486718147039741,1822468994867658184605565194750,4139826251733796529286615405055]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10269021797349817165489307709028328750707162884600526193374794663179278347411414793773752483426249948903765569704520641969500552923520260464230242713040735104416196349205012694493022149890824248090577943573508552129898016011657976083056251541962285117874358172229314651397452595717827218333699003603579027151800081648492029015148992091664357199687606697479282605338417276080921301361893520795208896026708852459712321022448975853356985544814455295158983286408248786894771524548273922128079439253096509737275001313508391440709657967616668120020336959382329422336876234212996383415808755029649082200458360268149797851122158261187910477623969906399333532177964307644634604154962504742124638336539988534569917367338405367340458972537325120678907147591428125292900583967257629839043793932157375806707747929486473440758504020240693589917550473980136837202551443587878177223998986758383873943376112039148570171570409597048474777495773968948160922952970541959458219805589890497179601941686636047651929869491035364437595782036855416584463202958597467114743608259628068457923581347962707772214220451426703256274295393438793649330497984120063624627021455800600590247660623830032161555468099710014742374130556335177301364114569141258913156186451477120113248275792368927829560055396783922000791801297860946217702337763284262351613072074945714691582193954731502555959527154200997071371490747249051443950292926378672485059805571775474819513800040935055309375529324657609631800289454952625436037402695733381255085677315562239882100586035460403478792404076976848201869136003001148332647257614542471192112134178456500913389863143177396933586154324818573248311592315415357269453976378793832671966756025076328511809936573709269426523971562011454957571014161397758629849231538958462743314446897727097567005262982850330926082319990538689617834777002955870990966466712146099490755103197276073264715419600976160057767515489189697679328246762926719541405104688592348838087968304559498456287455645168558494085199731967892744638677243753075745503413030327252802269883325279259881399555868627204013129359281166645119931260864064722904699972652544946272800067735329863139914792789344800716791248991357269666718836890005818307567673593963084426815916092874253382953711009378749949235646396872073125030827494550475634665555433624018570417237485130339736666069416678630801926186006348017767906631206802686454724870758814914745119713061072222786580387013359566746861665361919950993138098345637306389845642818426293719417111864743836269713103639988169092400267236960499077241165712861077196067159707470720786356743829240238144054906165144881826198152799164790040864773040573751256754410492051147794196362870674678110215458999898538730815155431689793713565484451989815215661899934666828680647557269406369870511948173109125089373934010574220075577654833810011129687140493805803910098451697276680069675316948545753677418194546795352619852287979710907875948383974625952157348514871918806531535622137690436187486583298243290285353928542951149903601350700102845931689889065208648127835256768296694337382696963301033555200733219429829966672392994624633270567364461257943340167734136676864297328416419423602839831009782817581129522036149536870383845465728936820108731909276523098956120779167245762782432415021929401629276920244548286962189395712197267858041433615434531628841140479410097023204117590123390247450211410798677292103985966416642888149076582985315775244459119806656187993910400451878140226269163054336889289919634129838467252515633074852586828648947223176725086294581184513190422904663435868737379001469023104046951243519646287358673500792223493128869084218789971112716600533464449993967184764868307845760175240766993847963704948006442697309274050210122337864851305248293781505765254627426788205139887848632791436826024020295133036555509106732361934917977324539243036151305007987103366832921293827505912655722632352042803653523301042491841442922821069168838863618276930044402038835901176735378123994469428230898131644938835464734164048011527941357976732584719190100313182541601118442019565409647699425782380100434140053248477081746627403428360813885863987180040813533751065584913003949647122404224362115645195631369846673437444037499338700013966165788804680480102932722517465450125009702273022972427730294896907424297214314970854041773852725114461310329485064141163723859873507636713734240532039263768806402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4169663750920776907672069607937,37339633152170875228675,3723878399419406482655862362628,2436488466673677744486849548805,372366714822651027402134022,2416686261748444168401519415816,116241764873,307104349844871064906371597,34831632655246777520655,25475944477188039748974511996178960,3050424501049698372594478256658,162185288738393533331874391573643825685,2466271563903663596975080739350,297428516934256594264887832,287123632921345234632269049637967237659,301057360662648111433388572,2436545287220325404174139560477,84416120145519756447639098199015985695,489630011036498777707057702,3723878399124258614864468775465,70456386216624325530816945786311741997,9317956058027188911068416241286539404453251273538647953969,32470161148251430588979,2228553225847625515833628430901,454574999821002989960434232,2228553227175809090343743525433,116241961557,299849025120701883803275862,11463884421369655322013755367581424132625535630,297423793991242611088888469,295011108088938300936131222,2545476756236518946122540257944,35420667275173707649700,36601258895891119215270,23909718829193849737896,166172485690399667443894345174160052907,20122527447360128641001240997892788,257528946796050265823351497,3773371812585659403318149386955,2476113429001218344082526769868,4540129834176254735,696982703574187872805471228387572096930579,23909772878986988360468,32321614270791040504598,3783299521305050712447506158361,696981373615698460698393135481845781009179,3793159510400823388086532182814,696982703574187872805471228394173193687856,304684727102000548824912690,15416493386690639906371913330037605,34240472037204135482240,3763492480676610709047746139009,27451565702741574980483,436437274973455094019986308,470287197922664710911759238,93912141179860216397936683971227026448270876742535,459410703171527897864082313,295012731564574974148907917,253902020150347977033862626887724929935,10304702164986902995967419068748689,680637185043761743939122031412482794525586,30506011840789780536690616122512278,304684728561435151883965367,6302382012835199219587532164958223264276576517190392910820,162181069680248259861680166990502433766,93912141076414377340778953890560263241460315526128,3773396000105323967916474635249,2416724952245188739340851319795,252572792412054589037188026212197241844,310730538034866045987591157,310731423478581585656681462,310731128330676405766984695,170824378374084054708975776755671897081,310727143257418763162555386,220755175322178582205110817694059334499492337881835921326605567029507840250879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4021888260700582424787071950995838656977054271830054736992193606017711804068836452385874297498544970362187002575693222451579997801894502363417788909769867169018372945937859927021850759447638873648024425964304920629071960377952172998750045356250671876587220540902837961094008350918043831195093237509376336932286239624356866950533077848957900700538817203937295044722372179391810605455100463621139366452277855321171443976958449636640938331697175036520258027549776421370818774215349176285568855038638597409683950592285170927646778849246995774164982789554051335023782549662377329251358567737531476678739600017540167811987644053442051813075612663466265167523255138043344438228449838689229691125042091579609778934219956916522394688360282066387366776977664137123466798015028484208407443218290694653259770543131956772918251498479987620575444473953319533453727827777780453372322151998801206020023194142417953545412152621398322938448969805344791076273609172765670413971226808205900163838059292213957842302006163612799146786174661943681485507903219780761910600098624531696833038392751936749707977394487469716683519579338244798956573708189519845839966646753819304253385575487508582145155845917043997306952281610466511132323586392701939340719767662717233875652253976475808023117631974048544963238522096487094500201028584847957367294263795716988160790026037171532000661443730591180969353726604842793187107974233741886743663277082602346278154975255350524624702173776130757284908092564260412470698837628654248971747674930019612586378040470986483251987895379096832961932424697551523829758599823710897831765928348577436696321006324857645597152492289055557609743101283338990608958968995505509715489890337621171898862587781891416264810380034480728056029620162266198232817792261069967708575419082899274945787782420359046024486034556191874947537696959060824098140688868968285609889002289046126723358777688465742786629957943998014980193731951159265571747775569329644404492723072007931311686115079885234309833947245006152540657170303296311330128226966061871179222497664185244457175213258889006516010768630216865058443604281983504363917374444352916723679619716787029119375123399272269967079225485059318217367487109937272906564515139182512372019280799070795280667926981196307552845472554647034568015005974307329547975611038168211841908124165575216704714424987708971904783999864608317690931244923590711229258812846797599636529608783893551058645954481672559248581987688165145072223876938473849805851959806615096104205731743943327385825527043575259004417287085712454506253045596208767177734904674680499552227544433675541021608787007015618037084839871320267147813751953613776567153178627551201888095541844119775884930439913025105724956206116976394384154114726669108334767453033214285882170982428721654840533841524259368814663554491238545530299631177887863054656768318631724415967855237061652654294175799314117965804055972883348326108446903356987661249396721141081141722259288627233909184073880625858879630672548921086909220636740927169221339302691697373204527614049298785617503710485826792303219572457729465214393366188198798322404545932987351643644946519951132)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15659872394787220599591808007345202,2416724951802412891149093475379,93912810278460690966169915043079129546851616199760,170826406763652843000556674305909855314,170826406763652842410170721580812342356,170825270938805472973245865189673800789,20852595154266096137973493130597462,170825352009016720327063313294923666519,170824459503751488258199125066480358488,170825352009011883000093021146527044699,30108185147923100734558,32173968282603196322911,32174472685761461818464,33945143970446965806177,34535439789602838221922,34535655962384952005731,29517817271173190390884,31583672463447323907173,29517817253581004346470,31436639013189729227881,442483380261475680100226154,336094070185619924984599659,442485446314837330271343724,423138205676134613663028333,272040779628476411782599792,253902021312832249476519025,379621450313938522672108658,295005647186089374683272307,297422908529495076428682356,279289906697023172663088245,1257898213499540007081870234742,1257898213499503969488221246583,1267801729533547841065361478776,3109856503562975099229216085113,30911660032861337989466484223644794,35049271596843900279592537636476027,493256788495342665231176828,493257378863210619048629373,4120007120223468589941995541630,4090301394983969988251246466176,4209114615680069486109910996098,4209143638755366494641562391684,115168220293,113023030406,475112864947218479671547016,475123491568991181428036746,484794307758040261008233612,484794898125908214825686158,489630601404366731524510864,109800101009,20852634768347943638010248283296914,20852634768347943638010246135813267,20852634768347943638010242377716884,20852634768347943638010250430780565,20852634768347943638010244525200534,20852634768347943638010245062071447,20852634768347943638010252578264216,20852694200351194982689012337611930,170826244444937964578368738540960355483,30255578934535570723996,34682797512225863111837,2545476757565062839389170177184,2545476757564774578226692887715,2545476757565062808602844599462,299849023030893115283379368,32470161148247404025002,2416677798529620899475105158316,19797969280834683930549271726265518,1399393972254563807785832397132520876414127,24795342688717003560117,285340291701623079168152759,285340734711818994744169659,170824053726784629392322041442915194045,2060145022143449308805405611198,2416739461273719756116578145475,4576066273292424389,170824784022289427697683793058421281992,20447046011897116604632826269275338,30831778316589461103425851427263693,37192960029468036306127,167502525477800362327216208234809529554,11463857198782654753101722317786762981406151892,2347406355559875410397355840727,32174472685761461916892,664272391165903886098524722651838063973598,3723878398533872701730917553398,2416739461273719753907621893413,27156778182317086840121,268409573888093161519682875,478748793378407555699512699,229723062631075843718976893,2476164203885642158507327034753,11463857198781194171982352412807680040485000578,2476167837747515523384649094536,2337456890013122228009368130954,2436525944407211570107343934859,264782796933714012697236877,769332280656428047090113984437046487145992179435443606,2436488466673677744489534297495,4090423499148424518974465578392,411048357058066173695497640,11463829976190947971859601080088296852905268705,277154422952952319775224271699651991013,26566121987203516503527,37191878987394166724074,67134046473138351511050577483606922732,30845766654107052021231,3763492480676610673863373526512,443691420259010822885676529,84416120135610192093977317069605344756,2238416850724273468736130881013,28484961778804815500791,5575763480342384365521542506042605297056486904,27451565702741575243258,5575779813895996342807375619828664145218311679]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4998902210886376620044842486208385375190355745921340442687050655101964046060582953849807743865116639627790843105161942777154843861552883766894870322403329468580551441538016906813945877054898779915307687997417629209065506213501859398180313503574462558015023482321249188287431814484051676749705238555018352269791166141513647124049482058474184973758949510173794614380666752805262173050267402787397585326309189156517072975603468250034536116152195110211372622450234564789438097406082668405935460358529836648670510385029478614203023796577912361366560598358158587750462808807391447471645873563904283260063397677879658659237705462959006931665008392266530764578661286847435174347580964833901956158567493192957923601258655206228585367113534296599231248838409893463921099431070792734570824805867023597630815157508723435244441726746774264510063613643920169768707388146084192650475745809647401299600052185405952875091890817623353444574390178473870907034660331159757611292311802295882058047834026725884257549716789551162786117588382845188175351442626746605947112510330840407918509864378719761092149383944754412864538606284299460468050670013308395279991228213290362657938827879786376519836012770287175696522970126691828184893741080447023802831086335304700297605035311164682376796161762054359927748848962902481295460998042755251047202344055413874841944463286749956245134039312996708387753729146594908576797988605399192623615822376924868632717530596142541706698601922222270439584215009342641823809068393139990647213524350906237063715076857906562349101232289288745038056801356778306493439505801929664666691262664036983557713611315974000896500938096209743895179438522818001362274534915349201617752147642375855183070799301439372606901161209130079228445756760409155312574811520028444824608839452597184126505971604138767862614964950998578034989081602993948425436184923392379248029732939937527924722669636439923598592518568503712103534606506526547658318626864702674040763875000542248820143213850560546176070564335061881553262171296901058666198143270551117527039317499534181678228944906070115510951712979971198708924172974407301943122472400959225107263360909532969510652226686939156450737274841684177679150832313514423824738329826135343292963250289985325260168528255704080747450817734617566749627936914264932980266080397507114829793829938949987337423293040514629663375483636433442795533222223633666832481591129600406096548855768850957717534881875067425828650718179797517655573095777659125804172336384501644612994935557656157126962290322724493934069893160514206820645246122371207771505098508168611958635586829330096386970597227615017428312745562415329020839481362906447565225721279790324728871526573527025260572936778310480453216487506949356534417448010995775026375741785884458097743027356662348463830816745281002162460431640732517816659627836720913184336942795083265734962569556077391166628626624561491926620530136946295310274341972224860889309809338703561793464105193952821634601777888644384181064614256178719597826176471853602179204110413265480386563628483142318406125966136503416753038132474457695558108115544571725995353359551924265423375407799534618701300040794726431753953040499205132867045001960782321496346108156245328553672724147608338154562430145744280966344225466059859718549012409661766931492441981712893744609044024738586076411449655324804621422430501497744023974763197120528)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1248192556024252897748193200871352530198125431272707591,1248192556024252897750059400435963356154521565572306452,3763492480381300674281539540504,279289906678997778231399962,24795162489736195118620,33649960036439988278819,20852664489790252187581410830718501,122302606976214152304122268360259016231,2228553227175809090344280790569,3050424501049698372588841571884,2268127411667122595333709862445,380168002392596665094567311982422365111180523290695220,287759176754980183470413366,2069121502376488532258625379062502541661753,170824702932290484889507286037713917499,4107742508908418620,2436553755900015493231129433661,159526183382859106899611762777817355841,37045314008291889780292,295012731672674566862411333,2416724951802412882353000191558,2337507670653596706381431477832,93912364214556061139952127068626283966974922331721,1350402617231220314772453588674158735267404,20365995605281247586097345128961615,11463927984826296261899404787457762727705450065,20122596786517113258000764537804374,1361255759516408360197053730528824851633752,1399390646588297132984408388790397882078812,696978714186309683797953633063040772675173,20852763514109372788231844142782055,34831632655242214119017,2436495720228595419067758450283,11463927984826296261899404787457773730874791534,297428959638095568348845681,29518339723916216669810,286547741313379242513241723,3109856503562993133419739551362,10225193418219527299371861103900852836386578946086748231318,28042438110221288937112,20852664483745623035465074260579993,93912007413525244759664144819682274040513511823002,33208084954392925542046,10385811996363685016678019982038688,285334978570979689565918882,85080734133492979066594167933251491499,2228553227175538874366101296814,2416720116099134423836301366959,259947093583189105867265713,276876482852898333780481714,2931643911904662260353253775027,3050424501049752422387882268348,290175846667452899757823678,769325702917663905173459440092509666847363185541387970,2287990063768852693607158781636,229723062631075845329589957,3892234614885201898028365321927,3050356800613450082206221506248,3050424501049698372593137063626,24988522910625383073479552463050443,3050424501049698372587767830220,3423140386208716494,24989127097901136785827552086333135,20852595154266538733642511663240919,15416493386690639870343116580034267,1911609144161998110052523808484,17525824341162468728607610947966695,261155133526676654541412073,222466703393909317098968811,233349840089919731243095790,20365421138231644363140675460994800,170826406763652843000466531937638946545,23203690676168195185877944975693555,74445774203715787254945616538280204020,11463829976190947971859601817958059801287333621,23909772878988867475190,20852803128191220216219797592479480,24339485792427016597706669793253114,2822654423304230979103673423611,2456300343153096226788343453445,299849025120701883803277064,2357317124706043034587751716617,295009779797257610433042187,24989127097901136677734560738088716,577178715886279451109385750502753301632782,24352620850743750104847,19797493857452180447155474391045906,28485195987994196285203,85080896432393560500852723380489983764,276872497851704879334332181,696981374102832885625458337764288428250902,36749337333015270102807,696981374102783336583550101968689448752920,37930559479659202352921,170824053538580265687518522429513668379,2416735833167915194939288622877,20528215254729396253992505972135710,3050387024349290319090063152928,23041728506159402168703226862933794,11463857198782330135512860747977356250564794148,297423794045288006176937765,238184952586128548187150119,2228552017806835285576793921321,2099763938661282206735015778091,2228552017807249618943145875244,272040631477986096472168240,2436525943521749829172438275889,35049241881443712377145271124760370,275661653210286653181663028,285334093019179959473772341,2377054043947056028433671001911,256318840042486368486102840,11463835420708818469156676962106254750041773882,296215310875440560202356541,295005647204103770776639294,295010370201167567222085439,166172485720110228386743467371007907650,74445774203715786664649797383481399108,284125314881608709078587205,257528356446190115056555846,33797732162838648166219,3723878398533872664338930374477,3367337155682124784364033808207,459410703171492704633395025,2436545286334863663240038782802,34978125583382422361939,93912364209112208856810279167686342935422128625492,1260165177169609706096111527340017896493736958324053846,2436499348039234091454317664087,19797899940475415060339222150616924,17664270088143770706670395756067181942295959389,2268149173217337386396398688095,299849023751484437014681441,243021246520722781740603235,1225144806833465099540523710507598361171818,164175317381546085392101686828750542713,34481304688683962324103680413308794,6302385006355749302419286339773786306298952630434331629438,26505307904401227366037758542820420158992807916028442921877021115150014382,10385831803404314033131170755811259,1904765418791841670605807719813701091600141541004124831574828178029501719264401407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5017448703676430433892705468641475614169389766946567795366666157644681655028639950368301263112193356186853535852351785162907191386082295138773127764277279587634768013541931418488485288898982629389123171247284135312682474040371730455870254011982555729228475216985296734678113151461501825307242879511596935752103409790763997792402746273949853852574871889697347505329028527042647642998855664298225753986145591062027941624568810850593922563707306474672276697747144864621559116489620693293191538838577540287846669700134678287165671218157728089077039126474998841682803589989055938770099382910059645373462075097036303622628632778251985553890157240999625952753155813025827418087971681376696236583998402854164753494224449655506864281441515943627069232395646441773546694162137809948111599971622509934737105364139273215106942102996486839138692025757487621560072143770416954780994125913573488623979115465884588119584088224928469051604852231243784161114846161130874848231114034002337836800845642560864354515025200576219555223117356148312717734266675700804786640788130912374870635781970576847293745121338476177720768981716649944989285414702966547238780631070446726706984014377249352207855343338063158956920431456854157798768731446896045144560061015651349844077388854814801537274534019110154105081141041796995242584665777426591036190688490312577944957789278495938671707324626818372950076526928560500051635576660227983207547378508365400618929820281841003264601624163045387130973723741144185506495147881420398667198968989271460142592331703651761647162188242616595003207199429582867984154579258236830279575775335219475895430529163305946200879538384558997260290534366333076079809003969081335245538644301784061417111639021573824125802145562403150360300423738715646667277301657710348775738588697175875128663340417601265909459930606089189770050836080538341022893805910432341799833499209326551425459475444593616113809721361353794317258368302391190264294530470721575841125772745622887139930351726814822308664207609360895340946853788978104439076469401395812443893903983290680517905947706924565248134658906039316672467056124676352291780230949943559538728670135915657336399470537519961102477872488161614170917927699015857236427441382515044660146551098919633050358539495904785329652918612340581898620411688610753818900042099446528578727671823739348885669695569394687588764219354070168287669665488904916443613150986904322596365311692363924679790985664967799631560651648534653967578255385880623473572485212496962037320095361998222705672304922497412083537169114508092357279819099325969718609566404835283708609391990751927462401355620742262595473004266124404112944597485133264240276822490154449654757161723186928306446664832816629499368061963365855257951070772541713871920520479656629877282992049423248384273510415604898978398719400588545072430481229075417788086389512028351811811706875051965763655854031157338364298554484397758671572714688695033003140710767649914247059415892983534944754580933004534682021465808698696101921293653577149837637866258349597359269400206176930854217101921534027444137904705230142454366980853115254083912733607088096244852543265345374191038204039406373447498612449910563502911827077814779697479183491432485759018893501030721717458201246584941921393953299725222707638402078521856708360642617518367180183264645036726046354785108144844774638296025848246967189028231411696833345066099528027023082867079783224059774541)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [17039674998013049738214102396634022754804242538,34156845574283226654767691946825847,33797912333214169733241,37634835091749663348861,2228525421439308221874971842704,93912721124490529486696520374273202189311223011473,33797822254624552360083,1677071026637774456877597154626454841759893,170826406763652842410170721580007037078,1911606725867474862646596966555,22717170333583424771511195684870301,3050430544645670673623737473183,3882326258719940343936451811489,19148456740462739556785849406527652,32616690140372225661094,37192960029470452226216,33945143977044304173225,307104349556640688754137260,680645826161727554313344410589044968659117,3549205980934084782,20852624870873291704896502248249520,170824053538603236311235002281113557171,35126834603619243169972,459410703171512495842433205,295004614078322860752017590,1399405271585241242907642185938170797365431,297430878387744801109088440,276871021877967608932833465,233350725605710460357810362,272040041236183747312163003,1399393307640496578596142800043708471843004,276872497851709278186281150,459410703171527889005484225,297424236767143568129857730,259946208121428378947197125,279289021235282238562310342,308311652477198167364376777,1881896165367509754192568359115,2456363213789078203247221774540,1399405271585241242907642185949173966706893,2446459694656197445091262077134,3050430545678850488933465331919,1881896165367509749794790807760,1911606726310196707220949702869,3050430545678742395942117087446,11463911643959009046612063147967635953838201047,11463808181504115153813553130651831268338571482,2268167311384726566704895465691,10304702164988674459868046803376348,8600633083084024112648552952436957,10304702164989264179202262459259102,93911828969441394674494560558167683941328513145055,9087618921352024811390322480584928,20040932297552012376965537136318689,10385831803401509677656611004127458,85080896432395979681468193672747456739,85080734083947566003203784101304637668,70456386216586847059251190246918002917,152367255374054305724008349510814931680996633024743,1248192555934793988723529972610682611881254232887859432,28485141944798668986611,23041728506159402204740819974920436,28042438110216990333174,1399409259918226052204788341332551407245565,19797493857452180447151076344535297,769330087913273981287949606331017474375625534852307205,152367255374054307590207914121640978149123480033542,1677068371670753600593998911891938563758349,2139417916241367092773257386255,2337514925536680037839022496018,93912810283911192959133437932433831370489318611220,372373504827760416759912726,93911516584768092159512923092519300617514546633078,28485195987986680093050,93911516584768092078383284677912618939326588787077,769325337542140235578521251297580758625035395661568435,156201166460358784938607688588101982678,28383014314306572703380459053024873599738098075592713393833147605308938751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6881759743853530020877981131763448122749997853721643468348268376964379540848839786547460234186477199673391935600958539806516193214464003362985051220704108143517386860093965150195939733701531225797555245297503789677940716097272637302301640661182239809772498342471657513013876873909238028399741491983147563987453363329781114079680402127228210076825698859608745741647564184526931719142585823555163989340545620252760156001670346554530750389749833808255999723311741662939672480566493746416470749941240951569953011579588428530333320212669160802791991377803870760995580196420342437557944487075236854469065464065759502876227188855327890691151085077166760676327354915072187152570383064816469662107451325591867984214703420918202283299727876819841209914619357363791058118223173599779217017170974450527843742061073781177061065583312135499772793918455445977717207356481318946598272227915983382059016103584156260203967499357384682418676441162176695963936391306828768333273758768617532095310548401011069011059206017717899862137308569297562701497282184224352344064341894392402311477794173672611084468188003899956023960828982036940181842448987511226279743852578412945849665871385659845920936895033551815216648071797946214082369500079413552863235332043320059861142622399031785179597872942558477472123744175301285488705867568699157356205831327701228253539972823629104336656552986236889888816110930083867126902290825676130357119648915904893647317320141990231284473598907882889821488992535976905095435446372698500622738976581232559278671816440028968402008712859674240958732072230622762558013748837639832569105643385555250930088021100487821495896263625376639885542862545950071491827925461235856976378312345647713256562311804167973363952477475465762408400399497085862075731171926877396629429593585814911720325498535941410365829449076413039032402823574339906784421207069781249470979697518273866728187202374927042055043905117495593700289126087299393665297024466435255047453081881108962838033789478810678886691925853861965918729479364019001222963803811640617633432226753923080018049472706051507093270716380763722714523908950700767319388475145031521275210518275040771958493201844194527799451367343316958218235958756258169380055013359073860663362577162658231738116333992454740309258675170471492451821336393871944646877038488758143653961335279347205598370297813797127923090608539850286977199105994965551011999826322159639428272612285094673961369089803032835420685178720774939711154182829781401186649328239216601913405505847682977836567050599801485502033937853252428637409096920986787238699975144788106580100854359356038443940492341345681274656475450385706070569078808830796553144952251169044372086449510353311531122235697231939897254996724569625457633937417622730935286594167854903220851716090952895896958746008003489200348193437600229229019696317766685932303614870894176317455436135359586594693643242528606239483275958258328465054882267336235364211095449057051889978059844228686864119346297650127382283834991293299698395598760448830782367328057167807275524056195549873455148459757269369995988871525980777688364373088430172973682866620615966881036333690169258666446860639416516513029796500082584)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1911609143571648241102979340818,2228560484568226127152182827586,2228561688623078371256443673156,696982703574088819461061451322750323268166,295005056854228226041059913,1399390647480782587547742521957117112883786,253902993706008952314042989545632242252,1399390646588257534619186929650362774985294,305894243703966059134753359,297424236695074984881855058,2337464144601003531920529037908,372367009952535204732901974,93912364214556061221111492969137289363383358331481,1822466577016127052733388954203,308304569071606643158719071,2505823989943959364494886541934,30588250744806652926079246770412145,299849023337186274900974194,30911541116865416832086569659439731,3050356800170584100455439964788,2228535090779325313723062819445,2228535090779487476296339298934,301050276284162520556804728,291385954105731089848113787,20852822935230225360730533125429886,295006385055852323065338495,3050356800613450073411470662275,3050424501049698372592063322757,257529684737870812538509958,483584496656866072398338695,3842681952546502449131768650377,1911606725719864881259901590154,151133585647605209121987211,1399393307803072809183761820826807221885580,3050406367162458202950262364815,285341177433676756256201363,2226978633184159824713387774299624301599382,3119711666549271614484414110359,3050356800613450073412544404120,19959772941322317524549829649603225,23204007592449162097017086804531866,297424236767143569740569243,233349692191672781339007646,3783299521305104727055732284064,2436499347153718307328715692705,2436495720228649482054496197282,93911516584716245370697287382777018376522096056995,83767947852194386293373932039579941229546289463427273930775204,261214153717333932868559242545661614757,258555697725764101122751628425100925606,266531065700473596360174470786782993063,271183363685720801916634990539451013800,263207995711011306679212148177768946345,266531065700473596361471665828469807786,269189521692043428107279279949030496939,258555697725764101124048823466787740332,261214153717333932869856437587348429485,271847977683613259851789699027904371374,686227028805176412515229977486114262541739792918785062160805599920,51628402233492570652545217933497444427612225029085160429263538,84571416874323881431112237338219878828637862599189682142255796,2139866347252399593786785323684637646428853,93911516584716245695255455123051173138833594260150,1399390646587554307297797985932224587307703,93911516584716245695374311875408937307766253623992,769323143862066267457077931754480917129473093210938041,83767947852194386293373932039580169037110328870903649434540730,295009779797226828402891452,769323143862077156492981542215060303177688066895846078,1911609143571648234502419421887,295006385145924310243318464,290168910709783553533024962,305886717522460378378934979,227304768017763045266856644,297423351251339651318586057,297429254335577019732662989,769323143862077163803816767517592866132945911691811534,664292329748109851069134687919590429301456,2466271563903627561578576091857,2416724952245188803124070226642,4040782583748739252703300098774,6302310171989859556170734872567773638804264435891628939992,2161644418735339639723697483189855159786202,18012919148377662056769283984923356,11463868090477095554086726004050288648715246312,769327164642390377099826821179898525169540050410019564,10385831803401509659648809564412657,2337507670653596743769121790708,93911516709993996784933900840794521628458456980213,93911516584764103582960883201790632106942688402167,31436566948994058132218,90624074787994814455689503248164587532471642135296,297428959638095574791592705,217629671319171210910767874,33797912324418076842755,2228560480287986919146734951175,2416730996874286876269943593736,163514516476654276642881347005000981260,257527913670236370182445838,263872609708903764614817289196726786832,686227028805176412515230026509375139319384845727593716161454480160,506867032057164953920338385610623934276266636373533511056456096558,422939871096774136691731521210141559209673212304922628506469473086,1176448907948054458980863037526498885716864413958314819,17529785116691657472301345814490557555097377604,11062476454305788048421487830757340944226523976,36601366995456180788043,36601583203448168160079,93911516584768090131044162415982288676665117121364,1663987281216199845507476790102,2228525421439182096894270610263,93911516584768092240682169544196792285735123688280,51628402233492571232419048908879855854239556131363789834754907,296214868171627981108353884,2228525421144070220511936748382,2297859734160186512993977277279,93911516584763439293521164528019617330111645752171,93912007397188366779078471516799884487137609390956,10705207125163430163121430221790100609884265328,15659882301934312215355111972313975,85080409585223917500359771730263808888,93911516584766762606909450418867703058950040066953,18256080250012371000543558459431819,11463868092471262185185395357419941496542993292,36749301304219057396621,301051014153925468938705807,1399390646588257533411589437769424607648666,11463868087816043116966301675646286067345660844,93912542674962826469427224777499723596551631150014,3050424501049752415786249100223,15416453767772203485967539201743811,6302364054268767317217978111736298185998770298177158028266,6302364054268767333572800183269327271120138206265197894649,27389445972473520780459825084550077191153402814177484304857621660098468863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 813385277242584983473432869410251854449674911196724721504798261879135584032012310776324231752896168656421737063888779728193721731978706614565191401824298033050950404824198184807656695094358377035885913762374665546718662733675585741985919010765342966735553085869936019643184287585408910208084138245748798611988854108187751222218829805330894358346651576083871545218291913767258324837587710847100945133012378145214940971011017051508493332592214276386952084972672499973542088895077125148691569792262864275323198547031538043359803184515973041811768604403370927570358956598166403245180339967475022929585693092957963122420150132474548650346347258624201113889533664469625772510004082569051089619736952817705013331183119818922055557396560657262844215912532573786520846351074258311952860513897105754689640675379835594433321096450183659139523713243323684996002130525128169020048864141802430352050275911517919514982004965128570775490767124026569830077696232816771813734997651237637529131922534249668130802529990854617851698165052367341469536150573559811340832191718393033061800229853695262543328765142731484303889087123315085781628023811584758861563309319457376812734060289688539254177199031991584530288704252131884227322329188380505396760973857295899234651613118657140045242532074224645189873269838522617231474022770125852839078561727888765665159719737133288284337192418024767067967959355704400118929349238483864032348147869548419363906212744025797325731431645213001376965790037272372106524004098329630824653642811310769894047540694714361062893525514728726522302747378672751472654841883057504426657305674609679263392950870110389340329825822465579180776831078857398171486312039018297276911708638572563591207744498004458767207663861568191722983341533636959922869046411192259133367895726352331812696749210267472384546222821823724633954457278411534099115581370372281265859320801755818305714181206334558681120410079816885292753904637691895312155355950456330607337238928648949844826460253883411720729675605885787399294625995351780258057808797979374286646239506653140271887623579303146287954281535966391587772359945706045450291107432429340435572006916493606105758126929144637159945170368251912777338221728890572047066402930248307611205973558034239268765396818975214569927367040737570405646434065569287803934340805847195198006719343730362233142149780508868288079030144849156860140844581104390974174290955130560153579995942254805536760551516521914939972675934402170128781765221292109511361523443045925040471824075761175452443898939156766293841392128022427991556079498473712861453251923517380503387412209234624305307485815231428471189934588561103180742598717201875149743601718745004243213940314825326837141298001870963524449165574344327548349915052363022849108115537388717080650036504033407683978518522915348552452017822137222462005704653585267660306707936875248850581954904807465449748412033380423485380292810749661078511345709445812962454324692701916108812691212527717860591036668999288782525132405127019304442053455161337897241138461361810140365596335869105460551341869155602561584996903305697976346734913674292487712592771212525053997324373631408229155920813813236962440221880560171896956219465165224237117620113906659618835547454462347039257024680684509302270042453529923377327810234546562947173365283386244338742558437580670547579525441536407476627261268457798513400993095140685461464985843982188808708)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2307781390870665064049204206923,31436548934595548847437,85080734143368687593267697174912048463,11463835420708818716751938816857884070963060051,2228535091960331296396007841108,4107678717906165078,3723878399124258614872790277463,11463895317719071851832304173196150158560599384,3783299521305122723869572930907,769323143862044489385270314668322054443144739259817308,257528356446190115055902046,297423793973223808626892130,297422760919513692418055524,3464723424024773733766437231355152643917275165562125493326794560052594,162183666145628870042725544627421126005,51628402233492936697102147808002809069204282285227970528484726,10304702164988673883365509836873079,79752000473272846511460528623674058666265703044505762273631610,139589017583722903455449925625923516366415752797563,6302310171990751602316217474676814310236989675292765724030,295009337021345646195940735,233350430385732287898361218,170824946281552957251039696239881362834,31436512846421143690644,35126762546024131370389,1399390648697727183112755400676143969869206,28485141944798668758423,31731696813386354171288,37339507038185021808025,27747164064665387048346,37339687186570310458779,28485069849815329578396,33208012896797813874077,27451998116492703866270,372356974671531139325009311,372358007833314454061358496,461828407164722774384024993,1399397960263317328379727295416294731947426,285340291827831633759870371,11463846309746263998350176827922309061572828580,2446402867910741228296811519397,11463911647284675442030211544084141767722016166,2198842669479695075289219243431,1881891329073755308344841182632,10385831759876785952599403114962345,10385851615280202633383372511419818,30994017786378045936772819428777387,93912007402635544079568703757311831685734868721068,85080896432375420562882314983457562029,769324972166730902852872909248995805518098686021213614,26566121987203516964271,6302295194518180738266947443880384699318203620512606920112,37339687182169042689458,170824053617845909034675972185349692852,6302295194518180738266282099636518347407352117287876500918,6302307178834506302481558391421243489854315765884704529864,769328991296233562835897969382285775296402739835706827,307102578254869650828959181,769331548924098887262814226373537171104787247591693822,2047290265992884137408423911294619514183167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 65151271698020277069539715388551035929739367656400988826898376924289896513184017411462150069338871728412801094135685934095121543673594480773357191523864229950037420913655077086776062059644457188379140281622846713462583430397010531393532755596007833197018066371895001667291559735750420988081505974045902914706030959268401377088690833741684913335395468599015872673692930693236570444420936947459953044663303932512191018594566020470799797544754798681723322488697863345798426591014689490716848829658610470212315962729976902650334652372221030695319592901347868739692994521885856790865536097234807399375132236361562238559496560639869582713633974003687586796702428294746569406124718233148021364620350014342894934481303829416717172149677742501684183158438677579876709199601274728678337234472755775335518523251764979453319525169990423223729329498514035689255435872902913956530783355070846103281811139907691003214602612228501479227298990999150080661194432048861952413908191010534835405708270174486290006569384309667434120563418039268107360051324764200486315134035762760547947990985483339863751315108527875575931933857924587496154004928244511713231806645791509957195742999936855429293015950219522637470313604602479735023548549918224911499992033817406158216619352429542801170801501404044416451258799295488561178588762498301850815326712145038189526168135733789656438788055770873666409717813721050244632308102061163608263319801926403896115256334634411996302564993534564295154134438490980431757128908461897142201292607337612114165000070855582219834019683649649084465591361345577341992275358500724108054548973846879781102393391430160488432127407411517159490411389103576013388486410181320304907114662872905978705888591457734545994918743811498105945495885078335300187897725544596468393434893963884583026442408534835289788298234152746226177253007048748649280041914524910847167116252255786879135450006697815296223717302216687028973202684254517420074663650592409932749776244217475861384283567849038792945543407807681448469054626995603908916349682648575083143699136229191320373758533178596851305969742442572468377006244969466494496073085322370001854133427270635147200037255623535980314558441325435487648367812826451552660555136505023373733304943701261945329124219076168007398257974413785961082819957349634535217699964859368510699720903788117499765900833239141675136919364953758784054001714198209098876699436160370489870400875875928181078074185795381223108660302855807140748038117246828887373687717765318267593479338354226647354718305282679754589802528880364183673775562000941235864927796012797423885348749476130688191663803026072511430726205009078265655852021336030130576863902450364205044226267228317332268638410320153079546824637547151614968481547189819625391963752997405424986037636019465245856020367598621481034760182096097523463813399257507450723834256152663450719144801193332090980149022303710011131608094518542358800758045157688725514406523980593705831629622970296912433228863227490518210821608779744792197764398346432752887408533652067452200)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37192960029470453767730,4468072241212071477,301058835699517911549025846,2476177510334555939558418128439,307103760846097399959527001,2377054044537694143150382390925,286548627387671304760991375,20852545597974323216100562965110427,295011108070930515604151964,159522613688678429739258135161049980575,51628672075465502169409616681387156136223989397176087312080553,25477222246514202538200337923612331,93911695164956246353411054483224939037071452413613,93911695164956245866623310802978385017180779191988,769333010425736220160467037950579702419432806425304767,20852664478908886487136850157248193,25385530366486105661209,20447016290455841378974566117941019,295005647204103772118818588,2971186666981141018193452113693,1990830050464581201713596866334,93911739766451960570029392461825390530835986784037,299849024039802788860698485,276875449258699078823485302,10884026937243897532080031589239174628882161597,2456276161389608552295063920574,259947093583189105867464639,24339961226686310358480019850043330,222469359995307095705198532,217632033277264906562969541,11463873532333913851956326842802319239409344456,295006385127916516320354249,166168915966501173867060172761350676426,769333010961128334149363499089144522170985298372599761,93912051976879422275444110574503816247280211369951,2416686261896018120989047168998,20365450848792587464519435612757992,93912051976879422275444121455278968679907341410302,93912721129933053515249679440353064307775942172671]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 126333699984021944571580914523347883678596533185176868158431793104612259396817107111090571217119385523665571513690718440589806438304046534782994040521405391391025519349595510591636419254671250475356319677410011272880585815768369447294468619756565356152614315369863614228042480768124830629667518847823036216045733020478705909899416780398612017829689610391558055279093556234909972328693232513313294568500154946698903971733321008402548453666228081665461294218606722319341219355627594272887255198017753260477597917628275659039021733014388869845186774851497846615336452818334769060929213584692406088881425953434599563608856413270401759243303268478850470527007156485066207999412015955010391084234878325865703892548845096574346373238690584854416428527659027238455902631874302524485794052186626450616593101150686561233523080900494097849119598629186447975454714032559236570516700122994649271283126020222973562147887013665234473476773504135646790146459300934306053237922711032494981603022481802250779540077178206484778683606427897788643420199887177896512477054585652426255029733631112790939831084708813771644150713732723158571621929988526874223643027644713074967585430531657351407198192208812645736688009255599386726537886480944185857413567451363764111290458742834522611290508534339591957123295399869416048991607014710807962351567350860422857955051645758002621967862754765734297872165472301637701728091528732773404465489709335183431010552411627497718871919340349975488199650335245536182545286505947857963421761742902445059555585881918407241906994115961904701675321928683201841230366505878393612465198046884807750653033293757737414548993084043340463117705247693304610399915571483083454074530066657006664571891455686777610017506049971533275148296647675651176762513572761322560447761504841888391136843070272126125058945657945214142252711156737267230680589651507268507216106826941534583930550892039746276923210745257290480256081416123628968274626539636487251847511754394659298207216405212308237180142724723414090514876109983196263746338422620763509137410597866806351228892417313087408952918770019972759462685184578679536089260538925556124887408209693526814675645339071547003679345241842546987920488948275808375819212833357790028119120854896005106873416665776613948410636345819621614797364800976063627798904469466831172736146235989037089377063179748235476536978839485033333146643584943750410229240975342253325618940352754721472213019789158195354752321662329267533793060618485013044543453966274378544684059497295578522363023934156929039715550989968292160177042417649536337304224385228465709780815314699938437691669038418442502361380002322027304308598339923389987697227435360140789516342659272701663042372136356579579629464282377531125312957651516209451186819186198747629350001105630052065081840085500195622796198098197164092932712156235882225246637275565872992625360635442812622193714410565166162406016270746715390339396210735432320523283604578818886319179228366719386462761867795699166691548112820180497468285)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [299841055262570898324758609,252573928227026243896456886648697659584,93912007397188365156455993874715562640424333484236,232515751663340991337524626575996579485263161978672658385285440073653053563088,15416493386689754300513593473179885,46935339881599858503755207119634442909903012179421787749246424357110227239,2297888753102674166295080214824,769324972166769016472296835765867615437704323822788920,769333010425736220160467037950580587863148344483782989,1399390646588257515275931039871350957973909,257528946796050267701944728,769323143861995474100735146600142203206850597456322970,301050276302181319259103646,257528356446190116398080415,8609122229326007457482697016486310136326070691,6302364048786218106241692739085134555163031645867594260916,299849024255975570974482873,2416730996874286876269943759290,51629064436231061607203458599669424605776747024769661542080990,93912185781350613459113635146612966410294564135423]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3693517910321455380370095366274259922547057888713322269860039917627110824969581994361307684175312742802625191441654045434106510916827041131475315786721090004243031007253719427319854979362546332179830727456021273887343342336723225711713416965987401522961868467887965590341680338471376326380045731811515286201451061030554717484862893757942326427481502435663129158118100514501498967439944330382383416984206776174088404685710519176097637702817722490378016744597771939110453312653851376958099096684405797638622972413038677716952731222279918339134474807618596081521469977454303475291737203680555355841936252707861953733034614229226502830213975488954737209172583866802836344937640694381794373730833381720913775159775490948872939007075216027189772737630617039919801521880052038627502942723992346279556474158929794447163270974865720342206253630464941251259922335890261109171672038382389273939392279411568867504449773723319968478227245337804347607550973514606694062387272541949325523266358669624475122458168207380889514498464459521971990095424661773331890091746816191877946390551083363493027847344417263431119850309424877722569144603087164088133579829843332048239053805276681449012223135091031090835908514904992091042119713634944074306404589805726546238767439991135639215319865267299612852058053579688784887690581763940326985125312224823000991832573516548625966819060253451898589162658755092295248766831597886362925373421020604140784408560648852976419277622401962131457100611653866372965202827981558725297552239170208660241892582653190722825948422942893709060909648247292002306109450086295790669183148617680570292240013787893967823112986526590986219117367338629313201296047801468764521570720316946725752431851344479024394708272912030543836957714541760125368080075591461260940570129394659026146327300484165125762182471392408237930027193191625939898579284652549553987574292054753284499053068411170271935035712328933885991537482120753930114183210599378829245045224921182991348735021696383336494248934846712938955672366982611258865506349974818170747200774501585430863141507777400711168025174374626355309756673773291443584343169436570689692104462002389402819815847307964991020113582969286778068330189751322965487219199920769130034795561023657865459987907937155801773622797600877549358593414978680296745166450600309293527319158921629751778417529642321771921384655992326891830167033605281455416403410503278664055636597631721311656632276066354124265810466795874433924923916648528066283050996503618535432418232004917122200303657789184708485194153121085211025823369472793710736007840097787587618338801075857658063485364124055638856299693066454438280577892433598527932443508870683405683321960679749667764242715464337689842065581393683375280391836895788300449377109548002171750229517358711470976087657827652959640927072658576588724075740080652669828078692330034998013159084059665116205173316112845169464921185618)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [19473024821395324973414137009283671,188755243744327666796628100949362483800,170824053538606866188035102929233388126,93911516584764104150987207647173515969482179748457,664272391165903886100738620193052010521198,299840169386474611397239409,299840169314399425172873844,20852545597974322963892374949634678,3723878398533872699523302990459,3763492480676610742041685402236,276877220794718876200477313,297423793991242609478181506,5068892913295417055534090567880902036781951521591764896978018117034634,10385831803403870842890248682513038,170826244444937965021252725896574935696,308304569089632041884656275,3723877190198438969443599295125,279289906697023172663288471,279290349526967332749222552,2287946543324916370087401497246,3109856503562993133414639051425,2505867516734332337680407634598,1257893368645937763517066945192,276872497851709278186152617,93912810283908534503141868100688023747572664902315,769323143862387536551615515566524382354739570031469228,11463895317054457853939846236744246628420428467,11463895313066449239091506627781342753849877172,696978715322273208254870365990496103867063,279290349400862145136534201,618771586969772637494057494664347447184120354993434677943866696382,28383014289610946427014652703313697317392385248427364765620459389214466774,310727143257449549488595671,295012731564574960190137049,33832327020622881016240913838121690,19960000754931576289883107172819678,379621450331966111025308393,680636520592132038016979820284234238829291,1399400618394473400469442413541008411730767,2228553227175809090344280400720,2228553227175538874366638170961,170824053607942388720555081564585206617,11463889865887526057029172257512833924529136486,307104351141907757591438184,281709381649680333206659945,769330087601041754484679271339092294953824813839819656,3109858921119466405711731139465,15659872394787220599589610325222283,257528208872237526721667980,2426592200504716304403579642766,37930559479653024899983,3109858920971676286937010709393,20852545597974322963892374949208978,37930559479653027259284,372367009952535209028395926,2545476757565333105936023561111,20852545597974027996150971900502936,1399397959938481831845589209651222198756249,1399397295324483941807275590736364069856154,30107896884559181423515,304684728561435147316405148,217631442927400348351374237,34535439787401395217310,304677201370999989695062943,11463911651272684066795367142588689916641026976,20852664478905196651884954139370401,20852545597973437736369410213815202,2545476757565116853989072577443,2545476757565116919959770244004,20852664490999768375063981204054949,2545476757565333119130163094438,2545476757565116906765630710695,20852545597974913547966095155405736,20852545597974913475890908931433385,20852585250742682171356986295591850,31561974820039563125335892141679535,32535530481014843305685360203408304,33184567588331696759251672244560817,2545476757565116781403588404146,6302295194518136065984523673522637259230007938120747131827,290175845820747581702448052,170824946281552957841371546378908869557,170825108639908517135205994757547762615,93912721124490529486696520374272913950128238666681,1399397295324483939389276215372152900559803,1399397959938481831844556083896703406973885,170826325485406005564772661819463836606,170825595318660274104637399718417540032,1399390646588326868936040455140718943806401,271847977683613259852708468542434616258,170824865191567313955296645855302788036,1399397960263317328379726935084338437825477,263872609708903764614709165428449125318,20852585250742682495655741884867527,32211011927356416578957188622590920,2221534115313424820182291933012941144007626,51628672075465502169409616681387156136223989325111881975112651,93912185781350613864860889020043185026551241909196,11463808176845244885383561100684730630158099405,2495990595001978371716375028686,19797741476888418943878138688873423,93911516584716244397062395825212671289898754515920,15416493386689754300491601089569745,11463911653930815212945801179975610162944025556,15659694097567212688447393966236634,1399390646588307066731410405489821141705698,3109777922941762106782305297379,272039746142370141999670245,1399390646587554300043652736396496647496680,1399390646587554296414513589793652329292777,11463808176845244835846612878512267520856105962,1248239693823373113473861396902497460670343295095710700,31805363735283383170572810994328557,32211011927356416579051756020048878,32535530481014843305834912040625136,33103437949917090077714232243528689,32129882288941809897364764181799922,32535530481014843305843709207520243,32860049034673270032626865228096500,31561974820039563125494241145791477,31886493373697989852277397166367734,261214153717333934788425942832595772407,1399390646587554301250807236120121771697144,11463808176845244835846608303503531466713113593,1399390646587554301252578375867141802173434,11463808176846299580590098079360737160166024187,260549539719441476261678226742848037884,93911516584726881060991914564915274735056921076733,143609485833502741574812382510558946010354592687102,422939871096774137422660794843158281728183003608657897134618485759]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1845936068984261256675213888498315255238889958050878467118583208940824210749266650504705356393116046587344116138050649066558632817954405611649024465600361102490397829985773425064131082126792390263996689163526281745775883614995317052183077316791059793257092548328135580072339365473536591972641907164756863999847314986588427156997390430722631200513464554029875483129860308742658040316465374255923431212968330756706922114861834241796453881113614286012692653972257920968626533977772950233564214235164534200499273526022692934948552140558233733873812482540047644443779956170853872956648616808898398668794439960746909808194242912194532162041917689105808190825434096290620043463471569163135692975190150919065311771506472439298224965394634758187574980749575251201712766944112354287849783170567244049542534637495302013076957030592096950153152266876699097393782773471438370920452266267013535201450392565099009613529116771785294821757306862848534890547054357879106830069365479502782043909445189283796461041110866285021185551115531074504761445313139413519453333043000188568470006162708157655182083393174390535539559504795746268177071407880809558173184321319819332518407552956389345414292892779857421009821000903409919096393900647065261901061092780828287515750159509713820389251470046617770645861844051898929761786515641447922805786086696571791200658199126384173790259884466926430293181489686564038913289636136063493030919172908341858296240448388954758264584131820133906168578433496722760653493200500368238981645443409586614863682177720438155309370598075020077064526297381751200128517101161177568581695814143842573446688404320870655885834728899323618139668191309894064123735963593236975497966003035067184204672466739396512077033625218871697874059648854641742207922648012791960456673402418404666184232344272861503796153924651468562122610065733559842128330309122002933779001149500587119379659930106117766520110938834511258024800357268557583522646057729738680627454827556026804602736660265181863970799919889058609065282156186536702607487761879819702473944773168483077801994171371218703580419585856481547337800574625345745765479670864071521765559347273484817470309193753987729612385768466719051456489234435684689360158214084899638122805345291459186877774185779164734938561299421195059447711793242778091679582259653229966145573955202482627970200531977757192148612532184394671520556363637529793925233666872642506243989295985184730762530329088012475357500376518569262461196276541159268072378007965706538445968123579016779395153195042089516758873370743442244223701308493748777737713336519455274487754371763157438165556056452589714093332551092039443444165213726189477597342888365973878910899869360793024191220602093094717050408048294205815403966918513543238710028474062987322027954466751717199968533449587366501892454826725159892051245853955260641735844736758302276262937646095879870144038139572972251434703459306886359350438739107021209842024819529875478845988910707736356040100596167011140590859412441238731663451305311733832024514765898156240540974563085621284844945316959987080631508437075110175337880839775560152924365057981982055808786905325240988426575957144158220347809674347809994987053385189657670393137600120730274743562694771389975092237262666763630110227391868786709021876768041453859449545038124384688610756172620531030860340122788643991766143445173581591466872107654836509033688557053283168995022290026700)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51628402233492936697102147808002719918179230973894056731386880,11463808176846461839869343373403847336138351620,271183363685720803244908683229118800901,1399390646587554307297797985923427420546054,769323143862082610981198367595714465418569316203144201,75532390375367061131210484622134298634259874975240321653056523,422939871096774137422660778512264748176797105446490018707791291407,625343360184291788955496172201930390094691335587210289962848003090,170824053538610492965710119599676597291,297424236713100378507420716,20852545597974323144042968121877550,11463808176845244835853869238127780402008368177,1257893368645937798705734526007,1399390646587554304879946310674169218868281,83085188219282875150287780710198846522,93912721080924414714451980816942431373623668778074,11463808176851330321408799293283845019478172777,664272391165903889725302217531119676826730,93911516584716244396874191460179413907821773857900,81087938364829725631864089626882385006,5441882780582800120676116861285351378241004655,20852545597975061266042681620735100,33797732176031713469568,31879811257309774587009,34093060229597429736578,31436548934596890371203,302267762221753456221332612,170825270800106613611586999353240593542,276876482852898336198141063,280504588657459513487664264,379611415068972046080713865,2377078224825045939800417772682,11463808176851005783040845797647588561482425483,1188397414584053255788393745179087797776644675943965838,1125538959913269786728155840436279408105926494757102735,3050430551729400572706068669584,769323143862082609651645764112153102692782206289224861,467374922681456003061764978784108262390162481548254323122542617761,684581524247855206473164282091665812832343126003469663545343124661,2545476757564846640215824540860,2545476757564846640215824540861,422939871096774137422660778512264748176797105446796263482452485310,1257849847316485728441354593474,2545476757564846640215824540867,3464723424026073394755760629376344688414083309688862054581440600777926,10214966463680302749065745340443648791373030601,93911516584724886164213895344226016899657125242058,28383378301560155166540079449091392366413484879741598896521358913561208037,625343360184291788955585391516278124722968202169924213076822762726,2545476757564846640215824540903,2545476757564846640215824540904,1140486101106240302455763824772623824747463123833693446,310729357443245329650033927,1399393307640694661087553937739760086164744,3783299521305122719464814519562,104510035373382395821664052612957919237990045492498,290166991149266464848520472,2515798845737099586736362104089,280504588423245939216590107,2545482806917248063717466711326,36454819997761696736548,298638475717465376837379369,304684728399037254392522033,769331549593295474437547756035708655064987796309386550,20852585250742682459591769622848824,305892030851352330064143673,20852545597974027996150981029537082,2545503358655929295438456825148,170824053736688153544194491485987022141,1399390646587692957791861764027772450514249,20852634768347943638010245867382091,625343360184291788955496172199271690228874521205110732388191839565,291385806531778500171703633,6302382016124068519976431323495988299272230514022537504104,1677075682668208464557948565369922405442923,11463966103761820548345948702233189408085648753,11463966103761820548345948702233189408085648754,1399405270692537883091066362477553284294010,6302382016124380752208552073771106394565846136668078745017,9220415156319120205701706879015564851180995653546187302333,272037975254912675455837631,92816416120229103961418740948915653890689425089995,1047162826995466270776348659861111793911612642794701005811292346658342805247307666732224226775,15603942081264980301257611917833113855362187348471454260926865152307155736784979535359]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7053513903775826105981773130311420088875074652779755726790976457091672143019580629261991103924533102004031014586150537505632658788594687279081186862681875622847311409596940374167306041524879060152358626413394137080973324463861355195418017115453683153884990823642802641495681899661737376501356379158976755152122825044694775002841188195418236055724103568460574734285237959224952504916452806969732894087916360488769402956285375810563221214416263549807832999944987251193318606853779377185368530125793471773636873786249094350518224428702574621306612385872313961803740898325380458573293417602328814409370030481255433760532097584047974791168966661685689974260287074970702064275427897636220153839895602390739572538989813518511573108711634187438065565051527201961179794491663049299164084819564089373930113732078401107962937506492453481658537079308523472761311916877849259464092756611929019422138332416215273493847384659658206587454267826092783327160184966393166070942130302207942770606080041004186801975182238285953613118103128653942048654430246064172505298316681420389007705977012184887740045678421490222911350901876656056818282153042826314300837435133166580474195462410992627127089518533671872042479543501318793736804259773064032420934425593359301027877417989414680155261879355160453526892009881650836567766729331688947036980008306424732431406904302192709673719937688344795243567013753654723558619880409971051606375160633111929891421923590027652337997258014973691271466407498498217650471418122667714693095678876252836614369487325513796814974866921183399438590401972253571626757168415798068695787739368843841144498605265058188471697992498583242803362842259677167819702177668005193238512007477059755702085611147241106786850984117572849710518727439521538554540286268543088256283679221406131271946364140816937661933747728921572957810977642392767903603812515361047568595520920881653194857047059184430148816029298118715715883465696964078573189288073976455875731618524508976970710491798165172075681068656357981470724000752481313956871222109492295952341848845937176934787536448699744123482445315117775462925807759612022529308373841023190261933409928711209712760307692722973334510036131413152948446026073715847621971364596293183761166900728181504214532451632746056432942719626903965423944461613656485194260319875564573508051237574565723944057434268083704256005207072709282418949803246422052297717971833341871788013049794807801124479151604912049831577827101265240584895602715206515252314703213491387993710912208873839304105988473782719558215813378482487112843405551130637502246289598684557595267519364706496786548950025686038664486596103623002949408168831216148002506412334530195697888909422559673032955288256861094448024162038035188796851408831354401060410540489480928414033050644524880177610702802368370316782437413353914197777032844808711329760792837851885025457613078110335090619312983162608054868896754555544331692941318895952987657364061274906369795871111207793437861751732476574302605752297779746784193733461696789866928126336359351242331974669400691166011587962519808237744096527307039400713189863723759113333731657306191953449624734603152307063074738915315813163054214175559248)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769333742202683197291083016817762011055401138923251410,2545487642620598588624296486611,20852595154266539112076837595391701,170824784061928900086845141744103204567,93912453390306954099939132607016218501256230479576,272037975092747905303881435,51628402233492936697102147808002650591119031383051665412859613,516745885336236150657057811443622097232570750359254272879188125417,1399393307640496584641214836134209201383152,307104351286267039396144881,769328625920824225457545855230627328699895978732726045,11463889865887526057029171371834856427242858397,769333011407224927156415086455475671645811805441206219,28383216541880153660510869652470385775281313285795550589541824460995078104,64487365409792031450987195762037162112128274406452557230236473265705566356703499551494236475713216522747518953471]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7837455633707759420088628631509392361970677425318429367086075723180869670127807363902077414780671213024548638787105847131476718566723493595315879000117926756580583416399355936806552140446819799941661831217771257806252895996366019768339910415624236283410909308770781806083356643838142981247479483327575149245683051234656589185112640720699520233910845039866258676222115557171478343001857397101529106093004508797836924570971410656414309790058727305475575875744760438879065435087899053041632121210888027275336006671100132061638883345004225986763695270165515330988558236805140421078236812620574893177266085137046400597821777198411756047206781871821365696670334227343096317163974818793421799098719093604604086446419668418972197722331511390582359155042325606760567292448945761335147356511258183488825444454147606421260918127462665375896797675852190863268860011295200070293609919237984949190598306560500480656846963333165649777455993980590582864088386284897900249474826887222001229309272926967446377075283802879273848958235788802074228615630990117907671201794914764636180874883079457518108770378748337575222761277045066977609319624721846956874588834511381304600450620494316944579846345583509829337456662857416283039546977610497850191580173816557159625278806356497662814929775220016990301713825215628839780657959766467993464146312310774904941170928185404613390728745288982857926078480900454575297631741453662720900829703888007334220379887675314876896901236152951159364121026631190268479359165186609516789737968042154880678569353522608288058062398889717325494899723379681013937606512830979588468323817996997763127145394169006399929521803024729701350875347336373065633763545279979396636279160921301737884689676730552138233793618065770773857765729869139938529207198949893924496218523153870646743139675750866808118657111393543878293893980792919099766826306176737435108339486781584375860317101979009471960691100599104326436058544973559070793884570489393277386445222639166482208756511174694560547016431483860756403615095388801136453985419165769399210155717510459722583358917456802952534394065716566154374178809686014926028193040325414391431230768874116780606394885685226010965019851794038445372763654816455322981057722660535403127108356559479032890331963360195720904438120872869747170329995303579401652896780037577590620124837233339008152652322456879933997887151920157720050082031168990309059383173930055031797643110997478727336823464331933535046554180923366711700898899504527847188273556936148838257876193296825696934261574544471655956486674437495767626817536475350306203358481411809396478438073160944478198948029953494846673275864716479417162905520819670729129320049725196066486857264492921901225692926879623186708977673488754555261734676914369934138057099202065006811251028501094588149335801797818335692)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28383324406356622849455267242851533684623496723974683299052944475842979899,6302340103543392054944227312896087619454828326625801054296,11463889865887526056998945716794517981680806133,769328625920824230110087021350227163957861549291252210,258613361357962479548457578841784699021764555135473980216563680196904900779928347533077562583541094792525894316068474187409959423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 106428443130001184118406659544778934959291707603023830805656135303169255598338767290630622528639297426281104454000316546366056543814764852158026398757906624837163485635314651778841126686331929544245524268957975245293103158602996220454170514900544555096838591288090637328148297762711630652295928229035838771830889129791986236571412838877796945982967017885972616025987001706448788982561226313921380007646265653054882585361303776340626054642760863179548398079045411692150843778500249147042195957820216691105943677100785842738219484383367149731865645878272027245505342727841192876475653631050076778602910398140932492023641868247026546160817967031432167891440897642154576814333275795942745953517811402249692543590501879887464916019197518887856530741781702697498976788197200868777298782878520627905926917931033562002205384612539354696690497866141609959451160189135356791117825621812204617993758687450492892275962711432975984694629575395624812076928590400734504281031622272044024393963423978289574747776657477454648221989248003946086682130901403229641511505582873285138242430655920039283409075122028739648282895394170033117814750921206954026004892013036464495885704284183525809881848129767482631408314763227234526530828968633968263623474498313426766251780177087612921003893872811090442940460935744440660135109035954968859918139508361455593350218708523201590691535690863530691352789869472052499191126536521496514674924704186068248881642526196707479040539238302476942969032371199081791873199791869556319354095304739787177766830953403326180882464273470179693218399892926009214633207351189009398157001907782972369190130643005207367772651575766085203875397849896249702074311657723114848842504755299501607176573276402610849825326975556824177720761413294352713179543167924013144855260788670154038198636387722625622210051567473718126353261532494499265333717689309388800018199708134277448096017836825205720546047239963270063618479862250662632961374589221701901631401581705531963108228364210586467062557217386443360661956414005233052826361758668210559401885439771113107470218224185734743682900966750973859160473601112297193022289306488901732179860811305143626135500152151772434418600201008000908962288082965094332468610543873962870708797710070307906172406810840844464634207956944574122170335200178242324919973701059784100749789210143723387128866975314629849145113645889134220000838326468881954983208753229157861832893188812946354862824963582383544679598980197264746420918665624132596468117415970042568762432925049440229678525938696898299516583215399243759645534262876545371240721588146253555927181053101412739356778275053981357087830974669152132244154690805986388299183053017949786369423176274580815413650409035683537415275983966180646156339350071759003190298173)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [170825270800106615677460131241106778860,1399397960506745872215604377526660157156125,170825270800106615677514271207885548394,93912810327475976231821657325206192468855252069227,11463889865887526057014662343466039617315056554,2377102405112649988619198016433,70273907710092247269209384216040563426772152192232230341511739809866403417291092773408750536244210687]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 14530285788247950298969930788245799094908952478410886978501470127182500805590117783318818322386028700835489722677125858747646880839792678082330088549490214153695258828670269543748823048796739681836839341277883862221299802297384803440475061818093520277505945369689998520553427967106567938462233185208213024775791039665367129882400414405609325087685381648486724993658938619661081196805025871989945054315769430072982598079716209674380916065566763474413555082424604838019840585273065219402506534855323442344315685525411536259680674309214150969130791883560806644686253406877423231327946305588088307253221002835197131701212788635227784817530179143156520035161976818258636446869227157944096414806446641388031415411187865306945661615077944833222193485791298803250047826191112119415725570149876653998317713983347942873006882561964511545807264138260938598135293174789964144547189758469564849930196254664818834896753010425902760132337082441506582416948226446381227403714054905004837986792914955259061320289163429923247104700649690985974196234499008372715875448396769043896718081087398030029757438345255534179404698610108573248345488631413447573388866253728479149285882763722572585913347036493571748806227608513628975364848207544676232951466025681879500119803625178679307313098602940435925704818228746738043864480312838964472161875015007972086109479717256105364972720481051297135615311515336267207740672585308399385744202406935522498501779551249723677514550906114741108089811431675012496721676595492957198441891836463711560260230526996529244011749051901691824996079514862873428147198251123251118581181913087334793574398412964129030675373413610511106398602263106469574603759077761272114087856041625513159028280372713941582058272926805057431476045563896852062051659082089917285100502841186894486363989981794310550403743283489897675700069760141587344215255129800060882214488230955711826096360119816659960505237938966368594467200328628338273715083563452602614553470435059059572634710728397222884471691431587868828541638376114160713435915126228314314530842826329732824424751188500447660086768906301008298430735499594360673695865474213061932940870691063043018699829063000305207545794928872159283753952706137264795710521977936007730499773021430898030281899693656944634846977538333435607126553403469317560965784220514307088278760204121841139918107485089313633751737561273706061983135414799610769017576919204426895666491421828236964423067906165692211873491162023865345549182443022375658334729461739340838349077299426646802939791265358373581815867987173090512067765464568346888847835919611607022265842621880184807501018433509629600447710343968008919208187116332130899466139173446765542746166052381102402054607388819187147299484049042684655418700169199033986390329582036607568800)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [310727143257473750557797758]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 383 s14 11264 (Replay.Compact.unpack 383 11264 34542254500929799228114514984598184481921808910721548204876071812131734419303799181086003130828049091206499804452119493158801590545684233049705088988775262180160349271637813850105190609438050486793581534908067821358327319748495061234970457533193302486148723470447682068355411221799773701327366908714106589290899328664720706140701143039435651991058969806892212118163335132291896351330571136967718201350120388293330290881237196188387587254924983953258028903993557372524502653139564671517144514864157735198177301535167688365052884586301908151154767377044113283464024374385756690645192712868540030097077137292567572233729596844509276502730461225770639600913928760003076455889989231448191344224417652926816422731226312246794945451535785379388767957948871340781242927177959516095420777384090100851511018623916270091888890158990175104618263462193329936629300632091080442774049107679128105024424514819631734879274639823905073245743193849084273227181188541726482770369503235216402132212678540824607605215903738951679519735618045936590977270938843165953273828951586282652886533682525750033065219634114383294248873081546706233035172944236541677042569187948878873737898759849687395220360967675677164800188101722145915778841608421760153593493066446928262658243609752981183048766163591993369002951445905258956071608789507920319465526307157562506949001523419317179388064939966139440801977902972750197107675070528721554348552093246391081860050738172859875990035352275531522648995120503916218916595843300525822084742122749491571973491711895944508705842296049357232757283034621215474954136890295770379115970048541910136359406657751610431750379520088810440543008770346801423051685464128032695765322354823855346719875683437950734136062307102300830628771512800099576065756158101004073564686685585823639756348106212352311488538545707266391520981816753833912115333688352332800655344536973258547513890804146862277991875152472966160750865680457650706740254487108741074955136088487834361392500463927328700683575656958306050751332269182764067995073009230118235236733719438612895928356)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194009713041901478371450862925872541066542369999163842625536 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11646
  rw [show get s15 11646 = 231584178528552284194009713041901478371450862925872541066542369999163842625536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284194009713041901478371450862925872541066542369999163842625536 : Nat).testBit i → i=112 ∨ i=156 ∨ i=183 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194009713041901478371450862925872541066542369999163842625536 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194009713041901478371450862925872541066542369999163842625536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194009713041901478371450862925872541066542369999163842625536 : Nat).testBit i.val → i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
