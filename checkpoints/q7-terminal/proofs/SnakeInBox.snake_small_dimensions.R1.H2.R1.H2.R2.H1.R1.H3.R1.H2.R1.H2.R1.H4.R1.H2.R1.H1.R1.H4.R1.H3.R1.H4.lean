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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 22541666230281) (leaf 84122371432581)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 25840603766799)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 114910844559501) (leaf 6493974569610265067656))) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (.fork (leaf 46730922074131) (leaf 46732801122323))) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 117110136283283)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 100615582834835)))) (.fork (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782210711)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120407060603027)))) (.fork (.fork (leaf 120409073885339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (leaf 1286173) (.fork (leaf 88521223397517) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022437905) (.fork (leaf 106113677910173) (leaf 123705863954589)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 123708011454623))) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124806046703747))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627))))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589)))))) (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526037914533249156) (leaf 1368103))) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 100617059377319)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))))) (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130304812884139) (.fork (leaf 130304007577765) (leaf 130304007577741)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 61026184060971)) (.fork (leaf 97318524510375) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 26941189333009))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 8855234388183685070992)))))) (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878437923)))) (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002857885867424645268) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 66524279021593) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860085) (leaf 68723570860077)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (leaf 106115557187741) (.fork (leaf 103916399665309) (leaf 103916399599773)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 1564735)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (leaf 69823216607263) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309471) (.fork (leaf 105015911243935) (leaf 105015642808479))) (.fork (leaf 141300197695665) (.fork (leaf 7121298999747529801888) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 70))) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 44535120453641))) (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 128106595147973)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13758980235))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59929625469003)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130305886871693) (.fork (leaf 52232104534087) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 119311441649815)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (leaf 121510733373595) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 123709890977949)))) (.fork (.fork (leaf 121510733455517) (.fork (leaf 123709890928797) (leaf 123709890863261))) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 141302345474257) (leaf 141302345474209))) (.fork (leaf 8302034753247350751392) (.fork (leaf 63228831637603) (leaf 63228697403427)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 1876069) (leaf 59930162520133)))) (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 66527500754985) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744))) (.fork (leaf 128108608659625) (.fork (leaf 132506789388457) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 131407546245323)))) (.fork (.fork (leaf 130307900137643) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 68726792478765)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 110016382146554406048989228) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900350637) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (leaf 130307497500845) (.fork (leaf 9298240007368016167116) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 9372026984762366017742) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315699) (leaf 16309313747)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))))) (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320629) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (leaf 66528440377431) (.fork (leaf 69826975260759) (leaf 136905775538359)))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 69827377979507) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 141304358772929) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3408145) (leaf 3358995)))))) (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3408169) (leaf 3457321)))) (.fork (.fork (leaf 3326251) (.fork (leaf 3457325) (leaf 3375413))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567))) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3391829))) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3318163)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (leaf 3539301) (.fork (leaf 3178857) (leaf 3309929))) (.fork (leaf 3309933) (.fork (leaf 3244399) (leaf 3309935)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 67)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 12483387450) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 131951059927056) (leaf 92369177608216))) (.fork (leaf 98966247473176) (.fork (leaf 102264782405656) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 131951999451166) (.fork (leaf 98967321215016) (leaf 102265856147496)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (leaf 131952938975276) (.fork (leaf 131953073193006) (leaf 102266661453876)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 139650057355316) (leaf 116560715481146)))) (.fork (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026))) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (leaf 139654083887216) (.fork (leaf 138555109113976) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨(m.upC 31 1 [27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464439810,43759407107,43759800326,81369497767946,151742536912907,327691245096972,362875617185805,327692318838798,362876690927631,362878838411280,433251877556241,59379265671186,94567933251604,367281180872725,376077273894934,376077810765847,499224186818584,62015180826,53959954459,62015639580,57718050845,230917039886368,178140479787041,459649822396451,442056560644133,512430675628070,512426378563623,63089512491,178141553659951,204529834561584,239718501879857,450852653797426,521227842523187,486039173369908,521223545458741,25503961143,29798928441,208931102887994,477245765029947,208932176760892,204533591281725,486042931925054,244119770468415,543221297156160,512434432610369,525628572143682,244120844341315,525630184984645,521231599505478,552017925083207,33021399113,31410196554,31409672267,33021464653,31947067470,31946543183,31945494608,33020809297,33019236435,26577834068,26576785493,22281818198,66311589975,67385331800,65774129241,65773604954,65772556379,67385397340,66311000157,66310475870,66309427295,67384741984,67383169121,60941766754,60940718179,56645750884,302267762492004626020765797,274910391472230,266113223659624,266113222611049,274909317206122,274909316681835,274909315633260,257312835670125,257312834621550,257308539654255,547622563254384,538822176313457,538822175264882,538817880297587,279308438048884,266113761120373,266113760596086,279307900129399,547623100190840,543220758712441,543216463745146,279309511921787,274910926442620,279308972953725,560818313597054,552017925607551,552013630640256,4107749085576597634,30507002302834934255472677865918595,290175846595386509626740869,295012731564574974149791879,2476109802223759500190707257480,3367337155829698736959615799435,36780085392,38390698130,40538181780,44833149078,129756600832159,116561923903648,116561923379361,129756063436962,129756062912675,402469848453284,411265941475493,398071264546982,398071264022695,411266478346408,402469311058089,402469310533802,411265404080299,411265403556012,191337842970799,200133935993008,186939257491633,472847183614130,481643276636339,468448598134964,481642737668278,226526510551223,222127925072056,508035851194553,516831944216762,503637265715387,101210296509,2476167837747515523381427867838,110874169535,111947714756,111947911366,110876397767,3733767402735228284338795843784,473913975381508598435877067,494455678061052546466844877,2139382855178826834701491671246,113021456591,2337464144601039569515252420816,102823137494,113023684825,102284234970,297423793991242605182685404,28042366043830084112606,229723062631056051436032223,478750269027835068952154338,113022505189,27747218134252147839207,470287788290532664729211115,470277161668759962972721391,67797605706495997883648211980384342259,28484961770008722477301,233350725533615477018628343,27009186215327559356664,461828407236833154376339705,111948763387,3050424501049752422387882791169,111950074114,102284038405,3773381483992414502928971337990,3525797111177821447951515521290,1911609144309572040648746340619,284125610047548079492993293,3723878399419406515654096589070,302259054529800367040696593,297430878405763610013012242,3773381483992360453135567819028,114094805269,3763492480381408740881655828758,24989077542822864908519858592583961,70456386216624323759461067773664432413,372358007887384040822149407,479948568225676996370370849,3050424501049644322790874190115,297423793991242607867564325,24989077512599129068293976579412262,479958604479581744309408040,70457359891139638563532955323616923948,116242682158,3773381483992360453135567294767,1911609144309554032844085170481,1911609144309572047243131654453,302259497341767518455140662,19797899912666431536179420566294840,101209379137,276871759909884336914338115,1911609144309427916661356007748,3723878398533908723922275438918,3723878398533908688737902825800,116242878793,295006385145928715806052683,1911606725867618993227567108428,1911609144309554043844301951309,2416692306967892101700038824272,3763492480676610742045980365137,2436495720376259463445486866772,115169988949,84567298391,696981374102783336583550534367036677165400,85080734083956028483959120700346536282,3367345621852282965716307153243,24989077542822864962569651996103004,2337507665930509660763399033181,3783299521305122734857977958750,24015403004543193405159708329283936,302259497341767517918794081,461828554846790343225610594,1822468994867658184605565194595,24015403004543193405155310282772836,3723878399419406482655862362469,372366714822651027402133862,116241764711,34831632655246777520489,3050424501049698372594478256492,111949287789,2466271563903663596975080739182,18824344290380910050531342291865969,297428516934256594264887667,489630011036498777707057534,3723878399124258614864468775297,9317956058027188911068416241286539404453251273538647953801,32470161148251430588811,2228553225847625515833628430733,454574999821002989960434064,2228553227175809090343743525265,2179007819572186580172700782994,277154422952952319776017004200585204121,114096771482,84416120135592052156078966266611765659,35420667275173707649437,2476109802223759500190170059166,2545476756826886822871376990624,34684040540910610682274,3773371812585659403318149386664,696982703574187872805471228387572096930220,23909772878986988360109,32321614270791040504239,3783299521305050712447506158005,696982703574187872805471228394173193687478,34240472037204135481784,3763492480676610709047746138553,470287197922664710911758779,295012731564574974148907453,680637185043761743939122031412482794525118,30506011840789780536690616122511807,276872497779647279658537410,15659872394787220599591808007344582,170826406615080693111725665062105911752,170826406763652843000556674305909854665,170825270800125961590419781369227383242,20852595154266096137973493130596811,33945143970446965805516,34535439789602838221261,34535655962384952005070,31583672463447323906511,29517817253581004345808,31436639013189729227217,302259202175839138057458130,442483380261475680100225491,285340291935918021595533780,372364058473490014717514197,379621450313938522672107990,257528946796054668970463703,279289906697023172663087576,1257898213499503969488221245913,1267801729533547841065361478106,3109856503562975099229216084443,30911660032861337989466484223644124,35049271596843900279592537636475357,236630168396478300677392952305434890718,493256788495342665231176159,4090253029095270880087980478945,113023029730,475112864947218479671546340,475123491568991181428036070,489630601404366731524510184,20852634768347943638010248283296233,20852634768347943638010246135812586,20852634768347943638010242377716203,20852634768347943638010250430779884,20852634768347943638010244525199853,20852634768347943638010245062070766,20852634768347943638010252578263535,170824784022306354282580022106448007664,20852694200351194982689012337611249,30255578934535570723314,34682797512225863111155,2545476757565062839389170176502,2545476757564774578226692887033,2545476757565062808602844598780,299849023030893115283378686,295011403236843491831714303]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 34283607979435372996424731006087638075195047024719978391973524530249824541738240395295592454000262732134949737871012898981524251312044655324968201957721437129352380110377217913760975358982059478934366710540497663397139588282497146687652436162030647998374432686136181744963122762465200379290225378643957557428750628764793992858741300830365480193748954359946505981580337134667605890309892974177978713316192666118567056073362369888305591766252092106719454442145478127593319422920411428554160769574837285151991923245668863389718909496989284720539902449980660177661217265095737201658321512330215368762488917951194596145181657889183958301583950076196485791982936625547650052917689469560722704733409284458361196883107692387815319011413588924457144075570847216213250346634219810460382263395677513722898767548590768547938505584104639181478010706928448391782245530503653862715971475858751065615378404272201874211067330842423878660011439773195985620886002913865744223563701767539433943320119838758199517227079697531655322830466129014402997570778300881356127180520106156899657429368925113983594062243014476525808183817523090817183045906153356086015747420003725290620526949472718914545613537850869202818720161712634959870124013625241556271772220840813565744463276054486272248477282801398185147880715230955549937654350356693902084260559734224539483388462234044312811695873040527154462088432628951139274959043461884508735983001628013769645499522243384765585879785655576597067279089628907779735080742359440537733194778868057381331362366279778369081267282226421726863328334276651891184728170919235051041237204021042661130707215580427282055387803923837020033069225150152397524060270703469747170151114306452863498809893766885861699144349771830556820077766445156968637883286910315169740326471940675842691836188508041845062838291704360480271486144313381781521846015550668247540986700456374721365404863610877548299963032994473934962278635254332254021679729956252648675592782365940215436925844320733117473077249033214003634618337657714190329612604845309841306076637497509653187080782422188802155171786331728879169460362479316567184764461985590431553672063160927630486157679139055707571150259820554868072603974832634627178140628577055163950202054498897030787255929719049351063923505109619101851841498054792464233062919215882735773507592370393032288607625319283219799683037073722664431283839586481744358730091512302499779160479015991013614471787658090675859295945205165280414424901899189134336940905946396611253775513050901010690695089776428686461799123558968752747837331838728778965010150962475349762792287354654294622037988981406906352081379024977165211664354450593481632358874062750861261687600030876048916982007765201698866447952143572024087994287537714502882582377726157679864618047987548677702319447981896125955839687867959626225815751452298729765103423156194693788937996543874925775593844036951127936158936563172588380058543036039742757196067036817830381235488288699364160079922623834451217816242238900639394868940644092631018718270716911455617713915687175221903348543258964896243748612000992526858113904025778130010555240477651349846229371442312072697616933302046124875189944441793650014933034072399202679151135279604129265379816898754514799929725020288368913320316098031963447856458851401768742805444807656054236122922773568118769005234160956709047759831055038421315592888261694672322200233526335480373961622296248329785184176489530204544640241729910683033304390203682055022833613915260963254909832653345682808425523963776261653095719098650094878248733143638602678777634783014259747024008352826616332371245757402570998748491803835498848315246082873636717280260544573633100810007970807938446878972323264465727510560932057011116149801497323828635356565119401013995057736532069372923029638281025308843807777886875115004649546463667689282701293603750213023437804367377492157872032004168758846926448556946250506222924474132251886334475102134499620686742396248469604799814078467937076730700597956607485423338396071183467015296413603518385034275676649177493035408258325530872218990440561672851099719766146311178968985746753951929364823221467960292396119517643624864153730555548374946848284973115535948911698133939437957205584095805354066043327499395115229383692486329321100718911292185731835193104759877265751946754407624868866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30831778316589461103425851427262986,2179007819572222628763344966155,27156778182317086839309,11463868093800165593079918393850419727891436048,2476109802223759500195002421777,264782796933714012697235987,2238410805652345438235759317525,411048357058066173695496730,277154422952952319775224271699651990046,2179022327420179975438831587938,24015403004543045831202720606360166,10385851615280202687426567234556526,279289906678997778231399030,24795162489736195117692,34535493832798366831229,20852634768348386359868017312535166,2337458098201018016701543387775,2228553227175809090344280789632,317309547632615659758158690172641915485339541842367110,11463857198782492246216330556394377378765738634,93911516731772068754780549636427230258927599358603,380168002392596665094567311982422365111180523290694290,170824702932290484889507286037713916564,295011108088942715088802455,11463878976851784656315729336719256172566680219,295012731672674566862410396,1350402617231220314772453588674158735266474,302259054529806964110561963,170824784022289427697179385502109274811,696978714186309683797953633063040772674237,20852763514109372788231844142781119,34831632655242214118081,2179001774795568621825156584134,286547741313379242513240783,3109856503562993133419739550422,28042438110221288936172,227305653569578170133058285,20852664483745623035465074260579056,31879811277092125315828,209169109619915558012523255,285334978570979689565917945,1399398625283003041502753832489815236940541,264782796933714014039347967,2228553227175538874366101295873,259947093583189105867264771,1399400618394631877348718849049286241948420,276876482852898333780480773,461828554846816746537980679,2357324384901914691888170341128,272038565550731833475994377,3050424501049752422387882267402,290175846667452899757822732,3109856503120091105275994411789,3060338901548675894280029442830,3050356800613450082206221505307,3050424501049698372593137062685,3050424501049698372587767829280,18243686561005654557808087485114705637470835493,3423140386208715559,20852595154266538733642511663239984,17525824341162468728607610947965760,261155133526676654541411138,222466703393909317098967876,233349840089919731243094853,170826406763652843000466531937638945606,20852803128191220216219797592478536,769327164419186899207574772946403448584591491965915979,299849025120701883803276110,28485195987994196284243,85080896432393560500852723380489982804,276872497851704879334331221,3050435381382074904257051628374,37930559479659202351959,170824053538580265687518522429513667417,44214974365898902536844484252674918008472383722331,2416735833167915194939288621916,44214974365894249751705042562472903095274088567647,3050387024349290319090063020896,302264220284781517201019746,2228552017807249618943145874277,2377054043947056028433671000936,36159095574643086365548,295005647204103770776638317,295010370201167567222084462,74445774203715786664649797383481398133,33797732162838648165242,227304768017763046341251964,272040779520321841877619582,3723878398533872664338930373504,67797524626382444011397843746247807874,459410703171492704633394052,2327604145616478826740408554374,264782501767774641478079368,2268154009510857614275298366346,19959713518990767974763075358462859,1260165177169609706096111527340017896493736958324052879,20852634768348386161661255733482386,243021246520722781740602260,2297850062753755709945628726166,1911609144309572031850236908439,2228525421439308221874971841434,33797822254624552358812,1677071026637774456877597154626454841758623,85080734083975374691255843334925357984,924931777783629687219590047155542843048823326352020403,227305210955804592599897013,1911606725867474862646596965303,22717170333583424771511195684869049,247857539806734889492550588,27585225980556892053241351174394813,3882326258719940343936451810239,33945143977044304171970,20852624870873291704896502248248261,170824053538580264359262877129878541254,27156868263103848158151,459410703171512495842431944,302264220284781502705275849,297430878387744801109087178,233350725605710460357809099,272040630973543352835118028,272040041236183747312161741,276872497851709278186279887,459410703171527889005482962,297424236767143568129856467,259946208121428378947195862,454574999820965605759783895,411053227052551430178739162,2268178192159897108293098443739,1267801730861713414372449489884,2337507670653596717376547754973,3367328694677325181649181905886,1399405271585241242907642185949173966705631,2446459694656197445091262075872,3050430545678850488933465330657,1399390648697727183111279426958666388476898,11463911643959009046612063147967635953838199779,11463808181504115153813553130651831268338570214,3050387024349236258299932611559,4090256657200985375872209490922,10304702164989264179202262459257835,10385831803404904617226887637537772,33831970449157917228006705197618157,10385792185693475230774514389128174,33832128924828120053757393903424495,93911828969441394674494560558167683941328513143792,15254224202714187119042071851078648,85080896432395979681468193672747455481,85080896432395979681468187071650698234,277154422972770233947747054236986676219,1241490983080968519200789682732888321463292,1248192555934793988723529972610682611881254232887858173,19797493857452180447135683181745151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 130273040815111196713098511033477675816265093724031710841299290509204450603511166283821061235146943792022994883821699729052797237315919834939452955450039784470401353870214630922715976072086021426767221637833063453640150000330641518636078993461226832864873368753898496808918011410299035846308836539098844131155004742540249747309825190850619922161583468480940793333497555509355442620359463459642491648268459244717841025323948620658074833299313999328775287803159215304930838306192023890524162931984860616897398973528860915481976735859849948713693444195087388639268689950345950721930310801316606887713104263255344876720213709537025433221001075040128507802791599028942005363646350572749165267144573229155855883057046908144064782902092947633494754231389624672505122532195908075010816703406212443124842594876585193062684925219830569536772125586218325341101106327657521427995301889290684604495630689397728580637238874317973727562243576883008312141252612913985806825431277185417345054904049857713312871591092041889560481300476861843194844664790862075979241660235891788734433293450339617797767073857296529003387768319124658832359245704691399939570811900440994073479413921211543405709299546673430326862456362007535323859091364547393378671162255385668373420934783969308488120761177457270808827365950924424450270872295326504736423151111711087313254321753411401426281578740487966945204122062279637472208891584432866698366881367758732351419056783697582918357319408148825746048912516488016480231148096927640457965250602878990675503372330801384196989948957607538811617512493062933752744755771626463107105644018941234190234025823663428752029926200438867246323961002686458203061163521134691144412592656601481859748000298689494874035335589292565193815557842817010908349868978659391208331856715954364869433043848217706172576855628051686868187090226654143486754992616908043974875987191377960682723853616765700433392493671366983338379023674602696197879901305604638541721326498387850943872863001436881789035774173182074501527974591525620562019581336550091537251793464392105127602427091882633088479231155030953930356557388063295164943691966775692791789174370444299476750645994574350493768144720359855937347484799812158676484197106168897206905444218218835961584863778705669164436403164882290343027445707667920509096814118574465726493289738195344000076984917191082281395756561999617361732358920303290279751283584695795525353747692017959210946391810913515266420990229781441870697710418216823900149854638669948473284355842795102207287954402342095568647916746571342694988589046243926611507534309288942586144602471512630958568756790723676928293978970302736906253778270567737687351438754611648846232343002340141744697473560607088535132035121978375585495889443740040013353019649090938340578471015611177264927368662859539552749572224879824740485515358282962986127789520410280730043213533365810929178432134558810508082412336626487025396632663981512988667742544627534672737775298573180745268611249782384029060125824811749537815785899621810788401218147764438084259717847773879394701636358985711262333314236021379594296167485367324726071085629795984426425729342508490177467034617150207510407204167391668045889636805400569104052201078659638810454395497204453241411672357570742569289395548317694428888797686881934170196845772487279475836945083897568607363071765467370386339012739666949170033204610103654438442143297512744340345303514905326254087426220826951273456568226316582443396100286582635918506190967881875194820763723947181972467073503620858290282416566091765135113881759627981119324229973866106648268151972179212296101171316561)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [28485141944798668985352,93912810283911192959133437932433831370489318609930,1911609143571648241102979339276,696982703574088819461061451322748981089294,253902993706008952314042989545632240657,2047298245255517294055790867933787678577682,430393531643407235837727764,297424236695074984881853463,16308968923225959535192349040284700,11463857198782329986940708350335166971538576414,2337464144601003531920529036319,11463808192802553058555752355642985984195826724,15659882301934459951446084327216165,1911609144309554032847306626086,1911606725719918924455430034471,265992165457110434103039017,299849023337186274900972586,296220033944594922343076910,1197934844983480790348695737090046016689202,11463857198781194172002907841522352820978193460,2052668318163444066229437635533237417284667,170824053538610489866224760849708880956,275666375793045653396034623,33832128924828120053757395245601856,227305653569578170133156936,1822452069906255648387078722634,225993748123297664182642430146966754379,3050356800613450073411470660685,3050424501049698372592063321167,3842681952546502449131768648785,1911606725719864881259901588562,37930559479653025027156,2228539928253725423486414689366,3050406366572054293003138372696,170825027450844143906529888354170311769,1862055270388235384555915580506,2693850619857224027070871639132,1399390646588297158373916708142039740978269,256319723558434733344592990,3050406367162458202950262363232,28883349732136901950712539292800098,1911606725719900918852208071787,93911516584716245370697287382777018376522096055404,261214153717333932868559242545661613165,269189521692043428107279279949030495342,258555697725764101124048823466787738735,261214153717333932869856437587348427888,271847977683613259851789699027904369777,422939871096726239262831544146456462303208677540690748309013468274,686227028805176412515229977486114262541739792918785062160805598323,51628402233492570652545217933497444427612225029085160429261941,84571416874323881431112237338219878828637862599189682142254199,93911516584716245695255455123051173138833594258552,1224313086570641529551060031364613746062938724249048186,51628402233490378400089217590543725500084382197936738869056635,93911516584716245695374311875408937307766253622398,769323143862066267457077931754480917129473093210936448,769323143862077156492981542215060303177688066895844482,290168910709783553533023365,3050387024349344368883466540166,686227028805176408130145191688353560496860186811670780269299963021,2109703727635435256167126373519,769323143862044489385026955472107118563040952152429713,2139382853850607218198875575442,11463808176851005664186511144633351205612426394,411052931922660649335395483,4040782583748739252703300097181,1399396630710753448022388126077926430479518,769327164642390377099826821179898525169540050410017958,302264663042668083249222823,2179031998088632935745348801705,233350430349677102063457452,93911516709993996784933900840794521628458456978605,26714002281350650696878,1881890116753464543982989546679,33797912324418076841144,2179031998088632940144200619193,2337464144601003534117673407674,2228560480287986919146734949564,11062476454305788048421487830757340944226522304,36601583203448168158407,93911516584768090131044162415982288676665117119692,170824053538610491489682363327029187797,285334978318753916881769699,30992789678531565876407684022768873,296214868171627981108352234,2228525421144070220511936746732,2228525420406020304779682419949,15659882301934312215355111972312308,18256080250012371000543558459430168,11463868087816043116966301675646286067345659192,1911601890016640474734555731257,15416453767772203485967539201742141,87698395097166325625917754456977892938018722715020,11463889873200876281313097671529712082883188175,233349692335809961258816977,1306833842785831606872821772137977951688152,51629113488063914401132929093920270249290090625795640075654655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 23187492954118596695870917629040720261459445748459931168968967558389901461189114959750081902103716608645652978330920786097274770822770973974431401660051273632448900165238758708002536917108877683515649709224333776693930945796725267866698748750098120091646897385493954049016407201746961379773314905494046719737559053387958616417041428614765367824304580338280705301309522385443345146382071103143044052933926613101615824211229084090698793693543298204359603813361092776876931773697796763579304712655330231020697778686372569385092545048520211849395547321690280869504718029216633297494105226766530064306567715890382424279803537557239815599036550075081067114769187074627023622887778229799876528215911694652815023232822236836242877791849947279096656938984014096949385338884433857527873986868356687320525847816641688258514862615825217260673319209980060423338888650664008265728956732619062993937443487175738698644751588819394449314525988711885191048094949062103370344532550563079707456501421129539885895402403916871622017982836143605983716330304156915064968774623601137452906127133564120998946532051964192862643254678552593841591484243348115026396476949505995000449301427168437542958167561330921279800426196031367398885790130645756625379776521795504636806626423004170168792918360696573964136177097862436204694364890067639065537579310456142197528106717191433836189553762153201848679531681124784686860597096873553184357005670105270752616411498471961860745676087984228166203428988843823003024071880446436780196353710803414433272252976856584809394984009067317629176647930442224158281486602654243765018956817023766467426603296441365209138745760239533828873011997358621179669888790036981229925166035638920192719335166267933747728296279214009279749211409460338446810127218807440496293985620800806157874623131438102758326687992699805819259440105225840555240448191611512331650600365122322696419076604130279887176108085037205060059142334424204312909480593052873075197460181290660253301553853346514058800622949994209970404906458366529169373609596569105081794003961626532348788524547918451509550615386678666645454613657336828235067324526010586316313040373555065805629140650092324641405804251866313594271483580605516195994867799007935074339705301309910824442130185376485258997784397992948042620894842837121558382749660622922092314051911484441295465617337031313696959886118482728538644029492171719689247686814758033702259046086927617537313564136529198432975839634882724465159724019440910036713451335330723775209467868499300573933845477603345878810057964174825265624709761472453019313233158981737966760525238282404309836508921184836362287435266379094579251067147313825661254902019183914383059359234070070463777596174567147630826950209997956665441935933595373545456063876407261477538961967106751167340130584352419067288718370401230293914493528912152131693489987350521214367073411085288318916868838913317787978563125465246544126405816696636594287159670119183411925508190760696866519394362392767325583346493161324657311720807127899625985946129640336855721039789724041400664189136453004326566067189992205682999033682986515862526059780707644891146486065192029185502359792175600944722888550305463930644991124355441738080635720646267155322981340583253811840858731153210884448)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302295194518046863008382335803059586815572455065204692517,31436548886215157978681,3783299521305122723869572929085,769323143862044489385270314668322054443144739259815486,51628402233491839901764670754328330220339719431404631990933058,6302295194518136065990504793746543418985387841143171061326,30506011840789780536686226666985039,10225579571801072545576542280407462455806622585418210809424,35126762546024131368529,28485141944798668756563,31731696813386354169428,28485033816619727230549,28485069849815329576534,276877220524476501689407063,499298908349729660140623448,372358007833314454061356633,233349692371847553833801306,11463846309746263998350176827922309061572826715,1990840932863155208015122634332,1911605516941799369802299381341,3525799527848742913905338259038,1399390646588257527366517473710125878875743,1881891329073755308344841180768,10385851615280202633383372511417953,30994017786378045936772819428775523,93912007402635544079568703757311831685734868719204,85080896432375420562882314982115382885,7577427277184816598333319347995221416756902254040609658472,83767947852194385579613956787473182198001027562363239478269545,75533640987521073912848815267130822669280607097470309902784106,170824053617845909034675972185349690988,10385831803403871311273408169547374,1911606724244071301171686971068,307103760846097399959525169,1267801731894731082500184086323,149555918778703749344625641970375333736,2179007819572727036320462280579,1399396630710594991699425884953770500560800,93912810283913186801127115306243187081079739127713,2377054044537694143150382389157,170825270800125961590365738173698938791,1938474340153056685617284850987632383629234,30586943388243852785925835039840181,20852545597974323216100563233544118,1285060426521840917223159052494453521684412,2436495720376259463442802513853,51628672075465502169409616681387156136223989397176087312078785,295011107998866309462497218,93911695164956245866553978905895284434111936600007,295005647204103772118816712,1911601889721474546360600401866,299849024039802788860696532,1911601890016730553324172908501,251482546468226288100480983,295006385127916516320352216,166168915966501173867060172761350674393,295005499630151179220654044,15416493386689754300513593473177567,2139382855178826843498389608421,769324972166769016472296835765867615437704323822786534,170824053538605655195999994854346889197,1904765418791585546175554382240016793985692572521285749737018453074339101536688123,6302295194520946351938665368733559650530605059683953154047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 208976311097115250803054909286128515414252159658917441350158534591053193829325106792623504333911787570892885378976849617611272711637932822080417205944237637461462992594879149276674347956011758984888394638309492030038819882566550099806250151007183356454901294736811334956545743796435183387978812127059941510940159745630165550339341309366542007498300777278642902714792309380359451566568739394336955590974353307324519093138980474332074799790395074096445608303703741019155279397939161190487064535058472515701749176081297426078401152599360542361913119045457389606634726346910819818992238069730802180906030454327247822783723788838906968481620336048029271069339068442186539846245570752715033005066863993854236400776278531173517157353305133021419685610303381896516380218995098955567479225147781318435096614110694216858695395232702779245868509273262394055642155868801186160651228245106805972668717731203531217371020963399443385048479580685834491965712347437834499914631140764616520800385662868010923331481668892844204473655659368746884866091582355028677831158757488483293266426610261029391197727920581631471552698027069206072668670410377959575382683703404804942262416232298862881103237809002806348953279739273684595267884894449699238585849966583962307153954732799391754511014466290300056393521036186308444329367043991324900536611335666116014880304056753369039109350715887297006942401300672208356494605511807927217023019614706777548948914145360551091928572197466809615587961119638563235033555534452919697359792115838340559614988678040145441157971123871619540936209360039629320556896633649125704132172280577876740834865154346950048604343716954756042489040682546463819889379572677039553795214476787540362293795249406093794132636917691265836745989181490995611200192839493729396160046058388746378432250840534913952506081143652542841206467411420267598649681649050335654208575421233129671480682237041824026956908709751745426612320005243046347630979890438674207487422600143608129194138628924563689496759742730886503436526235278429081193245248702343510510411413379982254652847683448721650836650208581884794028049544471920611142284132954909464466365513119699866347424770034443902440508813328323522026858614845302014031135309297418706838441824702007193826992001986571627395742724982363518932348465782607271170072097995445412815358469489323286473432090099293700666604447894142880337856944089501261846861056535877165994269094207371768599570028490026265775209616412755944452170302896687570926522606610919435844716677586768177384465932433516869600392642592211634847982065138756532449999865982917132860788167076841085886589595750271585785703236899445913849679271751265447166817604757592324693812437197477739309877116720875361093018494677769297747271682886010742087365496572751297624413473387020322306697427462327808983967353752592190139755554931662060073668210775478584486578838425858016529471105654628274973297823568683064956380122352677239267255499621776606107404904477983986365476421720333254288982191746845352350987037956080822024296438900607131649506455522565756372813604041024908883451906736226754398128680812491620314739105776388219323294994066376580303073259765519262629725690229474803489438832844766816509183018614)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [299849024255975570974480416,20852545597974322963894573972887616,10385831787681637027841510403774539,3723878398533872699523302987852,30587349437412885201626820899018830,302259497341767516307953743,10304702164989264179208858186848336,276877220794718876200474706,153543197137668628560356537483162884185,3723877190198438969443599292509,279289906697023172663285855,279290349526967332749219936,3723878399419406447471489751137,227305653569562776970369122,3109856503562993133414639048804,10304702164989264791711600574503018,276872497851709278186149995,696978715322273208254870365990496103864450,2179031998089119331102979889283,1911609144309554017451727427723,249914336420484756701012544137819101325,75532390375367063584308794002529302408091662374672631584168129,31436729082983253711049,19473024825022397796371179230468311,20852545597974322963894573972461787,1862087914927247936883016472797,3109852876785516261938224765152,372367009952535209028393186,20852545597974027996150971900500195,20852545597974027924023009118394596,1399397959938481831844703657849293083384037,1399397959938481831845589209703998756886758,1399397295324483941807275590736364069853416,1399390646588307053431307622058667315435753,290168320431994189867555050,20852585250742682171291015597922541,20852585250742682243418978380028142,2545476757565116853989072574703,20852644671864568265944540848199920,2545476757565116919959770241265,20852664478905196435646201327917298,2545476757565333053159465425139,2545476757565116906765630707956,20852545612482908502732039442012405,20852545597970485716815292656916726,20852545597974913547966095155402999,20852545597974913475890908931430648,20852545597972552184514704540309753,20852545597970485788890478880889082,20852585250742682171356986295589115,11463857198782492246216328637878930716568721661,93911516731772068754780549634508714812265402341630,33184567588331696759251672244558082,34535493830598265837827,20852664483745623035465057883789572,1399390646588118863573236572115730196470021,11463944319709704469274573042368550717990770951,290175845820747581702445320,1399390648697727183109360911512004191459595,20852545612482908502747432604801292,11463862645959224620994861741098799480874342669,11463829976191921626564242869370160446749153551,1399397959938481831844556083896703406971153,170824053538606865892670967782154049810,1399390647561912246513793187398781433682197,170824053538605656081407681595385977110,170824053538603237344324736798978087191,170825270800106615382474430429357545752,170824946281552954446846335861738838297,20852585250742682495655741884864794,51628672075465502169409616681387156136223989325111881975109916,1399396630710594991699425704796579184384286,15416493386689754300491601089567007,11463911653930815212945801179975610162944022818,170824946281552955332290051399797315876,1399390646587554300043652736396496647493927,1399390646587554296414513589793652329290024,33103437949917090077705435076630825,31561974820039563125485443978893610,32860049034673270032618068061198635,31886493373697989852277397166364974,6302295194517467010957472684181575474383352855185790146864,152373009499923475765832398537531532400218533665074,1260212315236387870179299076471028906533686248101976371,1399390646587554301250807236120121771694388,769323143862044489385026955456384589203748276274338102,11463808176845975062027975253345123363612956984,1399390646587554301252578375867141802170681,112912465291989096974332918941903433398416776665403,11463808176846299580590098079360737160166021436,260549539719441476261678226742848035133,1248239693823373102838008951954143974155154539365931327,11463808176846461839869343373403847336138348865,769323143862066267457077961479549560253909591009794371,1125538959913269786728155840443533996779888132813003077,75532390375367061131210484622134328355703659480578340047722824,76337894647367492385715278445273037221848320372824591770982740,297424236713100378507417955,11463808176845244835853868942979870824608962916,1399390646587554307297798039966622948989285,1257893368645937798705734523239,1399390646587554304879946310674169218865513,170824053538610492965313798433616173419,2139382857244862179753859848558,170824053538589938422439195337488210293,170825270800106613611586999353240590711,265992165457110434102778232,284125610047548080298367354,3763492480381408760679576803707,93912810283905208836944548169184351672032063527292,769327164419186899207574772946403448530519697053325693,1125538959913269786728155840436279408105926494757099902,6302295194518180749157977027344073558781375846990023006593,156867727846904408840717657774124079491,2831225165319055251650466608275518791365988895213951153615922439774703316064049546,170824865151914539544818572117100992909,2545476757564846640215824537998,2545476757564846640215824538000,170824053538614117676701268461550442898,10142403199118309083605799151835540,2545476757564846640215824538005,75533640987521073912843373407959468140150865295630648447768989,1140486101106240302455763824772623824747463123833690547,6302295194518180749157976783955188537664027209988502952373,310729357443245329650031030,3783299521305122719464814516664,170824053736688149706803279418235558329,20852545597974027870032600082422208,2515798845737099586736362101185,34535655960184314304962,2545482806917248063717466708421,304684728399037254392519110,769331549593295474437547756035708802638940385985796555,20852585250742682459591769622845901,1399405270692458651302513013591938415729104,20852545597974027996150981029534161,2545503358655929295438456822227,170824053736688153544194491485987019220,11463808176851005565141631872140837796546517463,51628402233513033772037369654304379952600373613895122271640042,769333742202645083004935464293943884188506900441602549,252573928583581989430317104130395314681,298638475933664552598542844,2545487642620598588624296483325,1862087911828140880508190333438,170824053538603236753830721877179767295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 175914952341498896353647032985425554247563836403864605073634386144197647055902113087664557794926969031985920194849062529032128679543161735754924286372764021285211049846067287152001291102449089791277436114481594909164952037665095719107591482774676280464192257171256102233467769855993796117310819797721679907473138096886967942107781785788666297270762522418510474951873201615786767070277687671098259724549719424965377268998311951918521860004299255582602601304954494015677988264368177815208361104333431727717387748166897346294486083418409190123756782519051034492791861770949854321644398153442034900050402884466861472051365994335564386175526837716065387322629715511274244624293642460396434148926192804596010405580876944387722378693131597393521626375523505637575711068740298827684462422036553044702752192175842912895885807839310160517099163271284151728699671137266926003588618224451057458176123005905094180749114107479338447814384274528658467175444435093408857511754128068871435606033952100128092532545430125707773512576084425154571332716254545890425226003500408077320365580803347597046372910515704025270073568982544197880904867271896516023393772472301119113796424168427667615152199953158123000563519388978260271158602986056208397423039106964521243257070408527605277057073790228128449118666148609633665156094597012378462812641942852367674389657762436787328987173455284866298064350182610891548691116430088727871595973723699987962571097265191016585864667262784182768696791306037871141250250181651456446922390896061633850539751484722979706905432255017350364908312584797739943854144881031106483455965918646575925566489172419644807157211291947698368092199814931521478025108218972539846932535627520940995353893195764182782484224933505010461714068525505917928214326608846218182918760010475844733127663386025046738201103797952123457443423129882987535239068110271309974365469419895779429326480752281740655989542969406292215470086145960321636144601043107935457107742993982144829797477171875133934853078843811028638272052964872373976109375524263571968768984553571871602760415108171968968020474721750354831253630931832725458705135245221506635147715098509648592232853811837187585742826527739494265420083488445075945450863305706874365494599875910930068480231617504994742402490631585514400901153806576926389023967746553325704558870250503676094913855486916815022185108784982087969690234653883059886249872122186313071432870865016274380056539594729169594602654427183110423275060990733460532122539474292025162117016899709737341666272869049344093590874800296153685053878066527018167014044696579467860223809184442806692076301424044730416348006082605012373823842367809994217178653974580108515488263998554753029334649545150133723970669278713189319517503707760497450708579129846316097174704612554514742976838645266507859399174507352358824219310446473110081114576878459290036822984320380527275827860794305983346706671057994718940767559714767433049151332072206292141737089778071327236031849179684225523190371442331077176768198663833351492018973859479380095289980181169655160964175925072965155815773254457664578559331707802403789767821624417511942140519479335690285690206762246725213816461084531396437493136503837274862030015357185816420994209436772525145735686323171603844583468011386855405285640464909663147066985085856381892433195340222601192389514030710803515704448809092705900440623898842101141373685786038752834212660169404305721188332869419375903231645779584748663471987060521099843128889697894160517674367044804288445928053457872859602699102833929906371615563436297975212635353271495389915645673846592243168)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [170824053538580265982666442996658346501,9220262496993049454493467361159806628611809777624877931036,302259497341767511475591712,290167876592982002906995233,2545487642620652607620905441827,51628966332565721305844876829484782758358994590588459149138512,618761341955006964786965514789371792781650574621858628275944036951,6302364054268455106789851792392983239673899481890746571366,11463933432002298153006253762178541427273538237,1399397960506745872215604377526660157151941,170825838747228289235477105286609115846,9220415159609506092877053131760596513416605064285758724807,11463922532994750536449934899506878779819039432,11463808184162571145389430833615014240988830410,6302307178834996935213467767079870930349112673590301825745,769333742202645083004935464293943884188506889432865490,2337507670653596717378963675859,6302358066496246962093889814545901646348031956338012068565,87696521551450067233959089525865696577961339788076,1399400618394473395633443554734979296369609,93912185781350613864850985499433826090587246107647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 997040510536022176241662842287667544778166248108015783052731853425686525250800032544601421374076447154288456886033055741473482799606441505605086148233899556419099376614795633423562893255471125078764246594243697043132484511967482971425875709288522794607966730664916541459590420322095901357525061113449220318704378476179396431579747609162259558237513006001120136278981630010351120097179132719435302512366458203141880807849598233602772270525827178049726372401480829107940508417280635665411714317916334280679238637023849153218717494411848494798199545647613210728468754157208665494692026696325509106368749782076578465066567358563238573634313953732198793955508453562339815017324832515219918804147960188918262863891748220053567058983243712120185459014392515669791683974794467173259892318945298661029397475738573613472867741924840312406700941125909268744003514289804176479396421727490126637025198657930310666292097194098050273735218603294013974062210721908365086599343936750618096221655004374571701727005161556209835157833406308542949117723756332471590400772634393584640412579045684890508299074018352646684340424810166393551840801312593124304572996520325337848125017116123159130487532996597352487755964299498625794413005703553622460451169673235060013580035352741212408025014944293567808529962110187223703292201658553137767317452337379438724665201294604024888389896861733886316748873760223301031540463035848836676617947118942074563318118981944168086643254096100200728154466005042211708150076127845134032976886132258857731255294259473841965349408980142894026052078106047112894735414796046943705297593181206597817613472367450633590789432664171450081302289262011465163349712854051207136074136229853034345165099548763707151675072856516269687023360329970582252865554160634719891060446615003819055575957908776329873546173488451829496580138531382738113485092946829759711513715257451295082207099445194881551371800503147910513873162994178570304566234058889275355037154547186400005577316478673398686613378957346342548293260786039797319536416920369255376288678194905651664792334092685356193336243475949177372901666151821420939598567296279124424079510335643461810840681789982419187340050892924555543262661828324140905278629462807428876271719892389977181604040949410271141538606068881596244448785539730927796039581259040978429591940230906497764439121697110818433791915917187880930787972991890231460504195556579027897524681806867248279219972165014022189164670759782897321148991213349892952106647889645360691091774570984871353544839374449170337030957852565261538869138539858623058399473147832855351258375551749557026315554224253896637631689196893410703419670195168573138033370170514744272701929861539126391414895480519177121705534839836161894818450595140484391245653689727127324148347950320278138760926798405612968363943495103489276180397946926380132663506876902884946320057232)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170825270800106615677910590177609784322,924978915671974682413897570873867714182997553888336987,1399400618394473400469441981098675347561734,93911516731785361278127305574577060663432951766281,93912185781350614027149878827313166971457871813951,11463829976190948041192709155205964796664356169,93911516731772068754790464035155374383928144436557,769333741845773270131867448478720240991611030868893041,11463889865887526106533474759054195502540529037,4715988676796779237384076250906025638737852680439301816484655930788706936342630048995473393708739989208866218,28383405299362870299734202509344896764942026906048394120649053610515078655]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9074281302243151936736087846590294891307252023071524217958102852708045268093539654207752559973015271379806117237920326572678324872468081687853163958847128868387014703904131252672125360448189003310771342775981868107126036340413346684899884540487055046190678282727682786153124288323687599885868679528190929619496640457149023908218858122502570706725096314286376019496174409713530688840234002600874697615020432474836287637130709854011960751186821400759330816627060845987542178447884036787514527394347250791350909486977675954344110129875616104505160965202661388820958708151523361656428718701396401942256863651204197555585105041865049746411830222979362945666355416868045650975009342190030363737924458241627563611059737294209294977325140627941378584071238571321994691415907579817728251993623280394314586479349503416954598277167194577553495854676114051722225914577253698511721763230283880539229904212934970838963613525774273598012070240061760569090708782876706416209745624166751631742250961019298043891076926188893012970988903995213467381428194988117288110994173016892906721899997380204669662325166788250905940440953363719053989024349268315550435558131980024755429346412660975979602972972960843310299628928800239084161422572767763832188292244026590167506158879926633662535551770860685076194248140352970571841739227905476103922206189207653154966603378172904246458668925733522130847191728674665518941928375975664999818891674035463582389953690744846806131789956108408505756835387046144820850479855493266619801574506905929982847254310366840463976146775016609968766087598161373252074918904075542964134676174784011739977943729149728480586947653425254220706610334471681568942605362256656799024303947237939894181191163722428266599105774570630404077356870492891147411006351250374222849259250905706048705280102850975474229760832960629668052910271481325167059562274583079391403500337578062227372614161735567921468210139552562059578802859309801677532389345956449277855789414233524214593955520483469910142834099052267037139723684777361334980396442992839787129204950303295331146942827603808401864127587407244078781458152402568906502857018941500810124017955970967940956234345618857005866637831397132372159383131865566269671267978231445179146313974531910802891904810285293366650711942102998400595614818783202295299769581289300625530240536754201284322511937498949237829614310355759241166956880522084314614895120556204336997851756576994031636517050751003448567096927666472035255326223188223471856058192740255351942262168765451159401096728193896079885876923252294387150439416619976443532857903267057664615789537010465556439515414653492331665443695886002973027592564950848406528224342472434297145340775942729060694703643404172727458750089417470154095420301192809443108)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170825270800106616268242429333334400612,170825270800106615677478174241146150865,51629113476088369315646923406127227121033413726850404416724974,28383014289610946427014654165038374787993626455799383681368337899058077688,372734170449153384173328661715002546228574201615300431975017476921479310778367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 939331751650934184926266103421094396966669160860513765772170941375074939408362112146195054505858879821039066059810141712151743985104024231595410773977692173282790465577979669288163891894775205008421350181531955259181304497191224468716569636973646345198100693035469771560379534937064287600432501799129726107200364728711762859554191019154140442665149824116338898726976095502104789355835532064068739029680336873405402313471314619901630160390678429624374557264724609424710024542275331095074263452790221759956265622982377952880568097750105104636355409381308766981247184760053822288371891119551212953575830753411806846583543546183016321425563354447388981626368074242283332472486451357189802893279218937580835538681318591919143554496346340010433987581027297483099610352064477325408270280411313566628518130245051295551811818126489573056419008634696185619972064212542508310863057333135028848413698599188625110682141821124200968931331508072293256522165276068944825481608664226331215573835978205386222346212162563265692346908519143026179401155525004494992432603504711690545278291720124726448385359834652657369925576783730976559033464670568594310763219161777999219319284815289065211722131371250096192767831135372295373455853096833517679675447238129627670210235445911162025192142389608996228997553761652192271360857530919273505956144111205659517903236504305625342284256127760057444282095866261402183704708528873126520033633352404272011764189803751815025291229102924081015665995446114740450488523146855253773561148520889821629565213961171446893844569676718815868012888024961910038480044999085397683799516735287959725725340239272078140883561151414232840531590171839300846338661194667569413883987346820117474132370277750593826101961632701513790156984932694458572221737164080324646542721319016696519369051395356774593030491184571671560042429794959531987732031821945133250332762145951519194167454537767301653834761766073962293836158630644400220597295094791154357743129654656874739473056765354257275090619635850573604563502655425777598477083949107372219831481861301809610803493694522554315062745690802563356023088368459455363004429953992726645382963217562287351317883273771473322870113680010328651498114102602327201676019861946592268033126322121612752650071045101142374956680597656643839371407351870698751919785983579556464444628235113920896708251906275588016877899952387814599520814297680981223853522768004876012097524203885752074461571589307293556474892187361391653801116683818393975930797453129225809566867383193587007581872775464195544836982319047254732538994630760496781838466404606843126062502716266616833773034216591524437269827097967231681374389606525253605830191201142918886191138414738556231226001673601366041555676183876076221)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [310727143257473750826229945]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 186 s8 8192 (Replay.Compact.unpack 186 8192 229060080836552595636345788776851918084333439728562118229063374065981619486222867872215443294416500671940267578830422443120706591089796558666896449030777617111958435118913018639562519511462890219182098090028157398009195086901183604836494715575645775946461089692721846580533812157144993770044763401418854108302073088810412904734654125480126018256442395459839399663304338171757317536265239195670893848424679059047492763663262155678088728247742974092596332743618603708598858347036952850029270537439994923762989191098010483787738831466465737701520820823376579584504847730064884265843425866244733490353493852660891875647810120948018333067529583385725837390313970995292917128683895265329541552240277513395934066353127049021453981135637702608584466982993151155526983543610898271245899886289355371874455664897305616894788436235255398148262947069037309960284903415160019724137521306677685387554558327665697485933308714486443125734342463049024878365126419583576825211576736027005276930812)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194009713041992822223784044358260271368587137687892338409472 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8377
  rw [show get s9 8377 = 231584178528552284194009713041992822223784044358260271368587137687892338409472 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194009713041992822223784044358260271368587137687892338409472 : Nat).testBit i → i=112 ∨ i=157 ∨ i=183 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194009713041992822223784044358260271368587137687892338409472 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194009713041992822223784044358260271368587137687892338409472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194009713041992822223784044358260271368587137687892338409472 : Nat).testBit i.val → i.val=112 ∨ i.val=157 ∨ i.val=183 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
