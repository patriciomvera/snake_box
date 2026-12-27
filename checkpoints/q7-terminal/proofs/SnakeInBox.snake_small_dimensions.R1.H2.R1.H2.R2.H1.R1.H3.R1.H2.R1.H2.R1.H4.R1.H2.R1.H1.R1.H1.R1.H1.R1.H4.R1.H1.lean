import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 42334217674757) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361882121)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 45631141994499) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 46730922074131) (leaf 29139004465171))))) (.fork (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117108525670547)) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (.fork (leaf 117108257235077) (leaf 117108525670533)) (.fork (leaf 7822230218758660702340) (.fork (leaf 1237015) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715631349911) (leaf 101715631349909)) (.fork (leaf 101715631349897) (.fork (leaf 119309428072601) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 88521223348365)))))) (.fork (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014166282395) (leaf 122608365609119)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53328528744465)) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 123705863954589) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 88521223381137) (leaf 123705863938201)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (leaf 55528088969251) (leaf 29140078338083)) (.fork (leaf 55528357404707) (.fork (leaf 55528894275619) (leaf 29140078370853)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 95119098552483))))) (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526037914533249156) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127004935774371) (leaf 6715398561535624495238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 57727112241189) (leaf 26940786647049))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 101716705222823)) (.fork (leaf 97318121824393) (leaf 101716705222821))) (.fork (.fork (leaf 97318121808009) (leaf 128105521160357)) (.fork (leaf 101716705222793) (.fork (leaf 128105521225897) (leaf 1400875))))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827026554915)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390292645) (leaf 97318390292621)))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130304812884139)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 103915460010125) (leaf 130304812884109))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 1450033) (leaf 26941189365801)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 62125695688721) (leaf 62125695672361)) (.fork (leaf 62125695672337) (.fork (leaf 62125695639569) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497287824))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 136901614182553)) (.fork (leaf 7084382990303170461848) (.fork (leaf 9150449853405433594024) (leaf 1531963)))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559979)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 102816351084699) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860077)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570810909)))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399599773)) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (.fork (leaf 139100905906333) (leaf 9298023808194401697964)) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 96114251527134608856825886) (leaf 140200551866527)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7084410014100092207262) (leaf 9371810785588483047582)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))))) (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 117112149942421) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 65426780905495))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150562459341049888920) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 120410684874907))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605853) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 123710025179345))) (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 9445746397716005191888) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))))) (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 65428391780423)) (.fork (leaf 61029808136231) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 57731273498665)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150634525732254580904) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))) (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 68726792478821))))) (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368015970476) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203773485287) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 70926084202601))) (.fork (.fork (leaf 70926084202545) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (.fork (leaf 132507191877809) (leaf 132507057856721)) (.fork (leaf 132506789224625) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))))) (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 70926621024345)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775325369))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889492541) (leaf 70926889361469))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 116061638510494949099438144))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3326223)))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (.fork (leaf 3178773) (leaf 3277077)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3195163) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3391779) (.fork (leaf 3424547) (leaf 3457315)))))) (.fork (.fork (.fork (.fork (leaf 3522851) (leaf 3211559)) (.fork (leaf 3326247) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875)))))) (.fork (.fork (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3195205))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3244369) (leaf 3391829)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3473749)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3359063) (leaf 3424599)) (.fork (leaf 3178841) (.fork (leaf 3359067) (leaf 3391835))))) (.fork (.fork (.fork (leaf 3440987) (leaf 3473755)) (.fork (leaf 3539291) (leaf 3178845))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993)))))) (.fork (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3309923))) (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3309929) (leaf 3539307)) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3539315) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3211649) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138823) (leaf 10200743943)) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 15033171975)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 98965710602256)) (.fork (leaf 102264245534736) (leaf 105562780467216))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 139648178307096) (leaf 98966650126366))) (.fork (.fork (leaf 100066161770526) (leaf 105563719991326)) (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 105564659515436))))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 98967723868206)) (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 125356003328046)))) (.fork (.fork (leaf 100067638165556) (leaf 102266661453876)) (.fork (leaf 105565196386356) (.fork (leaf 116560312827956) (leaf 123157382692916)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 139650057355316) (leaf 102266795671606))) (.fork (.fork (leaf 105565330604086) (leaf 125356540198966)) (.fork (leaf 131953610063926) (.fork (leaf 139650191573046) (leaf 105565599039546))))) (.fork (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 139650460008506) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576)))))) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (leaf 15033172047))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (leaf 136355548954736)) (.fork (leaf 139654083887216) (.fork (leaf 138555109113976) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 0, 40] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 27] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 3] (by decide)),⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 53, 29] (by decide)),(m.upC 61 0 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 1 (by decide)),⟨(m.bitC 16 2 (by decide)),(m.bitC 16 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 16 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 2 (by decide)),(m.bitC 44 3 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩⟩,⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 63 1 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,151735020720140,46182978195469,81369497767950,151738241945615,362875617185808,433244361363473,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,182524567982108,59379802542109,340888606314526,464033908625439,393666775060512,464035519238177,85771840229410,94567933251619,94568470122532,367281180872741,376077273894950,393671070552103,499224186818600,27651248169,57720213547,62015180844,62015639597,57718050862,62013018159,178140481753137,195732667797554,230917039886387,160547220000820,178140479787061,230921334984758,230917037920311,459649822396472,477242008440889,442056560644155,477244156055612,512428528144445,512430675628094,512426378563647,24430153792,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,178141555494986,204530908565579,178141553659980,204529834561613,169343313154126,239718501879887,204529832726608,459650896138321,486040249208914,521224621297747,459650894303316,486039175204949,521223547293782,521227842523223,486039173369944,21745864794,25503961180,29798928478,21206896736,32174977212080062009441,208931102888034,195736424386659,208930563919972,261707122053221,477245766996070,490440443531367,543217001664616,490439906529385,472846644777066,208932176760939,204533591281772,208931637792877,490441517404270,486042933760111,486042931925104,490440980271217,481642737930354,427975384820241810414702707,244119770468468,230925091967093,244119233466486,261713567125623,244119231500408,512434434576505,525629111111802,525628574109819,543222907768956,244120844341373,239722258862206,244120305373311,525630184984704,521231601340545,552018464051330,521231599505539,525629646016644,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,31945494669,33020809358,33020285071,33019236496,26576785553,22281818258,3664450022650534889795930886291,66311590036,67385331861,65774129302,65773605015,65772556440,67385397401,66311000218,66310475931,66309427356,67384742045,67384217758,67383169183,60941766816,60940718241,56645750946,302267762492004626020765859,274910391472292,266113224183973,266113223659686,266113222611111,274909317206184,274909316681897,274909315633322,257312835670187,257312834621612,257308539654317,556419732115630,547622564827311,547622564303024,556418657849521,556418657325234,538822176313523,279308438048948,266113761120437,266113760596150,266113759547575,279307900653752,279307900129465,279307899080890,261711418069179,261707123101884,560817778692285,547623101763774,547623101239487,560817241297088,560817240772801,279309511921858,274910928015555,274910927491268,274910926442693,279308974526662,279308974002375,279308972953800,270508584964297,270504289997002,560818852565195,556420268658892,556420268134605,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,379611858025047785011482837,3723878398533908715133967536343,35421856170492501987545,295012731564574974149791963,394127675786517427570020574,309522645737434884140306655,3367337155829698736959615799520,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,3490025715,4026896629,7248122103,11543089401,37853958395,38390829309,41612054783,45907022081,120960507810050,129756600832259,116561923903748,116561923379461,129757137703174,120959970414855,120959969890568,129756063437065,129756062912778,411265404080395,411265403556108,391704363136410020340699405,31289353326164871090446,33650536567599693697295,394124871286943072905269520,33945864629959086248209,191337842970898,200133935993107,186939257491732,472847183614229,481643276636438,468448598135063,481643813507352,472846644646169,481642737668378,226526510551323,235322603573532,222127925072157,508035851194654,516831944216863,503637265715488,516832481087777,516831405248802,2525699939344351588937154498851,2525699939344351588937154597156,101210296614,110874169639,3050428136091370625695794991400,37635807919851809476906,379619974628471217820340524,2079954478262363281442927644973,2079965361398734984301899256110,111947714863,110337102128,111947911473,110876397874,295010370093067964573847859,3733767402735228284338795843892,3060334074553449714211733901621,20203726429766389912307142815322427,114094936380,29856974723800339790458176694391101,461828554846805744978694463,473913975381508598435877184,494455678061052546466844994,2535607095586705494856107430211,2525699944067294602927847412037,2416735834053376898483818205510,3723878398829110705291095970119,2416750342639204063090515775816,2476152119350389026202514690377,2476152119350389026210031046986,2476177510334592010144664064331,113021456716,82956423501,102822875470,3050424500902124420003460845905,301056917940763964056211795,2416744296976998214624686018901,2416735832577565334771339530584,291385511383846930658562394,36750364204313750999388,20771653705709708026163038458679645,295010370147117758516138335,85080409585223917500413821525277938016,278084965896596592349352290,33650536567599694778723,3268312835528038054057002471781,291386101679666085457367399,102823137641,232141651959884472465232234,84567363948,116242747758,30830500685095895032031022117589360,102286266737,113023684978,102284235123,110874038644,101210362229,309521760167592166357209462,2476152119350389037211321176439,308311653576219430940381561,1709784646780773366659653855012440492937595,232141651959884456358908284,113021522301,83493359998,83086161844304760700203810415336296833,478750269027835068952154498,484784271504135513069195652,3723878398533872666537954611589,3819501137640591751,3070237586602510439716137669000,232141651671581512439763338,101211738508,37783490022612003590543,267200943162201960253231505,2535609512110016986025940717973,113022505366,2535609513438380717716632736151,37783417958417406103961,3783299521305122794240196153754,2466236504464184582819367489950,170161387127468202615645079795671437730,470287788290532664729211300,2535609512110035022425957601701,105505984934,20771653705709708188292620749050281,470277161668759962972721578,67797605706495997883648211980384342446,4139789973480088190715560038831,664302963572076130396118206641637491347891,3070244840157428127491185906100,102283776437,1992894264339822927009259099388007521128889,2416744297419774144189433156030,309522645683402684265075135,24015571433298488652639064568369600,81753850605307540441347916236635574722,302266581756288517379789251,105505788356,3723877189608053071708579172806,309521760077484981921518023,70456386216624327301416111297609929160,102823268809,461828407236833154376339915,3535697001172510454354219766224,3763492480381354750471275680209,10304702164991478401066422056653266,111948763603,94768894420,28337477658498314113493,301056475002715806500065751,309522645611327497235796441,309522645665370692764242394,2535609513290716715134036709854,25475914766627096899847914416869855,256320609110236662459961824,3050424501049752422387882791393,37783526058004213338595,83493163493,111950074342,4129922732009881355041239863783,3793203041324257920268678074856,102284038633,3773381483992414502928971338218,696981374102783336583550588416830081208811,3783299521305122734857978089964,33507748967255159102491583862608369,25475964356764217491936660864537075,25151445801896717317554086385226228,82956292597,3525797111177821447951515521526,4169529558678970041954773570040,83493556729,9817300338970708342938067867996668,114095002109,102820975103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9355265305301461920147450473411867006281819722625496380862932185470115365738666269166817424294761347731649846555107421737848869128245547328013279265928324174983092603081307777550249679740959411041691581064068033822035188613001410442450062761465066582236621505363110090591469705093652059653995526210379715070325166656773775486814043666870766091125098046495277832176715378831931986830562138229617269394771328673589319586623450695187667885122121510358923157111760946263614809732012330612339241637097634656000515867110284696384486798021408845558766209337778145527060091044593270772882301527009227128991751895828102037202797000835386938329023623714583737559370357514341719001110622929123517875745876832441863837010438395597513140265352429189172014078437351945831748356076252644578305491453200230510084861991821336317657521764019393933472366073021833715325509416199828737053767686330281464006108552805546880919563762498267966983110644524089241363053249173802559432019825916828234764765387061060802660484285403491887368774273684164242209199640650948561206417501617297268469109936716846662739214538024104097491367301986908816699866248932912191694800912649819415016484064265032527446202459909945174618773340019139315798873775633837623499340188950444313460542719821683757970102008497179348351179375058636700473035993603618889314693151145098548391181065020044002270128755145667069916733265655526231029236442728471565924875564964545340835612493826806868224923154081704018676835974269109621389034286915416989428134824011679729141769497500052005032611883214250972158503723972150213168785930891306658581727213129680300629665418963417898884709716569503038197041605435521911598975719329424942350257340527478432211834589810109996252388838115052216767733269272690158973943640892300863358457118945655200133446341129999591816323276782013099759945737107486618966340167543802873328414483494623582133520416211420741306468602169453241102349801130247863162751711068148196679385996237054606617047207012356741807691182670705728705568979272782517314095241511478720977706634449606740989054702886769080106181662742259489677571653588949680473378953408094171053663539919858778634959530414907129194845717215531018989321876884011675701526769535344953557780288507462449076803723157034361606514467131790992256165678477789197074302061496341250204441695370211428605536641707111113770024866033115921541554171895606609611000529842770421962169924006154864124577789418637258508473209569563992222028499824370164096859485173440309042634185355797655123155259402537732293624523339431070668938179489572619524930661703444084446694367975561052441291341796350649341870453139885537196747097922878933065896464437871970567027702316460624991422683060743167110928038897574632383922574091774782252893075309096978515193277938850126545909479499725596847484158010572631049594401174527570949914148943719401626648184856762904531389868270616214866988062351703837378906892019923045105286883411806109205930376927201929078297383404952936863466225865414069213667269561441559279872364696125282837800950046125689337611713041644582974425859968804162552412666086602754722231737926863424050072881231489875683181687154095668627220962792696745355273714869220053335449736342564371442079598107870837754767226435076199477678291330777911729791629116338122738284034782168519435781671437752408809025711562317210528707578082586915687439440045951213261900486099814485877426075770105492237957996612832779635787296712693994191246295912605909277526382422494191055390999808138176385972671710377482740891216312288854643866396979176843758187578042520026888965749740246956745504709769685802235591598979800274790011730687549219060473002594493658410639346334412047503340929382133449524996907073577724045622318873688666078077081471826213092925132460418247943228297741467929037799019261448344093728056157850138713495381219660087680325281225276951149890064817110684734513479738606920081848454988312256447526918187577239194068806245504594365454778092201099607575183461797204583492809877916415335771639082900622668713329540952543629888035775566119721637414314267791968285468083808307764926665905815364514664878443933318010212496965416130505766090059754123944415407463937387755039482675406743888946739739262605824418207053720443719137061587401227918838704771833674709151105829813646681385926966760547351023265623289151764534352288053240127406835284499077980765681243142628153755650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [99062419969,284125610047548079492993539,3723878399419406515654096589316,309522645665377284733538823,3773381483992360453135567819274,2535592586705838537843216519691,309522645665335495506235919,2535609513438380695726400180752,25151356650877568910254172615152145,309522645611292299977789971,114094805524,101209903637,20771713137710892578834817741558298,3763492480381408740881655829019,302266581756288516842918428,75729922594317519256485578309858745209281148339661022053995065,24501695552863879513411458949485115,23203690671332491853376231406244413,101212262974,3070237586602492414317411734081,24501695551654658545891650421953090,696982703330798953933988280747377105998407,57159562523592106204728568221783953998,308312391481982579375968847,4120019211105230444888229417552,24989077542822864908519858592584273,70456386216624323759461067773664432725,30506011840789780536712606355067478,372358007887384040822149720,115170382425,3367340786149004507199608328796,3050356800613450082208637424222,59818018515166774244110451217749119586,116242420324,479948568225676996370371176,70452816175774495827795735522111001195,479958604479581744309408366,70457359891139638563532955323616924274,110873776755,1709726168700643943845543476688374083588726,115168023159,604413933879797012808522119577184428495481,3050424501049680358194627777147,116242682494,85080734143412216007620653001469497984,130087472816109308461992601534741739686213767533185,3773381483992360453135567295106,3060338910847023991884305273475,3080120554292272171703679980164,24015403004544226530929624579445382,25475914766627096899847914417197703,1938453072505124126963317885607733932200585,3733752895034952956850417570446,10304662541229516724192954207572628,3119741889989765757008772010647,30506011848043778176258150432543384,461828407164757958756635293,2535607095586705433272448357022,3733752895034952956850416652959,30506011848043778176258149627237024,3783299521304960605267365434018,25151445798269497118827035401425572,114097164965,3733780710070000138491606799014,4129908222390964493305439720111,309518217960331654812439216,2535607095586705468456820970161,83492639411,3723878398533908723922275439286,3723878398533908688737902826168,25151356598886822673028008880935609,116242879163,309522350535497500080345790,3070244839271966393155766751939,309522055369566930322854596,3763492480676610742045980365509,3080101211478870072072065389254,4080536903795363853606105649864,3783299521305122734856098255562,28558900509164714133691705498047180,3783299521305122776637540635343,3783299521305122741453168022224,115169989329,4248750463800889492696113746642,3773381488715303467134850044627,3080135061402197639036995769045,84567298774,696981374102783336583550534367036677165783,3733773447659456241663342318298,24015403004544226548948421135438555,85080734083956028483959120700346536672,2773092081588683954088936248036,3060318349957280364977865233125,77103986340849304360926141043612717799,3367345621852282965716307153640,2535607095586705459660727423722,28883270503974387380156560709915372,2337507665930509660763399033581,22717170333585490824875045145940719,111947453168,298640689452888005488022257,162184964378319173067663356096038966002,162184964378319173067609205144074097395,113021063924,3763492480381408776077034001141,374776154674522877107835639,3070166259093691429063660081912,33650104151658132509436,2476177510334501825987165655805,1383073708244919693518825412262765475566336,3723878398533818651929728488195,114094019332,113020539653,302259202175810550217937671,109799772936,4549820300882864046527025410208304708802712329,37272261709303613452888241376064467833965156373259,461828554846790343225611020,30506011840789780320504639868670733,24015571418791378817272311907095311,24015403004543193405155310282773264,3723878399419406482655862362897,25151356598887265412911167240442642,29856974723800044570495402229895955,372366714822651027402134292,4209129124560900398920001327894,3000909317625070300434263118615,3723985992931854458917058515736,2535607095586795566837647446809,571731539559820266956078559138598772413210,309522350535497500080345883,305895129976429694563029789,163514598081719703039442622885966910240,34831632655246777520930,3050424501049698372594478256933,111949288230,374784861591768861665694504,3070233959382329738058779628329,454574557099129818909020972,2347400303698572666690706477870,680645824944624516937202231289189549871930,10385851611652834860714722671235905,3733733552221550857218802979650,489630011036498777707057989,3466348180898822679940456747847,3723878399124258614864468775754,3783299521305122770042350179147,70456386216624325530816945786311742287,9317956058027188911068416241286539404453251273538647954259,32470161148251430589269,295009337021220287104717654,454574999821002989960434521,29856974723800339718409370964759386,379620269776376397172642651,3783299521304906568672933286748,116241961821,29938104371886057809117016161915748,299849025120563342383289190,114096771943,28337117550869238256489,4576057476125528939,29856974733472189105270564448539500,2476109802223759500190170059629,3793203041324257920268679123822,4540129834176254832,23909772878986988360561,32321614270791040504691,3783299521305050712447506158452,232139437269527187454071669,3763492480381300700669818606454,3763492480676610709047746138999,470287197922664710911759225,3763492480381246595901639005050,459410703171527897864082300,680637185043761743939122031412482794525565,30506011840789780536690616122512257,1125473186451626877995780006771354576774523099680019340,30507259758095331026126583596061581,3773396000105323967916474635150,696981374021673534231614373698323306943375,295010370093067964573193104,374785156793719442012574610,2466254643221995685269370573715,282920816586847321784849300,2515763782460643948986347033493,2377097571032919215550838608790,2515783127635229254868411618199,2377133843235266664079709705112,301058983453634264909747097,308312538371322039957984154,278084522940520851268703131,2218658173032152683010557219740,2387030109256474025168583267229,2466258271770738362762127217566,170161387157173928150219507070226404255,2218641246004390540363750708128,2278072040624667082946726859681,1393962083348219515827364241484561250259874,170161387157173929478240947597052220323,2387030107042468368978693591974,2466254643222374073399976661928,3763492480381408751883483222954,32470161148238543098795,3644650234838908650420291539885,34535655966782998516654,26861594246142497985455,34535439789602838221744,27451890065298370401201,31584104809011551474610,29517817253581004346291,31584104822205691007924,309522645737445879256585141,232141651671449569433359286,36159672105764133966777,360275538129065881879253946,340930363327552033328272315,442485446296811935570006972,442483380261475680100225981,336094069753274360757031870,319167042135229309839872959,324003335781555780356019136,324003336069812544786797505,442485446314837330271343554,355439244482743809409618883,423138205676134613663028164,20203726411630141056451534640911302,285340291935918021595534279,308308554216915279507526600,272040779628476411782599625,308303831273901288814711754,253902021312832249476518859,406215605402765844656952268,372364058473490014717514701,454574999821002981101966286,379621450313938522672108495,253902021276796855387788240,374785746963422407639733201,1257898213499540007081870234578,1198400920284492276967687263187,3070244848864345375677988148180,1267801729533547841065361478613,3723878398533908715125376586710,3763492480381408787059264885719,3723878398533872686328894493656,3723878398533908730530352501721,3109856503562975099229216084954,9979718091468205620281728056234971,8600633083084024328786146398639068,30911660032861337989466484223644637,35049271596843900279592537636475870,84415795567524424396280674722102875103,67796956609947007405797159546214552544,696981374102595161235098419262847787504609,493256788495342665231176674,493257378863210619048629219,4159626034822479776645955523556,4199240116079611945442727498725,4278468278593876283036271449062,488421675800973269150012391,4278468280955347790035913348072,4278468282136083506145896502249,4090253029095270880087980479467,4090272371908672979719595070445,4090296556919147956344774661103,4090301392622498481251604567025,4209114615680069486109910995955,115167761396,115168220149,4129886453165805148516367045623,4129915473879630650048376542201,113023030266,4169500534422937317313139020795,4169524719433412293938318611453,4288342778194333823703454946303]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6066299086186017527702635364192829099571164628831009164073672075150961324675505075226485524006578349462038542081181972581953239048338855780432539012966356123278945988039541828460980326601368067927801032875154737106717302269131556521123251316472541666209634080488285528365990034737552726149322927905187772696263179323012739268401476108580107451011923319246074580876177839108273668069547310249539555955905611658002199738328519247088527114810940451739800791183638379898134344136033863332464449479930086983154312307885486452013624960055595516888753029672849109845329957895978004972319330919175153584531085438253125638709142830610979783340376410785525631864772466517744293893838774201444832161946990046941971518286542746394800152575736509696816877507617004582420331291917248250047394693977102716892677606808720086637430073460783520342284850248358920412035623364525217863861891356273727973993682854420569055663786745078332201185595009301546818849827278849659357385541488611830931276966643283181112585313656073866566086470113815111311974303393381007724156525473590040869095072298382343920979379331406990108601127692818367598012844633146852693587854168995121266091775229650008579989672803196068653424479885839331584517547769920962450542428555911571942686993452785534560419110530936018765573601070607267482106393385284298446635024752853364124873751740452525839518272335987183768706618492831095397760558915299535472440161222224325465522506797019984399778172988237778307303883222173823924672285505457277685840834803003514309795451765314453821315189956139748977124822249162310834737724996811633353234379276452250471418401211120475470848903278670574480339386527354917725128947878483893315930289273446157222384915341296160570879200363806017121308319507183474934499029146418445465885812938827769894489381689939127380208950508493200098460810868567658865213371970097417078316181364242537910418896425496730530825960808679712981912699648916831460811594382424244024204841549338413201132672631734811978549550028144633234916504377135477156149700211892483332190473692171200356399908242494524487632021787173966885584430959246768476720589858702151441158916795925723103366395195876758804594762963948516604640901878582285582591234388013976814052671941853150119339449992431940082077028527283282623788315794124699436538990313492099938465120444475864884205782397670871702202601314863881620626060663740637386751409342587410735224932450739256086736313974785774002790993638346736205125459267272714827856088520993412355218693802757717461379744453836822463510267993595430658456853473126266298672809529655713336154474952781703534897338796424047175600206977005755901503156440205921912356621516685684213311249873828506520738490881527554468935823399738374319207977741487768720171279888551710300507961246987555331923485531621317801629820810942978625107870003460471598809971647637164628833770763957687410936888197400662456200903806370593243760214132994152398905215922639634525788784162648596912267175700274819663864292406413717002780677799049154334576857979412236771467438995552235149836794155540134502588458783555708179742113992116744488324845527453815420470195795365758122745569547620186923649930075377485434132234263117007755669097510964726033290202616924944820237390707492269872617062641131069902610567541355835423565078293105167685222057927956785560213947411709860810488124786299740765141184079494606251056954715784764728899186498595395021928954370408530049345277446960545047072207298958788624665512753366257216021640658308963942043665080672725190625782255915821556452791764865868745528974972254242455096121628076684753935487473686704998025409576415333840096798600327510511708933726352974076756088983216511850149287084896763417067778139010255282625851253784320764023917378827483970989740644390799638180218943240486648235959434321266441485193045191776692110408003161422225136034430545723347415533950584358431101979939971295230559812360751783750251769293053892081242068929914020715378778452772433726312673051742)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [105504412672,105507099649,475112864947218479671546883,475123491568991181428036613,484794307758040261008233479,484794898125908214825686025,489630601404366731524510731,109800559628,109799379981,109799248910,109798790159,109798986768,282920816586847326348252177,282920816586847324200768530,282920816586847320442672147,282920816586847328495735828,282920816586847322590155797,282920816586847330643219479,282920816586847320979543064,2317699420803901034147696612377,2515777080644479565913584047130,2317687329479453352420422849563,2317694585100622575629924045852,2456355958758781312716815471646,34536232493511633540127,2317687329479453290847770776608,30255578934535570723873,34682797512225863111714,4863953572553266213,28337333750042583897128,28337333719256258319403,309522645737428285192541229,36602663928806581244974,20284796639806441709977091107198002,454574852247070182097589300,2505892906980683546669371757621,295012731564541987458782262,166173459780896683451945461498086233144,232140618563834795087664187,285340734711818994744169532,302264220284781501363098685,302264663006639271734514751,2476148492572930182314990343232,2436534410725430145565474788417,3819512132756706371,2416735833167861145145346495556,2525695107773648276458404779077,93181881081063554290827703817534084096209696330823,285340734711818995817911368,2317670402747001198388252251210,1225164080801683048971092456887859493737548,30831778316589461103425851427263567,3773396000105323926129932506192,85080734133505068915752721102109676627,2525699944067294602927847085140,167502525477800362327216208234809529431,232141208373131048906036312,155537688445777277531608459808732091482,10705403166358850700887272667791065811720246367,460619628919076135833965664,696981374102832883205835612903788915725411,2416735833167915194939288753254,696978715322273227600782983254887592301672,295012731564574964214568041,156867889997223168684656616128699700331,2476164203885642158507327034476,2525624985795799388758018593903,2179039251643550627919248626800,308312391481982578569745522,2476167837747515523384649094259,3733781919438559667073521161333,264782796933714012697236599,308303831273901288814613625,2179001772729533281170834887802,2466254644403037751711425893500,411048357058066173695497342,169497016617535866885980766130150708352,166173297343346817027320409715485774977,277154422952952319775224271699651990661,250569863037254002317148130494045099142,1274163412410282611471123490908825880368266,2387033735443474937917381448847,91546621077,170161873954818711302031084893849523353,77103986340849304360926145442464535711,1137536431269122218452498237037195407227462534208558242,3763604910482632954184346768547,85080409565416876133923917786426348712,25151386309447765522154606459917481,4728182704997860381316373069341823249441690796,642530208838850024422386701555919427343534,3733781919733707565641575666863,85080896402689045958799755536240186544,227301668748563888372356273,83084944444126711705341313534976758963,696978715322273223973710376501422668944565,3070237585569438710798272664759,28883300214535773545715035251446968,28883389355890008650011861386040505,443691420259010822885676218,680643163324250194075370870743721303119036,102285612221,80426731772140226843980076709401564352,80426731772140226696370095322706187457,42388588039088110638547471222378470547784763151561,25151356591633120091309052928169162,2535573241531253212169137591499,24015403004543045831202720606360780,1611704907308857890081905950305162598585549,277153449228916991009379161167478527184,3525891407391679324835229603032,10304702164988674459872449950356697,3842681951956134581177951196387,350531041734615954526395497589419683897506948192467050310516315377,2476148492572930182322506863858,29856974723800044570495395517994230,24989077562165678022353925388539127,10385831797359241744817104956593401,4159633292952730481638818845946,2535592584787124932813792482555,2387020430027524740010880668924,2218658173474874540779586458877,28337567983399742739711,2535607090125532381548998825220,3921925832277013384419533460742,1361287664964085383856516052003700722373895,80427868072397680304756257846635304203,277153449228916991009307096971806905615,82955769104,33649959783549092664594,282921259308705095377491219,286549955535177423356171540,37783490024808610927894,10304672454427731070294098092791063,80426732138609165279380033112810231070,1257893376615039338133994116383,658865095573719212305854200108931993081123,309522350535433726526887204,9898816217095866442381053704082727,3060328028448395935792596391209,91354468772952370909614731247881105668036599223595,3109858921414632362678089487660,19148892559436573398894741836928301,5068891270403188715524427851700135228722822491904569194413055668426042,3050424501049698372588841571644,22392978635996709780170508754621775,11419293828651806548417129013883211904421205336,4040787420632753455921579234650,295010370147122172668810589,155537525928988365603506984596575098206,309522645611320897482626402,380168002392596665094567311982422365111180523290695017,2337497992753065312660327667051,287759176754973586400646508,287759176754980183470413165,4107742508908418415,11419266602074200938909577917991763968499258737,295011108088942715088803186,2535609513438380746313332135283,85080896432399607344587011642351162741,275661947511497510402856310,85080734133499023252970383310096602488,1393956766192847460917691109681748976342393,2535609509748491449034037269882,309522645611320900167079291,37045314008291889780093,41524114644328693703750891459012896321072839689375213770298741060034893194,170161873954818710859561455092768970123,291386101481450518387627423,291386101679666081696847265,295012731672674566862411170,29856974723800044570495395249558947,2228558065830944903022669632937,2535592584787124932802786137514,706466882693010695956006731343804859076652675496940973,10385831803405641748329126239180208,2337507670653596706381431477682,924931777783635155664132792036547576456193129270416825,721436678945680837283778026001709933726009606560290238,1328615238961551985241418645183443440244159,3367337155239348846021986358720,85080409585200949090504828480282990024,380176407186797085380599672055043777483267017900496329,2387034943336042406934912079309,286549217611371284277499343,309522645467177112707241424,144902403888464179111295630985744356817,15578742729772703643040896451089876,36455018197933184128470,1285060426603059688528929517060357298853336,34831632655242214118874,2228552013231916634714707072475,76332696027358731559641257202510552594109107528916596548769244,277154422952952319775224271699652515294,19148892559435539444334936036513247,32764840562511371802081,20690504250582623067170107717326306,309522645611320887280113123,2179001774795568621825156584932,29518339723916216669669,24989077512599129068293971209983462,2535573241236033231804097795559,19230042004891513066336210756048361,309518217906306051203831276,276876335278945732292908527,34978918342278345528817,19797899952564673418709661704132083,2476109802076023400422259463668,625317445856122726377570487789859473246686134416380476117007603194,1285060426521563559409908849036524912285182,25475914764209097524518880639817215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6581687224210990611768998978767433982200769754463200092200797146595030665566395056122882902008433425923552074505444110225594179981604608893683039005028648007636213177050660279320138005132004635699982343083655552796267106311294721171787135260301031832394558458859089174040272413857501057899652742995025675241614237746830056329965364996402289159893700144940760499494752422694166174196368813352540022384337314690445469963024960168577002097240814720167315306597830214477258910707037590837045352241701960964323444739047224565523434021982938311288045751183561499116021996342532316071524755598658399267177971135962476424101995752140534611065609992093871675696571206289850942086380265744877437261098188012631075903402514891798274232769552825015305323348631026630616388479475708508814741891964365070174433150144820384732250011379230693452773532679763099679459110226810881599956331637095525678015398477050684515339508481885064004064434530824130020434395172828109016269108261073056205578266893139033192138601209662805676908901331616746212988468991325504901367287123156891277746582390047409956240123477944937619065331929192676600389412749774450744286283520615980406818183507713757766309195810615822712820989918909349388577014330776687891902883788711605494049942533760876708647594905378094736552830111494340228341878787403331467917553806951566276883071511483139795303322259684235077221442290415556060816241414408911037840574813986813413413413467885152064661449765766561987441875519093222740320242252556989198909051136015732426506308739143545274361566241281227310055433188296349535706127940791056137321366765721720718714525980439096423447159824883722892608021850628434018007707394748941821308820067425479000073197429417573312500138488214623289375694156571080760394787016571609182608700779869063103383816836518217862933114618643196297760485673816729657731416763587962101413753135908789856139290155084990291112753106086080780989516709895895884543433370054762827936041318034044650245241537731755882596851486198155418573882591282979072837328357409097302851466566673596974916041426640877851921785411157117719853691792340303976438088463155020135911380578113136027510534613637740960217438106387843474558302080709632316079933853125628881147904258557750724305467262759657645662009337318832307375114204495047834253240989090052558942234590769170455804245122437714167608665031846690735526910627653474252126083699673850778763948208132135923586522269709418516597218731092616149287566877724698971664955517643889645753790412170834024599650889866267289286533452118410321764902387826104744892578424109368484164581693639635837007954533038418548905858177143082355640332212062157613810105079094681274238309957146403961632745031606349193036802156742837142949363808599817437569758442366732831553684990913896120700344366516667988199254168864268995145918964579628620826114955070857496870198379948748257926951412486849610371245845490758443265911493635768762945737881216045198598427554287556684862911098336540937967911689877108645514090977900158292981803476231501607776347548340670661254853722499753426873682807803361305743236626862717900054835983572302526613724722437886929973600370343921764019500997049862239151159652164952158278431726465577792254099402008962219979756727469616554690324970767944597132922768819784474875810963527873682414753450820723860976171472610869591589085507929071923669786753742593168423353544992747065410523467201155241113735111911754472874164146515277918878466743901280420721771203048440347364575559556347404170329685107974804107120531682532800241455212386661910861789144506264016327072001163387756298857790627405967587197947542614378501595354583443653273544956356326198830)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [516713542176878468666013457419403722997683510306693115406431950341,276876482834883922386097672,518381345844123950980554113861316174614108749145746574035799053843,696981374102832883207163850541287111136790,4179298573119835717876046533221207588850162007390247218346514719249953,309522645683378491520423458,3109856503562993133419739551267,308303683537808117436683812,10225193418219527299371861103900852836386578952683817997869,10225193418219527299371861103900852836386578946086748231224,3783299521305176813237878625849,28042438110221288937020,680641837260320210849177688211651086849599,2337443590648406740186889229888,10385792179644418643879110057629250,2535609511666448367955760551492,696978715159984189434856885181354175927879,272040040677724198036313672,1274166737670811925036443288381576492095050,2535609511666430322770925491787,1361289658887129440048280389664088835233359,2347411190672353560814115886672,9817686570217893435538939128550994,309522645467177111901935187,2228556849082877147605302122069,1862070986719092325309359887959,2535609511667114971076871755357,91354468772947051888092614823171636757256032228970,383170293469302626178438952732978563710593639194498730,93547479519629660609805363402724537787538535880375,4178997445785551641153246367946457778005631831957513128217658645419706,156865536980183764192241651472345667260,3733781917667420008022474757822,309522645683378489909810880,10142403264407387126731452154550133,1285060426603059688532029074533869735122806,3060334065255155668599079671672,2476152119645536931389383808893,696982703574168047623575859793126546118527,3451287888355920932261432421747299524053483040852787764980802670335875,155537931577180438636897449143091337098,33208084954392925542284,47410287944047701738821355750765544481668886523838155082471325,421296977789431536560476803266849144108797563256859693460037048233,127329198869917682453017756747855184538739736416937322564450333147969358344446986790672376,26063582643420945041261285784603836290320928225081339114241629211900286971,26285031732562287174125428531357930610133799887709939503842799470377211903]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 752138486098154691416752724352546626177884126606182096627867595735623303418297555483147839885771269511684755809452237296630175814125501691990290858654777965614172955087772198076508652025952992505475195136215601355455382737637386596094810158047416229827140993733853843830035328720642781110225410918135422335935663082364626741773568352344090134775925264603519319273591556052085840182014979966629815444935231160434860290202041798377444680764468086199477179407846277813567668715505142051921079456753241124271717424228088268962513768497834425765556466106191558441952512543107245318397345905538351394374608599479676922583162998243839823100351167303977174864612254824617249978969781869096261363737696780531039607778918396338886679561321375352126872179936128761793875186759363994883237106437573839057321011187463587812797366839145114917254456922120523864215803400938208278815946199503523753882359460703314058324076349101263125131365239713998695126834327576563904728769779342203830691359935262535169968061510802406082969707773118631181514124107434201193252788092012568077346150673421716771009158125070883021162074350143286234095573644628824315514908033344124079290989558378596366007239841471638344086280278563877980115021384200077439851401418315091512640516289385019863678269818276238702444146802899097409275375686005490578865227333281328923646290609380666255525895001949344923309769840412775858870032840829600737360471763185105564703231171920569581988058319611933462225477643049196547039055846782436983000314351882610685086942693243832893091927618443350363700590408605107231348527005679380183926883969635062296627521906645968329436146970137243045697851952190732596615122593790198691361866031020612380446836837215655535812541620542949986694305683414530990192300347016907635127108208912217426785030854830819306851557203380775479913001651859482709122061188581767021402184673475752763493171438491132390037113615569722598339057236559184707716136430014130039357254842642349546299178905301301889280438470481326540836661235168327647648416251278000279159142419893923351297669381259537751287080278876033608484641326057346670871143283508606460765715752294126078843790816888067784725318927272929991458125927787659690077188965595718099087510631291697549333813880656405540716136267602030169699258630953946162124194011536197646365279964124450437774760947323705055369413893470295518224764923803948432619954438937249608429545036252461282986842484636200369792784880388114125175439029164848651530630250473584962027193972723592259037593885010076646375767416803145550674519612475945316468297490635706662416656187364403876123028601838599599184836763543310351578691212621442741327179754456020316413465674177982089655793478105556996079639063355098603901925154697816069925392862524405926725498907455806208857590638396053081887627049441363290155945035143141914505388315631712663917365720201821439821030856967389091624627515288551191729170919910477264374183385795424012485897)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [170161873905301109730940170454987446363,67797605706495997293460516603259197533,421299791059072379426221369079303601220949348867453024239699138936,383169562584679495519756140684651142524943658595457412,86604186798589437006522509056565222507276913318308,51428197150766038163990358935292115442715344722092414525741519,25714074067427899878648395907027149455955222216966015486728672,166173459780896682270957469025534220769,3138925056327739149581983188144105246683264429894630840802,1260165177348042888277758437005708333140100380749011438,1388516236492808304886409900429770429045233,1361257088825573395191381476774787451722227,11151663096233524598278063131423339468923345398,1361289658887149247086399658056507480414713,83314157510996417419169564424099879851349656246778,42076240860574447477561395891523908953485348679188961503175634049315445247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 396393013752754172488354868651164785137934476379511697240367854149594963182263675210162338422890751345147911363322998828295097379137922598039552673547045976243164830177497103784153677370392846381933317926256481251346225680048935682445610353273694779706441659319788822955193768880762413209423114106576207258833578070271080076773448700161612208242019833753597583977491224307585597554263468822408390208440932546973348117355664546427921908871188473557420844666815342855225451632273616251791398603787205403297377779328207082910454359093971984468715942962711185547015424449464029171884596720117873102732965119502439630015874552612169620488306463096218587899939155547727154111671072435461759901509485817824453062459537353414426953273038208662315810226750231095249538319497621387701382143054103076062476851303188194623880952054972508806482865861853508403190626312434481665798400934473434473649339515839862098298376261875859621026429989609317520113527357339688680344062070684052532552740250515023433517543712405888958388687652144625322311678361093561281229060044880615940487012925418148066215697456819716757883658464488017037387123118773707224638500652779045264162921372337114197443861202775242765828914435419993428270287306317571693197523485747092106366660327754234373587027579880455863822508837549190356341009068588714975333141264585933389145060455776782465133313534293735189039478768791608992989348490135823995263659342736555289981049110408356866594833408337568079909565704878069055070626131022165626806669411216197985447795464453473998216565493611625964063245867009329606288073379635899290124507193567199286770183418829553829688657172498082979919464795224714328455767064228528101924401150913131003060206989950717392962527459062646465930025115753428427542264878614952058357215960667339830321819499288458282647186528747783804989723178346423793319133573801207789587425810942423651175621150868524943410750964769468576937024801593091570968192766894935191728872020014985140051058683328695081167041030006205129211557607336861974957392516103277133352701966932804763225114957934557112271094744852062414148918697974346950820572036978575691818619827932550937706988600963526554261579420616171643266981391415521425600191960814547593829330713650605458950842467470711833344356789336287451647202305223108398218606014018541045132614646737579596203811054847145830163202052955664195608446337705942113447393704503698515960103058065149650446427561776646985918520659266655056400786155903831744990513033850292355442726190373725973993376322652273630322097617061943735859803010824717171385995817364451304893064088256210883921718739449482498934074589471658818221293419733401962809500115805503827621568355162639363377137508303506259203716469514332269482621980205149903607134219833496337604691144731513572929577090451278025591845221843676)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2317695794469416249623635303184,1274166735480272073760805750426476581231378,11419293828651806578145828566897529738028391212,3723878398533602377991739185966,1045463086836506913845214545636024539978545,25231862298595339648673559995783987,3451264850889304993566124034027574083539692922138366028950365619395428,3195123957153871455613485682324684112929212914672803373836193997233049,1125510093560896173292978441370740884195791339521842077,2357323175976059072650696006562,1290500289092477120007047713568802945899432,390023151208455506930438837637286667005053429698495854882345163712,51428197150749594352640976290738901414291392599544687695797235,12683959120015280749632269479220144543723538797096161861407362801588534507461624557156248347417599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11850777928583999749436464812180828915173704175647505051937038392012884599131477792248264176138467421020050108406641550615872343254688625289032944642128732110166399441181327951175887168197355078011223081187442394097099681357589377091547020404646427414109329456096836476685368206525595937489740008946872689903867592337318717536765809599260417648845978923625848942356922578551688800912268188742989946568839644248033306855059723645746230497055453771768966346579389271560923508903980060705128756211731488081438417218305310004709175235988357325595464576243243262012118501304599394084855163513135135225121258857043585977040679737519784796620542189123421129114793598456707389211697386350789096702062098740463369182388334870998808653598017013168365042379916641467192926722099598170976233412893978078537609519225092879394987209868634013286112784971832506081734749907726996174249813406195735884406287433880868119467800519343157976341409390429639036096789280176289586332848210557640422969657062221992330551606863106319487503603603788794435879721066294671934315540238079834067677736099908605063358495309772633385314355470969554552465079169869938741213929600585248229335886797726580996184384763555927791102605566000287237375466330806257144906920038964679985696901682142454425169382034447131764741460987913683558642171579086415366159872060329415762556974761374091417099889385649292730706012417703537870804434874207927401199588950903185333747899693200035211168477703871857655155476938879767573413693275197534832471581240766134754570563712018960372302614041968510068402111512948974207524857083693831565817081558595396077860954314983291834958107362446967563907638600309207770821023173847005453976391365950909129066413911939082994726436900899783608595254494315838357679320549378231972136653270470899861891260128596704019633120928994871190365434726704051067745790107082136065119190587330029770537645959037560210380500884755432925369126192067381947942967038690436231682347081662410980968744205468631289604120654896848587587166599965076351978029829919891355859428478717186704118727294383350222534403567122674990796592837402996804501547157519794810514473035976772860644974048284117854655149620812984531506773103742308342775675303750029971328912143433672324061382031613923038279017769458536577280651567634778221429769294815097777941966221237897014497577833672694337678076769771801383498066810225747194906130203633236266614585327730121215899982091261527495933354067200634543468611780212847496111375386408900245728016947800585199883307621156785645918005748583386155296560702123247287794941777713845049011555831811058396151205024244117112571788434556698502063823189530160095981147919745443154952345974771416231661950501925622476068671854207449629811190817457542890050265764970337679983027192910137227031582814128131100724563544845)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277856097503612591875119176115588551549242260684727950438,85080734113695610434880810926968806505,85080734133492979066594167933251492975,19230042004891513066336222298774640,1393965405119976311994014343617739550104692,3060342538067312797528396536949,85080734113695610434880810926969330807,2436561009897618968197820128377,276876482852898333780483194,24015403004543931401038843736169595,309518217906306064357268605,461828554846816746537983103,1393965405119936693077053932990426079304834,24339961226686310250395827815455876,3050424501049752422387882269829,4159745723053954642152066522246,1611747450475625213286473300916752916552842,309518217960358043091508363,2270449032992933821782380903406934020234388,9817280525885007812789975659814038,1238086335986491268133580741783,35421784130496021437593,28883300220580402643788181124979866,309522350427382521721101467,34093618750726335110301,454574999820996384031808671,3892234614885201898028365323425,167500902667128020416826783050263829668,461828407020607583086943397,3763492480676610735434146159782,3050424501049698372593137065128,2218658173032098639815028776113,309522350517465500525960371,4050661917871631396599383661749,3050424501049698372587767831734,18243686561005654557808087485114705637470837947,10142373488557809100456557798530244,24989077562165678022353925388410053,80427868191265314913304215336900893898,24989127097901136785827552086334667,37193104124854432079054,305892768649011490688343248,305892768649057679571950802,305892768721132865795923156,3119751561396466806824578522326,555407955725550533873889756378362844355800,85080571794990405781694210867874372829,1393956101173092447338212755824855945845985,2466267943767591090154230521059,24340010752750362402902629859859685,74445774203715787254945616538280205542,3723869934872201397276067011816,4129890079943263992403891166441,10385792168764824173152388099906798,2535607095586705468452793916656,3070240004454149668973682400497,303470489268775985860320499,135596834322724938003780128137981992180,1045472393785732161168188804388404248714485,1045472393785732161167450934625455866649846,1383073708244919693518825412262762254245111,20771653705709708188323414859717884,696978714916545803743622939935099366972670,2227012519653604516969650643044061765901567,10142413177601617588666006243122435,1393966071681293525720833335011433152257288,34535439789602838322441,2377133843235320707275238153482,85080409446566169586263853060223278349,36602664199287515421967,232136189759849295519194384,232139437269527187453943057,374183153098463745821511475211967241250153042697919765,85080896432393560500852723380489985302,454574557099165003281636635,95841328412,3050435381382074904257051630877,3050435381382074908655903448350,3050464403865959064571037162783,309522350535497504375315744,170161711735163212030488837863302503715,305895129976429699126926628,422248705957159,1901671769201714720458137410857,44214974365898902536844484252674918008472383724843,2535609513438380704522493205804,2416735833167915194939288624430,44214974365894249751705042562472903095274088570161,2535609513438380717724418383154,1393962083753946954197980196493206432521523,3050406367162404153156858977588,671437375683057604647930438034640251926948766224063353494144982330,1393954107331098769964994128340561229258048,11419337388782131897354842801390835629199203650,3050387024349290319090063023427,2535609512847994848568916417860,1393962083753946968705089635530011438751047,11151712112846314364934975364545932863846325578,3070244839271966386558696987979,93547211899800236180552425446599151824621377953101,1393962083591657954718565733785543567744336,170161387038312338023610018908561218897,7601558050696443016214319091137970288889610540590601215319,3819512132757790040,2535592584787124941598610726234,9087618902005669670419954672147804,2466271568626570575564973415773,302264220284781517201022302,2535609513438380704521687899487,90989450219105611911955673714253939524076925099362,261155133526676650779712867,305893211515041631793323365,2476144861367676229619079421286,2466271569364566459110237281640,307102579966384845933780331,20771693319789193838515605217484144,2535607095586705481650960506225,20771693319785061695752510596193652,309522350373304133230173557,253901939080186295048263509398439959929,5174388188365004046107196731675076593772895610,302267762492004611255803259,275661652363574724636482940,2515783127635283298063940066685,3351078359224917375,1198400919546586452236937338244,3070232750013770233668269219206,2535609513290716715120078396809,1393966071762413254568725784189608730303883,3070191646535903336276329209229,170161387176995477069626962895728024981,2337443590648406740186889231766,3070166259093691409269766528407,295010370201167567222087064,17688162846152130068757161623690650,3050435380791761079494198992286,170161387157173927707353516520935267745,309521760131528181208063394,284125314881608709078588835,1187040492654556085498254464893342642609572,24014927624686742370886763183381926,9813373359747259914436883490899891325969112488,85080896432399606901774991719746805164,3723878398533872664338930376110,37783490022612004642225,67797524626382444011397843746247810483,20609315192253433193377055350201781,459410703171492704633396663,2327604145616478826740408556985,264782501767774641478081979,2268154009510857614275298368957,232140323415804269529701822,2505882025615091126907235737024,3070196483124643542324197760450,24989077542822274594695097619357124,27585225986602111447124855753579974,33507541039267740267925912943697353,307102578200817654910197194,2069166696128345225447508863867476994956749,33507511276721658901699567054593486,33832128924828120125821589575048655,2535609513438380711118757666256,24988770503469386293974805406064082,1355847134777367443422545915224913008926163,90989450219101622767268362187481719517346709642710,2535602256193681843239114415576,2535573241531037015198573436377,58491062406781639478676247560183127516,1274166737914488048416515396964290939330014,2317695794468947829082900405728,696981374021623979145520266242244528086502,308312391481989175639514599,4090301392622498481252409875944,3109856503120181183866148920809,10304702158946406833337084407160298,3723878398533818590357076352493,3723878398533872664346716020207,253907698650631610280138872415893888498,1017715208382050300251315152331098527013199878228745719,205375867702510262222590531748359708156,2179001770811017847711100739069,577188687043804881214510415249475293617662,85080734083975374691255843334925360639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 58949619096345921742333041814247534239109129397137103801572948440326679867954635520977966129786388076818749772969024204426016111247678437187679596345908755493744069291826468204914014294907415634166879980725581331747678367897266471270664936548073758718180761990930670825164450375134812812154182619755478105322327189512760801004339122970217151912013666408848629029743623441855416254364712109753947197952239987968708770208236407911194320529963563355423358349542305885854140187446619787660302154060748662682104829704348423521788584795666437840854006893350123102029135173342710533093195705029500248107091199573099755941365971075632527237583693033504255936913880805919872770035663522201539835497228438249427852798048396122148722760674798798857971341665460568753439352084903265617443026610905453139471296004019123438334286573422009797583229741916692159463081855157795727925135935253071451173737699506606673924246654652916426186423406348183544065065752798931082555268142721153258909935001754943032787118916396910965050616268368623714609838343927473347425047943196657985872044860574364186647540688595623310944208001050739992456090342745651290469079720521255315050620278909316647073990834129868951498994713083714521659805345940957343781795800721814676922183633453311438940654318970561316130946792551311241991357153833102038941570315914894987125686505709749616328300021188463883488807753099150945103630202204744953396085126984711667768959783779097097132866479702535808820227068482667414466855313362523908286005529762250987110173886405910819608505084495143040570953369345698679593106942764332446537106117976634386048768016391928289809291605565184769350398248986901899744420594176349500603346137915825078004027425612933220916734542825215319492862642912234448606776261143078116765944238014234336129940063823128833537095054018728100044024731696277394839774374931259767301028399600616084631292540252980871199173662802765650005503692632056874059756525023440119279584661295157545501096047834457450460405505914992709738460109523808890554589975403966272063124338996057457249034196175469354729893486737928970578888115704676667895693368404811448655474037777866966228722133555949744147766689567695665436447241018528367018401809802769394175990121305514661558540469069465672332269107045757852261287349602991539568127758594290263263083773239978827582454232182458673110926329088295914660881311901892538534387155021237015589752055271173371868175542412548720836606010934818514699757578849637738055121804392848905118071600154255739243117667272981536190258269621600708540237911489218724374256903373415179783102541055871387381212094239004978119116472132689657321762509784029537507093159671699547021700858074517310699213832894971574038405589001526322904136752004008000059103238956527620760513438010765073363806725671917334956822855211720443967469207983946818763096526252451058111340933170481307431923099004939619917960321316463201891061791983564200642053215943040135498867440690198405707620807021569897099531901503606091169412934118409401086811767484487767870412608896381399211214626083587032135406522301137772513286130304934524428417294989602413068524934912680975972513645464664653450549703615552912958743949708457598499830139053474449033905203211641925783960374516761655474227091902810905010246350033741351216547085207361199583828955766418860691100952881750882877230066699711308853513300119174033479043944647598889668512556002704915294347615952509208088829924211642953591201488685072327089810118400469790255474628308780472)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [924931777783629687219590047155542843048823326352023058,22717170333583424771511195684871700,307095494705136548119059992,555392667169343382335576779598782557101595,3882326258719940343936451812893,1862054061462415769927009312286,1862054061462415769924861599263,305893211316826068484103713,93547390164169795882669416037524181618091862826552,78432889818080562102233055728447397434,3050406367162404153155515981371,25069612924076629232932020250254915,304682366567314857698270789,3060255481682175350000681492038,304685908918776304995671625,307104350277216629134728779,307104351286161486278303308,232137076789023220387847759,2307798318193863412611398245968,3549205980934086225,35126834603619243171410,33208084958790971989589,1901671767873459075158502284886,19960278086147424687383575307230807,291384330359841057743478360,308308554216915279507201625,308303831273890294772244058,276876482798848542256012891,302264220284781502705278556,272039746358481350119562845,151133585935835589569191518,459410555597586292834475615,272040630973543352835120736,372357417537512892522471009,309522350535453506997755490,309522645611279105838259811,309522645521233511772429924,459410703171527889005485671,372367600176287969400626792,20771653702080126229825986624495213,301055737187024657055358574,264782796915679820830973551,454574999820965605759786608,411053227052551430178741875,3525789856442185959491767672436,3525804362961725590651708677749,2268179400643084937144448982646,3050430545678850488933465333367,3525793483957514632296224038520,149555918818317829568758157036308405881,127621060600771239709948209184481746554,170161387127447651171913548676980547195,2535602257226753569969767325308,1109328479248702872074074791549,2535607094700324881042642050686,4090276000014495575089557380735,155537931874327154347719162468929379968,165508034338067274143738734399155347073,3050424504739029172934121660034,3050387024349236258299932614275,4090256657200985369275139726981,1238086335986941628096317267592,8600633083084024112648552952438409,10142205132339686487468421257010826,33832327020622881016240913838644875,10385792185693475230774514389130893,33832128924828120053757393903427214,1393956766192807864975043926454439767973519,10385831800987052239343518724791952,9087618921352024811390322480586385,1393962082617983458752626010424546877775506,1197921552703522932728223795431397799239315,10304702164991035931339861804752532,10385792185695836269885367168310934,25070296340730316931745904729923223,10142205168611741242949953351458456,85080409565416877166995646704291880601,83086161774936595842370646887915396762,83086648750910034172654521025814077083,85080409565427757499354152972433268380,80427868112026271033429461185101340317,277154422972770233947747054236986678942,11419337390111684441408814927740607487933423263,11107110617132178985172922802944878480742948513,59819560017913150879960194246011723428,658855789354739952179614824804237683334829,124232813523199499542396869181042300533244967460526,1137445807864647083870656279453923267145172274601893551,1248192555934793988723529972610682611881254232887860912,9244375313765968602896380110397918853172734368122965008049,63075383566513484944581720876392056029989186905497731722256050,2476152119350389041610709868212,1198451699891823006217954696888,696981374102595161235098419262841076457150,696982703573979861394791368157268372233919,9317956058758073430759218042018397655946250032988809207494,2416744297419774144188359548615,10884048715314325628384766451984207245547151051,2436534410725430145565474987724,2139417916241367092773257387726,2416735833167915199338140573391,309522350283243140362936016,2535602256193645803446979043025,1393964742534457032954060013996527411273427,2535607095586705494857716997844,2535607095586795520657890123477,2505862675570295097027421445849,2535609513881102575485661978330,31584104833201075887835,27452034198047490154205,1743228743095197694121862143711,3109858921414614328486222700256,10385792179645156549684050672262881,275663423323072194105745123,631639182581701491216328069953291956657892,84415795537755828520043395090938601190,1257898212318209692665838444266,3351078393316220652,3070244840157428127491186433773,2535592584787124932802786139886,25232387252879811866067955029778159,17526071947304213062846633768165105,309521759915322405422931698,430393531643407235837730548,290170534041230236980911865,4169562199379942833079845461754,17201266186720526109506817352965883,2505892903733876423708277284604,155537363669712743397447774189347938047,1851340786573205404646491160354512563904257,5709649635919088655512741982900857830319365891,1938418523693103515270380496212275793895177,374785747035486605189783307,461828554846755158048349965,3080127808732633588212000038670,691528875508913310793031386910261880495889,2535607095586795531661597351698,2525695107773648283055474548499,308311653576219420471172885,37340209683300512243479,2505855422014891020492617424664,1842265156787323341012868407065,37783489987422799666972,2505855422014873001692840206109,2505873560772702162530139643679,3783298310312817347042902777633,308308849382854663074553634,2535573241530982873046192791331,309522645611292308568743716,309522350535486500937539366,3763492480381246611295070232359,232139437521728770345246504,232140323776226382017634090,379621450331966117467987755,3060341318957683344359503994668,84415389364677179124871669957140979502,2525681805457057358504417730353,309522350283243135798517559,309522645737445878182715194,165508034357877941549763662685065453371,468285033373239776586210792628156408995645,37272306354354142867972021413906551431710042627903,631635859755516942799583328910709858901824,19554590263066253544172814187110210,1197934844983480790348695737090046016692038,155536227854774942888634960038787555147,299841940706251253621759823,164839850170563486015851922487748730706,2387033729982662174168150744933,232139437827973541247885159,1393964741803775298120152052659046749347711,299841940742280050640723847,421299991975367779704047184409833426588664291809654416354298863545,766340218976010010840689305636897790950062132175347660,1901701993380420958878332624845,15543226269498245564073420580955615192718673088875906493008626674816431081388353298431]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17574541644195239192930869887110356355730551330549845258639178789499341265580368575962945835184891575852138455299979140177031237384981916961303316173946739131418286878620801873079733705576670075701596364216445944757762202323139799920787565839232819492603854603944392029444772938144166034037652392140013716130550393990051006555101387259391199853159014906057062186338663009918216962754486456176848736948606901221054921600542105201548505409392716675086937889480649111506369015666402102834022816769242090048496998353772333333323186689625650559827428266564162016065362770519644548305985977863036626970311867997781279447953301939398976841481045373321587860291687890214868213557583826284835042618440399932636005946461746382142141146185488920323142178976239919847914679341089446039494024781381019942640490799071076793259312800312382036685051652579197468666115064125450086254237772178033908213980902505052933870535760703001627646065505525964707767799617475628048986117674249555190739004586078748285687587868623541095450810696959886916975608532312471685096082409730773857005838270385529877254965782908005132233772375848862050132638148693883236417591068572401243526184781711534530313296873506928052420155943078343967919713051205857147770160874079997339956204255991133284521675936097741420684344807750197389351175193899857196672648481103482976169378701603894356588291515857876343708984140095706270731361628718432964311110146949440627343371912992227395083201034390841586724497301594212273188233986239997278338462086405452841107403814947287148165530992913053892217703660720338908229552845330803577987626283416252782993450505184753562818195437343370047724508026336188920587359534750898896642053579491968473421700950792012972840847253507450229295163400900153264725242583855749722683925288558980858462836574463032008263569269711356554020229582619509645863308391219241646422845884595709631477225144173396715696847293863272109773669607424604282230960945402092958826256738767741940790007657332908319053344768133715024212435074107019827192573364266274020867887473136231094117029255189883317099964392285626689243809226579462276846446168706103894968380679911504889067446712542112559219395170244940009902952013719897770671199473431860198696421146832775150022345057757464740278628297435249902610707273169486613473783032545866727999433218112342640179788536177621392894320337384658704415202691402667615938348411987923996940399714370665295694405711614608793295916908975882675559544399698276722046534006071294845639797388762219324812398256337827875566891734087213004645263283093135506613304521410288435010743986951556948951784044232867364581454365130209132719720168847331522315552440630527201870400460072079237129834933268059135741949807925212138656498759588674102657484828305657781134390502055227320292419951839493761885860689252973991024963927715233956509849012862065359010309377164606970151667981373009248519195905394764002689499714956221224136313488968575205615890446396006942110821195762354747238836429674963573261099866049179553186914613674466890968635143070021624841762861682288976875186663234193625604472290883923548386722894873944472220010637316685684994349249035410650472349562071758978044152667055750309214542981287597189933383293944552551631302814459218894195472648865574593073501890140938592920370845619634987515265520427610509058939336728029489619977160418411697666471547948016934783442808634506644434351022028179538942498732277535613391530170441910085315633397726645655003934900887573710360695618564783677759274429842388504995809331187646577676464247404656634)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [290175847027696876595224608,307095495515865831752835111,275666375792860923899846697,275668145167014355499393066,290175846847588086878773291,11419359132290035647760172272278335533897523250,33832128924828120053757395245604915,291385954105731089848115254,309522645665377289028509751,2535609513290770771524779253816,20771574470293638699976293981855801,2535592584787088904016773521466,170161387157173929478655296354956353596,1274166735480272054416074121158949246869565,24502240263407307255064124298731583,225993748123297664182642430146966757440,2535607095586705433268421828673,696982703330798950301011905231397888139331,3050356800613450073411470663749,3050424501049698372592063324231,3644748160043960787232238346317,83492839502,77050191959,85080734143383198392956350007671038040,279811905220486822755186775288039219290,170161873994436420517592073447528210524,10437973916993133313304611910346991873682317406,3842681952546502449131768651871,146232605647891251157237260398805655649,309521760167611957567561828,309522350535468914121023590,302264220266753909519622247,20527908196028086056361049107079272,309522350517430316153348202,309522350535468915193946219,3050387024349290323488914841708,2535602259293131190792571592813,1257898213499792219662293147759,309522350427345129734840433,10142403199118751949583155377512562,2179031998088632935745080139891,1862070986719092325310701674612,24015492190628864643013307981308022,2228539928253725423486414692473,615302305899477270910535196570884424835195,11419337390112333448800734102048920557961879676,93547479525073513136266762005567082693294542561411,1393962083753946954199307965732154125590662,170161711735163212030488837863839375500,3050406366572054293003138375822,2347411190672353560825658613905,766340952314052720636727846313789232048214122845708434,291384329783294536016404629,461828554846766162560098456,3367314186239072009213235208345,2179001772729515266772325408922,1862055270388235384555915583643,85080896392761338715454327031082393757,85080896392761338715544414417597964446,17039707665120274088873382851348301961787220127,2693850619857224027070871642273,186765945317449330905674259475242557605,2505855422015125207673240854694,2535607095586795531653274837159,4090275999424091667344141689001,2060155902623273661480957255851,3070244840157428127488770416812,3050406367162404153156858847405,4233027589130396953784078759299296020976923550046038136068740934770867,1306841153458658967574555208856757248893110,256319723558434733344596151,3050406367162458202950262366393,29856974723799454220641849069543611,3723878398533872686337485447357,3070237586159788581946303750334,1328619227943643260345179929275338797883588,3109815400085126236027799544005,2525695107773648283055474647238,165508034338052766886329406259382460616,3783299521305122741461758976202,85080896402679366139698865363563618516,2466271568626570575566047322325,295010370147117773816504538,80427462354844692869505417152080158942,25070177490018751505058565048180959,2535592586705838537842411217133,2535602256193555731454431830256,19797969284462789789188843414659313,86238766787806195355974830643106690422003485122805,1045404594881594865761790211022731503411447,257529536695491077269889273,3525783811222792113366019252496,4708164566098476023723227593328028181439204198915810468251,75109576409988840141768722878856569244,85080409565427757056632295203404030365,204721233759351578494580298132187554206,1257893376614985299336512184741,299841940742086534714663336,1045415228786829455761797949068030960083369,1045415228137732917650324074786775141327274,75731663524217719672497119274487340461822808748589907410362795,3892315606715947087957032313260,3852701525458814919160260338093,3971543769230211425550576263598,4040868417629307667988055335343,3922026173857911161597739409840,3971543775429326372593704378801,4011157856686458541390476353970,3852701531657929866203388453299,3892315612915062035000160428468,4050771931744475763144120213941,3931929687973079256753804288438,32129238419872409224308235301200311,10225384981258663176892236027413526785121436222618910007736,516727000577250261119902890124634785101265354055631177897444778425,33102794100192273748222809993126330,18243686611517535381830027159321738590411760059,31885849523972140216861078991053244,8564041564191484836883591034997231456145351101,1045417887567339584087673761923824240173502,33183923709585428626567723789525439,18243686611517535748265115081422649414880797121,574730042799074216134132137336792433240805111194853826,4708200484693109036622666012829540175550220240329478644165,7601752614929860207776204852919563186848280259261680984519,127614975214273275823576868114226684360,15577999904083731588509743625511369,1045417888541014099398050326985730058035658,8564166793420803048093654938728425091928105420,1017742977359196276095158683247372732075721683496018381,8564041548903658935135530177177711047948411342,574723100131062676027248107208826841140151016480711119,9023908477219271235611990726329083103990123674870132908498,8564177683784798918624673400602329491743908308,290170533230531735378207189,8564041554221706822344680990775962739557999063,24015492194255642137883793501069784,3050387024349344368883466543577,1388479678179248478311899987806571508802010,9902576340540327672170317984614533796747813343,3109849250008075445639590814176,232137519600972773173240289,8564063334952213800136677870702441862288056803,28558900489821458171881489800274405,8564041564191484886412073676820866642938569190,360275538129065881879421415,8564145010695967387958122796378375657061818856,19554520926333467435386793267044841,3723877189608089100496201884138,253898125888145605391393394132514775532,8564177685115730676440048972730814321442103790,2179001770811053883106263671279,11419359161533457203220394509570569805090824688,372361697218184384223158769,85079760340128170626998182576533316084,642511599809138600658772494793726065517045,411052931922660649335398902,232140618005263095088980471,2416724952245188803124070228472,4040782583748739252703300100602,32210368003878269464707326762230268,162184315222353895374032518914072781309,11419364609377968146825804879554119413826331134,2535609509748563508814213521919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 23748217949305766417872562559053699197121706957192930270535605527282647232725987553559371335429594740637509625967478792670397334324935876297345757419815310743638584182096145237963288377294421815345402562014703234471385380558688422747214107652773873634215044722271014779451446379260587700276851546332260341417340388049045211906578613069800831217627718872948217030466134820642323540191654856425805968576666948716619332204315168112443058269740598415140962600677133222997118815153291419365753318363858045375182843880877658749195864371559619556748463474812682448681147081150717213089262948031601205802695471630023047548378847416680709128966426304466959951947853565301838491532325768761503148016289806248196964060850945866165553048078850484490769696373331487142747435763120586570540489651694671516698763722349402909887372033766512262756046896696867062134037556488994480403697153018640125465287194533943265603658609755310432291867198541595977989445984509521395017727355287029599447350953811064431896871204318789835628667427058436523220166948111661813787000152506284462210423629131023718716013295266666241521739283240545850525609977169886755186427910414670211223901374890467345939789683389118809809496543368003959678386881066792710106729137294157923691862827278243394775543496110798497900905770358658749136836609258401108370115425482597363104685663514854504281800696754991473957185014413297694065994679050504014760335221198733703989728629294731859434491725321592252580665444457656411596677171346574379099850527598104201309628988564826864811221239002043640200870654461824703424208532402415742799429778417855491591248890924672430730069929741410013522162964859344166824148485596882829822927196106674864056288408886122088265750652512639421599411592589066926225272652611106765127600194854870458841077977731625569740787892691954131533770632595348145889460799513860213240865884750915316873296343533401069904357664898331203358597629453863866113950749122414015098934104938871797687680607290599777083534753614428612979626862099123706028710311090335971636241279140441831813693867471366343264243515095336728404984070871002565699603408176911809673316322086002900933611409377661046016629988024505609810434616492034284461406020108397024348107004426676491692046857933403539335060510528143190820615892639317523880672796339202551082909384850447302482239767044494356721769967944002879315042257727282114674493870546678677355794992850311432101078273201345647453874160909440561631254713970224860818160141874700670918644240771151033969581176632092650098601508765094552892728118749608460040851924282661094622948407745607155302438177795285440330952333552662796699929343840588086518152735758135731330582535145703443736256256034535656035370401376091607649081047712603909172310280867605998895138483591040978613990474451016552418312763114611045169901216244263816968427278080351519464368610668471203402395707024654552517930404569126340714521256469208490837203098328409504804573629401819713826781239786855970099296441126254639769534466175945149993626090858287727561863393948122099505053725588938683007461238456729577689901054370365248227500636158404696081802682292011221432146336004063361566375695559026072358804510562770731768072777754292829233203250499572690870823239685213954531904541376612880696863272927300021593238681663012390680409311609265748102303375898077288859081603651799347130727493586727282785214629472293811673004821631796167134571944577890822387205296444699911369053941779050080225562563135824711791774618591182356500263596348060044982555960889827837818912861361969888263849545032563193)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535609509748563508813944889856,302264220284781517737894401,2535592584787124941610959249922,20771653708129330552777185116201475,3070215825937757376390993781253,29856974723800339790458168908751366,274490611761449387114373338842778411530,1017742977359174497359061725482584700300035361186456077,309522350427382523064328719,296219591114641966700995089,37635321559668350362130,309522645611279106643567123,1687985307406472212181922545690290837594652,156867484299498984165461861715700359754,75109576449606548619117637523169550924,302264663042668083249226321,112906711155224912099422375519158583611733046338132,6277865080625567611820905891747126396041029738580579492438,315961986183655411831991147991732509683763528179264126610726658676,83085918386064874237383499096763179663,28558900509164714169720502517015347,10142324030199653918863712181593045,20689959498930699710053617974125560,6277865077702385691632079195716322425928993012401013302267,10385831793732464285971018409092092,46773092951080819068639963599177025570432208118783]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17806078670469000069565914282649992638492895549622542714784323208776152580056405480402153365079586575961138185030715674188077437762208829677048940123121732671623881633259365057296924302839595039981334878537995085166499110002510393015548360175364206444449599786018447395663796860184336934939654809411714113571810947278922416830628800358035624047512360447069457366085931566936140682801526869440324191840713723019150684217241367221521782125637478192463759933431312984459758307077796667648343385338479228390906381115165412638840424019370536194408172127860988207774750897073770563766576888253673500167697047855236134058890074786856158431208730033230123744884357724612236479775548553419514673148319620797228167011763500819657272322711193793309379029680618967207680452856358356653728333013503299653430540031945777193372130973817593615624741725446169786205099409387864344132995116720388086636856328132711745504780656646477101216993196993773599553662896725112420599265507950163199305399872980090984181035216209683192584614056258564000568077827360587921027182622162320937382821894404066004238832505311698768748015696625752433934685841819639055352819270059270297790310666264709332580628811926133467656184957101073485476708585372023874515889830267808524874905931347856374682139960482452118219147854086616272415064752709141732388370063027965358790415449226429101025060432407058012908634612062186354685396610415485176297981327359210082214750769307432119671011690547041391921468339787764721517659980303498786694300893506591892454949493272926135768747894520794899209308915315360898963310783303298098303512234126257186063964040811681660000505722397280777796829610803199057481677413356612627876131524497343823229512110624299893295360920219804801473690275098509485530303783657242421176265517979505192686550297472451819488849274071369557790668827150491680275469216641854544681153985229337651495386717338918127600785813681830329644777393037416249051000175857059493586261919765745898144581867047985702388560078241671344777732041695963261173929903013404340706215335923494131511566794640021807775159300375813595956551190208888260196453863803859550197251713172010010565230340551821990829616265288223901594403997256698416662297766312121078950730346991310502210601113207234836223816619503014812148972309376973976753702567054688985724616426779204748733364772500983332350440132963057278885403187507029556283682898478794692320400607587601337824265192649490417341770088406456912991405556243657090542029615196441564848828711269157766605408334327017359617348652783036695495729433209351873153457432012613341724774304311851255809937408580979576242691732273532826513219926524730069565997050072838425096824916881671464114678353296733831426243611080612068570546235472894209980885356899959027769722515020695251181920141406829098028730221293685542830988059795325670858365882543771779227320077451786756035719735183176336978234356009808)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [29856974723800044570495393638949889,1045403263949579538305127108305914465231878,275660765694750342608233479,2535602259293131170989013640205,20689959498928633422456391489889295,718427444888692986358023787275001814649310910455161898,232140619068112607148024908,70157654437044744665127000751611308148826491266149,90623271874026129967343820580148908069704830854250,3931929687973529689284308771949,170161387038329267855205211948386886766,475120244689819433395430519,299841940706057737695700089,15578604076861231037670026576209020,10304662541230549940045854631142526,1274166735480272054415926547206359570457727,4708347173788515021219235689148760529034318177525319836813,38569651993259866783167254042120211331818345565163680698672336,1393962082942531727809469752223893293114590,307104350277216626987246816,2941499075186286837969188070625,93546810431906919612579791893727055219217166279909,51428246232531538475584521864283959271444793836034936582481156,10385831793732464303987615941829893,3525793483219698919139366249735,30830530399284500387288126004831496,1274144802893535830630783282942188835579150,226094661426368320423240976,30506011848044368562140501685609745,30992789678531565876379096182629650,252571494337902819915676777259990656276,4107678717906167062,309521760167611957566514458,275657519067782373536703772,33650104151658132120862,2387033727768998828933336573217,2337507670653596726175056700706,112545796368651476070107927611857091663056260080931,1248215940095051657335478030690127781386894068532061476,1393958760278249887178221021078019966641446,3783299521305122723869572932904,22716853391916786698027702912460073,8564145012689565923378682229689880355033720106,7552712755430523876199200329047419989971406471578446406961,3763492480381156550302202996018,261208878696200952742236618621892896051,18256278296236598025810060658615606,275663423251005803974665527,170161387176980970844676684979235726650,30830500685095894815801069962929468,276872350007501119050229054,2535592584787088897419703756095,2337507665930563710560560653633,85080896402656396549126187409244202311,25475944474770040463735069931808072,34124822284311412324663256544814892343561034852057264661823149384375936334,766340952269407668782871989871463482065468576319415632,37635303532075701675347,206045917960596388938194337033578915160,1393966071032097905252500882256162694636895,170161873905296274027121170022446146924,2535609512109836822241314645366,37548937880144797175763857964144451283595244754170603739367427574814287248,6277844124151448780232362990240328136149478973919724873130,6277844124151448758452961792516730625409100161146990929332,18256070345281507152023085996058056,421298987540878690133988674220902984567916230887316745353721849321,696982703249500886758034990827336755193322,1285033838554064409278150461741879756072428,517195826815979415081112681247479920998075785648288903329385900953488899517218962154437945431096905094933802857833983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 65550812124340812229221071648896264977002813684178071559827943181213013681623045250328460295324144596615210824049236864727711725078758387895290279390306567529668010042245167502703938275484050964906048970681403168805136171199777739247563671945660284830123489086131526026142109403480701909677842138618417493509424266936409225021233788458407950544303142668250575115177173509523022927394916887607662011421929289192528535127305064991841369861155418660646351967524860518929459157833616570030128260119759668316624911966887374815119990063920045722623181440072563771036091356253327958220570073284000921378400411291001756755343362686487090157372729955568336961126051116532378275048434114339286254055898260056445061326170504800345332829268045366304483266986432928966088171552977662347380965929958600386999460849732037201168020576634161654962572776659758431180113824161847702610110334975473473780735599382547722675179021839933332251545850649700766638278998198128312528843663766471438046915423691646518025396729591155686360810491060874878472966875750894534828133383736390267809462186752385459866702360315396307897413644016865541196824988301009253662762265004030460573404695815427170983216131907977147703794215516757367907138352213737876806466048877557817093732801551849691406290334908719544947955056797388893359179284143006936653758186606062044991799318289558655521733325606433985528589124764777523936739902383276185362074712806149717667941812078750299707340012406068885401308686094109975298441399442980402245443887945300604279972816838233195621780366663333872894064470581243218029582529798813534378709967406686507546639993907132174497149412500329669417058857067615971294319647020915748582872298507107747349257980053191515739249268595015441050255551511122656426751723936286748963746730444651419125138220359824273180303118424424008689053066711505369966337375383502527291827501386142590454113125126968641911322945701979992805677662393533602730186840539454404162300743395970651966579576791387137822440396416273292326652080573558750320019229287019599275618108981369929829363409103501306919133933810305828288243481804006304178812944540644311337654002413951516298844632187825757935933183280912930555314157649860369717246330344208208829232304054438004482243435278856791366697998525651596177430065355100763622264350128820767891926744954503568013751661313791090531248381872991090878042149041626952069549943066622944601454361963107887723167394215940947458850074212266766901054318202733611401401138996062015924605506634432388696897055031363373566599933663936137842438328836300597805628750354203365440820132788625637453445005860088278690090823916400385673098145228673269757913168411484301989029648010390568376512430965108122608474056478027386936705155629418277804895343556649324607362613789011103401034127628470749472087743080268815674989936132498868006828356751096686400449882745306249547224823441973777853121452840755647573074042545598866605544769786032955601808385662466859740714264263615706356656055463823841633177146412858616120261049420732369086458605497590423163250462406774013353665476314066735860872)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [232140619068237953353164339,766338394061456147272090062563077468922000484546684473,1393962083348219533963760292871635090810426,152370109874884235514584720543080860936445150570065,6277862083083568280588020679395955043094773501509475018523,2535609509748491325873968817948,1393966071681293522087414579891471281825574,170161873984532899022122810020213040935,421299188653480177312646500013881793404426105495215850709698520891,11419337390112090129214964938132226970849650496,6277808190210245677745917799418376321168174955984439257052,170161387038329262984850377153626253278,11419359140930423268554198479561560370745485279,11419359164856527192682684191830087455791687648,11419359156881159217973188954407245094109620193,11419359160868843205327936573118666274950653922,33207976850400554952675,36749967916137334843364,11419359149570405241156151653436306262567725029,309522350517430324744300518,309522645665370691153438695,308307963849053923833489384,309522350517419321037072361,305890997725591199973976042,305891439870876066513070059,372358007833314454061361132,308310767249662008489846765,20771653705709708188312414103545838,309522350535418322625669103,2535609513881066546688106080240,301054999191141112865400817,153551437575069246501988338,305890554174958949322237939,19148862829528684590510480895780852,454574852247034997724981237,146230658279083817792557353573640316918,3070237586602492414321707231223,3723877190198438989235613902840,2228549596708515042955090208761,3109856503267827205044978919418,10142205125085246017967721440159739,10385851615280202633383372511422460,2227012525819863090485083991588901069465597,10385831787685474004658636735686654,7302192384999163925776390898788351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 442096592747766169177540063515783272756464301240241580402296801245239477257618730308697364213006633080093674592758577373418302363806932599801066167732165441992558143853065931179808528151873475390302981098881219310381672428924905641066198008362620893297229553675939017897086283189933886966318645432815900783196787192951774020495777871262721518373230256557632587390608919344877747744804519600128043149717719631835489586971159403839408694204880782461049327157233891735734808737122145288664441554076919645577032114489753227532711111469971101445916192063817823242440165716499011259787934186548078551926266185262189381860237186752382159980787718202464980391751201504192975864927734806044139063694577937462099251901289632013047067968132941357302314719390293188173377343978653286924574004660407818768188601720296435380930680265058575438143816667034554118470731504938451984000128123389902089866971389103668013245467792612731529360288520292713016019252045653125805027952983871757607615978830187294743232836261767737089810403592062482335035866367549688944161450139434720335208403182334203060814291124374148380703052435048742735110810957410060372340587256090918414751925817940686847661231339653315368885477340475469632911470408079220123009598635226211935028409077529803360941777917143574453600199585498624921919417181364390240642031577738880943713861620369593803637462383250109055634069428870824846864215734816650678814638954331220781971568622570560599918692795362569406009611883654337309531252701934151656868322860909257242452611359710908995330302769432114421447798306702287807212004688693870540017087528511682328824807894162546563326538513956022488303195162487847881990949111114518799335895341616354875038506448665013972754048958625271377229004082296095133566318893357027057179070382952534372163195927706095818901267851810314959280696159877324694587217702458254365543089314807877834249150628851014977589947591945603736052829805270306836662197076261926850181442728028198982071786565410914585052551773759567214715569809751340957542982287700405022271524863412938004310375835716032590078666992991259453547058031495475650197795831454657158730751139516943481944790891993383933798093432355482086734296067184171772028142643649169668198648435022745861274678605672743883160393027571014594776266825455004592932250961585547986009083880838503393173148463017836602088209363091598353040120161041928959243271635379974232440203332404581081766367466095978715948492985963830709575623785773303863074796509589141252282892485170481609228431806013842888983536275551459163903291076860498614951024254915738336900700806171007355470563697195561794927384344271363403902941888891188457062485641492473124552200538932057152915475956464579944312667542277390439066543725511678775782318142333297537207842505006815171438859225662136200167553494742829112248052333412092915790872548467980715067612331910451926192175292500048)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10304662541229516724192953669789696,9817805463237877547547047186704385,8276074915343749669611879468181506,1045415228786829446086997191256831389116419,10142324021736434843430602916800516,236623354943004590835308113878462900229,71786750255154611560057517348058441734,85080896392761338567880387636350822408,112909565666949860211867675157979405747067608573963,927948317252180201144556256458698394506410882702125069,2466261898843615327814699460623,871576285513700948363704838161,4090226434055945436083524839443,10304583244158525925768669290604565,10304702135972683325216325318256663,4708200487250915346026288688059634394569523413934133159963,1017742976734748184623877521215311939044624570633103389,1393966071681293494282120224301257752324231,309522645611285702908029064,232140618563709448882923658,232140619068306123074087051,232140616978426985811585166,232140619068112607148025999,93546631786379898752956357588309678670235319969936,297428516934256595875506321,309519988901836724865345709,1393966071032216787391119726156478481967278,20690375466127450329217009193068831,51428098933346178842755363415140033128718502906168656902007110,206704771100504889950822901659060021619,84414172420100960024646239719670458751,29856974723800339790458168640317824,29856974740725743986920746115443073,1045472392893256610124430724168982758173062,232140322929415510848022926,3451291181574697985171070665414892743052813671533106720567174729345522,86604142197134929182292051083674663632620695628282,28272977346286046695225401196855543945126521080810525530126307674029337087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2268049637743492766164126185116717092496794021943905617010506586650867791254445139114110963002003036919591044168934859953061164096232305427956057618531030187528615145036701317954472573078204451464580862834528086513408445462910919407150762576410191043252790367712979563090683435757755245208923475756378738883040747437444790583271652518249048788323095665736591945145497938163192594027475869692993598602393399930863391329663944032460156416906687968889154930277349489940524247661036310253959315640877988158313270476898365062106692489544665964837108020839815684315965948323312901029449566007318475301773025770234436556290800297445986398655754942320877215313524898770308548151639257586278676307307245083582668765274873807784652457869103791674137111377310415169604636504652755582049774770151081389148233786080945516509186720948933461774825358617519098931085924622942643928753667439313947518278225745447123977265057141148438865742310702351680732363454826672545365768555339410521076216362541952211247537294337543897923718076000539982626820273030176002732871459047463283585031351020998971010817656247972456535088661315681516062874099235533365646730405126705750366404189784452199496908912133734575009715385700554769116904646641426113908709094060094899201214216715436682035966450096943534104995914833734722088631037489807725520119630909931446428353256841678946150940666451370056257845083068716003031632794070518565403472072302110061798924957525106095572722733663882569858460791283947564779202444025974930432561403578457934561454265107901479758666494677233185183897890813241389608890561270691257624441290474590532174008080628939713988185461212588295376832144890041159432861577674503734238662185911521268932862964428985543453415992567333486075996944870059961240038096094946020281238471913805624206769604978867493424551981166038158204491792627737185365554171374768203752253679526354954127538831179010887735217352779479030149327192114348665180978021330313130868048511948410243862904532373457453501912418058907212342422065966395899935093039216403339947131996971004594395177423486264674339722427261857336763592904889207920650559407145945150487399406288565667467934054284287056559231233795966333641634330072088116100387977353177670276071837979133921511209377173279828419811314400593272858070392593147308652475983090104141708611320032132517601726983333153455145729967431011516014414595184543332501486867372143491048067000029316901959010830605310957850927248867925523131034873843672977387198393963495095186645354129527287739399972349152333161617938648898403538010653231108391954464838767165080826563808517771084612206550355060319248018108580090157449435352292105742759629932834552556204443849162881816028933810856033985455234530599370118942489584591401214512875761605123846383775886940875190919871539169567471103662508742196762448380011842941767327373751127374193762851256514292820589733961761028603453960028432946438092810908175433105555079202691043512720464777512775143415376562639633306)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547211899800236261612730756377973401354978208272,146230658288987337221396693406632651281,3525783811222792113367361432082,30507200387757775583611032619198999,2297877871589706013921538910788,309522645611318701143829136,29856974723800044444341829394279165,1267801731894731082500184091436,290170533230540537913682733,270827720116710870238636867,290170533230544937033935684,6277865080990942781586868074733521999368453258119375629219,93544669266355919635986212441877272296464512756644,160191203375586194486613862455500090282,157532098346909046182716790773106355125,18986355939303434069415758684761015,766340586536919595611773599505683726073013583505304565,8564477174141454544054657302391118718773275640,6277862067006604244151094459966915468821759564458902203389,5811797843297361359109185743901259040654897580765731433471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2629696807554131196862150826704456778013257044668533059149055147877207674417611819062037667249219083865950300665783080097478745495433578918691083441624917218932999820890706940975087994096503431753175817872633856646766441402487472026611397109458292606844562186957573755874242364741233965057767358714925299036919435957438296147095952430798613784149646320457184642471283664871370786817074199559144998131785373960852410562633155989503694270250409653015223442732883147494265568321957470690442575348213076363268040231197613155536028241063489370581860964908358349330032294978105154265322539145771814947705585358937035259912323618618484102418273970836844161227909138701011906749966098345101134162657231694006715116882704579900761512021771295242470124566200088984579520875122236198264173402880705966823841333778873649902761046787752186968411682879810934392167750108864434825654187525416304458643572814528516078174327245916996198550406098867600003902598398530680792183487081684408725617448728625731379116899242068731463105209499741697210388188727808967565497752024015291528485994059192324462065984597923142315267682060622210312530813727099345801033794262856465148172114698276654055990949785679340801674599376723584779196020824390323912866124021466920731578595114106230450627663732042983654401537097871270899038173383390368396052984073593450683687383647221920210418994861873259714210560760047754394871656852881147234530650483439974547789695992744690199858187541613272245272286148146439198677096742451701365315383620332900785013743449013184221913897614325680870542889628258275214107796786986954086694468337062225989644226176033233899606105965136377404559862113870459537491767559845940329248885827338527675324523661956968095499135028949347821745362937765967219628827662797010083618461199676823934903073205846044501500479952118921751969100968080161109797033206665897784343686649856750965794718856638834286061608401102253502892826527048861070496627805000574005007963674243805904018903288965098313529343100897843794839079389968378232924447556924596741811579502247554389259140590310809358120530180965685607367835830323689712059305684247094763511173603876471849179902114952440683841731039696707811144281060425630100795232151672870881440965541895270324636599626843987850296901748435027273222820565318077279448433687914986592665505133705906637265436223740110178919802055686324577235343784650502027206870526131446478185463647597257895592144054485691046719220294679426902002840096736103555312453152524495990619426570975091430263585894381966900762411633243109633469526897369969891893123198702652139185656408674682993652537060216354075549202661973975804271244048431010541846302482415985373769611556465397132952473772930620676691559416746392568197866817951943705301625169354876054069738397708308483761044772275407682677582752872187281259051608066252442916962914165948516310348506340043803622604027582006459004397112)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [25070296340731054747410672606915723,304684728327155587584371866,309522350427358332196891804,2268179400643084937144444824787,249914985616125770868377612486201552132,299841940742341623291882760,307102579389785553017777418,1393924195563136333763393945125880440597772,10142205128712466288752366194175245,706470171562447216413640861789610167044150202883648791,3723878398533872721526152506649,286547594045691218167344410,1219712916790592715958150311037638016412960,2535573241235889101223127461153,3525793483662492838916586089763,166173459780896683451999504693614685476,309521760131525973862296870,3367348036162021218834153352487,379621155166037741365800232,307102579389785554091519273,208704374071082225164718702680987839787,275661947133071982442360113,460619185080217896071114034,2525695111463303382172450368819,2535609513438434789498658204980,8563976214690183759764965606263517004880293174,1238062155109366094078000540983,290170532059437488628084024,20203617475326897378009158395112764,2416730996874286876269943762237,73923858245385385619517095773011655944573661146160788500852033,29856974723800339592255804840258882,232140321830530604162526531,3783299521305122776650426035525,24339961177118580614634365438307654,5709682303027043301730011855023843929941486921,299849024472097771527089482,10750233357081648259455458907449263346312817997,2525627403647438611418224438606,299849024472097779043282255,37783526007417282211153,696981373615767782922593831537802363088210,20690494345853826389068939088997716,85080409535713575534448358878604602710,307100218206544119268912471,3819448341754457433,170161873905285388824714130906931015005,2505848168460459721477325630816,20771693327044076921776683058474339,77104392404992857814493172601720221028,20771693301656044936485472873491813,766340951912328932325755124487168979274088210041711981,2588454398035898846608142489078465528007473841702837518056625129008508,27451890065298370506109,309522350535479910310227326,766340952447813601124612087209213249317489513023712639,302263925118853128750181760,309522350535468910897966466,307100218206544118195170692,25475964284228668315058909844974981,679637979412757403979162090278097432355084461844198105058637032842,766339855741499439763253251363270674691505305171570092,170161874024156646815781388398513630650,3080135061992529484792206765500,277149067753019218712570960580185468351,47138468109936476645546656257420904198784851160519,11419359170842678196988982174022278052615040459,28272990846005434958399771035598215088373308677379807511959461750835031538,421300394028506200942061533464670209952776248402543551807751499263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 225007828855484728285835350357205761994454384903518597737728327770644410466503321559287628842525928047564377051600185373754681084748951287818036184658874790901388669026484999698751085780243961219182512579211901987012097868737794177676279231019770231963810697073180524743363473206958330426944437047723763587595395136500639519854463123504313225086887457661168404613357555017231951927196317517783078651431580511512306279127867568098297904582456593933938942347699246145113165356368326566162185349256158502287159324508016771758982754465596270884592121454363567285713985506160641030144733352140327032118344694742324411496546230309147980481259283777318322743423598154494209056883389608131295347894592192884729099094490828758093315460464396243018819423820955005622745283699684782014022103929527504719358784020852770040461070291073729421798712415926000894704833602672118094747277042161127528265071952118006870372586673245962836592598494076984874218483629474273017470830356023157467433043773747068116972552463739176277835513730029965761465641326518007650842937358170868987137735493171121603270494487563809194008556256724835101827977461595183645513907444545409396310185433173234859580904186214275124460326937451789889369782749276179239512595985829189277135641702216801487256083010983643180408707659899611886586635169336143541541897902948079339688115457538398871418985415285884718955657538453346402587309798168676496470697200467906545737662182751005754250762251544301732786131326713772719559608181991957206403279070715610119838254102490371004649043618630423568040659407139022632816917807576630926683445117079893344883113388367266131537215019934739037041261185842064598531809198421359188292947399842362466598845213605446602819273164528269453313943074630022043875049463477898608963807351697156679629143384341816231957459160061122762968998272382649709128542094523760041515716339058176509416001850562922365273277422493314514350639266458307082882667173844874883088529033000827714942987095128153308240485873256957597928486948330086225344454298857389806173128384085223520756155262827488507181501491359560956678841596898558015608107796849806282516559270026698131263320964010158952424026579836513285826882361570594411830915265741920712020372671682324726377594684308761964145127362324411356983689793559486445637569671874995386187101313195182679489339621047519272284263877247010426322215605397948793881681934070656481787381669995929479502760757653137870161188144837940202113485527568108864413282935824823613999093571339319485739003403089304881440184594949807893007942592191867346921698344461532156961901621421037781277381795049597627176178124134298303317207224942341439719281054770292501604596374147911735618296404935166965770948824515338145515531721639304017005379387896321242532598547102933451542052688597823786798193944378043995873954145465541523073801321481260994324236338978901029895107443546960495996699918256616974987849242589675868036985556172744907949707783762913940348756477502250524415185444424345450188071286116030403927662486356420073502976580038892184548762094874029172112823979114086198195996352617131435680135586554433)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535607092486715556988159077894,296214868225642584234438266,308313423580819617781558907,2535607095586795555852462763649,14006555826428095419675884380261923514299494018,10304048454061554695533109202693914,11419027010053212846172797941776644988520935243,10385831787681637027841510403780428,3723878398533872699523302993741,309522350373271147880820559,32912919032622482009937,30586903716127367748288533996121938,80427868042647220530197195795442478931,232139436386788674066755412,276877220794718876200480598,304677644092602646525292375,3525789855851890149130914541401,29856974723799454148540266781781851,232137075798055372184137564,34535710009978527067997,2317687330807709024126859489118,19797890041791246993900453969014623,3723877190198438969443599298401,2535592584787088871020418608994,2535607095438789152135241969507,3109856503562993133414639054693,85080896402675740247755807804422827879,30830530399284500837738257286868841,1393966071681293520878488742275641766784875,23204007592447390921342438517288813,25232248552812557963737163645890416,2535607091896960308352077574001,2535607091896960275367265742707,2535607091896852204368834637684,3783299521305122770040470876021,9220415135855777749660788979232152802448238037758789234554,3070159005391055660314035695489,33832327020622881016240913838124930,2337507670653596796545680420741,22717259500327316129411219466268551,233954512971077338478296418980930957192,25070019017977687357384608017166218,379621450331966111025311630,18422353867429172723648597384252500375158009743,34156647478486546852604745595629456,1257893376615039338133457252242,3050435389646198234879079264148,11419359156881159217973188954118810203426434965,79734747030,11419359132290035647760172271989900643214339991,1393924195563136333761327873556313420378008,232141652212086035491205017,3050435389646270299072333754266,8564509849892312196284644837253087492099288989,11419359161533457203220394509282134914407640990,3050406370851734953498916990879,3050406367162404157555710799776,3109852876785516261938224770978,372367009952535209028399012,2941491830782053207821417983909,10304464406750605471758573379039142,309522350517454505678581671,286549217377184074394120104,19148496369050663838468216095911849,19148496369051549390322921769414570,19148496369051549390270145211281323,19067366733056565541563028217409452,19148496369051549282183754154389421,34535439787401395220398,232139881090491989481664431,19148496354543554003092665999437744,291379459914890260707159985,276872349863315540217835442,291386101679608872731815859,291379459914943037265293236,284125905177403645358387125,286543756528336556858421174,291386101247263308504248247,291386101787695263788707768,286550103253245176680165305,11419359140930423268554198479273125480062300090,305886569966530951894151099,305886569966464981196484540,247858130048466844135075773,232136929016888057851686846,232141356775963674126200767,11419359164856527192682684191541652565108502464,232136929088963244075659201,247858129832294062021291970,11419359160868843205327936572830231384267468739,276872349863381510915502020,232141651671449569433366469,127614163670267267549047601204593569734,232141651671581512439312327,9244587832546108358459121005186442927468604583568103944136,19554471397849644947996303708008393,155537525928988363684991537921494757322,167502525477800362327216208232658153419,4040868417038939800034238017484,3882412092010411124847150116813,3931929693581826335843115085774,3852701531067561998249571135439,4011157856096090673436659036112,475136182460442759760326609,470300479181984243061501906,494478995574276826555625427,479971885738901276459151316,2347411190672353426660811747285,19311191457601483823455664046747606,127614488228435007823202363516091772888,155537931577180436718400016866520477658,149555918818317827650242710361228062683,33647816052534278270940,271852114968245006162729979442004537309,2357321966164867800048237686750,156865536980183762863949772864917745631,156202870093627765991588760343109054432,11151712112846314364934975364545932863573766113,146230658279074145205246684014941974498,127614488347291760180426065305875263459,19067366730638566166198817048113124,152213238994951065304191844542431244261,127613189896698616600727254276609060838,127620167996461131911213189365128114151,1045430516775000372081744987637747203616744,232140322929415510847565801,20771693327041715738467053549793258,160191121988451413348621129185427337195,149554783003381232082518597138470285292,19554471382127853062145411762237421,170160738060650326442367500825853833198,19148862829528684230178511718330351,3931929687973421565516031111152,160191121988429651798424350322224148465,479971885738956260898910194,276872349863344127520157683,156867484368849016611632218903063965684,156867484091520222305033430161469878261,706470171562447216413640861789610166972085984663351286,18986355939303433889258554485256183,1045407252769797822236934278108339478081528,127612703118845158484512586463124271097,4708209469640469085266931007225687776700137375014270775290,20284727257128865654763457466511355,27451890063097732706300,61871822877515958724271194292014609189871693340181517654634495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3071654753383787828507904950438449420216672552703647640456822422125512893322159932380792683034327936903437736754356199328779816007267269968806141224648865135590737451720314692287244945055369616225875556081651857190154738075098287495157421906745756579939386404516098117401832320331337740727067574145730076942716704149200061867068235841366828949661832423701958528569499995805524779499509010036499425893586175936280822053407074830962367076535198573600672793397354038508810819679288551216720520910957600720797274756360045074967182413999265491589484822813438948080904971574523520433275261091656072514932485926862156576257559538213555887140236078990954755336177921386004471582121171699069930024884998709923999458102648020265056265483607584696585745826646566732378375773049578345856703130474580332692928384626868166837515853319315112855532457402347700314223290285162976532850728465828039958407306414149717802098524282101429998011374330482561429325288491531464682956328376261986118134443953154754493079015745292883534132237285801573510610256422479729383211344457801489610667168879169290271370759448626285619090313291343069126149982571538145438490737542513284328473376388646154518147831080120444558316573696952337479895538167734955244035633799120569564184978800343856987771308163729879102663822825880240307713473402528158910320267287866506175357279758757737785925434566787633476229509775833593304966755566274712480839314057017010275982253484006208601405020108670278136653520079724948686532160968737476796932056779879286473026646711303355160809863718214243620870443159032347327641938635202486962370068414996851963394780727189083375722025390443997531398473024637734972050978440469408515565670961982160942362306709786785156414667593631834894911662659537688252189957166609539306202942174090723475362026552821858333748525966929965223135009279355346782411981629456081030652668008561602940998871449342735233691860726324262776349038115198444154772273825957116836871043843524394524490241157982498594396144676255173537200265514277013231333806165660368803984214490022891601873729742456790627222023145522806067377224684738820431701717079471565907811744164129663010595618319843204999111345084723545999469130129086894495144823177434796880586914223104757630964235115682860661929113792491077146416781172602715637405111071320564794750636197546878802142339781879291946359086995345910036372089276082884618838917155467513690742928923899411086913329780280642416660067623659046649777214212368420595387002723361995857994265734120046623707383557049828134617114607053047260709083971510691050832677239737196905081044348159121403079723969081622825326522538832048627618919708782654524376377373432580402693337496898150680730266044960510060693998357063494090454987852755703521816761002184096662244127528458168476940067987351911413316216295015264523604504419683064736802611365572383068495052946382184814242752544216615325156865100828696054579765593093465136456534642946650265380008407303641402683035334681288735745230078462311342436138530558699326370575229567858416411592582766250648028471964290634073841818742295129868779062362595732093734360517329438465008830708448408000591645559763047328714819084856886182057813617966003681118269751333574581259338749211148777843524113443174770543453485199621007345130725852551148081473335665278010484471122205127211476170169617639164388420293591190091133577933461232408023143916206087225928764000148948919483283661544266184649)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3763492480381300654498920673286,1617104894175752472010764901069606534557708,15577900838654786720336648629006350,127615867293621844265984299566486859791,127614163531601055678312773031934701585,1128489725652601117975966919561497952188908812475805714,127614488228432588200351466005399154707,9318147621066057212337441963426182932530959131411150123028,493270070439323704448004117,473927257325489637652705302,479971886423562783526236183,470300479866645750128586776,489643292980479816923885593,493270070511390095652696090,478762960676014545556221979,475136183217170658032103454,3922026174300831204135430172703,2270491568369928514640777886967934911655969,4040868420433627166531104288802,3892315615719255397562290450467,1045415230003843352996321075293932646805540,15577940457572337426774320805457957,8564145010695967259195429321555256017969885223,127615705291866770207005682755231723561,70157654355363682295764274439755401808807349858347,113274941070822777973171770368961469276706253713452,15577940472081513693895267054530605,1682483638330546918688232574334658287546415,127616029879760787607634872989960810544,8564041556880811969901554489672825284503679032,127614163670250338012240014369685286969,127616192158830149749253019072460206139,127615705321573701272928588130626449469,127613190015554162245758587489891790912,11419027012047217158566258360909989181490769989,85080896402656396549126194006313971782,307104351142046298202452040,127614163769315770942289491918337093706,127614488287874265662590552745855299659,2535607095586705483859915354192,5709649632595774930515625438992475011876171859,3922026174891271129682211680341,2226935420860184514475855400867840923938904,3109834742898240070094595469402,9817686570217893417520142572564575,127611080476584655911438565590086496374,1257893368645937798705734529144,20771693319789046264494816560033917,127614975194466234899862878536487809151,5675490061172860133586512428670790223662217521291895308330460047519873,1393924195563136333761327873752031858831490,2387025271191850134064002117764,6277676487720859186437023478090361045150378847570243137670,51426725787409278455292096332191669655346440509814840159940750,93547167004264663487911737520291095317765399294105,10142294260395147136065585011699867,1137977347553899399700356156388746272845983,3050356800613450082207563690146,574722733595851242153572542634944789442597639097462957,295012731564574978445979822,309522350427393520863948975,1045414564497419437977711196818509964849329,127614488089768795952467535344506646707,93547211872543082517471416611363036646267914727654,1110809266771762682453641791405649229656296,1393924195563136333761327873752031858831593,232140616978440181561405674,2535602258554919147658795331820,127615543131651743604025664341034873069,37783454024602115387630,30992789678531565426005931521192175,309522350517454505409163504,3783299521305050683868794794225,2317687327707719158852453019890,1045417888459884459773189443845647444881651,3070215825937757376390993588469,309520579431856258723262711,304677643065920479614218488,421287737650456809105752853155973100586003195745669503148110786813,170161874024127632596128713270018191618,33945864616762796945670,232141209364057108151972103,299841939787431176589816072,2466261898843615327806377963785,309522645737445873887752458,309522350517430316153352459,309522645737445874961625356,309522645665364082808566029,1393924195563136333761327873752031858831630,276876482852898336198144271,3763488853160849721467804201232,3644649025913052998198540939537,1257818414654825881338197094674,2525695110577859666619090972947,3763492480381408760679576809749,2971207224918288568648252928278,9168649467737186072363105460236567,33831673308485212695278006945755416,9817854985674709519345596144857369,1045471727873531292594505487251829685629211,33507134947786305012396238086385948,51428246226524766567775773201290416839018341177898786538959133,85080734083956028188793192325585907998,16771837428415488374704705790241118760609820959,75110144763119784046696184388976095520,134466714812128183962165196836142137677095854682401,137394892213579680765689947795067941405478154449186,70157788241512612778945712318881369633724371546403,170161873984522016918858897865236033832,39881383658228796870613430416479367465,11419027010053212846170373596090949618952876333,766329623089112137875463711816337507977413863230714160,20771653708129330120396432218272054,301056917940763960295829816,686226827128730328857077441222747839114413533633224789720669401408,3451189146832542180194327373070068518630131252019265848606716712497475,1361294976529536858080047013021757680988484,2773053392567967126222205530437,301055737060904061247467847,4326845520656268923980413987242305988397314382,3070244839714706269717056500047,70157119110237053103071213590364512819698251837797,2080014540567569833150925644613477519569254,146230658288971620890431648670214926695,3070159005391055660314035794280,70157788274191019820771417652012975373599321862506,70154933403088011342647488109593751670482595787136,309518217960325056939209089,277154422952948685914143639314405405058,127614163670274521694351237299176616324,499301269460948690666631557,18599866914792227322763724866227412039503753613,13203641920893782702312004390577990345501225362,3783299521305122719464814522772,2535607091896960178608629658005,309522645683327904588476822,305895129976396709213680023,280503998127444381971788186,6277862088932072742051594369954353410268054823146123211166,33945864616762796945825,36454819997761696739748,249914985616125778837641376060657119653,309520579377813059704205735,36750364191117461696937,1143455502731183454441371067261949032744701708780646827,282920816586847323932340653,305893801954967178574836144,24339961197672090489566136931365297,1393924195563136333761327873752031858831794,2535592586705766442863904207283,373576231514607144919511476,253907698650631608804507435111357591990,170161711675738470008826186249256579511,2327559415213290843119338664376,3451189146832542180194327373070067189077587188376913533514352736121289,51428270719527079809644579437444863368033351325709142374789579,309521760077504773130826188,1393924195563136333761327873556312614515149,5675490072220804393142112743235755917405752833600127148690140488839647,8544954553356692359018576285691870406390710117370302689968307619528455379310915705822384067752447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21137141067233396424789137670686933612782780563955848626689472128375388133643844358024917540885296946100830277431964415752058244444063568182319080455472793184427966155656148805088549301049327676095708016967334897878315119341807199413635056959497519119091633034020904053067361502009579728528750973418101082177823687662859221857634128265030613342193059234867130600189973588333338268786653757977154638402964872216679346726217975526691686991101648773057280578612527197431463392470857846077691120220920420596612778613512235316700462382836715126823445204517727118499793813520592952355178126275012872631404424173229718235905100297520066688179024574879303412644522916063164403445172401855946882940133886831388835414340359663062717987497920091447553208551362463562208584552792675971670769852085231817777679444762142120424142678261456196270621673758580650089233327455544972912864527568391195541870365657792044842282654771010123955351990486162065482567551169581066126223902934145114796866788321326020403599247354215065002415431735838707780912587987607344141180665055654294084520543380060743560265318109246725453413949552598581402594146194089230331340340406284691263389460642943959446991751942601160611982494887201184727025132654655553963415100033759850544776728113214985247881998477602638510368797057475982277918224039096777262518275867091421981935525090971017907160960913116405254687627244322140371331104677626182132732941358096001921018605640123266162477462841728006709075072049829772445821158844814594011766818043097911256356564086421421588371690802130809146962593727158209174886896617085552484094746939194887759730301409890443962708558004038916599200894158110561517320777545574486316813754350110458190944055284105600809964294165426307979538339108942035998617010563221649482506409998750523840522206656174323067024369305262821726652321269201910757924682685766666832809272943745260411148309297469680618031529752889507781812868738168523291246792251978482428591102623225235505518695603129021236615071853061961427733241774875718177251262738625289161493399826600939366408597192068967212820787655187195485341609051995660229645167210375718431764498899080878530924401394306384067488455400858443300897113423311543866329096692310505575379106184654522982239952193576136994056402601223334286595054472753075926346122373601257554379234942224886157135719341782938988858100250164412118747112851475845488743187152401279809984477702356174878727257650452222874461972328657690745971628259970722681033534973852184880461365252486792631979824116804821171801296219736775079674891184583010145857721626689508349425670791184869520170493464626849561404572506747024086152473324200469556436895063724843980012170409741800016931932623940109937192462827601362684792633236285198922732845514891558148642005883499035283631257336583540802150813605348129038809023032355639045066720121567679546727821359376290097542916437143452740516760789086548521666914842963128588107320079813951934762286926991308178075845734652239274613767379375974217042832142248774361543577054291379049280994100476179980099875140860359447223628942181691290712975384658019998525235272273820417925567569978508191676718920803442470769159692046674497910782772271522870969824044544745751705252710590868783120846000964897083654878953399424606824565839442053037087553585481331491770824757942023352295585572587568669765066504039874179575483774308376911341238360228821537279707824762784110932954994330310077223953890927912240390937698878126004)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93547434912662175048112924461326548845909306028586,8564477174141454544058284523454543496356475437,34536232493511633547822,1862087911828140880508190339633,20771693319792293486003939354620470,291386101481450489127514682,170161387127454905612310980793280246342,305895277352188717333230152,20771693319792292891519984127193675,301058098604442271745061453,305893211515041631793328718,2317690958323325861345359835727,6277865075509821215767717573377983324370563639365197935188,170161387157184810844229640143780196950,309522645683385090199990872,2505873561363520493809108529753,137389718092239824256752341533741352964351465271898,2317700629729882789383269003867,170161711735163217490797178659299930718,2505873561068372577634639426144,1688005245907538624335508336326903075943009,2765619114906811050639287421062212106358600293,11419359149570405241156151653147871371884540519,11419359166850369186360058000897363155529020008,2466254644403037800105506779753,3109815400085126236027799712363,301056475002731210129551981,1125496570611650429681560773026423375539460013047951983,2387030109404047977767654929008,4090256657201417734630576599665,2466258271770936576136882172530,295013469470373315278418548,162185370066125327062785836501350494840,19798018800855435240626029580006010,1393965407391843880550663706047808035369599,692808845358015153025697317952977322264011913153307305947828630146,20203726411631174452483617416295045,766317930629987693656863217542745718837089495625806474,2773112635984218767575747277452,301056917940763960295830158,2466258271770792452152713294479,224887064042325242608333457,301056475002685020172202642,3783299521304600310704133354131,1393924195563136333761327873752031858832020,170161387176995478250344712992152629909,20771574470294229428220192342454934,2387037363106611702120870589102,170161387176995479578258060530851787447,20771653702081897495618820637733563,59462445953471515741828245527894924864924781983233836076643067,766338759659976384469377775822644516501741734569751418,67130557591647166846538534064950391678,156864482284994152617834145322641011584,6277856101524169500126802835210527234407090120508008870785,93547390115169135046074092804416731074305623110531,24502240263407307255064125641110407,6277847111096267536253176689418837299242711681488473338791,301056917670499597967963049,6277847108172416806047914103348831406187692035829702898662,6277784244967419648232504651627053983735612812993957442537,6277820175985619454277744106778490548507845565500649092074,149554783003381231639742693974889346027,3451243455714988767492212612365590248828431173864309285111624092660722,51428270716533925616143982106630700295497348158528457708811259,231612340916187474575844161002653436581545087860395767062835509669031962883071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3396624031226779318571543948890263677884229460368259904591765208758631749283402377515294376153463846915829445436133521286025290620159934378306084399617524151558647834596271296571982171653857064487185059948131675776410820515429554640036354649486330834369344221489388826464771665123816358298020172861253864264125645219173209238315790963399169125866613041094980049445608524615127908572583302064806022651711188384746663545937256549931687168766204047860267891155803081723851641452243250652050210294086481068764825909054813336330263522415762953265143540730223137923195032045746182043877881590818643659373529364715143706891102962896538325141697939653153391746318702966401044732569557926296296691040952391359614042592625495055930664766079233977872599700401179641483298601099476034927469485971742032928743447519014465499994982115462144993161489114647477778397277291458471083697914051151893005074637153659099504606829133753545028925319166026212198928322475414982546731766283694250420741874346875600630039839950552689873417688443120900546852102736682011434724579933694200696429306436701732286684560902986722354049631829434893751359109356206262477683185971476179282456639966539190756939436162755512123014700438733710375672247956567398176047842813408912493119615982102639611399623968583105180660745051945031103934229899215360050792314198417575514562497391204636165503141992762110985396134445972724410202081488218521278207456337611925531911396710999704115042265612904425187904014396661459225012845371132982600078079885916571414585457081528648208369101790822854367614943550766855532777180254578994852195437179834986923336547209218655202791680120489719415827608858799599780201446296543738429607649327798383321820903707212195100126308164104874270362104735679904106300587260249190157862323274407950226477375787058802186940452640010402466984351659370386166532544107456867709920017166926589502194816007567085340087682415368659096669336417268782339102646052999134569060138296353753343405201823835445476092812455521206285705784879129585722530860789143542073056892384788618990346919888628147985659824768338111730503852705415206563390977562615899731612086881337544081344143684725831238733620227569320584267294155843649704160548115919753268292962832007690278315581193961966939931329388467001980270306209685665261950606760304522956076685880314764185125126742895064498884729452402567424757653540329953107470963375169996095068495479740662065031999933223171674539937481307067160639688600370934202922434723943862521094696893243344443331769111227220480385247529741133004138387218022486000469442831586871944717835592072236792674221370581079810298347887222696622696690975379950692627390673074592186020110089220723720795502361898216547664569751617059134695866134852979439611805539888385622171785795414338989088654074638681590323465005965707489657818814825932516274987720770770173564589058369408542590510749823430353717283414651066463761486465298958726448335396824849186443405669659184464323731742847670947064350374064893323568504065686617618910654)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2466265525916005950286467183661,304677643984516255468401747,270832296386564773354943572,566269739940119659594507429348574212633689,93547211709207546801088960518670550030355455587434,307103760558005563345089677,149556162207236700313818019885481997454,93547390115169135046074092804416731217247503430814,169496124042949619099103943216806114463,232140618960232926156928165,24989077542822864908524257444410541,304685909207006681147389150,10142403194282605805147282453017826,93545516749123295454107442251807534632914516227301,88066000864200967174638622512568631867370104075512,291386101679666081696855290,1393956766030548583309242237247358872073471,93547434716659532107320375875853276513970515391745,93545516749123295454107442251807534709880330171650,62072690109102723325955184418682291476451026461339369501340943,62478746394136387097333625545495721248,766325604807092245268256931405456470693472165738886605,642526221317092234733374724950148107417038,2387034943336042406931690862034,5651843624243755619699355910894976130934591268098979774309983841932681264412123601349840518780630875883156961,3046612414605828071228872851869956169720860709356488917352415928576468815430031178388243453312113942599077285959251473919]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 14960111676171101523424128346617618478116948462078681409201664021365663095636537414282400976713075518937015004665235515983972070501253126680857307932222840755361504417819080889570002213873344481474625079424313566742563102096317079804167937512334372771015140477259255966596593015360299388091830857730422288142736949510314254469220959482680413791066357721313821370233277173101366126587920298592811781574686781849124914267439137837797176434604171865116456254723767077812014757386258415202235154398176339236136952485153460940666310516088351264473010846296786092240717507566296952265285015117538162503957895301188690885256186932367531818617034720174586236038335445532073461700075662726211378050059989167232720979287208291320204449886122809264748857286696510464838830599731075966528317171813721524650517924976112523348673301856860030038281097820044563416967030319407644870561598270786155335630032389144981745543035110615959465579167763958242902680271867957385403534415825679728588601088020842304307729837394576039190982943083497886798740534269811140218981489464970614211968118873639102016786826797907338202466305009924583029256081161817966795876576528384721068155113131407271312882763717755056274617740254980302566911414744865548500349360309128041903426299871618296584639944775406728127224452262873564893594094475805862097478186159490432720590325970308248264456675902436281665653343281522619058079860589929440609680150323612643195403272745045739348905267958803637528400401724839841868563360548123811922469871731838761639237376075318457124574371347083663980960616349674455243365699970399528201666274188035416752628351067396022470387916538193995295885071924058732305185116001836274610086741216596518371369806624986813855155625313531115042371600295866548934256892210898337200041477919343210978409517151493979174553414112782832239142723587625817243152410892303265782283464260934930741512289459312447623895966012820331446621601312304394300774682322615286345256311532805808608268909421943040470341189865833767478378705376386901010693014166468792941179949773750821894220245409762378996322999033948860359788988167821103059023949416284028552211400823334240031951649933478268418762665535231516106025460822380736567288660941179885591715178333903920615441813656493943822700303020119028996552137169141248143378598450823547646908436038165821230921221717634291547451773141188873228780817092210046646051729090240625159621527798475026987922661278382092580961689459002102880971576580309646930251884585857207126236279584061537542715173345780159984420972195108528700234524472425085750560839648310547821505626385600389735964052284753295044454568599776490004657985953282140693283278954944305960133122840117249978091475722081438152742080700698410308105566243107641826896629486608603162200637614607171291146440295859375242603813088801236758185372632140739200023801461186031949770027433526872944193633134645481285)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419130462539464777112724884253849436856563353,5263574805029619586935805599109574319678207643,9817716280778836266646740151547548,64475022564176752030557602448761730719,302259497341767511475599012,20771653708128592628986438391707303,282921849910760229281216169,939920938665287537254323738102280720929023018298422954,20771653709336485052612970624857771,20771653708127116889460541627578030,10385831804611468424867379661813426,8563834643931642009600523450860122518078404275,372367600176287973696124596,301053966119418794485790389,436450556917436133236815542,33507709397909322960942432741177015,301056475146855194298431160,19148892559436278196900187464545979,257529536695482281176872637,135596834342533188886205306259463616191,83680068486708915656349403709605192228790890542790,10036380813061875360391536765440586871026890449,152212184289844637297502894512967923412,1246922213702407268742176729623919334930140,22068024277871707647563658317739742,574732601542172836365763706363120537214392460075382511,127614488337388239718406914531939399408,4129890080385985850172920411891,276876482798848541182441205,232137667174925385668245238,153831611512212483059931071643704397849992991782660,1125538957013644744832531775038627776122556255750993670,6277676487720859186437023478120071611553554291978396808974,162184477570773288781391506868415772432,277159615279532289384752482317115504431,19554600179885932434627429448169264,18733671399277638645817884119964966977184642865,46493614581128070214340709815671113514899747088901734379741911029281240898,51426725787409278455292096332759666280109589499495570740131657,205376111180572908448973145806877767505,2270491568369928554535625028106082283468635,510157839495361282346495727780137011296297258814138203746115303261,51427608534773101758320679438927130234331875342930197460858720,6277862080525940415258940572400854879457605847701051979622,93547434939921318982988285167365318252682867423079,2387031317592069924432054859625,127614975125129501375487971010482812816,51428123599955157799362325998402884029038042124179708155574213,11419370059878419617507048166926660316564568006,11419370059213156513172958441884982207626360779,93547479525074177425656969126675551088932673697747,3451282952444581087862790491915139195142549155363816812822281619552255]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 25328664763793951832440382892092336320909984554264307325775749837197876602949121811635252820218006871253480546031225036607268724178400110643248404357892652252179007088367682793206543689666401686811757477563669461352485359329354041146941266839156543307087496279056805377276281751851569490852313797449385545551166799531611873463961623703460682089383958328709595408415201161180331454338946661257385961395609454367561971223872223943146340507414449236765795240151082429003550805074517065891657699076122806813342464882182628163814502766144322519065321196856257278954408612310163682690186779181944429861997259741420527619093512924256363188991670421140623806730432610417369275172258315796481417775380555583526465382989586342911601688837003562716319982949641044157606770514309595392571716610763767583231399253290952716056467829691579886655778879588985820924769059098830083037731884782562132120433373135309491150614184213201482375349410179578564111337982624160714881671083703037431872636217101084368219580101155920517701917210883821224454191538048166724920215008346431256344288506211876830828783818328843148112941872342160092594752643938297543719906452439481565808526654425772849665648660693405679471616001560868457849518972958169910992793109763691269076973875096242139759422741099396462148151793840052999455381406006580651971992119181558010226884222491612864664028524194282749934071732096322743586025409913984442225383818122332866357346940783482302987243931365674191996808637622872779704663269886022933153384696992374544431572039714535827138831948136515587533068976299707220964290713981349678432188416335087472820390505991151754607817591062575052501232810964372561082352929798826796622495070354740269342491476362659081789277831859121968932541560872098615903838844087284948377245634949798985447180868816660478281200231018263325822278598627436817811868600718302587455381575882593745359843602096342951717264152235420955752179074281342097887184633385213176412315201049025288337795557724584783364308967229617513831643285710172884102292545396491700563935752857037792277309356887141540465921506463165894052945791645313749019951359287046219623076469025046144284026877454249125870818589897274898731368441594799195695296700686948685318860381121208642552209209434308098102183145988400840316534800440719038132440972821984078570239448718323506670996191576370531256808280476479772123543180668734444131421948827088384124586905737178604068086274040337245352253094645942502406010442787192327805383215460168215871044743725626011556292654424164176894011565328743824292603740356713403368189675882459491043173591058403710757547213211936606655069611345157495432217783544883113976691045585022198962858289775415145668123770299533028283261972960274331933792873704184075706626069402784122604978475823447650517332132184395165794632063014938646988552374643753314960139970407330489119868256665849605807037424400958623986490135418674783811898600424471150194611528948526226368818354062586670626241899628452453040760)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20771693325836921989593130000726050,170161711576683920953522681025149286560,305892768721132865795930273,11419359166854344964544528916396064747726846140,112909565650600351239076205683128341009130559879368,680643163324260101222610276660983555013004,1045389971183051855557457433984719930309005,3763492480381408793662777604495,78433376566199279135784717488564517265,309522645737428285728438674,2085377960764937990516702100525053004626323,20771653702080569330045513550018966,15577900838656557824017485021886871,282921259470834682499709336,37340732067866298300825,83085512698250257613679501540418435483,10142353740759858429859604718565790,64474698045615839901303112747602196896,309521760167592162867394977,1393962083835076601077429068948825547225508,2416744297419774144188091251109,766338759883163526813202109265066547707638254671411626,3070196483124643542324197964203,1709706232390305588548932890531275566660014,39881627076877574323529694068979251633,20203597646520142669617151785056698,153836785633552338595481368313203176173589721561532,1257898203758920446863727704511,1693372674072016880606894552763656025029056,8564183137609780959860970608509609967591668161,8564166801397063270535745577554367375051897290,286549217377184087279679947,272039156062756743654947276,20771713137711483451116911247505869,2367224277700905151633784060366,232139881090491989483895247,20771544757314843923370255388260816,20771524945434970303965188069538257,20771544757314844211635815912061394,232139880567951265929509331,286549217142820971910412756,286550102586536509968890325,301056917940715560309373398,308311358410205264472979927,305893211623070826770741720,301056917976744357328337369,308311358338147670435051994,11419359132289629979753802545529807567328688603,305893211514984435713849820,301056917436312402043877853,11419337376151220286341695552336426008185190878,288968250112437221305891295,288967659384281298372671968,288967659078003538362644961,288968249680091657078323682,288964117303141386128734691,20690395310649797412246706624412132,19960248367123705286459460201495013,167502525418376822147102688461461043686,2347397888649973640971475401191,1393951448226040374997764020761363065354728,108162540439980582641423834397963369275968168540649,11419337390112333320015070741739431348999829994,20771713111114525105770312188836331,307100218206544116047690220,275663423106890615898814957,156864482255263037131804135680908868078,19148862845247819802993957906954735,20771653708127116943503717828671984,18256070309009600186567950853356017,20771653708127116511140561415059954,156864482076992417919791688320386742771,232130434375680703805569524,170161873746789168505763993645284866549,766340952447546816425470413985198850828077639373470198,93547211605755060549158018167234002424455658387959,93547211605755060549158018167234002424455658387960,152213888160808981061033581854731549177,286547593829342485469870586,305893211316826052109548027,304685908342177009932188156,2367224278143627009402813299197,19797919763229570362103372122700286,162184964348595311136460916043357895167]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 17944795581991147755880994116267085803996657515393570850246672918357371731491921950950965681975734510060918316134904635035911241170610904141709319902054659086942132884468456646102503257476998294792596091876612793733898220091196630489588181396426492618965093717075453880982339289813704677099636642967240038364177430432979972737817998248208999215273797594044090064106091504464822369199919440064337125837413208672286024436609645131817415766403566042063903971280262146703668282907903469644273400333539277446903737088354980294278937605319749845596531378760401427864183028018711892142328881477154232447426135046466877191061671344856176561051492014465161544582701358218059910967047171919019767080144381899532564119527798800854283688643987005788620888524785989953099428079628028374413430008723395252456066806535111338771685414552729726905595890136505300963296138652963597095053381346906439799737992366365205265977310270379912996608920405733874041445334683511648743273124611997326723256668763594695954092439243753782100854311351389354088542535429207169417099108165428629635424909569327262914681254491450736806812022326449113087089543677856095603108541798207052381730069203421955074243379353489350200199508534773150893214319791775923159368656592654336115491270825429008111668920199056052393583747892363945522635183196390385288667779333299869584190676303912975612097222836910867916913654260985351505205111221038216986475555874675203817339183498465954083688973454059435929693304159448375123203914879255135097848563066519201320296792937448267851919702829510382489726060342783730383950213774324865799283874196643421335895769963048388277734642604684019837084052400062194212915334340885891772148487033433881666603076015734079500374533753434789673028993875703548616124304824417328650552551885269839095646143456593437035032525294351153639407470585671723912735802245901735353827330115325064778554339214074166065778367517522785866318720616209553314582768635516887614170490421126292491736569474889362416618322764942747248966882992240237577269058277306055773609286460998600208790475864911493337509949850990155369069416245824868284788162356757350191034728202454494829875140998085053114170686402722769801470188043308863776479116444123736616355338910957912778189720678839567390738700754391319761748979398170471859522224785123733759423735204112761352877877827273315509449636343868443223708461117693263969905799418565614920279451279164170099105880283733186983786304774674696071036593695507711018999882669241914337522283580464452827791678268645209552115215491014369839371603422715357659893141965920901415612687323849482541913009961896977709225560387555078312676792280631873547978062380350231052125696799643489906690468716676430182329508675315878058229039288435340154645289212878379819666001166069351179889773805949105004603164642504247470997524734715585747750458356758117038802637139132185133991599302597597086591026599709176426726610365867482181408851156987233105039654509076455949607050219262116894306167620441585420182619937525129637553031911743642076515794627305964234071297372454913486563482566739289555035425438928118271932905037945519928948654572909417104200598110286166944990926268549238406041119521948531019076030140302365)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [86238945395231562683280108851854812062137321961985,301056917670499582667143683,20771693325829690793790460018047492,11419359166853046860616916119384226345487710725,20771653671856981081751415217469959,11419027012047217158566258360909989181490772605,4129911850349087022102288153214,11419310162205418783192075104386921379928226543,11419370021325371449784633669475941438071290617,285340734711847585269070586,170161874024097409450674314752401881851,421298986461983870432283384902561540755193997211389510947981015810,162184396351992309980552058704588978952,170161873994386848507825188154822900489,766339855027875593410273310834127689516523123668990837,93547479388928661082453852978241238579154313853816,93547479388928661406992220933065094551081980312487,766340952224735391675039881344182684542051999687162842,51428270752451423319982270180327122049795634446804120499436543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 66650427538249455046747807878215305626037266569801220207950588517666765619629455296884122486366361582702427927124399734870299166507032534163727891150043358506025536396446176228423762360287530670936337345624341279784990897490819398037229561820398230674478094939852743158196232458909947652934619842508631335274894924977787664897110287809509284950649587345408857527430838241892460689803686374859766967975589855790534944116162839243106358644533917251930440712367318713645219110214665056398664206770569190180547462905779115973793788725843805549516908395085757585569880038120144956386204446291930857516183473578610026107732186988722506933853937957416269676174483501549649521672126396688187956437522292024608002664660742727985379752771956322645438900436718073832724218005524846794299882499594209840711988967236636165658397065500018770421206476385139005758953283414454159573274810098835749012114037484542743378184520620499014427394452039916751605015254950938237259357354012414250569348011971268807249484653697597503070610501251637303209930271858987802728061262982225425649221835816518874219582397015286677978817277651293105211934166573215144215187335589582917517052981936801857744148357953607820019984152307121244309004908962066201186239794182624264384188945258909168377881659980489612355746498936217748971126625456746279707023426639324186516241103923342083313753260202962419469590253871410451006791162363320533425325483636803292550950360154318459789122129392161177756149703761416440800904423093380329246088536480589352933668700760598780213057398564708705122169568118530744840781196200899536373253618237960549207910477765114840967797868788829477967397906282002504434377785744849376578535384084836693066455329042865670142517921203334441042080040461969575713989144039618959481538696574598047163546033314776001385174142123142625258401761849599717400614464479121785364772553476096045531782431470248136133301568224163219094374301186334567836811425517188515767412275320449150354252450457156203876361495214602909439185451722518232394115726666915969411557581194286598106330251541793417630905192590664600428028952148008018124382076108825420217579248916700924304166700099591737190318119982528805607106952799839077621352270173300067204039193151475562441315324555845575206496489967576019007275964139850817246342581986627431778155157765832066223991684427472702133541434997059937701905576772758455170823773200489431140494306826011492715539953294627493542959592898718729493378616847778467343456858514778940355950302984812823013633586770109976177947900742432451753714199504258996714628698297495494235464902355926742306572319334211691161460437107575559035831934621721175610856960184715114123118174111157576745613757807365953966538443524920340435468584531180499825461014227429237132476102103230960485405044187138874594315326388999385541684028454339319376808025208025063714597384740541309030583300297517888807219950129182008854925549438)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1393966067056319757053788289730932433534308,1095605215956398943783756531053250372265853001912499561,1355841817297387687454696068271048083520883,137389718092242484091987399051076982108824742411636,939920938442209291912350044526231836372641509143625079,20771653705709265466404065391951230,78945539573823949880464422037093555766985434099731325893819778,3109858921414632362676747091331,1137469192024665187052910277078966180509888436153204100,10526997206099185090432429297826153319904984455,10385851600773387999962795708038540,20771653705709264871911314071502223,2466258269999832917281595211152,679661681748712648791999447360920920907974661875215911521201307026,372367600248352166950616470,8564101453886359011463850513378158002138234263,70157788263299321241804253392653026806514727042457,170161711735140246277289333371252522394,388385079156481668111488808155228144575661452335167923828527873438,766339856098561817408099329977616594729758827688017312,20771693319790522004086708986985890,3525934940674891784031422266788,706454823832560965464904490793746548788965053176364453,301056327464807408079781287,14006555826428095419675884380261888324557979048,20771653708127116943552117815131562,20771693325835151102153245711154604,18662085013551253730998051965779373,1260188561508044662557806244402517742809950662587366841,11419359170173439175822347683156880806229884346,766340221518501861799057369626279127740752737802173883,5709682301697815305945095982120036869661146561,33507808469375222360948313726893508,1682441102953463015569633340165081523174855,8564041564191890564323170133815829575280180680,1393964740830546459356920561507539645119950,7699832327718712389158024310951550996776004160373027487185,4697636206192023431998890769281214384584856823197660256852713860503395168829372184695089727580319324991798783]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1875462745856252748988628787059346365080927786713002674182648040317149983948687419710037084466626379672079213009210113520581496470834737414377237339106113941325298017504087988710173492480992776671528836504975066960545620649078977819600645283606093881267920507106236041751831682170464471695252320397380231977032393886524246475574308299903934647918339708312435391267511435274021204356873483501102566138098562642427182710513584933812297200571413691919157942660453587434515264491752927089100874175801127735212694864556245634505158106775036393057498103866941667893457756778728990238408973650458832460851783768801008792737417417621348211229623065880556651324452734278238159736055833221509252949165599568988714662073258802438269728629218408744971779136356674235308111716874189970705663206337696581930921025465805843646073729912835076888573863112451476908684230405356357748565264950298181317652157801458444259584608680094227770410896575784796643171269627910513985268804246616603240914400270006336134130065451941781018094384949503248868973572559436185863345911584976464849653532203902982765500281943121357150108349201947065512962039255539057844604378168087573627152911776344752647777181579106188765215809024713781726623147053734596815824951470620302311443676753385540820744377037823745596669622771461412935153047723888752849228245763825007456647673089255656063198913261798773406675912402812427801200407869125435295275889084014819201031981264582578196128828666669049254941132736507540475046463177424165569455102075842688470551683391290902338291598305544489863343676348746539249927290976970204828666706940304542779741905925526794846820708012481250673328826922104834311988086856280046453139980021409779034515691220581520741139292354721069795222850691406729192780429754870440199143428086237967955978661938529829439394214836066504659235179867681802454726820155060565722881373677987059170284696322999413970247113157373895251598571364820419174520038840847603984390873252407755948371310853182627872511739809937083734105714996576011567417457755423125107368737107634945999723308317743885822940391791653227654418789231036888098388717995971703922815727719477462585439883394510690622066886668932939394652437321565080742626646646080810772621516342814057624116755540515473823429385107310597004038896897286042033796601400327025507687045707919913421682085608775890005792519853118887011623548469580446793023534292483887239824415460951640725086742317063122962636133381485395953133025227319445260130626896210647125599524071897524032594920546564534737801129064249248801679518936082985782776757356565839936168566530548173046054767708602966822764575407305642505021307324099336867300880247928805400455627891808150870191242592380130215203725150380139685899393913797698805525127385663816006835790330680575084175253213654020508009853310205186722295385690221110621993351203391516437681291628395660866848287878272570210675967506833121642319233093471136593206543517440883444542929461027947168)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [898054769051056743229172295232649317137962992457891676,51427804813932200297591858781619542069555024522474891178819423,1393924195563136333761031050309877689007969,1393924196293362510289179623442315419631460,170156762153703165742313360627623477094,170156762153703165742313534356635041640,11419201261876765477338893736761576750763523945,766340220626472053857345646320066507225640673113063274,3050435381234500951667375226731,4090301393065256367818458087279,29856974723800044444341828588978032,315958169485135910468706895679094459294665087596399616038038749043,82964454211358093834040228703816933563254572879411738269302648,93544669266355919635827719844646432201549599260538,2535602256783437157868979109755,2535607092486715622983821442940,18580588902568777445043960794201981,504136972703367413351169918,374785746963422411935235967,152212184289843425862817900512190807936,4090296557361977900505666109313,1238070616851765265771812503426,2535602256784031650620299558787,2270491568369948395426176651499685711363972,1274171389887905235242700032746497723350918,10385851611652392138856957937500039,15578742739443815034053726894964617,33832327020623618813939668965539722,85080734143377150074437397927974027147,70157743661808928074830139078053885679784177221516,10214852110193959420770552565813597101838712717,139581970542792326107527120149002621581996400263054,1611772695421317111137172450790784971358095,37044521275773773954960,37045295905904797958033,36454928037952054378386,37045007675528646246291,37340732041460302495636,36750364173507558915989,36454639807575902666646,269622780343197370922581911,288967363929986208823787416,272041222350294582015573913,288966183338508431682191258,272041222278236987977645979,288967954225796567529439132,20284846157406093997267266570305438,20771663611646397776527830770794399,20771663611648759500205618924371872,93546052108583470217432534716853678700125247291297,1393924196293322893789185102017976880906146,163513299779698709200478395970957098916,309522350535444721640587173,2278081713507107726824723988390,11419027010053212846170366364138509233739317159,11419027010053212846170375661315554376196341672,11419027010053212846170369758357433193195093929,11419027010053212846170366363994363252894711722,11419027010053212846170375661874062305057357739,11419027010053212846170375661315554377270083500,11419027010053212846170375661910099898169343917,7013465912932937403541452696574082789319900420622713831342,11419027010053212846170366363850248063208112047,11419027010053212846170371234096928301485965232,11419027010053212846170371234096928301486227377,11419027010053212846170370938949023120522723250,11419027010053212846170371234655484614764969907,11419027010053212846170371234655475818671947700,11419027010053212846170366363742144082649792437,11419027010053212846170366363742130887436255158,11419027010053212846170369758357402402574548919,41634785152987513307986640956271506372312571363627385352731142374040944568,60668188847264603760895504672583233114107925384341100851412921,9367379063702942689979873730613753557225988900780940509114,927971704177910000628791254312331260396488667060551611,51426725787409278455281188023131097990005735990147923525287868,51426725787409278455281187358111442001954451972824038732775357,927971704177910000628791254305077705478800893623451582,7601944200625438725151057955237486002487097781950979817407,6277676487720859186435691897295438353019944714806559555520,51426725787409278455281170741057415723218063094768248556339137,1143478889612175621335433805005350721223179678527045570,927971704177910000628791254259138524351463781540609987,9367379063702942689979873730603833108260287952885462122436,9367379063702942689979873730613753555455101469706702602181,6277676487720859186435691329189839805794149270370880110534,421287737650456809105663492281501134971473907146708436985847103431,939944325590924757334715840461943050983595253139357640,6277676487720859186435691329219550366736998394768898965449,3451189146832542180193595328770060620756095729663403289657232675618763,3451189146832542180193594124219444494740568308297821430021839561211852,6277676487720859186435690111997675579426927385340874473421,6277676487720859186435691329189839805794149268171319984078,51426725787409278455281178051811184554238325334080279119445967,3451189146832542180193595328802735704728139952678967121527934289231824,927971704177910000628791254236167753169133117503225809,9367379063702942689979873730613753557225808756797724737490,927971704177910000628791254236167753169133117503127507,766331084590749468778381915481818113248976173461192660,421287737650456809105663323482171469898973155099077521561447350229,6277676487720859186435691653906463870506536895311200436182,6277676487720859186435686704374587918185937426683819245527,421287737650456809105663361575185344782895250171470229803375935448,3451189146832542180193595194949223306710159591513047811026196854587353,51426725787409278455281145482398923127572068757230488716099546,7601944200625438725151057954930476873629785214708486553563,51426725787409278455281181375611340758632542605978365904601052,508512334938040076304340758596248485198930324969352701850556874717,3451189146832542180193595328791844006149172788419607172960852378435550,7700023915240855612085992164707710742638588753715140018143,56249109225552380503155108921322611149807457652286377104818144,25075090257755502915027826084450276603848330440330258312772302194469445608681784360929,82964454211358093834040228709009874155445679812141686828875746,284080741051782144083987718530178020555377381142486847125935140891984481533923,7601944200625438725151057955267196564315408649478631702500,6277676487720859186435691328823398673538044172572006334437,3486193907448908450642180620263,20771663593512510482308393150201833,20771663593512510482167651903750123,86237161106921334563249358769065991520555785142255,6277847120962161927911720270752442725386204313385912647677,164178319564444616928253088048716201983]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 14889360186348419652586309315516149963353868688900271788629574559700177821083682735230307739593077101540593850073048894461137324761464637483843316410520442420037459012874902087444827795021851848422545608456612771049157400346316416191772689385967220535633022941262136165227457357586576130015884935445513834551448043133569740125963470170942937553360455630512861370158606235866434550700409920747425656242699675290593993206789448064107736923032275685211708197857749119750158420144086264100154594724369563647622032100284078550594488467711594603460625118202993927327840181002269903966473612710718481147689428212641948414326031388303692701718310297447223264001231515795679380208399832520145452160387433628293976932040581562844290572429412743572049354711407548397513572248737818068066269239862215171293870669819606189460099616068833418350676493086283165583521019267168006243073730324566345124621506131812242961122583011474956065702953936882400876250662319194518459550406067023317175623694418364599070746976193732718752484919492407574454882451083244338278984604973081449828465768360997380687608751291337178705489469557788237821744701635723516075331040097376761308181738818921346896125916278862569598491015111278572318431660818288040507279077881453455353749362508842435542495323207803262328428258064849236503446573166024989534262945669199548133683482592565754203560288111285987664964254976823619780969190131900213305554021470118929108715663265063910851174977477577887493870027199271911181473969499168640905969659620847584851804090991602926504127986338769163313098460469168334911462899642229422410143982692879790477456045821767815563123710348921432194937976740825343518858519361383730430976082067063913981876123376987170858231138828709961936969666669270907417591681451828927056641645899666842816173738618651200223880137116292465352908914800888503735602008574435994768302972008950891640336215300624967673939907017219084584468330387661111607646895596018789649736620772760166141782877055877572419272265879974611288742974721734618092983925806610298337724491530721439482544303811279372640495025991754961684263957111757933942439320764506524080076281372125189670926514131246370461132948917942233142793994641465605144936075283589680080464657725678074074621624992560847321439752020509337002050450221494311288976840529324171774483725889861681123423106995677502720499744277569573981271336705165018185817934679749490497420677935661378874600754078670327207703453606060007288259404879524226545149468095107528516353803281370506145166990781830208327883890781221822243067980443702366709876685933818058490688263163758118424394670028971748993661943481002984344977235791150074058211993912367775858204725801084188540947906346903934648261452952844480784398046049634437756049620815738629072513392804577410243252472810932580558400338919412830845969318673352321859987215256274826521883758570137031729024134688032286703968820315191127938464007697397381689015641120034968147657491354977920991873217456173288504582076335465679764830005514948552706616272391575340373450577518136015822076249590122954658769912015837160373517738894219908000198255159005670451010361489548690366748340271542347020161455496782518623162369897835302162078169683548628828708821353213936411344854799277614869040014472415225952268177987853262727506008026459382926113595113232086665404196)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [9318147621066146431655780627772111247175246681976392269837,1236266705563039985806349347628570485847716537021284368,286549217611371255017390099,59461415802149469466523704399975955842308010176325267053395988,20771623984266956628457371830599704,15577890950852574271802042950500378,71516001443134824033343398254051414268628571619610722800123941,51426725787409278455281167416689144056650710127639507879378985,1065656853148640874091959881446011545362527398036389933,62074259818598543800251551109240566241898573186797827735568439,10617895425049507998400284904431609989191174835998546149432,51428221709601325633694446262470667527231436645549057751957574,93546096671947620513320798976576962693050102235207,421287737650456809105663475934651672698408866418993320044178751560,93544669266355919635827641254432335803637703164025,152214375017867633281423441436650520922,1393924195563136333761032167312537781846501,1393924195563136333761032167336727037657593,93547211899800234314174546690656668149209255395834,730416510470103232287244915952243693163600757244576255]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 27133349185819983440684317627343286146597236445028139910003730912036595213136294635496779750463709349118669225662302289466052424265379992121907798937825183268775013125670643353346565706898597211776971877209823673512293174132321295596341449825142736623862266792688154734882070662322968136783205184786070260138011246610384716195119902174965434710781584830600941547071541182281410462613782351942659337313486168871618845573711429336711276071923624717753859414756707564689853323024841833629164013261691758543595942595439953316243805134074329474733652227065384156720703053004386656028322799932532640777351511063113941778491043812782179119312660129611508156273558695917834228876119496208711170340441940828640319187580389399104504822472891453410165290729871873049919568063324927385555140807060812931553101006235113732736347816856672144964829604299394496378917387469135635005754226724581081723905181918468110002018729917345188464468014843931539658578488696402575782418471553279952809651795061246682991908798283045681196129607696308479211098234696037670340384676986942725804597180385296221621720302529166313986077044967098050250755685891363025604226094355229188670052609765979553241909648235394224628721928836862771882723968446211726361543909190340847488490939911068774673639621478978772996905252419025492459048671629700607920071235116751413751709780313149103063670572470392804857207095984361962482099773058765941533652130554157210135216626984881258948171162330461602797549324141351056917207846100373617354758865697619780723232895534544835009865122862423822699221978969083132481438502642623197655177114166536013379271731478818455500724962019117464856670552759905295332849863027475653411795987312558542408782015158721108837325992682553729137105259825230180062930418292115835970776167559413843088672342813193848106525906754337257356567148519250301521621766878180648838266971248295929597758087562199133600520278379270273505911287537137320261932120455765374496874442799081242386954381399946815018228208731005120719179098260702137176121671665221456118919794791706930841534449731251199208172507726298397802846812204477647994669305068629159501508318467953466948256780132040015706867728131581477048902472583275742492566092030004852118517421647325617748519082092271776789074470604988965239852218808315502565301956710651718471606347475264793295422590612787464546217625885188131169274656557099262491412871771768659692277587980498942342667354059231655919067020363403656683042553531477425492339543098936378869200502293596891634446919830150323481798323620839066011352192302709638492125690718088197410291451704473813118309871432479947581471725358123726809009729752296820326340068583389203732461359871329191288459138538735937713256418753648694359143071338603883783229238020260834896972990475042343239752845000902416656897302814127436637647683010900912185889232614014236609986273940038330363038806601812250258224117650152212744611645225953170350540782451384014882)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [11419337378809676277911527298342229311561417228,51426725787409278455281186027179159260106637688084172442485262,28272141497434605651112288009668953214828048558104230354138268397489766947,93544669266355919635827716216835739516756521435737,6277676487720859186435691978474602839795886772570884326205,79098477787631419938278135422956749659,1897353816810497179025409812544178990085496660343140388455675927122382601315468150,2582557743691206555967237014384907545062938438892259705653979496827216075110042976188742479614240671332701557127343915924,11630806090115280648085685772500221574109564132386111695167898708744356687764724089927577366128742041565995549613248957930426530216952742,613459593288847296097691331019896827984186997338990047643354916974762890251802263395215312663271979467796415075612609086133880616072000704901352433580655544,8544962706471765767852517638520323237821855300415341182899938184000572867992963593867418642498559]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 16761201123043045468790142591592419568231949319909633756052253076133012493426712346658724638664759102301296556808846374346917781754152479465484431669924816853459796727444570701011441317533490526730023142791231596232883363222776070125603390243333585362319125396480555062746605008484729053578989292369454189172946338259750635914557599068631869283046136694255401902326269388476355599596069247237123048852975044780103247204610274217527680179651749018467121528639608815852094925136107809696212959304748006950863660137064991813913622083523054064277913084782340272723429821645799664782973358116201005194561511094321135844679393897261473830527900948840966318355067920717412015082153301143989177782047726007122438786391817250775252526116516067409727147727079843307612706361273732895318763482366621725649289793711537875805273816704583954894082967904635412694393151392411118717216293038007933225102556138776530994623422226013022686853166941378583615003596782724011556886141453237562055393551976687796678524506341255343378223560615381328139215307922380805823518258711982847474297849859900615238925045646161543458931109133618607060985272422586557093652894929066477039628507107288139862517208137429663940722000173256947338688265084195457323790521603907628315383649042272812697946093393556406334566356905174511069661746063327024165927359779294402730918574967671180315390870587850181960631490549153137152941542134062573424481974470812213876397128836761651144248422014862848661967588986728887017343286815011578628493570245431987791550425641874638140788129429392364979450980462745598178908874380493698172917258512337820230546472859793057418531566150281721987275997691012646989388446948422340686633063629899606910343143352085953803297054951683676005840358116573621659562769966281700257137765425413580335851792375320425730995481943832382196680314383624567672941684139031869100042502753912008084757612032247443848876676885248528451072452904111074253190255756593263617065518146933405117990410990588596691019377574878915922157124627086182183923039814478174519972354718596488073404677093911632375145129280135152153616746394442520515139911989000039857914398083145714054959379907603555575787289168697453132211892770776988152027691213247337360835740169372523959170628682874282535009006640055307391323643821512810898105927975730314897459676375351096869949532426397519321367943478344832453722742562752998415020430679538038179200184948836224265997826981299605436169572388860607464419614307870361091353349360561378981557663539764044565380244372832593220146986255921752657705495422194550688663016454096065117222950574123879694064651966960771782443147055562510309039549751580236424084570156364091458295379494374141375770031816325298992865888278236992024081278364605)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [170156762153703165742313496973239698763,766317930629987693656700522479581602725951111794312525,11419206685789249399322170954444268478085252574,1393924195563136333761031050301077837891040,6277787238122772901921681133169791437800383564647480215011,766317930629987693656700512571225585164450395634058732,15542774155660136968326512258177922231108007857611568771856814948849612768665404196351]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 521431945567498509578536731133186433349790813832427948441116475273215399679750591359096208493199221701400252403007904816331781148857884994799371862412782148239071982851249148430491300177658813738701697219895030726468231032492194024670675343358330702089196699272165353902898752420020638827367217013224048271946710234587820388430914307663355833733339103352702007846113097780942092309368669780468680609504161884385664279635983327962600993003629765975821359238915430842128345955567577636867767179717179454872832992970482167169235331768910117789368320958053331593694074135951593060874050247265810222729413034006176057249585461374720449693280142999245992865132468752916348898819324780814131346419218100094916971605176984592907346604107458471200675081046291772707326706348335331821775881703805611013540440250563695767337291001623075726517726797059216130290911463274224606994808252514702832067941251849839434684469305534992092130319267476061000481005197857202920689308020344980880892402691133375894474049160860842645482581863645822153086262117224837038527317512016297291739883474625453258769895839606038246494776102479689718446418142328589956510278926533415565624485155515779335051687963248493588410258968112539611002002414539001132705370444912075911458981655610359302188376012812487998371880808843830778765325739142784778138322915597474640677024393543996663309390970441094858033945471576817510982992749953021117790164780663374774581560575769483321346909471374346416428059783136378982884023419880425430393109697758458758106277794085322328153298030611409193836205267373448303512187007556481313052395706162924365564585268337244099877992041047346882320902842420718666239467216176583641843145029275929093179817774419063788454488195815213351027064757931859785469646509649768774448612141672473222363330706282265512593680429810958318102718770423249759972535294664369145416770331845803356025453035141601426745013593464030516889700546834783316907943215343491433497658693227937643975369276370209033236524669177011870692267321216922620731887740619895301559718611399942434223572963464555446686650826463528713102855122587189798586659999241227308727775306574532015656067455310022213273212652335415124753537222172955824527788703866959774433485280567171467953254628924743910559771521359113033239415788194114852475513003096044012173257312917266606586999959363681854216631692196149926315136159767987754505303934617811955526412300134040427500132643376075537553704616860647635785376282962325428606761787220102916587068386247275210316329682754099040772699242897548414358085173034892267286968931698522473270678705495388700986102656157982872179267967386685390085857645827172476856607601593858342417499733441870642949696538774421943547041222790272385548704)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [170156762153703165742313360632455677871,170156762153703165742313492575193188339,170156762153703165742313468385937377276,11419027010053212846170366363994376452940548095]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 25662879021661167565976830692106144784124219793269673655301647367928984177704776950606505279427480796390522705894637136697666726687637657062330745947524301674762312249273037296478199044555225954261476298037642697446387009594992308398362440466507852701216445011094052905448711322595870680193877014994648131386459777838973047918053826118289728872824677709442699353928785661074369088138118068270053636858526898275282792781269329621112582074562947098440572453735095052488191826125171167051210316191810632232653261357260586286537048403396065600383375089727413915481299086559295031095371977211040589445637680171782721624263097353165698836422006947663600457851760836490935607824539257705745696965082799339313713575179554249132906760683618340372501489865395830635644570444167299196718169313128810771261083323069772093911868844865174443806723558314851187575808025732136115604997317412958489656501892803646670374222788568787987978352557009625096694188396588307625159147293911393008186393734597037321082842048587758302059710540637038509442374633099890210738919873040871558156351078008122515477334801025555578649488356111197019883318497420779076084115922806598936269031891732475496849059842448581855391487957809616771429488621314306974567967242356105553518881835841299960106966769525598782414124064705851051920708673783691470388207910566237199780905708548624479150210047146941045793457390313822843106694060824734758172189921007900536584892514167622648205579031382473877621429374929488261249534284610554178116011804410023441788532811404124146969870145407051346648386551729485857750111760156751606951453736401953145223214112987685870090436460868382186272090128505673079748272614570886736403240909616495829033886479326282899907290057615815927570306920635999306500625927375496348958888119894364639991141474993485292191755782920400410154841359101499781255379340635844791462383532683063195326183296660633184800794746328074423743452396888225895156825362518852104556936137310476336335720858405211694205007610321044666799271797622836907368834259745420829377756035469039140167164510101619887148869540804464618351069676807009020782572754918811255131413526749558556379006425273481522080033942127032826614692446484289175697948585724193208481299898653250732620931434018575785972076379576844964297923384180812878445883306208747748669665797079205509114843134273296540510150754660345607628917438338020410414670223968255787673762464432434238902926938033008926059470118274675450677673597068761202826061588372256668907337697086244646425021112536575839956763815884502029209678939882283755168202479069308759949359649193052367396149314761888191722509217786920237122333280206020508648187824836913933408565366963880092021760588886167858591285030604257150095116134360491163279146735653774803479996402736)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [20771089130090718474403486404757534]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 31 s28 18432 (Replay.Compact.unpack 31 18432 12658161358696571667552471078108297290039667785974840021271601652872999948409975970678639707198432815722669646651256403313118986160312400348074951448561065206849602173)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429855773167204431795577340537931741829167009314516590657536 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18462
  rw [show get s29 18462 = 115792089237316195429855773167204431795577340537931741829167009314516590657536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 87 = false := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429855773167204431795577340537931741829167009314516590657536 : Nat).testBit i → i=41 ∨ i=64 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429855773167204431795577340537931741829167009314516590657536 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429855773167204431795577340537931741829167009314516590657536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429855773167204431795577340537931741829167009314516590657536 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
