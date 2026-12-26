import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 95118293082253)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 26939175854089)) (.fork (leaf 44533509398543) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 45631141994499))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 15944596496403) (leaf 46731190509587)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46731190509573) (leaf 46732801187861)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 6715326495144419672198)))))) (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (.fork (leaf 18143619751945) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 32437539397651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 6862900449933387776138) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 33537050976269) (leaf 51129237020685)) (.fork (leaf 51131384569877) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 121508719730837)))))) (.fork (.fork (.fork (.fork (leaf 121508719730829) (leaf 52229017165847)) (.fork (leaf 52228882915351) (leaf 52228882882575))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 18144022437905)))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 54428308889603))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528357404707) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727649128487)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824393) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (leaf 26941055131661) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 1433647) (leaf 61026184060971)) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943849737030778894)) (.fork (leaf 131404458746023) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 91882494649641645491159056) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (.fork (leaf 106114751766697) (leaf 106114751766673)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 1466419) (.fork (leaf 63225610018867) (leaf 63225878454323))))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 1482805) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 103916265447573)) (.fork (leaf 134702859493557) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 9002839869819446395028) (.fork (leaf 31339772698647) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 1515577) (leaf 31339772813337)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 1548349) (leaf 68723570860085)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061)))))) (.fork (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 106115557187765) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 1564735)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 140200686117051) (leaf 140200686117039))) (.fork (.fork (leaf 140200551866543) (leaf 9371806279240076607646)) (.fork (leaf 1581121) (.fork (leaf 106115691421881) (leaf 106115691421873))))) (.fork (.fork (.fork (leaf 106115691421857) (leaf 106115691323553)) (.fork (leaf 106115557105825) (leaf 9445602264933327044768))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 14430101703)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57730333745223) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641470535) (.fork (leaf 47834326425623) (leaf 52232641372183)))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 9076798002144061571222)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 9298167940976811278492)))) (.fork (.fork (leaf 9298154428528259072156) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911)))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202699612375) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025179345) (.fork (leaf 123710025113761) (leaf 123709890961617)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 1859683) (leaf 63228831637603))))) (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100056611) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 59930430971941)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (.fork (leaf 56631493189671) (leaf 61029808136231)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 132506789404901)))))) (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 9150666052579048063176) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507057660081) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))))) (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148440629) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 70926621024313) (.fork (leaf 70926620893241) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 2072701)))) (.fork (.fork (leaf 70926889492573) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 116061638510497148122693696) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3195149) (leaf 3162383))) (.fork (.fork (leaf 3211535) (leaf 3457297)) (.fork (leaf 3490067) (.fork (leaf 3178773) (leaf 3227925))))) (.fork (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3375385)))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3326235)))))) (.fork (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3408159) (.fork (leaf 3440927) (leaf 3490079))))) (.fork (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3195173) (.fork (leaf 3326245) (leaf 3211559)))) (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3375401) (.fork (leaf 3424553) (leaf 3195179)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3178801) (leaf 3326257)) (.fork (leaf 3375413) (leaf 3424565))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3506487) (leaf 3522871)))))) (.fork (.fork (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3178821) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3342663) (leaf 3457353)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3490125) (leaf 3244369))) (.fork (.fork (leaf 3162451) (leaf 3227987)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3539291) (leaf 3277149))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687)))))) (.fork (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3228003)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3457383) (leaf 3359083)) (.fork (leaf 3457387) (.fork (leaf 3178861) (leaf 3211631)))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3342703) (leaf 3375473)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (.fork (leaf 3539315) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (.fork (leaf 3211649) (leaf 3342721)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))) (.fork (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 86871082516496))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664323600))))) (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 85772107743256) (leaf 86871619387416)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 92369446043676)) (.fork (leaf 94568469331996) (.fork (leaf 95667980976156) (leaf 100066027552796)))))) (.fork (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156))) (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556))))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 100066161770526) (leaf 10603847710)))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543371820) (leaf 13892943916)))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 11677589550))))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 14227767375)) (.fork (leaf 14228774996) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 0 [6, 23, 39] (by decide)),⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.upC 26 0 [27, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.upC 31 1 [30, 29, 27] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [40, 46, 34] (by decide)),⟨(m.upC 42 0 [40, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 48, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 0 [63, 51, 27] (by decide)),⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 6 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 1 (by decide)),⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 23 0 (by decide)),(m.bitC 23 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 4 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 40 0 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.bitC 45 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 2 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 63 1 (by decide)),(m.bitC 63 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,9395867652,36243148805,37316890630,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46182978195471,151736094461968,81369497767953,151742536912914,310099059052563,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433247582588953,433251877556250,50583172648989,59379265671198,182524567982111,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,85771840229413,94567933251622,217713235562535,94568470122536,376077273894953,376077810765866,19596021803,27651706924,23354118189,27649085486,55572729904,57720213553,62015180850,57720410163,62015377460,62015639605,62013018166,195732667797560,230917039886393,195734815412282,230921334984763,195732665831484,230917037920317,459649822396478,477242008440895,512426380529728,442056560644161,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,512426378563655,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,58794152014,63089119311,63089512528,63086891089,34536232497912903700563,204530908565588,178141553659989,204529834561622,169343313154135,239718501879896,459650896138329,486040249208922,521224621297755,459650894303324,486039175204957,521223547293790,450852653797471,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,408630210234900743977504883,32174977212080062009460,208931102888053,195736424386678,208930565886071,191337304133752,208930563919993,477245766996090,490440443531387,477245765030012,490439906529405,208932176760958,204533591281791,208931637792896,490441517404289,427975384820241810414702722,244119770468483,230925091967108,244119233466501,226525971714182,244119231500423,261711417544840,525629111111817,512434432610442,525628572143755,244120844341388,239722260697229,239722258862222,244120305373327,525630184984720,521231599505553,31947657362,33021399187,31410196628,31409672341,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26576785567,22281818272,3664450022650534889795930886305,66311590050,67385331875,65774129316,65773605029,65772556454,66310475944,67384217769,67383169194,60941766827,60940718252,56645750957,274910391472303,266113224183984,266113223659697,266113222611122,274909317206195,274909316681908,274909315633333,257312835670198,257308539654327,556418657849528,556418657325241,556418656276666,538822176313531,538822175264956,538817880297661,279308438048958,266113761120447,266113760596160,266113759547585,279307900653762,279307900129475,279307899080900,261711418069189,261707123101894,560817241297095,560817240772808,279309511921865,274910928015562,274910927491275,274910926442700,279308974526669,279308974002382,279308972953807,270508584964304,270504289997009,560818852565202,556420268134612,560818315170005,560818314645718,560818313597143,379611858025047785011482841,3723878398533908715133967536347,33945864616760112255198,162184964348604983428263295673479500002,295012731564574974149791972,311907879299243541086212326,23909610725211147210983,2416152809,4026765547,6174249196,10469216493,36780085487,38390698225,40538181875,44833149173,3490025719,4026896633,7248122107,11543089405,37853958399,38390829313,41612054787,45907022085,120960507810054,129756600832263,129757137703176,120959970414857,120959969890570,129756063437067,129756062912780,398071264547085,398071264022798,391706724319651455163306255,31289353326164871090448,33650536567599693697297,394124871286943072905269522,33945864629959086248211,191337842970900,200133935993109,186939257491734,472847183614231,481643276636440,468448598135065,481643813507354,226526510551323,235322603573532,222127925072157,235322064605470,508035851194655,516831944216864,503637265715489,516832481087778,110874169636,37635807919851809476902,257527913381994995692802344,276870726549865660946780458,110337102123,111947911468,102821105965,110876397870,114094936367,4209126706414113260082641113392,24339961233939865276169993920581937,473913975381508598435877170,2476177510334555939557612818739,494455678061052546466844981,23041778044314926414897535674814775,134466625875969976603971666561530415191293122089274,2535534551182010454857556201787,22068380863841420033864592079065404,158197117715687752731464747466059223359,2535592586705838546639310328128,2535592586705838546643873730881,295012731600610359648588099,113021456708,116241895749,2416744296976998214624686018890,2060145021258005580073207730507,251485055297462513474867533,5709682305685905030576451060872606052309700942,291385511383846930658562384,295010370147117758516138322,278084965896596592349352276,33650536567599694778709,2387025268239992790898769662295,3268312835528038054057002471769,102823137627,84567363933,102284104031,116242747744,2416750342639168027681126224225,102286266722,113023684963,102284235108,110874038629,101210362214,112486945127,2476152119350389037211321176424,30550979072081988686187,113021522284,83086161844304760700203810415336296815,478750269027835068952154480,484784271504135513069195634,3723878398533872666537954611571,267197991683150166724317557,102285480311,3819501137640591737,3070237586602510439716137668986,2535592580064181918814509732219,309522350427382525748711804,113022505343,3783299521305122794240196153729,309520579395827449621614980,470287788290532664729211270,2535534551182010452662828405127,105505984904,1938474340153056681989179226570437772317066,470277161668759962972721547,67797605706495997883648211980384342415,84567036305,3119739471842978618173023195538,664302963572076130396118206641637491347859,3070244840157428127491185906068,1992894264339822927009259099388007521128857,233348806621753069284561307,233349544833789593105207709,28484961770008722477471,2535534551181848309879687385504,696981374102704108421036125896660724355490,85080896402656397139494066357909393830,3723877189608053071708579172776,102823268777,461828407236833154376339883,3763492480381354750471275680174,10304702164991478401066422056653231,111948763568,10304702166201142054406405964435894,37783526058004213338552,102286004666,3773395998924588214412358717883,83493163453,106577957310,111950074303,4129922732009881355041239863744,3793203041324257920268678074817,3783299521305122734857978089922,3525801946881099906468214346179,25151445801896717317554086385226180,3525797111177821447951515521477,4169529558678970041954773569991,114095002056,102820975050,3080149578991026791500423827915,3723878399419406515654096589260,101211345358,281711300074929634634568146,2535609513438380752900200042964,34536232493505190302166,297430878405763610013012439,2535592586705838537842948084185,10304078169458791172989369094705626,1822452069906183584195434549723,302266581756288516842918364,309522645611314291016176093,30992779768966474831232562157818335,555392668548685884668290331002590109766113,16815420743458435572145318164672261282710884841,24339961175909654795021939850645995,23204007592449161808782309384983021,24501695552863879513411458949485039,23203690671332491853376231406244337,25475914766626949163754738743677427,25151356598886822673028004585443828,3070237586602492414317411734006,24501695551654658545891650421953015,30506001937269466253650626960069113,23041728504950476403144989771960827,267203895542187012700934655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 45353760143180867483406677476278684559115232342465901816189170591585026717717637517156711111256249195682249266945777872572303997493417805883082885530240804919760254923474800944319074201389467572755743418013206364395312821666875152266891863762113513348797461029792193500426336449350321404399732255315018671600256649181526343078533582025164251211673584215990114947212850879342750315929600487804017678871911429507701149699346161257984627567273110469900851680832484592263164531874068059583722955746725691157687822250178468201737813681712808010968135730190421939210624370881572144677776970891348318672186829456375865784297354091155393367512311177890042430670374325984130315198612017726390878868070737457664580836555238467128803096690778025914298195209818154379674562162541419612635444094070086281304038470229342460311314674715082921916842546169207341018319701206029684316386158856304772442155046717371944897766065599655842743377515311849453718082292368691255874612716816956876034852253062095496943582579168315078804188344557194591572213411832558777084489120482618956758147980144952032893277400432063629305727041381870467673040939678122866648652001432277801342195691938461927862047687415766731699248041456881804015550594998697250827504132495015585991766716679860912566736211779094879628310484716806310456206613151804164540458402620607994610279240516583657209607360079988674116255493845063695039823453272210760170766100094653657199477897966289429851791471682448881113453971749738001337928206886049696727263862412281425753510455873078976062210692438998545073931639237949705674705051088886145822186845627433752588678101360558075177574734259305665370166658055794926958982985912823544097686658474814887553280677452177918002892303974923696577566630735995102673075133960002253267896573758521986147342773189288420396786008738509332641912795314209976685626372688698542433230041434366588019381826707371155118234119172730085614686598748143568315053938776518042663897382575625245462255006863625843567569581113748385361382280716406472686182032465986585761284343405321805848386118112016779555260974238404218219190302837640322385687128313785363733465876074744212757588603043172644835267774978151660022531668601661893131296367559288289906452954526118071157564027375837292059274938612750157293239032742829966887387368084196980221719741576108173628671560317922115027332926603192852365891476244279632725428045475745101142259946129731131060779746435363545184291863364719329454225627045302818020623500951446006865230168433370597096166209685108666362063741739653128041463920628019748028404910964410837556498172361250375530021087143983694583098138318268937522517165472012348725008508777996528143902907844204456306363649261357969638706721326219201681678342877691134323389287950693037108816571126833022068040229544930971829992970908015081005745672410218443007772614908108967660539767210462809134533521521956083593077582846972663640095075804692262318066269116546686492906817965349522153772317423329168637956946091172508507622618265270912576407535913137595163011146585954944799772995316743358944447433652079538430637950267081551313733653372337875643245071191716388715705848481819848511104080754175810644939525689707656603920632303025343613669222006975234190588395971682532685264624550764001312344574313456433600617980910523624488988769544447835764283826037722591286404273534248018404730984596597886070516076732573261721418583938381141082126255543511176019777349854441650635609155328626930092356240144450745385070571555125516363992541450124683668032912060301354152278530965535985776082392600952780609096871393593662463396226988561160129341646549370437725018319946929340498250611793871920427297435537357065218493287229496141061154971611224708718030812942120121796925524893167190144545187560243116176474774793075060639289737400119805731483939061675424896452522084682866067303007709876669768348165222307376013997026914041512995160797289921961225059192020026695114783535863226133635047406806611594269834105050793130822946927788029656459281361208434164754555881168873984741579181602215453970603762597358406214167252261113313561821408198112921131271243453082980763541193737047290311952441546990637358778492570674053297448754795763241573390982069283646496378958595860217577245743673922596899850762150390775850767633363836589561663368632878780623507520883808400624555304249207029762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3109780340941191454815375233538,5397395638355251557166957296275062692178432515,93547479481495434987432636804996589530582674379290,70456386216624323759461067773664432670,30506011840789780536712606355067423,23041728506159402222755218484400672,111946928673,115170382370,24177890131257704209623073411109412,30992789678531565930422283925426725,287752387290192786956325414,30992789678531565930457468298039848,479948568225676996370371116,479958604479581744309408304,400169500385016218778800689,70457359891139638563532955323616924212,115168023093,696982703006230821012279327862065770959416,24339961175909507221069350174233145,3080141115182015798610119889466,3733781919438559667073520112188,25475914766627096899847914417197629,696982703574227489305465605738508566008382,84567102016,3119741889989765757008772010561,24502240263406274219370601326875207,25151445798269497118827035401425481,114097164874,115168154187,3119720129029576518541408604749,253228318989209752806616308309103350356,83492639320,3723877189608053071699988222553,27585315141253940271372237661835867,101209379420,287750321236769538634388070,3723878398533908723922275439298,30830530399284500837703066202313453,3723878398533908688737902826223,25151356598887265412911171535934193,3119681441632695635102310732533,116242879224,25475914766626949163759140548285187,24340010752750214684828251816760095,30830530399284500837764638585557911,30586745259800272914017127693325214,28558900489821458297999871284515743,3763492480676610742045980365728,3080101211478870072072065389473,84566512547,3783299521305122734856098255781,3783299521305122776637540635560,3783299521305122741453168022441,102283252650,3773352469772257303688145933227,85080734143396498347589266646191608752,115169989553,3773388737842498116878146016178,84567298995,680641837828544599656069614922436250604468,1393961415975388035672303829778610779952053,295009779797257605868327862,3733773447659456241663342318527,25475914764209097614608468057953217,23041728506161468258095874416710594,2050262055634513279146674525124,1709716202167943696959391352833303850259405,30506011840789780536677421714019279,766338392768018374927644969199959728946889259520725997,93546854875506962630642392820179202438569579287551]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 629466513129170266428701137353357733755082459541032460585314652187878399206160142870390097813143322174135534267351991922605448334169567344898668871376340565996495958726413854765232341792394948184288399667486584240627422467552785879978487248032941869128116550646627080479957735593591546185308472800849727078276788460174279266093113668796270626982251762815959395046914870193821016571213664766497490279136739122345603135271542977004686517590165170739520639530205378464564571987705283789560358999625132124729007955522752532454572122520683533440431778048534238763703692422009657285119890692881199950759204659044111520371274247743776093256642173069134957858450163174395249852467100002901827813890168382173026370966094861994278728173381335059238497015387436870931936872927475471874876140825503964618530644294292036388514590657815326864922436362580103728527781195787463758104469546709040489349369841130188400794329911474424383400860525865738008988072211537432793886792162608741571221697356293662460977886279816977065480909684109087329845740686149302718996227148561463987061484389710353099990760876389188759570300403302544965963193427658660152240796749706439712470058625524697049295274755871771790121964231454086207823188180559051822360354725880842577976259026435298397724691554155964395883496730580098068940665930624359461437858351951414513013008718800442813212928479596729602758170814288562642649844708717112709520872832037375295727649750156328077231449676294214384638312542931466889149174055779335973941527375304610637238436975766349323451089736910363904920570233114727255476831018749474620276839635642571459786293817890850129244834337102097766449750469041630422277233514685566632903487418886247528802896780360148533024425184468958922827125971433855005635681525747565690215849091485531068687627511988379548557748626970449590980541747609066780736639592017099338895964642722551052091061131044909363104387444823330103176835205452122196587391343234483884387316202124181306500613557419611324340433700295343642695541970180643284450509456875688150121460286518924871691378707103111062339090393324532500839624025594377011389218477871541717204871108517008994295739955601626642565510823100476672349999141704675717389494597118588807599061288038889277786224746826911212204283611255962650557793859856105696443245423286422671778149866826136624379395994687431796987395691919975801248340180385874082066768051277368185145273853186684331293841795886305956104249403651390884614475704491457120955015462519080373357151066768961719907605490492320202359658612280374913893143345060720807426231164681372977491659091180571595541364225758732519320449946011162676268018934223280299558720130190400317931586477990848085004475568280002610033114340104795416391203439987692471884975293456857118380397401230164445584453164864142916851857796865275882339307592016468372833297328199040666077991555740972222868945405329839933926359687152958146556460439935197444059277608186611327060303830570204307146179049599663191889840893804835330409042772774541381083808912139814676938639832074733395733105763195913076117974965444219659459880466810578878466006)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [84566578223,85080734083956028483959120700346537048,2773092081588683954088936248412,375985080566203897487365231,3367345621852282965716307154034,3783299521305122734857977959567,3763492480381408725488492254353,3109780340941191465814249510034,3763604910925408868345191470227,22717170333585490824875045145941140,3763492480381300654490599134357,4129840511328094432420354725015,111947453592,113021064345,3763492480381408776077034001562,374776154674522877107836060,3070166259093691429063660082333,3723878398533818651929728488612,114094019749,113020540070,241814238730091270764696743,109799773352,461828554846790343225611433,2416716485041508486718147040426,3723878399419406482655862363307,4129879201086446822859093709997,25151356598887265412911167240443054,29856974723800044570495402229896367,116241765552,23041728506159402222755220095014065,105504740530,51428099094998127654802027533790331453337672529783559032771765,3819512132756870326,34831632655246777521336,2535573237251068064956504904890,696981373615926283982748220930853237167292,111949288637,374784861591768861665694911,3070233959382329738058779628736,454574557099129818909021379,3624823851101936661010415195332,3723878399124258614864468776141,3783299521305122770042350179534,70456386216624325530816945786311742674,32470161148251430589652,454574999821002989960434903,379620269776376397172643032,37192743583977506772186,37192743713720954688733,696981374102783361978372380764608531010783,2228553227175809090343743526112,116241962210,114096772323,23909826915584906826981,4576057476125529319,295011108088938300936131816,127895220419994674564521869248765150071068923041001,35420667275173707650283,36601258895891119215853,26861378024972473799919,23909718829193849738481,33059484033738884519155,288967363785980987213878517,3773371812585659403318149387510,23041728536384761322409794609124599,4540129834176255225,696982703574187872805471228387572096931069,32321614270791040505087,3783299521305050712447506158848,696981373615698460698393135481845781009666,3763492480381300700669818606851,256314707179050564649096452,3793203041324257852086071235845,696982703574187872805471228394173193688326,304684727102000548824913160,307094019487900650284455178,295009337021325854984934667,1687928825440233789399876851799025475622158,3109852876342722328979213030672,37191554706249824998674,270826244341085788651361555,3773395996563116707419159270676,3763492480676610709047746139413,37486702611429177890071,470287197922664710911759641,3763492480381246595901639005466,459410703171527897864082716,12667307891352947544290165751125940642894976288,2812779908058520244229383787809,26861197825991664506147,680637185043761743939122031412482794525988,30506011840789780536690616122512677,33060384698677232178471,30507259758095331026126583596061992,3773396000105323967916474635561,85080734133505069652937873131429991724,10385831803405642649062245852812596,374785156793719442012575030,28558900523671824005096054224491831,468280382616925646485327670351186534470969,93547434918127298873786331663314957796206574409019,766338394239954680287268277546024167697165828224816444,766340586849385955295111429726483448303651107450492221,93547479519633645210440563498969820175640884516158,93547167211177611846555853409559203341735930205503,766338394284686855729712926448318444933045647121945920,766338393526330833934288337016881182972418260033443137,766338393793983338440579728779308409631445158471767362,766338394284686845758799196032198772179284553126221125,3763492480381408751883483223368,30108185147923100734793,27451601799733551109450,33945288098829181195595,27451890065298370401612,34535655962384952005965,29517817271173190391118,29517529023204852634959,29517817253581004346704,25385530408289024742737,31584104822205691008338,26861305980577678693715,33945288085635041662292,360275537912893099765470549,340930363327552033328272726,442485446296811935570007383,442483380261475680100226392,336094069753274360757032281,324003335781555780356019546,442485446314837330271343963,355439244338615427194230108,423138205676134613663028573,285340291935918021595534686,406213243949297436000261471,1257898213499540007081870234976,3070244848864345375677988148577,1257898213499503969488221246818,1257819624170995367112986006883,3723878398533872686328894494052,3109856503562975099229216085349,30911660032861337989466484223645030,35049271596843900279592537636476263,236630168396478300677392952305434891624,67796956609947007405797159546214552937,10385831787687244639828752843969904,493256788495342665231177073,493257378863210619048629618,4278468278593876283036271449459,4278468282136083506145896502644,4090272371908672979719595070838,4090301394983969988251246466424,4090301396164705704361229620602,4209121874843481996410426234236,4209138803052015969734732486014,4209143638755366494641562391936,115168220545,4248709354123799555275068380547,4248740792394188442878695839109,4129915477421837873158001595783,113023030664,104430278025,470285427035246831887521163,105503954316,105504937357,475112864947218479671547279,475123491568991181428037009,479956833592163865285170580,479959195063670864927069590,107654649239,484794898125908214825686425,489619974782594029768021403,109799380380,109799249309,109799708062,109800101280,93547167232958342110006038561387712614649166665121,93547167232958342110006038561387712614645408568738,93547167232958342110006038561387712625647235732899,93547167232958342110006038561387712614647556052388,93547167232958342110006038561387712614648092923301,93547167232958342110006038561387712614625544181158,93547167232958342110006038561387712614625543394727,93547167232958342110006038561387712614641918907819,766338393972394738565169467894888141991431741665318316,766338393972394738565169467894888141739225764485535149,30255578934535570724270,34682797512225863112111,4863988756925355442,1393961414839533475323924716512988765197749,1393961414839533475323924428251826287908280,32470161148247404025274,423138205676125801732085179,1267804147680352996499180033469,295011403236843491831715262,295012731564541987458782655,19797969280834683930549271726265793,766338392143575726644925396969875730386923956781651397,24795342688717003560394,74445774164049715693721557021043693010,3723878398533530386369204688339,3070237586602510439716138194388,285340734711818994744169941,766338392991025826912951200620157042548753228223059415,3819512132756706777,253900692949087332160214490,220051213280179667255104987,3763492480381300689674971223516,421298987491874754710050223768868859693636426953161749483364029917,3773396000105323926129932506590,167502525477800362327216208234809529826,460619628919076135833966051,664272391165903886098524722651838063973861,256319134397610654163572198,3070244848421623515705372251624,3723878398533872701730917553641,2416739461273719753907621893612,696978715322273227600782983254887592302062,478748793378407555699512815,287752387290192760381085168,94230648305,1049896470536797712518548264437,162184639830051325739460439622682809849,222468326869541567297983995,766338392143575726644925377162835101820839558395598332,3723878398533314149815147075069,3724005336778040008708385936894,3733781919438559667073521161727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 546673480064672272978146229851549512329725586818742453781644458351958142842320476141442805409188955792008696951731451831418029240120531664329881788584311846204845117060259021206759137699433299798269149461442675280235544759411617696886444089535130407904084508591793800864565009010778907293865137464053665265292280231817511166053947426423902795946485967515830642634675576094162934522720254325002074836183635313874965432380896362664358797915271608547325318830082808571856990605066893754615374100781448038341660838980175709528666667006777248065572212966261372332219003482989491528422375010001437133920535281747965974409833678935627348503003968927701343377014279799863636122614828404712494090806800887576459404470327124670055455736277481576265042260043343401545587706177572432582704525270041257026126081743210679055248495993896957517849540455784141448894661267866034291249386249592181552891628442670965874556244699186609536787209429529116969777398551887512914338946328492192000986367759155527636630030351630834980336765960852703473781758584203457040929951685966849366463562903577971207575068879318904074638924648471509385937615082690977836872398982084423319555426525423705280745419094417985985886083447161222362481760698753580911659158256017673172402710964192676850795357968330916175364824963332527748057717142372673480981434770244467436307908787338273369782534743601767946396235764269491071185037264726012499334461967796550182912243869833720808087090363270601896336395075864475663704850203992558737946622078347554699661770810750891270934549711913510582421288643666265948877633544179887653192913649258475720251800264127460966309871167274694396703626565353971506402109512726192095540532431925178022965013445364332921132887340308379659120490882794181021818102931910740058854787193613372537576511767314180630904432675423108618182734433968426582820321569828009879526071366226998233163182560923457633000992988489915462748028125219657912905504761712931565219562267683903409211576822440060194144517148395544712604680516572938537746124181612475126450774549005673208612266448801948234290483866794211834176338731896185975992058202246046685261861188219989490134698908868080226077697532419000850280668051479627339696981905353292088289421364471161587207862347535683462251228457790127272128783813569614135487708339531951799250378733839435773774078056707577723690839578147001968269239908938154445588701050736809985961803388643918726668466291828720648451082283262994627106113183943500821547071289632644974264314523879541319310809419755477319762663109413504383738677767032579278931956664756192832135639087360747505042803634954969883655063148903575355522966377934543305518403658143064095106970539410445990553615747811381051291363917290938508622813913549312500165739172941325406292266632033296690155135811282389916625549827250236381966666849540689282428733440747431283996675053597125069281585044439974965042869444567197443964376667563412021365540289731256159718720960314147374918212578691269039603231561719258627631755862861012268965592845373277837180105062839793793494981910851452722977341057431337979115573424545516252048325633512020814592522868656628289768623553306892795851564038060335474355740499599690954993863648959904370737495973320512353809362687945395772383259750825750901685218416836296363217081950100836245202721312365908970770389662780857094073130247317330088719175408523787169004373410760982374101141442427900624790413651391396032292188827864296997732118596194550668590462497063176782050583158890252547594279263368275379064979582670684269579835844573468032992078980128912740812725296769759804239657127970210330316162803667510540486577987596813235005158901637644644463404951246592093970079905197198182660813407600502454020577247285998824082593986350706731794083015133308579234467540)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2238410805652363463629657445888,295012731564508993519982081,94767060482,411048357058066173695497732,162185045507957588559716681241761814022,297428516934256593191147020,37783526057995620292109,2535592586705838537851002164750,2535592580064181918812093322767,1137536431269122218452498237037195407227462534208558617,2069153403604909313644324564816465576990234,3763624253738558737806075500059,2387036148572477422148150040092,3763492480676610673863373526558,102285612578,2387020430027524740010880538148,291384330143556117121472038,24339961177118137820708011818653225,10304702164988673919436088834692651,71783180135054858235495241966531974703,2416745504574418062178744145456,2416730997464582686614689027633,304682365432396758633715250,3842681951956134581177951196723,307092543226093552830649908,3763492480381300674281539540535,3109856503120181183861853427256,309520579431788082558932537,2387020430027524740010880669242,164843825948712902804893973393164375615,299849025048558531348534849,3921925832277013384419533461060,27451601799733551273541,3119755196439147967406891865671,2228553227175809090344280790601,3109858921414632362678089487946,309522645611320897482626637,766338393927853144510826285705965623842035135865001553,4107742508908418642,6277844121960668342219770283563240842657622411231507617364,295011108088942715088803413,51428099080031254673010021948138684137246857571218227369711191,51428099080029427305363297505429425463665368984498922741143128,2535609509748491449034037270105,309522645611320900167079514,766338394106231880187215553390330750226576934260545115,3451281306336637281524585884385072647107143762967234941795347961058910,295012731672674566862411359,2535592584787124932802786137696,220047522958479643224249953,2337507670653596706381431477859,75529227005228871135702049142757231277619619600500240580482661,421298987737151870596221931208873520040916344145854840806005642854,2297893588806168727225953850983,276876482852898336196400744,164844069486232948137899918192171685482,256315593253331624262571630,34831632655242214119025,2535592586705766480249178592885,170160494612241415298551199362852591224,276876482834883922386097787,34481294777909059709349235788093053,309522645683378491520423550,3109856503562993133419739551359,3783299521305176813237878625920,421300393906071205700895750904791760708249903858782116195327219332,2535592586705766480255890495109,3451292826878535317101737500909996605175703099722844519791942472406663,2535609509748473419229479868040,168822178809387606603971444087015478922,14929656121781454110424799922886285,4248723863004630468084084709006,309522645683378489909810832,421298987540998433888324149705853906679796620004320009209130096273,3763492480381156550297638573714,67797605706495997293460516603259197076,37192905966481298560662,93547434918127298873816042224257806922804153390743,22067737067318784428360186361943705,6277862087470080493788123478832221550832802844724982290076,766338394284708633801520385063638527634704416175232670,2416720116099134423836301366943,2268172147088005049414071228067,276876482852898333780481700,2535592586705766442870347634341,309518217906306064357267111,275668145689535280325760680,6277862087469545226900039694659031366942553287120671053483,2357324384901914691888170342060,3060338901991577922423774582446,3050424501049752422387882268335,696981373615817302942164531988236096935601,304684728399169200084915892,3109856503120091105275994412725,2387020432536444081214956377782,309518217960358043091506871,9367738265731277411833979673708073549715410738048250156729,2287990063768852693607158781627,35421784130496021436093,24339961175909212001093382643947198,62276107467147748232643990811998510291053158996045869745510085,2535573241236033231802486789830,220049884916230249637975752,10304702164990592849198520632841934,3892234614885201898028365321938,2080011867345974132072969990744461946951380,10142373488557809100456557798528726,85080734083981415483268999769270228697,304682366206947704148235995,304682365954746121257391837,3763488853161210035830299432671,10142363585037494817379169937856229,3070244848864273304883368335078,766338393794026897242001600472463467388810545363523310,73112570400034631188710815706995169008,51428099047101795282509917120728872379598116731344011298445041,25556767106472755577960190534162162,2386999880797222384549306308340,9817280530721006149050888811747062,23204334450932379557535878146889464,23203690676168342795868127764092665,23203690676168195185877944975693562,74445774203715787254945616538280204027,2535609513438380730910772795132,85080896432399606900892277393736374013,93547479535967863761162055861574980019031785805568,3070240004454149668973682398977,24339485792427016597706669793253126,309520579431796873013663496,30830500685095894941901854964881161,93547479203727314449488581177599095229110697793295,28484673341697928468241,9817280530721006149050889617053459,421298987737184803709589728109544340026015301720732730843146852116,658843159579349969531205120253056537892632,577178715886279451109385750502753301632794,83086161844304760256977487909752543007,454574557099165003281635108,24339485793635942417332290862618406,696981374102783336583550101968689448752935,309522645521213711166445352,3119763660248158914107237439273,309522350427382521722148650,766338392143575726644925278122795960564053870413485867,2535609513438380717724418381613,2535609512847994848568916416302,3050387024349290319090063152944,3070244839271966386558696986417,23041778062448813709110373809428274,494463352122790782643541811,23041728506159402168703226862933813,51428099059071858443151366901757393871108279418705587889608503,9087618902005669670419954672146233,302264220284781517201020730,6277859094314727261877017507030462290375367557738359297852,5040545601560716992998840440027482803316922173,30992779768966032055331598674663230,3783451845220452324605416937281,493671858133208324219337674613453370904007656660679965088390715206,231611567839674007296632110634559649394548737125987546876182104083251110713160,374785747035484401603123017,30830500685096632955841576960923466,74445774203715786664649797383481399116,10304702164990297935546492332054352,10304702090029222445108341492193109,3050435380791761079494198990678,680605944778108932347128211350956668229464,257528356446190115056555865,85080896432399606901774991719746803549,3723878398533872664338930374495,34805427028982903952681496392341344,67797524626382444011397843746247808866,3367337155682124784364033808228,3070196483124643542324197758822,10142403270453787094221273487939431,696981374021653723560518189300762537138025,34978125583382422361962,6277844125980422249403118003946597487190855586086028941163,3451281306940293512818377439320606927817150927244110152423544941549424,1911583752734730963988171495281,307088411101201899805120370,30507259758094297918360070739728243,34388009943404070901620,2416692306082340262380816701301,5709671412662073875523515135925491547366791031,3723878398533602450560311924600,33507511276721658901699567054591865,256315298033368850871621499,256319135028193776497268605,33059375901157869918079,33060384775652712028034,1260165177169609706096111527340017896493736958324053892,470294576908542163070752646,3644650234838800546445638768520,58491062406781639478676247560183125899,30505982130228099259251362005555084,10304058361208794047365393947498384,2525689059306924797475139557265,2297850062753611581562071127955,2268149173217337386396398688149,243021246520722781740603287,23041728536384761268359998252160920,30506011840789780536712614140745625,3109856503120181183866148919209,11240882405261345318022769672236922509011457977,2535573237251068084749592991713,11419288354222573499161209449714667284882528228,109625647023088057056655272312153294371911926683621,83086161844304760256959469112122808294,3208861485036234814373688154088,50624433811650559980874887421633608730663157749795479023425526,1306805258866423380568486305934425713317880,33132211076524967167902791307390753834597436611809483685238803758032754687]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 959620193702921561954077987614088923114451713422622876466256262990061660132980112381891037564620228752443759065384901586659442639042768705761854033884882725353638660690183359233909052979929482630883557906876594769218538128521984821185314905619618514347885291986335571364185327219774888676599994096580866724443128752743003369121504553155546513440841345978677041330877345663094748583015389415114120909942485781208339364227866400487847629080732587383036238397487553280520957536605030810122960096074878330243379675261095909617843553394551113966127542806416249351193702683972421097432780946668544350292266366214290180252297270068250608091948104583716846629320776337034563141491952339163288986218028123888793302315995890025536327362462229825737037928172365935416800407833362491924158596518961731642050599067701807448478671152420497284021180030570301624753672926407378514164972413631128747219852924225457495615177671190280256538079702940872175172964828239254002186755983124455194313918302975816107734298993103155081348122783252449937699530439295303221337299425110378432672932573887621073530337541498632641239267976946342524767821233821989710041505306845574943505129306001499023000297703821870578576720492961230376499382531104772134209398992328074803578204970762061730032384075748657851311643338696392520363367998593009404470506498642930400332396804037216925786720921996446304549767315685351932412426101367126494901025815018165475337728996075623650727017700914716632340736477395805012755487580648797255310592122262665679206871158888329783464840867132793287486267091173524983167070224834666878450389390488641844788133323870169413643117899395363867522604109006613372792016560446189333372336659141212705745135827910670888224675978128554844229419103421286831112312937579327947217769175750303657476826484657827198865062440148254777721604925990942886463294191407292846042335723291732059063595076838902612572987454967447607152565770478315728307188848675220606667366059149286662283629610235778862963057253103912685590537428924809945793778598002651141851864155432385077172874787636826284572806692237106406287989219154188443062718247712540677666532048525898644877337074528903260705255252328019507833084596682838488665226151018246207579672114628781965900543565761531163922943561907366206371714719122730005987790599025951932914242854455079001570214090019176130675262662316619487799943506066596425956988500684770170641814372321468053241006706327800303258300682412815805116754450433968747123598668661425357633510487975541808738395325161206067969872103396176884771934433303835041699276616639676753496990804662683582349860941110002531221103369936927969531449032726350797621390668575322682631716832343834478409134031897374410529900481255345979221071130684054845281080399150786653006418762074444119772926409400268371166317260353396793175867033773088405006325956021966500467893608424218396745336222577127218129843520791806268670127694372193236037608556468997301753064665759885671864271293518469995341540037931798234417664455471420183091260614008072775414138762370780634231762704356347827256931391436935304007841558190558752279700587873604816473547492525340867982097566308725616266632214264260700154588626883600936098974270796889472642963537134033104536766660709042243728860945366904855296596864963563155354068987229533638001836467388207668037745671292957436240006451013363045981889482416201669952781648170917119742684290881250476786217061486272074141251616009636172755437378147369486497824439278604135369717194839436156187311559518112071792544219666608766359417065667992483352597155421173931145952875956204717611918746896761872539580826390094650574414744623982632392617389505911403106531337914845423115836684170566311762)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [253908023169185270478725872963636598841,34156845574283226654767691946825818,3723878398533818590357076351082,766339856098572719737013203695671115166960460469475681,362693684952237913229597027,37191897052389272590693,9817557829289806056218067437394279,22717170333583424771511195684870505,10323243193606833109676427832760061685030465207014581934443,3882326258719940343936451811693,307104349556640688754137456,307104350637504599325022578,307104349412525500678019444,307104349916928658944432501,307104349628698282792196471,26861720371111921391992,29518339688731844581755,51652612997558112590204,35421856282648058960253,37783526058003408853374,766340221473965730209596863651179478805556047174310271,6277844127807388629736575626475411306651250793519848987008,442483380261466868974721409,459410703171512495842433410,454574999820961199659194755,379621155166037737070303620,291385954105702490733386119,309522645611327484350405000,309522645521233511772428681,233347625940143951204358538,291384329711228145885452685,372367600176287969400625550,308311652801468337530280336,454574999820965605759785361,411053227052551430178740628,2951402603913293970901254085013,1238086335987392001253194373526,3109852876490368361153159928215,4209142428500966916159241984408,766340586849375060275815737703166025206656008151996825,2971128636475674098945734384026,1109328479248702872074074790299,3783298311641415384663353432476,3723878398533908750318340184477,3763488853161210071018967538078,8600633083084024112648552952437151,206045999199247288744255341686135167392,20608176124192823071773857920719265,51428270740485015251680315370929037785310757798656117254756772,9087618921352024811390322480585125,10304702164991035931339861804751270,85080896363065285472934564519535352231,85080896432395979681468193672747456936,85080896432395979681468187071650699689,252582202588480234453816423091140696490,85080409565416877166995646704291879339,85080734083947566003203784101304637868,253907698650631607918955630976775788973,85080734083962073113039159651401111982,421300393906071205700895691015095101424116067834372738673775843759,80425190378337409663526048580602993072,57163132643667681455728475384666266033,70456386216586847059251190246918003122,83081780358507099588829801397086460339,2052663664323876836022251746954880496638388,15612209523925131172426983630989572082039036341,138859427645156520807110493202168964544589030627766,2476152119350389041610709866935,23041728506159402204740819974920632,299849172784620909687478714,51428099044109370278530811393257970766998367253686016299342269,2228535090779325331316591237567,2228535088418015971499210840513,281713808976379604833343939,2080014525801965732132583763304575209904580,24340129601038615233457584094714311,696982703574088819461061451322750323268041,2416730997464690779602815687114,2139382856949714265776266058188,3070244840157428127491186432461,3109858921414632362679431141838,220049293773888312896592335,3783299521305050677263940295120,212796772756690750714386897,430393531643407235837729235,19797890041790804217986280237177302,6277844124882244216721765203942947744896509627303586535895,374785747035486605189781977,10385851610443466391306522017339869,461828554846755158048348639,3451281307543017911988958785075345185548502393671076831979669955647970,421298987737151870961731221236040623620902582430473519818510014949,14929656121781454110374215408589287,51428099008179082205068117545357676658403197920866730287929834,3783299521305050719057461844460,36602663981590121454062,23041778062448813961316353404705263,3763488851832612035582506211825,309522645611292308568742386,1393966071599688448204292989714551957887478,742373053491605173658222463930682804516348333283482109,12757420219630548188219901722243156081182972415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1082884979509857995981200970683379892992305859722256766352825365909142980638580123080906253096119928640445773764915424501718551045280743173494357065522018155879294383269833715235403788842412655680774894133254140903723354430745113434483281025138302606655446932546248343453564440955607101651535546911003848903504040227056776745931689190202850728467542301095757475999617222533396596087799772233492970051204475558158334610948929460210948744216222509768312516839826027240068933892550708505776814151559155867681803034854027020800449398201757291484674586054304753737394006554232576561115915155206537204615812857880857208808756505164818591941742897984948315185876452351699118065245247085553026559763087948321193775902741822952555734874245594545334051284992503102736571663610759210390147002536762388320885922723733550898531991579263061445962126465430230707632329757560422465726906945222145908815543369037241109644863904153774145114884206407354264856869576256128486645920243212426182148391847068305219341819518598093138586334891712416549084167281797584840335292184242478083368494824812460316766478304509728016360640571875273432104760857209117752834286923901691406773632437559517224203954401812682528575312462584336046890983636635372058573001884181513498524388578283125647454376655926320319702024026098754323039248896212084795131653395907470166624969207663128198188461208624959279953835466728026709429666887599560175096062847490798236071319796425494573341672091800301814469549517256395557468503999426837944822870108360163337881861808603012917387735038334477097747355969337439195434591750787798382386130779723514680224349851416478184199170097591489964884334071640155511076400495395315831199024935646108804966392221094105349387046597333917816445386458891319566702525831202093743175270219496497102446329561833408202544003874502557423821494853209734990317310227473759366341160266155950507622503650416477223122819083588126732557072777000556840935736948297884581659366043697530162700529728373418302349079293458157990003477467429784373279902465936238020318573546241310624677236515453067730989178500523696443490071671092915336273072078031802980730337471951397508951614537228139379126227521818566443500776159312614152299848883213574454680550550855144327172115984912147228082772049580309174200165653401101037037766722281691024776625292782356533615869217168174113834348500484154323916520018028361248872137176191451606068009405812135532552405311595997108914543269944063440922028655275062705928120802499780365275247606450298991750909896769596418775192601943269049739341998324233117051292864812500138337769878393664133474583886884364944416491472577547538172507699820367961225228232008648521897215063539422558606516864673361552843874846535530050519801872540140127034436568801865808624439270439453665732031429635671429492446625546503887441465051951989425233836271430863055645178872892290816361373203111192503579897608947656171381712759883717478418234182955417087203866399230791143738766246146692436742875855400313389886454798076228610505113185983912363311678625349320999237205712639719485263173437733079306949389328927968848193389345013719966013644326108266928347149602477419340312406615942999698269399963630839614256108034169688178940968731934834)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [766340952224544810287262923274902342693816392239389297,1238011374025863440584814303861,3763492480381246611295070231158,379621450331966117467986551,3724005349912247896576760617592,2387025266911683102404143880825,276871169560024181851691642,3080120554292272171703679064699,2832519253416520878227651762819,2535609513438380717723344640644,2535592584787088904016773520005,84416120086088964778120943507185506951,494463942418609938515958408,2297839181240535336186712070793,19797771191084109182061381291383436,10385851605610567035968202602879630,696982703330798950301011905231397888137872,304684285785520993186749073,25151445730569651220407800007072402,83492838035,309520579323646692833008289,3723878398533368230394339826338,2812866950717532497529962633891,3763488853161210035821708483236,2971342618559463272348664601253,6277865081356675269661367102916742526254886827665181743785,2535573237251068067155528161963,2535534551181866324276317559500,459410260377623521054333646,139590177919436654624849254991234444822585609558752,10142403199118751949583155377511137,76740610311775209225770364081886170601430213737395414565133026,276871169560024183193869155,22067737067318341706502417332706276,1393961414839533475323924428064885955730418,1393961414839533475323924608426575158156278,82578261095714724078004129086027161465723936850074837133309155041698103724346462019047081724443204607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2733437945853118079906799917386041474160845039257509096851725655828039132711168703329548761361025647001271557037969837037677537541288401766038164316133489044237299538763831475985621050153123375155590067563748081891377194353420022419065813670876410802377502706006284150917323427807849097693231443442303376565896520013749563591553480414395254952606387159889824228162434010624919634243561807132172308476030734933924474993642073552912741741259067992826541326147459924590938816619714400779920248522471394082664530891069233347260892919433372258515582806483963944294266786011581699416221645685811758693809658979206122832143290485817465746461178427547195670462551053530639891483964894791401310816112732731610343931167366064081181244896593665864186202972322325953574776790823199326719385123755576807785907589459188314611264237481423201835359036255594030749927606884845727380804001255893237978521774980194098758758222187668653347601392613401935058403306708890288315876622942169262324512126864894267575855956405925127029946391195084132895453955698631391789865977938081833126670987450626677900720804512182985331174260518265830984908826753769885193502909646045224857387069825005021117206137280258137249870761774165063026612962497789357837682460463534047795338429637226461555985478501594378292856027499338895545027705776594957916221113564967165236344039812093326150074009665197510740247534825863787855202884393117072973831805633864792367990105106503352683216029518695875415031151220802786981142729600316783869120359735142393057902850374098610035373806446696489784739136616835254790144523063111322297952684693785545666684524007642981662300039491101108162776385328219351309489829244503823578373859276172759352469252960739047993084516170770210072698746279413510967520142326756296680155655746397160141519977346067635130236980499355906166645529829124252902288567498946719035515357219872007385614182079686361441655415451070620306326829357401530487720059625059575505115278649949534675939795881006139604041591178865615658823454991968399380394914738120184683081862707466889033107679993993436857212696084540389055599409137895122887189694961500401067342617479287392501188032608635249412055757609946117080759066252310009766577475950703055503368158248913845457918790847142008374174563789486423551489749089526000497985052051083443250002885823120585813277403677401740010080199633490399908152982283349971563787551430134709101467493741775969436376426364642718205510191093984846286462314614221563849001552532504869205530823788773379961025953921033385863637184557146536869953461843691725208821552772874675532783855917889518033324779080937583725022142497171537278067550703477089008893467972734842516472134402956684688906782979927868901034108217369787046058298179240241589804074290583017640830067103041979876157133726042277289028140276045154861973421994086850738937487686736835261014991031233534217820542403797851645)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [212796772756637965832395859,6277859094314905711394748717895717899433498495896738208853,2387020430027470696815352224854,23285474029140240649479316111662170,4090275999424091667344141687900,3070244840157428127488770415709,3723878398533872686337485446241,3109815400085126236027799542891,3109815400085126236027799641196,10304058361208794047365393947597933,45749042318667342388335,3451281297297512681899965497726612997040253583664450068921600920722546,3783299521305122741461758975092,3486301506421700763510507576437,295010370147117773816503418,3723878398533530359980925164671,23204007592449162097017086804532352,421298986486512778552241882044046907535809941600523345430143179914,421298986486512778552241882044046258439265786235420753976832957579,1176403600995709560190909549799747700150829260380183692,1164430979582694803484984963650135909653807860988124301,1200348843821739073602758722098971281144872059164302478,1212321465234753830308683308248583071641893458556361871,1185383067055470627720352989411963480008305301434244241,1200348843821739073602758722098978218129582050674318482,1164430979582694803484984963650142846638517852498140307,1176403600995709560190909549799754637135539251890199700,1224294086647768587014607894398194862138914857948421269,1188376222408724316896834135949359490647850659772243094,9710658085318415382285131689262808456629025528903395351703,380875691403497760234229067397495929738901640268464247044165165755767915224217,9637098299356852717083931031959612959366363691249287732378,421298986486512778552241882046705688045938267476336201223423270043,421298986486512778552241882033412434472986459252316415875000442012,51428098936341891913115464117516488773563199131121535778495645,6277844108440172352675227553407774506129949772461085269150,421298986486512778552241882046706661720453578590771026076281019551,421298986486512778552241882044046826455696384039086327225053748384,1222348915606326906771475910144586724447086637050509528580405236022820060454932867019956165793,3451281297297512681899965497830071465629501540642256306941350622993570,25560134975303300315863486628825358351635252917195609880760318840522411954809220930723,295009779797226828402891941,3451281297297512681899965497840961829625372071660718180845750438796455,430406665797251917004545192,51428099059062723210369943843640058449913113284311123522755753,3367337155829698736953710189740,3109849250008075445639590812845,30505942512520507732433790361705646,30506011840789780536712618436205744,85080896402660023916952910240332815537,664292329748109851069134687919590429301938,3080108465919231488580385447091,2386991416988733892787251748021,411052931922660649335397558,664292329748109851069134687923989281119415,4040782583748739252703300099257,162184315222353895374032518914072779964,18255842529252478087832706872777918,3549170796561996991,212796772684580371794599104,494464680288364089731259585,3070215825937757376390993779907,309522350427382523064327365,37193104151254522698958,10385831803401509659648809564413142,3763492480381300654490329717975,28558900518838481963915570269691097,766338393794026897243624232863299486880492276972100826,31436566948994058132710,1499385808387817014503984523768267377511797246535531485009002831029367046074085917403394546922,51428099065062188546819348280948839916370456715160317444594927,304682955638128525574446320,12332715314162286802272137536871665,3763492480381408787072150281458,3773381491076774974134491946229,2248670961509874850176664857702510758206723,2456277370315320078335502720264,478748793378398744574008585,5122811165745868203528733674896359591825634116658054045657866564377869,257528356446190115055901967,421298987663610049413231461273965027735816465370255190812096568592,473914123135642561435082001,43844125927739390314746110510794209815318802459235178515506776950243007764,421298987663610049413454457823621014356188803539826850230051904792,2535592584787088897419703754010,459410260377588336681721137,2387020434898185766802401926450,93546140995724400983187529319353700881857415814460,1260185640645902907242815131148271986925610843676155198,256315297474860923352915266,299842088370339622551297347,85080896432356078045114555475004661063,20122259999118463997752442510646601,34831578539479455079757,272037974948632716422618446,272037974534283957713116495,461828407164722774384024912,309513495017302269079625041,374784861591768865961188690,295004613916182279050861907,285340291827831633759870292,6277844121960177704034037954421245280490305966208697867605,1822467788303400159957789875542,10385831759876785952599403114962263,10304702164991035048625535794322776,9817528122355640828064945041874265,10142403264405468647333385704086875,3783299521305104720459468741980,34724099332255402363421858569461085,33507134947786305012361049418702174,10142413177600879592720896649567583,10142413177598518121249085675248992,421298986486512778552241882059334652228673289826807151131141676385,85080896432375420562882314983457561954,253908023169185266345754480522927447395,84416120135587216452782504348130516324,17039816640556232254009918674562183241630752101,927922373769325798920854030200395931908882486769425767,26861305925578472136040,766340952314047274128584851430266421661971286115327337,766338392143575726644925416785379135054434920210210155,871576285513700948363704835437,1257898212762012445133373873519,1693415217237803623514300417198781477166449,309519988901836724865342835,25151990559603158686867651887504758,16993864823983908972181235327724694644591041927,25232347580762146056643951582256520,203122561411729269608816009,2831165459912924358337478792596237245581424655593572236528153028826810032895860109,4468072241212071311,286550102550648480237821328,2476177510334555939558418128273,29856974723800044444341829394275730,37488252056408374025620,26861486124554717535640,36601619232245187124635,5665069922265012629195708573537546341639789983,19797979183146072394007623774641568,29856974740725743986942751649832353,3109852884902137712962876284322,696978713942792017952130642326770531474851,2248670961509864946656350574660313175956907,2535609513438380752912012746156,3723878398533872721526152502702,3451281297297512687886642605858771970008100296143014522031332734639535,180784176036588914836150370941794524593,10385851615281973592885236000529842,154206675261193696308501428277889605043,2535573241235889101223127457206,299840464822645351274388921,25385530366486105660861,299840464822610166902300094,2074519502297913808192951903103863506017734,3525793483662492838916586085832,336095397918854265183116746,295005056854223827994549708,14006555924800541286615913409864192894291877326,157530394208530304626563638535693737425,252573441568038000027763231499122253269,1222348915606326906771475910144590541023054392938575078402024627834663759529053228980978720217,36602375751213969743322,2971186666981141018193452113371,2426577691623741265414324329948,2367221859996695764190116355550,207957674394377424649625055,24339961226686310358480019850042850,2297839181240535336194228264419,2069085621009077348776968584234575009324517,2297893584083135722607916260840,379621155166037741365796329,299840464858674148293418476,299849024292039552365534701,229721881895267356502236654,1633476334599445428892840872563091457875441,307098446670588099741785587,307090182313070274271419892,307103759801262286407671286,1267801730861713412171815624185,1822459324789465032247671528955,85080734054267234994841383487504129532,24340010752750362258767647353642494,1633476332651908212040352438488915151592959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1492950741362076965855210715511907425140018414899980556539229737938537013528332067844655068722967882127293898181937443379680078477467508387115064979896168488929574555704668172478706713605324656842609014451236725990685223088036151472441662099415363996266848221225746491409380907426610722824718003784262292036035896411884485257515364545355338179434636181902876477377865969491823174087039049716770373573576678957212691179170755987422439592607005173174697991670373409200905585779673067136896285474234863430443762635511920488664955702065993948246098603496578580959294965900962869353694264802482846831783480991773350035642814426947982928401611074748377744387716587256252477213229440616232236729143131638060378657030232331902061950132086981059897395638917499878384322351193948084634588522886438075004331149383472543872749513171671465489520256070138578593591251451344824635089382542479601620758747660347611742454474697421899970066087621234428791160730462377314739086492542708159473458189670611898377987370643747920699927897916625723314111967138023169754838026052118279361713329278718378858453749769549711132148019969825172893983931460824882784391218833064731397469670063019111371021282457278020556131626208859335073784632123074664203102159806081399925521265320942232633770370518780896438500436549352810083659082589573608819880819770992311977656696159335590597315480489970090166208485361285726851492005955259946956262965040377767024384628691056273667069974841391826875927231756641205355491392812610694222168776803152870789180866308490703644606331574375072259836626389880969532081462842979543503948413333332384653791607178410907232339361089445818695300560002691993191704688169906213027656143485784031018222689140765556302808046221743062589657418410312264057717401014525016748688089729982353951452810819501539179035323624472964641118604969264262945125658400110036044701190878172759107021975912764484446299391916491522538541785239367163265993741001205511719109583990407188990636758416835171746524511688400705904424443453936541546674209931472645677327562780817572974640030737740999929596885483364330447507946424536607723049355557875069711436155474354445442018072934836856080063907283371522813885845741623501220140870122448134347695337739692646151706095327625522242524310502937123850074490990747785806308450805968304441115839052743558659352323875303524619807862432425210769371772414328745820129992526117632947159177336026143536223160617640583151651404896709562505689325772438535280952881167570716353844131643096517734929823078262829659353916922366740972974466808565903104444387071453444505886207069616454527894660644123079092847676560879390376812988780219182761726956824977219150094351552281990939425177207258682593176752436853545532151383084848265499110064660699259377111109885156366011867145823154301175102231117422632115462268246370510897407920462976503564177540131613662635546298337596137722004948890968533354395928754874150500976041216279996018007282637316859342829437782224631709182154187769352362287583870519023026883258119824949111129383710104138194337283851921279431639552176572418518056953062330354342412858492238049511904895487376712786735961633671438622733333247217212041070575183641513120831415165392346606304277466396435177278921466410947968773371468690825300359648731438069082689906721963328902802234985565650980925473864614549365397338264125949167944453866587799696142929636594033502693072935537589221641793606378253676684178904430484478849019656813543339224247488882012620820680124310549202993880118757313505270403828951155704616960770306606839668387052091605691279793637121859178680439867396414458135365212595082324167528449475511525667842646883658637085)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1633476333625770888197088149050193219821056,2525695111463303382172450364931,83085918475215905487503445102160289284,159521477319075778796855418714431331845,421298986486512778552241882036070890504170370779552655509878349319,24340010752750362510993420037791241,1938410545323262848902126572510722506497546,257528356446190116398079499,220047523444921169873870349,1257898212318335824243342089742,229721881895328937477119503,307103759801312864211082770,3119739471695386651181347020308,766338393749251163662992387444461755248815500636331542,3783299521305122776650426031641,24339961177118580614634365438303770,309522645683363088960822812,290170681885480184268201501,299849024292004367993445920,23041778061239888141703923252993570,299840464534379790750064163,304685907909820435555655205,3109852876342722333381017640487,664272391165903886100738620193052010520106,766338392143575726644925278122794484788499176630001195,304685908162118789696888364,307103759801348048583171631,252572792570564106801779753887656189488,252573441607618231214372233678394138162,10385831803403281015463050269531701,6277865080625835248011801372039477147067469731136685317686,51428099053089567089094208161524398218615909588871989455330875,27451890065298370502204,3724005336778148101696511548990,25475964284228668315058909844971071,76738991254134389039796247067680256345210323833075318873890377,2387025266911773189790659452490,187009080079244237290561481296730643074233979623684644016862587739003095035240184568553041,252573928345834637301749856926650244690,3723878398533872699523302989395,3486185447329408450459689590356,10385851610442729025953329240055382,270830672082138219718516311,304682957223472556732751449,588075060921531483399199931770689956388444,37191446432922193010270,295006385019786137281601120,10304702164991035066639934303805025,167502525319324692124102191981284433508,280497946928776286155480678,6277844123422170001328744116759895890897502882600179867239,170160981320802880477821166983538056811,276877220794718876200476273,309522645467177119419145843,379619974628471217819819636,22828256845610868809882993322354814828397702536326002417953900889850251652036999454332,10385831803403870842890248682512000,19797969280834093634738913020616321,29856974723799454148540266781777539,299844891680778949317238404,252571494337873805696006026174830354053,19797890041791246993900453969010310,421298986486512778552241882059335058035347079316011442527756787337,28558900509164714061609924083752587,2971186667128732985183248457357,598938176717083698697919056325898242924175,2258274672583627942038856703632,18499786108131754740537671220305558,1792736672964331551774093549210,4995971333752116876911113419877538653989445275,253228318989209752806616308317693288095,2535592584787088871020418604704,3109856503562993133414639050402,766340952358648739931439561618022236568327679492103844,274495966981184685871136544758338821797,85080896402675740247755807804422823591,322075021087673129745696926572771467727695108391212814851677461787387214634677,2535609512110034963041860689590,6277859094314593435629748682345228788219112502526578400954,8609116780819478565285792114066819240422055722,4103816290599479792122311665905450514641461039,256317658658084753909784372,421298987491937619376950454106826020010377960811708829142099566396,3451292826878388149633481289587430804358567901226327834776987676057518,2535534551181956411663907069871,28272990837787755721782512947533964703422982514159062884371808496007913423,231612340970128763286236201465564120018603727873058123095372362783457494867927,3451269787604653496085323043730667970321949682620831947319947861860325,233350577923647275063975910,1897368297006344559599529702507490946164938908060041546526046948776372208464207864,531989766767176835422675646236187306030717574428702114859223321179025042605476993467650776346087186783252896328916991]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 140178783307585400796832188723309102323689249060800197649371326070234847832098555944744365883228839540243510303826724944708911914103646207238976603986974751225323597896900915119124297168539702129137263138618954413437129503572260885784855980073215087720889764869630815112185852192747298426570718280864786843111937250178979420183292658730560141830860606039633796459654208983347077676338800039706571152699869822481279830075869713634896665645565076632803221671660285005476078723947561438698218245747665534298858918863661384400760403506726054431068583453129682652685080354689181560925227860340943584163946483874008934198278261932063953468698243531966049074275467670698764510704380902844916139675354951963879018263170452036087691993353813506763137834354829046264370617578865959352732000532749700171761406727528969331175859194681191845386401920838499168726878370980348509649108298195800385800391110311514537436298640630234129353151908644235895653276381417580705222239507211137767201405924974150143716609979240638662807914631728117644315121032080294515307832350456902248867786404673438107242027352718968962256454594871331552187051998143703093810337930971139317251236161624342795419851020176687258489738458763567861606418242856659142606584932200228887021326240775292936986435456144497618556537582489262895299560387927675731479315349634801306327789115425867865248832568404663668275141911966798516016974290363533173560664782672801828169530622743604376401004572811032104575096113674979476438122346849611352891034291762473172119280993249438864546674571765083108795882527990858916381252467730941490810057986514923823320538522329175263669670909339665775933084444366686727860814757983063771121747458027632107035532161744058252567507609189654839972150999139957978431756177634083328863925726033942494231850672339003669000621005446694509231516797745832670517942845120631109135877363026638830870460812990364969337262123687861502162356776908744274817830090673993132750124460672209615983835415063041133539832552061032687885467903841668646930032207215101623136108364781211319411644412558851497798888876616244717847467290272399317710331771689961940995904140485532894420323699396904420037751298891137862742672992285418229829044306621399307764505860190085348608459394624759462590423392179952913839627700255405100017768571444503359777978510238310923078749617985112378877938121832118741108838501430146708979397785472954892611524166159741618706524068225072039578923760426345868558357313116165427373030455025063293860469909358332041176593704924676769538023650614011374670376978764969656139036309413952652709944595152351165529601901700476969393781300697666933711425704158419164451516361405260090084221781242234673044628626027841296796200789601394918847146341330011991604039330947575403829346857902783098400452556918558104049052696058489690211063094888778136226267685607697837662509421606251997993314641119704871628345838955229540908806385337001667214990502106960126696312849336343004917973746721287406177422430763845639467359431781107173679739608873047971543985358748383355082942368129299846683278128216348918066570565180929010550460627565948855191235209980883523643161258819066777233816559453)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3080108465919231488579311444009,1238086328017407707915699920939,9817617254039059761327089031880751,1709706897247682490312966097021094203465786,680604615468953804501072456292040583094332,92085665628277929849211610157303017606621405618302,1897361962528117806765847633170819688592151914293915942748303832221687019216019615,2535609509748077029896919752872,309518217960358054099689678,51428099044106812784562510308137348429819527539044236089762008,31584104822205691109593,93547479519619023134539837978235500874057374900543,231611567206082346107900046198570694950693379934536687817344162722365725122883,421298987663598077522792147394832401796795979043983251749024965114,1257218795221561062729066940023003626266279893160403454,25151990557178369324300691019964927]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12176060310433845440987262665810192624480215268580329670413413320067083402673417336426341431499598958434695859075196505838752522585817786951115957596281901975572293784829875099341717800367151929346043934446325509619677002234445378684029675733122334586328334611807672456786770466334853581663190272164973112486626451656431052979385428900886832975213742527508340892259253470158202584620005792453158214557030952473055114998265042196986331690003019785857294823715521114196461790253371531358969242382155473162992557448098139247958577957837078071052882212850781477661222063262780031024698499045458506234535387875700326460670286153645626826519629774482499205048950712741175976198180746977274740965938675962433648229564293494391305826316222136663542957822821998874246948244632623098034043451569386889370434406878455037841827554862234219483867362615956089344532406901353551923711760009300577491449001792095768586457337988400787491267590331749213800829443626287566065939657248020505861641906100106926763937224190398623209592852927448301747833467378027540559539873216050134260789786052040450748965086434157490459945729511719427082541770517264361365798700658565241637080333384295541750436778280488125074563822875982279227916159149767734890765764338020294865466505856900726867861867029116447571113299823485247435431129075954102024919691259715856375710095890899204960097046550999579648882002470005770026220868151198588181506481578894303997975249940088844529490041218799941097236447467836512808863612618086718882399724689400087223495369644778895396913845372993479630042673288171620611277855311882600712135860246064954433839659231310595679304717674740582792285503426886506902699392598083729863316102033018258179120918720929128205050485191470241775851902688124516419499429738477504080557483884112718671064056053926298675727492028393881457614824888459909387009948693144651216789450747364174142741194143120764032471039103325636960315834919326078859058209067736291985249327034251885751669039038191065822471488973949091341416936698280042462451411943502547307504644781405213423477912005105841555725784236017260019917138670482372290971378102078682281879265181850025503619962052467736031894698192459164785501967048010175324549982384171655241891377576602366369020508829377122897452653476108609765584269272053060651198632730481459391858869865549681491038010644157065777884297426893667211159230673844094429375981559573666811198547529233057614567147094803896067218238990148768411423237872186272190742176814629609876417014310119853168203699162510509251302191513017459744201294248913687646494875796129408502944479960371014909688022390000619178012329846300234530047685946279712887186137890975351525280554684850028482603929580633288150824569523023809720264594847169893800786549711600954356978344998235219732508567540342332364889437738956206245673320323941550212)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451281306940342552678608151038734871449252157407263376567829429854921,4169663750920885000660196270794,93547167183941064706390063758810620039458941444811,2535573241531253205581731504946,6277844120132363895396330719741337402915454296225461183317,618761141651805604945379819032781191634914609382604498514302346089,6277844125980199301836176653227224983125897011742043939723,46493614673288177941153407405161563270802712261880472119584919872687449018,2015940301011053510245842932599223472750572959248765975380866276654056185015346136,11419206664517138791893008950116418564679082969,3451281306940268992892281212964200945062388121464733836135933895123954,1393956766192570116400116813386045592445947,93547167183941064706390063758810421663371497972732,11419206701742094808454694642363963204500923391]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 41784065956280939235478536703094125041139759811588613669782070336567158375538241926063506360173931238054994901561277186663089502488036221148968303770600713284384836101552087414190156897515325387563909718697240916909971271741367974199888257452461012325334390260238801242636252059717902510043022445289242540862771545122824369557228014339782153817872565642871745327692971177321664283902379154706902704090260368945778727321292893764870453509770288263953889751917750535295705327507382226027418638309529584390873446723673952924293889989662255910320807089395648045181521759052556649179125257991788299086506259788760966772484649312674383140919722498937141223313204733316152750160318461411816342967771580883654674017818296331959544550582175237455849316282921977925438395735365609621772491008394718415756993363650705236016269475224436044164405521164575334007551412594282806497145569643850484372536937051281161388057618547889271369623934526169415120233168860565310137311398937207723123374944850487961851211894008174555390020908446224966192651729270376380358381814064280304024688280202398264911063942703379320347054775421983657761533045692122233951107263824840959634908484449136174656626151905347294766677773640840668563021251255146097423108158247750606798604253437496215420662359723384236344700394566133895210191397905701452922493805600378827525591149686838171669586291146494042237763815006494449039334956816923021695730302368287717115143127196931959265726241611811058840146676992003300384242085817925934735349987427982216132630843700414989209179782708106981664763505856762219322182562100501915096474680833461191742728881192837180052759859720495272987220456093690188820792008787912385825624715986686698412522947397639139005744789455670696746086107874951321009305753475066651945015874862822565355816143218881617594683108542087479685498997412910827612442171174733901301976846964827778238427892263753581569267842353872839243359860209238754045120547045872608315383436155981304249490883589281106247801664271537002103094323201843783220891242394914437025504103071422235716566975590247009292516732454016448677791030852946672453899105004497892069036805214219464467084717123776574480180795207836643230116020863551660588254373118763448323925947519199160110883226666464804183288659186118165020728208766445492284022371194394977375548830200103182127526474152862630657243797172520238572861118604206304955734947328142634751786613960123139750487626406056801600025954181858222316876868134545962196872946936558063223941225067807357362045351116205671784428619745459832014614069914281301308090117289578764550680839271197299089994918258392568117035165230520611058957884169709645630665373244344587224170022262222916408439948617877037926434968776696874243874750799489025367096429061773440950361037810829001215751342893754615293354134760961697007024)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15543189164459840137755993526007202450239221267692634366512720056489874372317583451350,257527913670269359289574634,500954137036049502311660617508715479311597,7672305778163103107055169209068881611227538677,1393961414839533475323924680484169197167877,10385792145795528748373012304930054,1267801728500530170732697527560,3070159005391055660314035692809,421299791304142959188447455217754048649557793207294235834365125899,379621450331966111025308943,23204007592448571530990749651608848,190089907822038057467945038040731002131,1238086333625290016693999674645,85080734083981415483359071761817642262,307104351286267039396439321,3109858921119466405711731139866,83086567542028948170751430060726691120,2535609505025548417440689431864,459410260233473144847771099,30830500685095894815816458561824220,170161305522403988687002493660262802909,1383035824354316620283941052948542828291571,2816295222592473003661617841850093540860069886292469319843249820505427096842774015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 78488267301012068191613620656889895273209373872931870134685169059767019051168719326451641079824771625763257409144968396191350069631845646000808924395204559655284356244510168844292768711561175324725504556473153928274509840783198605674899944351163788853964421642914531890031067723387811507119280678264882167203014216714289423481926656418886201074586840159587172267922986670330858555955414827118490915396730544892171180366237885899702956892825869736166817075661166518429798643717125872518209975193101630140391095096297998360274395578890464681386076144017974056348488274827501633275959077928357706293963000249418643336156398285100936587218953225072686985639790621189730032913236615897286859151255350081865659456670607392257790850214610508623686524469621884171977881778406338749474592605856577918124745238912879209129868194469558164001872467235907771331341914847071979052979015681764712518267604698664249702088897971489664374625966851616094382507412084709254917969514893679632970020434862308627750053125244678647924349357764810390530686626592949900454932690231680963647206031233742744239512034453361035769091874828935287054717215271775819631141357658484431668819011504145898899374002984232802021496027992651274635989297988372756060216279000257731989696819269032230712497979001262185884251721228109125185970286195436153632899250865500414374302652039610913826401792764813103653022659574572640027543207969556532647958032401788857523913775099759373323131798096256659634284953016107618877156195630359242561570531793756720732172903440093046643192902044684601947310135750910186114060784977080787025322433189877510187861865614445247401257896016498502556088100578314309783153180604834841359677113626999801854506093693001646728885491688039462214276571378852393572567989088623460500325635444454044998079693048194808782046958446765877257930888228650699016885674767363980834248415072425039126615799906282679390778806804390136067976689180207734807532559828431617785302794994323872366694198751084874883838917317046626717202917565159871158786533054278479550196809294938398227295649597163229963935845798088617120673498264476081586294109629528709791033994926928878431363623173666136588150439295243034871120798501226898758196304582661412184212892068057110306484069014137430852196102623028109744426154284079325079729583244858758877487479673292629751266000242994188197153798630418216372047973053275497214987318847885134284588754213674254485014223613933832637644856633248486592318964261173716452505665474116492637498671090029650946430621907732313592047060094860306949445654339901842712891976377645009570326964643206895658779094064304928537321034375358236661261175521858418238290481138098055658771802204287704029435634822339641155308789860677946867785228456203724335029372280942664703384660524756888217687845301207794421526959012702788980592487343679886809113651585015213861521869362146021740112)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2337511298758338391659726022224,309522645521213711971755603,304684285785520988619187796,170161305522403988687002493660264015445,11419331910365458229853590539930774790989030998,30107896884559181424215,34535655960183509001816,93547167271082594952240741584684936509845251958361,93547167271082597386129894022885387383515406280282,11419331910365458229853591720594453102438262363,143603955199671577171741888403289514178568024893025,142142453562340674253538203570573231158912092350050,146526958474333383008149258068722080217879889978979,147988460111664285926352942901438363237535822521956,149449961748995188844556627734154646257191755064933,145065456837002480089945573236005797198223957436006,35421856179289668888167,37192905966481294403177,170161305522403988687002493660264015467,766339856098572719737013203695669049095586586922755693,170161305522403988687002493660264015474,34977837320018503050869,252572792570507286845427869371210311287,304684285785520993182590587,6277844125979797714195372214581227283466367159669127292540,36602159508052907959935,15659694097567212688447393966237317,24339485793635942417332294083847817,3109777922941762106782305298058,272039746142370141999670924,149556000155937425658845304659569682100,11419364614026777111910780852036794887413016273,2228553227175538874366638565074,6277844108440172352675227553308709077184991538368657630931,51428098936341891913115464116704806095298424768953308955158228,51428098936341891913115464117029502932874838035956479911077589,149084586339662463115005706525976350235777386260182,143238579790338851442190967195111218157153656088279,145065456837002480089945573236006571931723571767000,144700081427669754360394652027827573243200793323226,142142453562340674253538203570574077958802911373020,143603955199671577171741888403290360978458843915997,5675490072421696189555958917699693586511934403605226383229506705499871,1176403600995709560190909549799757441328901812678207200,6277844108440172352675227553348327994735697976040834082529,51428098936341891913115464115406731880664717987939065283094242,51428098936341891913115464117029502912321032850965754297100003,6277844108440172352675227553348342503912055168979630401252,6277844108440172352675227553308707869882719644386423088870,18214418226574762266449271293648879594312409118569199797713222821759941856458551994087,51428098936341891913115464118571154261074983189126411512620776,3120133663977453651838804520120283001908513095338587569023670366506775690034587369,51428098936341891913115464117029502943757679403847353614640874,280462239018012622015351103835274072246379241024994623352352673978713218033388,22342589622554436542153127845648935102102119423978499844804448351406148852158142129901,51428098936341891913115464118571124539632969607224075655653102,51428098936341891913115464118733433330437124807272494012016368,1221300931294514897838126747860801065378924902618081009,51428098936341891913115464117516488773563199059055145647548146,18214418226574762266449271293648936465726113214173541478966615450493718272666861971188,6277844108440172352675227553189854742236685320232877827831,344690663516836449164363134582280913955051085112768789914358717001130348160781,340167535031003785280629892980379087156023122911542687647435971890431526741775,4799291805739300396229280927371553595776783054936123115552561615677200,231611567206082346107900046199667490277278740222642316016097290063903816558354,35421009621313155245844,252573928623278292400632431446867748630,11419364614026777111910780852036735495798794007,4090275999424091673941211457305,51428098936341891913115464116705043816058317843745339888903962,10142403264401188930626498035754783,51428098936341891913115464116704944760299450898537213252937507,1185383067055470627720352989411964513368273384564500261,3109834742898240070094595467047,696962762638974773157689732799422651574057,170161873994436414613859260551993435952,256320758936270567375513395,2786652446973983009018920083295265481982141429538796007884481366217600450323326772,170160738040838450701179124436231825206,37783526058001260554041,421298987663613042568495468412910842368652213947401499094378456893,10142294260395147136065585011697471,23042055367062242984571076682065728,2971342634054944467046801745730,2931723699828039097774736942915,1393966066892852104447464275923517426935622,81087938364829725631864089626882385735,51428098936341891913115464117273000803767076651076451041421128,51428098936341891913115464118489994904846321534558005790353226,2535592586705766480248910161739,4576211408288327501,23193426196166459520056123866961214437630213444489394583757323805059492275608964507475,134104194557020708203417936990634521350695282386772,30992789678531565426005931521189717,270826244899602522196092758,309522645521207120807569239,1372122193513587295840689635721307403003736,10616428886552806591494512167110823611964237658,3070215825937757376390993586012,24339961177118580614623372737947485,85080896155029703065822422508480440158,93547167211177611846555853409559203341739419871071,93547167211177611846555853409559203341735661774688,93547167211177611846555853409559203352737488938849,766340952224806175062659327362734039324419866404693858,31879811257309774587747,302267762221753456221333348,379611415068972046080714597,461828406966557793710745446,1238086333625758402057611093863,3070233959382329738054484141928,1198439605763145944131210880873,2337507670063300966395765466986,30831778362528642248748757804820331,30507259758094297359845538634442605,653328387852600072544010140162620094646793640542536454832501991279,3451281297297512681899965497830073460201820430955100078193964944893809,696981373615817339209791294231160549943154,680641837260637130753822843051913214601075,153552027870888401300793204,51428098936341891913115464118814701645943048309869872834717585,73112570400034631041100810131044083602,76335834946421805076729262991195315000795350440277407598225300,93547167009713833818960605239598936105000715986883,10142076414380894640993520912738247,10141789177232341332106342524823497,421298986486512778552241882036070728076528860520099116620754069450,2080014540567569833150925644613477519566795,83083646369913287367029703097401124814,1802636566501606151818667993040,51428098936341891913115470767713415141153676570445872759678971,3451190792336658079823586738356539957493586901336858032316006699706367]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1326752377322613009199897141804785996591560237662993037059013012717502671569827934812504004822367721976072338350646509321483099122919164251799276987431860410720849704630047409469470735580926318201309573667903632619105298863120984319439349271891962539964981371151097137917908562534718440366665113989298353332388924939134356124754149508905312759786851711114859879612243106389671909765360774710475804248918175021648529337992489658234869819189245803273730670094083959491354698393922734222711726003934857383469744613970043283440942380605622208981461223296200044133296668068201013066648308510813667616030920836026910746744096123830697118277571325644765519664382590745529837010345240151261029753884370657647958585184476089301354652136838446876538492390783060547904202478763644924509326050614215019827969762935857707888232631585067533499386840999383704829872805515636800208108079920946969004992395207211784300079026513796866472786751605999084146481349823639723347476837365834886367454409996140831010076487181046509683039838770680366511913508168002322572552206549332692272841987729733306537296186355943693066754074986007151889534287107018577430289262541697458275881040557890863275242172967642400348537312059611987722287302050159549150011554366945479037944057487249189562855112366865519027330661760186046771524690487333120222206519710801121067230605338597015769787609410320031602124898950044145530058894136863526524018404579516082162401575376834407117279546239094642438685987042606077316200289481050495725306597896648301709080881400298676227903278160595254104546636562229213338145005965162603836939356139575037268441686425307993615228158941946165239999091899026895202669896759916965242660498208929407957714545954215834266836442391512127748395318916538160653856684671637663963914622559185726903147596642861214955460183080794114070029867178571533182260007435619326399876562612798190531569285361992958627310018036498400856850107874414236076696484341843797583450599131835757785083279251608155542509633519343927835148328717594776932266140427818821996627599629988365707971984933768142950500734896905356338432508849821984011909615065022537819732666836937233824469216056098166180639681105491376694184748124507075438024026231492784792098209763822648389702553916320306706275281611705475539909673778032112856219547230737960620431146766307679314392941044449695528266632209818954228712243893296318806728182390877749101435284502205692182751966695241295396766967788121465015384414241609544926357374836331829216012377149421228065487256674817230975240474507491521837228400460945850858643884750804503667027660464352704097164889300837332554667931045106304817038796900819494311683613354878697399302798960428126922795442878028716541186499568656757555215354527591071542502291251659579183369506358555671571368125137041124806899771626739020404686098483946601813712551471529045657672089289321033027388991995394913594321524326108162963478878197284384692399020626434969844423964155262431382601427930517785794424951513139610922465329404787321233204681687622693253037065374430209552583923275880739357439679498190774890008416025757070488982415130841444752072854023495472616606087702052813955313360332626077785027219820912791340814621226936386409130180983350826825499381920791093158895954230653738330880663618631598637755186353853991763301557588192301583006206734431159788111500934164784278145470740534281901553948872880998656480096246939059428370371579517)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10214966463680302749065745340443648791373031434,41524357303589329257889391232956431537600478900753324893097178052257163276,3451281297297512681899965497830073460201820439417581121769735426320397,6277844125980110120654723852216464746595472394234619602976,188760517448131648692174417535225604165,14929656102436279525083733486217322,11419331910365458229853589506786979505004980362,3783299521305122719464814520460,379971065706331227457482419077114172643785029807820537520447797088429289908368,16771870052986848982499217930693102550410668177,23204007592448571512971953095616658,70525661666468363728276729050879262823523074615445,8609089558895063931674404811368788865408477334,51428098936341891913115464115731290048402926143371929977530520,86131542246940617284266097609015087034634343326898205649753038602605047103665864206024145914231826599,30505942512520507678364206554196136,104510035373382395821664052612957919237990045493426,766340586849353282204008279087845942504997218965891251,188757596781148724917920911364494764214,85080896402656397139494066352808700088,421298987442909734690878032848050145959136664309923025633937303746,6277850114849068914217744702824258060969535006006985992387,36602375933722696132805,252573928385564775880719306025218255047,19311171596153290128352622249683146,6277844124153099198733194710600331303637507625546900416718,11419331934958204571112775074409082439174301905,270826244863569326593747154,37192960009647294949588,309520579377813059704203478,11419331934291886741861587575614426155052804312,2535599838342042629388156315867,11419331910365458229853590539930774814343407836,81091264709727376477944521111415105759,24339961197672090489566136931363042,51428098936341891913115464117516488773561427991451493643561189,11419331937616985120850346504075648512527542502,2416730997464690779610332047591,51428098936341891913115464117029532660364579516620404154869992,421298986486512778552241882044046907476373099989731230718446086377,93547167271082596006926040974571798555102318831851,766338394284670519517644888293402221987141615695538412,766338393794026897243705560576957115537223676757649645,309522645683363088961087726,22068380863840977312006823049832687,309522645683385090199988465,2535592584787124941598073858291,766338393972454637567966195568622818934818756018153716,2971186667128732985179490134261,3109815400085126236027799709942,3644650234838872595242509936888,51428099089007431328138478279460425862309541965326779976362234,34805427035030336991898036299475195,12332715314162286802272136731568380,51428098936341892002323904720824539214493043468252105710348546,6277844108440172352675227553348331622841322393238399265027,421300393906053245670642677806695057446209183170014251841840654597,34677824927573089980754113417577616820985966820061759274820690541113649415,1938474340558704874062212580968800921463050,1938474340558704874062212580944608443410700,6277865080625612153422271556882935572894285991300386629925,116211479995935630560953984623613087671817767914260891232585385299860540082686581295473081078142609715,573442465212092146594228092863177892663507069993769833091208648795248614925913706054847192208840495475014,15879459185294083261562702769874759899877091656,28272896387461223890124517358357847934238370550460157875564845541148469578,421298986486512778552241882056676602014065477259011447172135070027,696981374102783342633197795423546388785488,253228319048638126180440218127293557077,11419370058549028956352607848995339376906840406,41524357303589329257889391232956431537600478989895888054489470468835551578,51428099089011816859080772039155413665130888370253110074779998,51428098936341891913115464116705043816058317789710940453218658,25477162755274619536619973285161316,51428098936341891913115464118652303711367692674862581850515813,30831520820225586465744796889033062,3783299521304600310704133351783,19554471391804572695708851207874926,2535592586705766480247299549551,93547167271079937226415917484399264182041568979312,37488324131624394467697,2535592584787124941607737534834,2535592584787124932811644512627,93547167271082596899599656379838687455408253938037,51428099080030523743845301222390979552323634849721610747619706,307104351286205466744072571,309522645683349901532932476,51428270740485015162450131927414309668250320782252421410564480,2535573237251068084749324560769,17526121473371511968435389931465091,143573987278232572819075323381236410757,18256288239656334746965631195457927,3451292826877995734981990438753698318560016095927157390668986739763625,2069076316737595693837744979788165223983530,93547167009713833818960623375109759960327955261931,10705408612870482299925928296514089821538331124,38483072515020869866919239453275813358279536378494341277353977157243867020957770362779101279053902528564303997439]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 236207616225442047916629215968779170258066097538220334802651054304107112097035806364208587246015126631366361353922063502250801129128333319263576653018137299486256236884501837454211429023260395113399567510722221517768310543654639672432031186701295453057453984022335005139107787440807682891273697579429323279635674731884334169574269251904221044407118003966722991629825433284916756823949205653570605597935008883335097740067364200850914719637950873865605007330094630847857964791274934746128500612618503306049156562411415723001942159762760633987426428017393665360207720252180606337332878208770682109374190749859277966268992992895561829901146520478983716060286897931319233382361150398853387895581628751873562712354752448498122673175873578844735458867850036382306198592178348528716118628573685742261053691328838446559821350240993774179668029268718121558966672462498023656702216516629226203949344327926554634330071745993552556132357744049628970631760748012979903010109452883633405518643988189033410344463209759144584126791587701094285309300530593640440888719198983388156213887381464498798689757735230247757929323907696872234751531260227890257669862007629062694946271201223938163861671766427792472402952787951698745365198917845962709344997401486607120385136703770814331976462582764707735750436871002347142775766226241091534011739581792960167852643965847060992065572043677955551004693829009482293099369784413936875142788878201469937518345848083563651372076772412652814163623032598486163422791277241752439469083000058449621608109369043140413358728632164426249514174129462577250725129609834679708226630916512784380508383116844469890721973831429887910497618680120051192878499396792736751759485993146028808658581152814788796265796227155826741025545951643335407381415447931963217291493662768409844498064631781838032253184826403867183528100185947458425604340502938055297559387140055823898876864394094440981254395047753015472149165195396947967286794704405842863295109078444354304748643335740069790930424012121101719395564402428679565175083238249743292792331187818918462953808976209426848700412513557666508511252224330291305818213947214763134290076607894142795929006516581344693569584126475145522287479017844392955637407724863374561346396524512016470622416275527148067087734477966026821022576733362691656983408590694234592248899040153024229607913208323667577754501777369459781590490524139188363879628263516118399362033324573516058127924063464516205000665115325280283143944077524755493042257066607421973028138170922168612109935346669229364526212612135975135844839860553984586023796558059485307407645908373837251520900585101422417386652435613356974601130506136830996327029169476433566971393082733403774782681008945786494976479157821262019736348553952409364432086132882249330306905779094757315981416975471324190893505585966023587194640129811881638516806074212721511726195133810931886008644625585021275577280740774117347662612448469661935214065393672945503995992533436735605153434598141561854544334043326899322338716763678986729862803914113138205023959763906878731158250820495911233386177893486843966112363421385166669427723877911723264422458181321870423749300571766706696049631537270752)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28558900526093807769041019041917558,19125044269805572768442769062472481913341543811140799041624901676330367648262182054532,231611567206082346107900046199667490277280733739859943365686946152766273006253,6277865081356675182525155067242279376861403167233113172656,93547167211184923979934598738195738144591339957072,766338393794026895248159606795089658231269338763864913,1393961418652666103354324325739643923180371,30505942512520507390133830403009365,2832481768008691151386056272727,25256592960893030148532320705884213462431506537972773763194066181797082286086648441692,10385851581424229206165167360879453,766338393035627317310012446922572915737581482716015454,71786506460147886157128891323620043615,83083646369913287366921568327295609700,23042055352555133149195526585756518,51428099089007797417345902535420240934570359884139693529213800,93547167205741733389846348501186454716851219704681,15543189210601493620285713742479715604791165948509559472288669352267930439208602020719,51428098936341891913115464116704944760299450682340238124821360,31364986681113619362785430603684481258967337140037902438758747717205633907,4868362669401098509501331524856698,93547167118606850257569878772366757708507463396219,459410703171459715525684094,93547167227521134100782195078715531584311180241791,2387020432536155833245276318592,10385831768342660890769587916549006,10385792145795528820441601459137423,11419364614026777111910780852036735513516682129,51428246220556360906760536118452189460802025096353436745444244,265995560126506518563171221,11419364616689695273215959851195443354762324886,167496845590928366066910446216868703132,140912934652882389667612260199467592606,128623206474414951731248661837985366530272606989218,6277844113920981936739993317345968721665989818207004634022,83086567591561058623177678062009887656,421300393955114056163689806473213646157280177365459939816053255084,25475914766627096899858909533481901,2535592585820304750312342203310,6277856101159552430487637047080656704810353527263875410871,25151356629110853625134670737812408,51428099080030523743845298562231225953241263192997938836908987,421298986486512778552241882060663880244254363191545053957253639100,3451292826878461757313583864260116122835888867699687753952187220077515,11240523031189637519125851327807711754710756302,598938176717083698697919056341292748188624,271415982046347294247884620631469928168065160451874769557254037077169942178770,6277844125980110120650071310842302297220263995354252159955,3763492480381408793662777600981,233350577923603294598212566,1350389322679097709227554989512500091595761,421300394004153913471353446979195638424036560450764140250008497148,299840464570199673311898622,256319134397599659047300095]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 14442920808820255084016357787288057982088256833814026324242078818464876155982368114889590453741963673606707169484194401648306215323471390226830677831556170979033207701595260832629074228067713288915767494507723974780345705001067005399045181845711524655055999092699230580786315654714809818504116174673438317774157535362670525924244192959346479664659733265986517913307143409559805056034894222502971531663688967585976478236915248848091948300803677111673662825684516979941078570531515104898006370042632243821856416378777191492562069583382686237095125546429909371439009814962006817966463884934002203589398515717190931304048929874257351555146631672453123417065374175539067814500758673167315693148524059802392477772978592994565420958469082519384846377629111943121727133364260286438867317162806114127462869798387220918953947750725380941152804784851071305431809104099940316270391666809697882102114172851356742976696777883504395593530951217787684959319030983111843815461049067559435633455932178050839795968361025306379039426590839356850106267749308750179831986120492836758435713878084073588645138306287974778574103414488452084002089860400654405368749619234785031641813398639343976497686026978532581388328929309138223074232294011113459652159852758694297563082551606139969197306859184598820173026693980536180164520384539450192443888630003801898186330996191013118459550079909473447001831833232395323482233949443432267596404362346092514541638904670369731276639975477256911223527101189023617930270780765803482489311271901749564079794661630748848357346387660475225997745369472001200566531547378037314958182409161457807923602494771571713483216273583559192176223181610558664557407539848208846819173896089721503082644707100617013880591551311252699728357673826718828675315586743044510166853312758969053788018743857521025396041404501674972984986031424405730954179593131121123238554577671406407881514511171984042052227984088038808194487036693215546831632844258279265801060431301520123735275229683109789041185370848430767326849539048649991441229262793018946505107474359459761949059792102106038264660613057995128776298409099562561306877382666012263394609432981674309476638623070181516626628183533127526703893317226022017379306998049828957609120100451492428709733923932531262458400921427596816168088781738392831186706736936410582274378714953925427134372001706901293315831644015294904623649252821632609866531186842551693992297456978941502934835979305754977901156688509857431846081543779953720732145182875944838588208273517204437721894476703857441280936240386896976352124230415713977606164625926939960901454810210186134924014978338409198774962169398617550204648943540089348530980188216118133718296298740794036579124234212053511070070814307113681993101263906185488403778812163259729425179524301588208183316604234434893414956662980388244894511187599337918624861768741529123667746215795664899734699553358561957603776695541913364398692000891127715895068216873661195306251631383354872031785529826749334204)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1238086333625290016694536678418,6277844125979753112704975153334930913550640138483509603388,6277844124153233073983117970465845548622786545410887232577,206050461299632601927762212785572490308,90622602633882817623153800622161554157916351376454,766338394284637831140744037272330433783037126277704816,252573441607614603698953493277289393266,231611567206082346107900046199667490277281399084351402563076685612946918648959,1140474041799677696581628715890886039478763917738486919,17039479059177109542179695211664337909209607305,139587412920971526744002568364074438639161967619213,939964056665893663961247764108845167570063997055216782,25476509113259813967637035065781392,3070196483124643542324197960849,421298987737041115077982005742375921784934150084389908120803847316,85080896432379053391773967959612075159,18499786111760451003080585176001690,85080734083962077393206224299293125789,25476509113260109674133707237567646,2535609512110035013629060328608,2535592584786602458077848972449,421298987663577111549492742980398142822640666125564537811286043837,231611567853180306493315006829631454336278882812000703069867781015926387551454,3451281306940023697813078862870201592465861323463196030776156590386420,766338394284469048427727342828019776722916149798218998,766338394061657615038045103392582736139184664687258980,169496935359086398229357966861832465839,1393966071031780985347708603851863613681075,307103759368916722179321300,11419331910365458229853588915896502656034614741,1137492581403667495895603099508108050914668528609996247,5675490072421696189555958917759607876809936306417934211639057663765977,6277844125612995035387216662935830883549108222154414960111,3451281306738862203136858827766658174920918384035919104745435187555839]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 38968397947821704094413361637658652027297153686739336947861694980893955956753770465102256197356566396936877274323035294537056283540055406170521520979150152274464110022692258674054156737612731484333716996813331780894029242695033864097565112458515251179774789114308548613304935507017430162298153124420913548552646619061096607732390327109980895231636164768366590082452870029108852273046790667309216790404073073420064642248107796519788098086969499011766947701276041253924752814227827247394370062239344952899816435164700258233537139003804333146661944213152154991652121863200390792073917904028605458556005868511365134172362575688325003086555958021574341502793047871703886386835237209638663988211475968598039947160543571219533101342561682333086969649229411538878470287706446102217707472773043677842014298517606271733118475380662897669499275124533238650568342575352832443660659692771487515206038259986100607989956717011568845470904178357265234090907863362737525941049266410891180761504748278163808632554542054214848232866380628131677043429095761712115810261925224333806164060144222009524660882105818354474381339011135504277676516052528819362775751784634616180183937229490966229074961910807938057440604395262810888477541167255316558634539729045766893499357078709143564207369901677922046119355965802205839295004588799269407656312174170952889141286779874297967911117205644295306137819085500405396817117760135324310921571781152887542382280078010044777296393602838140555401947208518793751672234525541107278683433149817267667148507843391233001886741295418754493767801448471953492425364071500346735424731428472022787181783064007089241748247116879874759798859706188423460613696702660968672102461937497269953808303706382394957639422567162334298046060986346736527701564008771581063972341916850344110835472339775345296626919422933965394991507854212675175233013976951498593399437973205339768817665801421345731055140744769814091305484358841187898737447356400076893886048236497752211246519566196107326565855858127893323249854881843122330439854527583092642507200822582058155764132725953356602726893211405384365003542487716309367867197968877921024244957590377328756095975312619946080595749260214403862226291632098654504322251151277221939639928895225217808359339711190567119125378903335954697429585282892687282169751274567815728919614883496891720526652982420249894459599038877593621498691229416249352593657666391419807003055105386354532385991210572188537989932225978566672380089395852487936263622149844924183145308304389271712354419724213969698400467285440523775006700234106314097933461892075357621666250882101911316829490476876119691664665775427647639669086686882754530084839862053554272243918393922287141678341753232759423576446944056585174596489503726120486331068228438708651666624238717870495942932749209663123333520238379749324838201978114856049134212105167133790575415287179738210888733513699034924285)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547167009713833818960605239599062243197031656962,11419331941602640718678624876459191605906058919,421300394004153913471398222710116029376303498933760044238987177660,11419331910365458229853588916383036556157333297,51428099080026503811379684528116813718152982168859136522825523,2535609512109836820040680779624,11419370058544647846926196266030452205067120489,6277844108440216992277916190293781364951982128501288284059,51428098936342257600740689430886706461702812835184747006046131,3451281306939239051116689468013656583186653079617928379495016406396927]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 480608961169069197744631596597460301808414821689490654393548179510685336658235211658704069092430949395579226234293259607516485256951410717802236620371664519007991354703371238256100117256167903035032162606616286941046852137752651550096504073204658256666176367515277872305091314568139748944501170609111634095329642494064278612609501543657866387152314307018118480848153407354322077730447842995917533687490078670981633287981947220866606927707459953070136999284264452196829639102725214255510074719101692121521698332253545317477093122486386496632680124074702441473748978547541314644415390052484638949520735542447504878287630953646820250263321235482035523021390961289558896039733614590423044899853985723545198032239513351196931366858751732693265334690637164217304346699449812341479544974281643881142439389182848248431503653492833551777492433959153884491401461444670680816182475554604476649772754988841505118732985437110943423388963588313846262515840523228536200221150986986325514338139922589220214504223973261749066545529115785562336080540927694342498602232363883559367348676524717844349484570830580844209344078270009520715719972712369037128014484432949032105997044932247222544916322458542170172249424124785468869830842006061743174175943524312981879582701434066490500044524974383791477305022096239896093945774186417593571810470772655013180639782482835168465571416822374669019894801358004654014460618601771171368480160939001173890218134096252571144768365718296796936626127626593739954780388485779358429710475600650265103354027468251471502292910939271325586419966391117693376863253341152079309831655188667905300280778624093635882586020310681497356719706781362922715033850697203353660015331952864337834073596519427061439298708909313606206170051615601410803988446926098119952679209136989919149595407560004811718327932038554366445131088825934872372973305791774692124572851720422706890873112952773979676383791148729494873643317463571843956180270682643735164248254437024674145975358299792486644929758182742052501600839498381893212388347554817373776889312440668458396411870228174433666254170322457612762563498647127315705655864328205470286852160900717990977560641453987248188857299442643539594806749723545838159722487415063752783449366274382910923051136167035625571780195194249488623582926795758054502383025442407487366300156666304475464829999898619213949961964298801559407390545938889507675929336453246216754124162362562537988364962307297530119920574716457276410822267280482821433921568636567339548790452713912761196927395964972200844778817176272496507709083790525950284471124748909722760572803063019286625690810223786099515853690813874129754144477696206075327531003128753183629332500971981599301151688268010100888185358950556305192745244218734205109602386497766237)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93547167183951699828539506115840383708482892574949,299847992139132936864182502,766338394150876926062060734812821429964355078618722535,6277844121593865532728562947159590548895367980034704650472,766338394150898720084279624293473560784915435148390633,766338394150898704133543674874483085939230711784255722,766338394061673945267938242246678556873761632594800875,11419331910365458229853591720702539507722727660,93547479519628327730510332389345881566689093333229,93547479519628330813476214688285337516853017030895,11419331910365458229853591720594453116665835761,93547167260189570553188072487072505791212265779442,93547167183951698854944222596674345575471139107061,299847992139194518105272566,11419331910365458229853591720396266145759211767,93547167009713833818960623375109760004308420374776,766338393570845202074747402295248095825719654457651449,766338394106259108757527262408083115632576589666660602,766338394150876926062060734812821429946340680109240571,51428270740483188329803489600725973607110758437259530502779132,766338394150729914110016333130225914633638918154465534,766339856098420260608074227353450087832409197535211775,766340952224544810287262923274903228137525331080622336,766338393927657125251237372559815898298767562293653761,6277844120133568266318108910715356841553550838363372499202,37193104116044648722691,766340952224751728551803274818194300228717946177696004,6277844120133568200978577225324152680442394245867868369157,766340952224778937184262994153654704869467941276332294,51428099032124325031086741254985062571866334382820192307032327,766340952224686385032758484138798222139571211304022280,6277844124883983870857205342081895216158316145477746012425,6277844124884162276818793587067027501904497332369793855754,421298987540998433522190400685551222052062503983719422557861818635,766338394150898718090437630616099751303104055161499916,37488324131594597609741,164844069446611613178221938290722386190,51428098960288596553009090721659332059956331080690703676584207,15543189210600499714886945048813155644362981056485656779899547053305942010585709130000,766338393571003113696925157688233852036863197758468370,6277844121593865532728562947159599012114119208953897136403,51428099089009989669763774635413809006374724382885391625990421,93547167249299207612002839649424208451242259493142,766338393571003111038469166118402106229249077197779223,93547167227511164890813808209668753031359077658904,51428246220550514677192864838374710151940798648097692343709978,6277844122691686813370453903530084895647346319270835237147,51428099065063285163669185343681936809197243135234426250572061,3451292826878461730374089424938994995477492153402995348287356806213918,421300394004153909815904475235455300357357417543284686500982010143,93547479519617029292546160604426199206676710404384,6277844119766988486063604990051764492484781802642514751777,766338393526243711677686156012178282774021213725241634,6277865080625389178661321120508300655948860138589729435939,766338393570845202739929337396188754519914801117638948,766338392143575726644925268219275646262981893776322853,51428270740467475135495507186881720278623841724313551567761702,6277844122691597572291327290438139514043417287765539008807,421300394004153910182707262935297981328117470245730164214326997288,6277865080624898475130739869542733461877791949905469485354,93547167227521135804544224329341506792453073383724,6277844122691597572291327290438139514043507359758086418735,24340129601038615233457583826252081,43843937208112720260267547841688600634701418589840937439150200266265342260,6277844123787812867141400204753385154790962757075132592438,421299389569790546291223221909264349429066589419572070880848490809,766338393749360056679430996705905264658077943290769724,6277844127075388724308784830547788908288051467209504829759,295011108070923909943046464,3451292826878093910488905447877386614163449531930464419135044739510599,6277844124883671600534729335272744145663124444887398592840,2831116609241112428061571341538601638687005526966686939548354752599849296372773193,4169529558383587914401835102539,275663572050104634171339084,380830376133559751063318861,29856974740725743968921741038104910,275659882106515650929111376,18422125197013582177206058525826018613738778964,3109858921414632362676747088213,355551030820193273265125158637591519540427432127950764109137445308422278426967,10385851600773387999962795708035419,139218022680624718820999599107773129899345670287714,1372167391727613790872615283763422792954213,1393964077757694780502923586920062296994150,1388515570093829623963549066327333429490024,11419331910365458229853589506786994902731174249,421298987540977478145803722982019553112611742688815895639339413875,1393965406985690565418796490727140563464565,51428197180693205764351248351427167384244402884288507434348922,766338393570992222002727696087571278241811260615012732,4248712981639218249496684769662,252573765967749417044330792882291618177,6277844121960846791742154847099043047157778719361692709250,156178317734932025515770520240112028466210695310789606193448942144171896614179954449592710,12283147805461082541881447893669716872235971203906785235079345944743422145475198641741077812949385,421298987393869878844671226711485959294004348857618936065668526475,6277844121960846791742154847099043047157778719337800708492,6277865080624898513258981937336869508726629161419438666128,30993978218240102020496085880811922,430395450176852902573912469,3451281303725362959602995891182005144077836750396488024163965633737115,51428197180681513572808527249153755061032500699916642888888824,2223439724923677034478670812213004939663832179464543637554659667447507374687007225,33507808469375222360948313726890492,421300393905909556675488430457588549607290257741721789654969528831]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 657209913652023995222928115403277907441676271759691781801828192293802916425337972912125917374542849250354744499747440797230541230800119999382901375888262865711573112709568218857609535348805156805415474254325562048565039888544732936385773434797070514367745358674475759666853880853637188775204028966211700778101691018008956956474020712624745655860388942514544300878877336486032383712754999787082005623770060988650555158586421733823060605039133537590564695984875664462760170756337460040165901292545662669320861432660569038093412532985391407546247187141948457999008441983511244130620060205011746819130014063290255029211314914044759756470631593482591367061342137875399679515710611641711635682660223333076436806106651479451194170228922864151946548041751774157541313069684368509872684405236740153632382231149707937459001147938503564348550897364354164234721276910893233714169832908727670992376510974424100832487130985538202136003195739163300224299926357608442114130378152631018115129258912393653665904555673355774369087346285249036431581212752334422546475195074339290958777853721084905734890062741520599881429565190229800536039208545089079853949125879035444419484642917295980866982977919613792170470489269873894226776826234839063549515104506748526571401401541751808861683719448157027029215030240064554494209637667138087666696007276821843668044513797740326718180441959120502506831640527438809601732811565357687501040647649008160861260804566025616660013540090834549671882243149552264371821944268898311046609465684045275672632207236830482242987997199842350185354391100650088112110426707220293300123224081670057153708287824310231568965512988078726576396522301469303880310859415701070778466821808959871836103562399208221762582604861782327886935613694685367694137048865103360718892473706659182279597705601234654024934141880047916446637018117072223261425918435406095949484886354470988656124006664862135913553783078021794246819464574476335248827454252565392056569660823864979088567415777478687129437029134322735334436741627831863819890665663575074767562494773283335921360585517195776113111757248023413585386779392873610228918257231549428409917674141391605982679854672247523986223986141202546734244893123357517708342517946212348690896395804873738780407837195391831592391004985878667934847268977084438542622518938591159453223072825143902817968262055147582516252058966532512605396576975646575310945021323625604437981896773974174571703118600904014396098341840223642767196127306157366259900591694165512034589115024244605228243881972647407506030647803604536149219120112587711544751944532211356110869832587040274861403335570880606304127961456379473027821080075513725077359016378086378779669327463488999968962495239084617258230700005126666517520285473426973412390785189567659656572464104870092967530903849521456156669535541774561499072784045345361458469173622024247859332686368291180739312510589267004000646584367146023178578305831564198782149599624341724327574064725426295523881851595824550321984757383561579778312751189774006891789044655364817867642239653541044234363036977552260863937181829820227142274483182414526946220363512718237530837535181842882835554828024229791791354019751327399739358468989616943280729226632031493090486316593533863724644)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51428098936341892002323904720743409568824143927041398677549748,6277844108440172352675229014365257876584005686427169698487,51428270740479168442200733394361167207119590669274479977149154,30993978218240397690968363106185955,17282603823243938782465081954054885,93547167009713833818960613702079276930106347926246,5709649626611084873778293721773074691979424494,3451281306337593663505812253822574285269926279096520652480396125909748,275663572050104633366590201,6277844124153233052191753882980052798914730920111721263867,766338393749387292561389217511652387278036716566196988,93547167178496546835655048341330284655971862950655,658865096222756302694351978165274835464961,11062498233711448862877260411290284507262399236,231611567206082346107900046209898046350971166001546897851707493651558177944368,3451281297297512681899965497840968477631075165275322661781709496759160,299847253152301326013739898,766338393035627317310174716106548482973085200186979195,2816295221819167320777453039399396100912731067289993511515275106897034189353694086,4233221784583519053760114440195416049402737930736210374593607430747078,17243083780465984104096532804144312928030859455467178375764966900474844007671112709069,766338394150860582538913973500194817465160816933057486,19064736051627775858803130347504735474476192924923813359362870301747745114285883175935]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45176202835038079562027883524971426692951512067200352632117706442436747377178997717251115882984179505665389430928390308348768369741671288506742992324205236174121571054945993814352470427883619828166803912792113062633253898506114407037630442111512564461691063747849603513255392188307193011510699413435877028616058588256769235436759542030977368754776793748504870641876372056160185078981395254222934088041252019096632030560642118243219442895234518899239039880993395531267718930099499821317866106992587117763354480977660711227910318160713223361150572584099629965916478031916178532874016697879619425598598261926048121321044889204881180878705188101560619326824667549567429909688583216499588989748380748297659486974159401055883156377690577364676634971278566909503274288335577129784860022694442539054588627763274790296736042447268419822376277124875089046013858654035409730192310981028408113656764397062135474657880672109108505407675695302800439019821952537311642562660994684960470532497485703044373598253635005451329053704619414499930867855653770461295451624498266984932990856000984382845458280714533598675290543656273467024501216837556484889126002567883201872659974105232863451264823200595093139727359576234541488721894717866146301169691316008686014035861545844706533564726098603840654132501833868508981935668492531843429117157837569753868363987373366264469873691756904594111900321088450839042273788399669026863724960223805605381889549852232405928717498828433348682419975552140894794315132430753466642310989392631258964072958449981081595501755428918804656638540252275896915300889575400185422766813241537703247613768586615959599177151873355259430723309083579319881785002786133184191941938286799240553761389808390522942561149482540658964294315238940314084368891869757259341605031535683508420879498763002078821161293047122518312246201672450584380912675304453029279939890553406184827024593471499559322253551249329938300880021020446835330668075286545652400985240086610171343805003883914156377121812829557004310724968889410641381343581319132439726557798746991202962777594428442171704413779038381846743569818549233056136887793848427539978637300637661718057459062006191909182890448916758205165007074222108569166040813323339764394895845948868811111748344790092896127518711761181278112950520853863991705619521122045844482722277250708901116935932499657758304346919482898461955356573973054953868714000303963596891532097739478911685733541712219802502767911859321142242771271053449640189438058141379694405525836904440653042394476876058963803583160612515877964582208273796397142357701949485953999226740619052908199807774142998445555946234296504231137217216570740276849972090881736343650092614227397500557568784459276802448727804610013277470470361101935199110336356191039251707836327884801285161904446301041778221517864)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93547167183941064706390063759253341897227971015841,51428246232531538520224125216236194377846588638559157797958854,51428099032124325031086741256445574372638964329299353611908295,15543241089072992848620140523786362036135178317682066994469663404291987771867037873373,28272990837784541060972465674270334738598380953967990240735823804501505249,138854074878367410660100350863876567567540047000850,139219450287700136389651272072055638232294076659052,11419331931633430750291755829680612265525196240,1897367392380000295100341425131901223545058404574923595401938541985462921015899601,51428099029131169722472654767140623767072972962919443689485779,2535534551181956411662027765204,10480729484239573988703313902131485176250441518982373528729219577278352247613661357738421209445887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 11350376927373073056945128838742433128821750134340686304353557465353390656112517311216636672403569628897478106312588512602453912730833615818195681782482377388724082114111711925044749830670811544810540842015610171669190176602505731290674394258787037276473816250957621129015301346556456494337152654058692768393154916544049416186665716583331097326471958921720897834955335909178083113749479148991017093885973577705931774798318564669420541791633499750020104502515046455457310538019310005334959348799688117757358011049453709577263492192564608518191687252080873900668956220887507190246554547119132547879834906976692346764153184688595629175539780053381232221041699007123118453738489479853128178495068034722401628596364429108056539362707394794083954245388896095600365665723176242835824407552639791673700354846581827973781509782726282274343507898209196993682330416153015921635168245524936408654419158684238597494405000172397274883753594340049486399211129199473497312043984480979690853004503990943586799202064236920253540985961272136683287372757492814061078158622401159004079338653063453376793968379105169445276509681521845446117258744657092610176907176474444255121695264413259186077668527687416421482167471160705511418877638420815140004681741721062952802316462605276969911743368829145390004825145061502559892548478211095639037979876057203535999450713103486238382016645659031968937392475999291922332935894914779963241875034802505594733812038918919320044567684837466715307748549807071097242355608728438060188160274617979238792884230600877379853611351060170519131314642362893705416228165047346942708273268227934678838575546041120621452699145951379418359504138952575825493141983627299447233200535682134299801268044576544433788703686460064287173156518134466240338273475549443252553975122760819413080462864792281740863164484924091798704605503809070901765537810375745132073523970415461940052648660452276806624078461283245830246527882654409127448287219540339406664301834818939941972304892091889458384114487043304238715571404523441416640467411970326304457450141248952874304367617289488034558996205624403618279952906575656579696135441335336979294922346560342179115802466313894496263759381183560511035485126394299024199404520038626134068818151105894630965472519407103859494777944147499195605698169496890741291014803887485807942685480214619374562734291171003756030322016984231394417367423886920722059680745062090666764092385331822442281104031620243637920777971040270378429297575544482653388644429193425332554196344313329382534478668698362428104696481542276667199163037990548560660755185082996921974888195142850330572267433936778333519183749760049822700958340551572495036272853691897812936421471977167711565275606601432404374623187095779298773299392622030921108)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170161305522403988687002493660264347304,22828256845610868809886284532900814821621821188439475019117981267376550503433330636468,1350344124058898162137583407821556076656310,573443560673084696863856590808400594871308574879191390804019497829843429412766977473691227832457984816857,383168100904543635589587128014352317624381540657968867,93547479519597755243218364080449066931342997829512,28272950397858112484741057320462380989270986348019201731420821187030595477,93547479519597755162019399813978390274815169509338,421299791304142959188447455224402947571020884624493821103485401062,26031661326396352429081791649994844353276601352677477557489641408871424689769835519612900781114888874187125650721906346375167]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 760008071600271689489343756985479084943241432282295725941477653276391832942163042786498054305795661967477127624630663324336752993518933386787850562319478046122524771000305412525462213495861940889852890755616868168308931826979468021222624681683942255392709687060564565625847230942439092876475470577109179498817589159050825950867234478060382325011017666876279151110617572390434777021688227135683623560358333476510829474163023339892463365612765886746674467182636012848959246896949898475610949205057074837499688727265025842455144792223971356195136167797994614025569676253907574189318814702162461805152965349132614289986202864140227128641915845471306268043644181510456561299825790869209592117299087452846951316336730908742687304327797752522449235711511569114529653145091055956538224543085892795952079219062592348541109061287450482998237689417947630126619974047250064315738128128985773344090119696367721072818338999690036822192285981762557043842609299350537294033509424016895432257693838523023304525026448528213426142444251218768954123315169180622572820831782654830749666518532942311057551290088677646065115313585054709581500838368409095571496707263085130678809117739952848907968676448382728704963954964255369604955214101214931591879741448619189448376665299543170734259195757439193445314677097421352545754750250313422265779833796544085223386222076796938893894749127212321267431453901976416766184543584616118891223661712340881885132261614310031080087152324161109726250491729670924117202391179314876200404241287727614382343298494625792224957194564671950957461956930724796360368189681166446339957787851188578192256046253998951770233252520839113660370963418038814508143341296841756213532159235600536158793063628871902833272310275546080797732438167482083719893224317365247776899157455664462051383879621766710793546996582807844004291624857056157810046401359954296898806399241068474150097787563089107833396816279661444750111843932794642375032715418108730572226219981309724950360738511543376116818614255817586360958948393767718990215948603826251385453150592134326894374895607903765601241681397859960819053853702408532860588713971537605656274910955001096217256450239962533717674165457490275625748689284237077255599599180120958734007928505618027964962971731257573348723337637581520744817279574369673165989454532064420094243168272113811423091539292803227801852538148824255695454106820490739666487211198351226780797271228206058722804485342128992932907425944436911429466579085557762254932405172721820008372878836432850246601811736371375048440234716413670288005051492488542715667436657493635348070463076330464524709629299467704983084199850596445716937989934347588600169928631097748415109930627952974486335851441519179075922421246733912190571491754659283392)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393966071599688457876732942630675803912387,6277862087469500500169114147070603783914529949742771157242,1393961414839533475323924428254019405593027,7009782951670444499158656911364876094389916163586527339747322838360132500305564878007688063074754022714718719]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 30294630675282016577244502116035120427612940945792086689857569408822579278902737444997370432877748103138647994712250781561486067271477051267431267766211709678328470886631791759601830950283174820864312014389140208824736355594723938934450245304924516561037968590018893006490498013205216708367130470749123275851298922153447214003502866049968125534556168766628655729488455125080264169857448744311363296766434810078606610639754800635597594411370583874181197120479988893446181663078662744516403421917854632601073676621948009084544701333514851595082195234367931059783597103239613579705467754995579972137085588906506595744770598289549069367683878788652397406899095012972075760872976853549552239417482810420387919758924291970221510709895045167799772941111707894647544187486858247304266530339369710750192383205851984322492973559848292556825162120285740262377520070566254549971292423524411301591802000611158818396673024600400412686943462811126384764589871334765671075248113003845637472343980811540728890086526932955352724909767755713863818673738204489350353927136322865991438854164179646944119996684128213276807289651765587841160375611650165988556503886980925179711921107232351109053055032053799304835025887320785030972834694777809867775000508353218301411075044155963178718770982255043177383944683350327979241467902042536721857004242858148918045381692701856558830185477207501620474909685255236910706062234897640229573148280377469638998539569123818621261691050604803269107172007309739526368932289496828217778818683248655362413210384375538005561827701210736767104735353880408072071906336580546262172413906460178481692875589812998223643984107147738418811633732333532545740992605668626899102213081523426579124679795570847463855010474037133005397871568164035517205003586309582117064092736409000439783633110004969793366809958355448504974241634869738673719470247910890860785552294271318990268464759896141016573698916499283004730840273195482114791691011065612083319699057320692490787830145311985415870447741175419562161176212245448702074032147892166738854800799180604804361363808577925687184783699618098158498970873600515558622214419201833005813814867322828059302983631017925113823382022415079687928264071641167135367725007578642271907950681372788787834567289261719178477084578591233358962605127641960321653098478516544461273654021317358637359223698547986181964916126109039281354054446712003187966442891191596219335217266762158051557843317888130931037494168352463448825723308748939549883885964073242809889210958793023668231316689095731314096192936510367463871538930662661875671261811660119195661987926864999219933951169632931128391886524476115821248617176697852832519777601925333383697580605243287473854168541255850923396753178153093446345512038999441)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170161305522403988687002493683349961303,170161305522403988687002493676639074972,280462239018065282982269258374800766660160202454586561559486767329819817949885,51428098936341891913115464117516280763362478054040627843316683,149556000155937425658845304659569687501,11419331910365458229853588915031811527847885814,280462239018065278964826047060255786871655371139974283527171489883156319321079,280462239018012622015351103835275098271243086227955674420634480939415206640633,1263103560669710917352648593128281682806016975354603028945060792112078341791167574550448880639]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 444925352012456216057783095643974709319368187115945933178078648297085929864520133001078216926547234685561228329339036398736988587352632370880795249870301968263887415878134833840765200629843979189170731919357904691152974936293630113073648411324504196354385215683004430993914690808387021190494231439098777071030772694122858466613473384666717060106170399538480642559037012679320984949927913495639573405700299680376271041371527236597306021720602095139721399593520136046550725601063837604636374775681783225394508780163933270191117831407024667260527863434252766168979439270208671842913137714967235568361238829995940771420525739566499738126261443360648703943617929266761495659548128555858382611560834317338134727806975485956591189334247604427957059622555623479688039525610144111003892862395104106873864236776393331651512261982077530712976661956596099586251778986834933692488656835359466659791620192610496747875957585543386460388550881741273816991683328691878952429332626256007170665399240214262432704672818602587209161892185356652635171006643714228189006356674294836765753305968365915754810112219368198109920299003819678345370754217291719365096827230916717325689055658644130052998653556087725896381051444956152099038127896695685112290679532637480900351293875783938667659004148934803179076324387692502246502397402742831293016203125330744172182855365970975458315286459754263595114320710675560261127980838914550960862568835335113263494136417200663260957043061858475343958828123670332853859327585405083588940312028037510194266439579642355761325645068313131347391049539384253898294744917516763457811012123208200871605118314787926182809506951774082692856849643646511393094702755288610841988807364157867415020395414508705605737230487787856449162090856372480591325339891068919158982708689717934727438186952190010708985475277103796115124087111874536592151696772323704943897997713206177620480380398556838231689501316142374916733430794045022227822112560694615831932138486670617656936077101648982692848448596328077240322889597709231122042932004724135701595671177916043959407573286568015994774293790951347019753656395133124586528988802192058033616171008888772755371488454737844816657141486062686769569354723894278449275122741932313575628955815882188112147322030639243273297405762576074517784193878486428120413026555384731832132683407381602869761571473861540261186564683563704719475998532783583483103594800253881310919718406862587927044201969211562920540447059171936249363289807286518712668730209699968758913033628785315601378471252263267049889834475889744341591779137923285062002392138273495249471174493345978129042424212545913783151036823307256869398228642740337254662017275686502543328088079366813930487286943226600488920515023128021)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231611567785780445248952407384124584750407706162169302020233907373347553164312,23041411575373391781799358620023988,1393961414839533475323924428064882198232507,6277865080623471085873257867477921647320442813511316127166,766340952224544810287262923274903818433335689786277311,206909537436933816491809650250929473553218418890575339114224067803672079344499794580880850,231612009659253657474949698714014079957437242988110223236696788850855480573410,6277844121960846764514911572806327928513353287757708770788,51428197180681513572808527248261022003954199222976031216287207,658861771611115510995746554000630071311850,3828733725721877363621268384238834260938693970275742156523047616036335,15543218856989540040988982737888785649834184214511792505943089508686132375709599415804,25074897579725638587123851741880417416390930849121977060830915897304367850867097550335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 240491968529220800168714369362677658172318429777790755708094797651789847421509023447191556867326109381628272867412906092924057714015202623813187267114882770787052659247525183838129514068969670865502799916682677050062856245442856987975797586519345278293264934043582100150461920936565347373292793349271670172555810108588409360735963362580424123671770997991775165361660719433890027725655963159853326573525147771392785778042984040769518766582630083992012671915321405024227223950641123602218468850179751256008069175615574526818822596768992399715694190188557272577002674577954681342121931300880584654489686070487299311111169154923351456804070758953375445798558891080151820642614156802556148549628231377389622697213749115174687275933204549346071874369092144303808792849834378099188383665758000555628672786712225844866329434748395131598734757468614271076686116057583250866854180318109472432785065152299786430931493830680021974905838738475674182759973147873246118637382087271442147919014532087439555079579522573202058002978197752151749543591382225718812839911496800276509346795083298310368329303369451031068443922812886824096116680435053255075079055618501727316344527630878498373776467970108216195793246173769263307915611513400365052933628691648987405862790076790297332942773782785443010283018070809508423863773847986230132637832590413766319531881951574613933357723036376263581049635405191307464228072824105472230369906147652479566622833740662844760137244281337864401840403665102849152045412303285171501955588596245511419932135315047334152381215217871342504129164758778518164827209219478893012057783497632700957085851559138462009159429172490843875464477272551471973154096455758497905822247040779883268207140922670831132889270907098220221408873667989649819826606021870609129398896456609952495192439109299662271070824225223196895582379712244355154876192776250611237352077159959685960832459909647238191828351151331303487569288154473700455125618220684626743518355489891618663517798452217510521820411075095073541676471643044633496082926709683950384518142735822875610967901597814833830749391570599491783552665076595905609434189679204323471444217548195824416902311949141067076950529438360705354040087473921183300838111434734850709091344215595618906842136501487941338677794891224499648479322823934537250212040633382127457716158824019762771311174504120710442668337600944118227103648047004244193727529717364357098168976558651251792569371028893305143837087209772362430541195483289430342112086540617850767534421423893135232230149561322546688633559404813888309255396708959154065814125812258043064324685549523233296645715251422819503554874981555840993626470808035453523465267478192856811536853579988155696534481606258296813027969974690642690989132)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [170161305522403988687002493660263530285,34236113172908073596761680426458461707454655410028160875805637439602442030,1140506925319001265624455111705036121683624297868803918,1393961414839533475323924428271601927962574,284080741901129070011658267362081401104169809288847947949338740098926218559443,421300393905909556309979194874935133721454406277241854085154914263,1043087760395946492033284068035579707073667784444157414397637446369103270057761443813415337963,343786037900646853009878586929904821233967409007885488090383480127939979132927]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 836415894037432657079348217737608880705811913746226962905314302830755906876663998192191543284002694788826337469895301727524912360237265818298637303196767715313929948428543077546626592113419517135274427299026468125509235773274548477701553097129745804463494609727454199404635174644298568733788031890605651207919848631334163050310473387850260085788247260774277006080106498506366096173498139765325930121562024226535850132134085010742059784228147057670723197618009891680480926831009642624525748861725987846596110608989340111404867528800319454599270516942989764199445795815862713960923988889544037684819682316544812155348159928338880396985189193660606314918641413154869644687048783343108639663386372337256556721366991301270080754660094836533471102597676736462220764830588892532757454453925208878658648663112947531838339032564578577306513531697404299570289897082795567044212857673837706576884847945434526443088320133051860517570962712853343211168101559614841891874399098435615286632208406054864922310713283217964812447070383836233652721955582445036837483295583938823245609739379891109474446579885644219852780326788857741545075787607817534014458551867849071564114663040909931710142288952814095459027448318110063592592877741449264370232608833360458106127163242072829377950417206243337653453165304982230413135247941903743455508452996602239088592278564274507503149756084826210398804689928690628492286540949912854635145424432563285618772593226777471889962342747859095556468339565601920945808760723419428459505676059350290748959129154568416692529853885320074192118229779555982729478775797289815878346465796926802117288490247175485461472001612866661487802103173602950593512931732801475009401899918433824852552331532031212386433306297809192876300666033163178778130633274402637440097395381445141384240849117237043966441102540000925426956608106498578324410785155455928244118552501549598827104443115918517991660457256986706715010349412755276215772684222793373956618618648582322014013942782989599916780147806279925142671261036786702221520297765333314496045933436975658218819785318478652269194223206650605093484812585768487327025314465407782018190446354366287834317982002055278994529797687284368509679272434801842215320854723455437296442533198979331860835330884030599117818242932064122418225578497214509535737982810217195200251427843511357511663267490778191668361606819832722500556854945320936033424394106763450750621800236565221121527161056074853475330852355108287998710998557499685478329424421406983741095720245580120197542998755229090203023263922186827779526985071914831131179824552701247336095533003298244207295201941577715808353257369522431967154928457880088938074813818082348413491486120043119106674417399997726566990365840)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20771643740527830650268859089404051]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 148 s24 16384 (Replay.Compact.unpack 148 16384 598037902596587560873557131343443817851180599735943253614129324937418946961566240707601532803280205859671761931209427940039597335648830444581757995753156113539917352333102207500607644671554735916686749566280128159723046912668469239500928340155132629690896452106492461125272117999049005521518516312610918249419541361731143134397242081513821836118785694741243316033577488733460763504514815118240393369120261199001418166343307810652003360768647522294529982484657184125201288465751282218697889831248027707330183036573214275643792050666389849694427769989519865243888254219085416221401928961581554911326642021694620329398537060242957872000137455329019641307492783891447075338502796308452167650014250507252906853113807139566557966001483273011274520016912426339567231847883871356125)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461825292345330185362358955748879270836690235580165329501814784 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16531
  rw [show get s25 16531 = 116244402085899461825292345330185362358955748879270836690235580165329501814784 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have bit4 : assign z 79 = false := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461825292345330185362358955748879270836690235580165329501814784 : Nat).testBit i → i=59 ∨ i=158 ∨ i=181 ∨ i=182 ∨ i=189 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461825292345330185362358955748879270836690235580165329501814784 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461825292345330185362358955748879270836690235580165329501814784 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461825292345330185362358955748879270836690235580165329501814784 : Nat).testBit i.val → i.val=59 ∨ i.val=158 ∨ i.val=181 ∨ i.val=182 ∨ i.val=189 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
