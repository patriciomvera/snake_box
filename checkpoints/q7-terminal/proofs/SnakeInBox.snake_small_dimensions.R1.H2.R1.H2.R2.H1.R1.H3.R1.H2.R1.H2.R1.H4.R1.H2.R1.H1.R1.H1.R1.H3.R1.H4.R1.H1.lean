import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 78582687194285503361908741) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 114908697043081))) (.fork (.fork (leaf 97317584773257) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (.fork (leaf 46731190509587) (leaf 15944596496389)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 117110136283283))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140563)))))) (.fork (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 6715326495144419672198)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)))))) (.fork (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736230924)) (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 86322065875085)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 121508719763613))) (.fork (.fork (leaf 121508719730837) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))))) (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52228882915351))) (.fork (.fork (leaf 52228882882575) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 88521357582479) (leaf 105014166282391)) (.fork (leaf 122608365609119) (leaf 122608365592731))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528744465)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87046201075363972919820304) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 88521223381137) (leaf 123705863938201))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 8265006124671624741008) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (.fork (leaf 55528357404707) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517145063587) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 99517413499013)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 57727649128487) (leaf 57727112241161)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716705222823)) (.fork (leaf 101716705222821) (.fork (leaf 128105521160357) (leaf 1400875))))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58826892337187))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 33538393350187) (.fork (leaf 59926672416811) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477755949) (leaf 59927477723173))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 97318390292645) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 103915728511141) (leaf 130304007577765)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122137102) (leaf 105015240155307))) (.fork (.fork (leaf 131403519221931) (leaf 131404458762415)) (.fork (leaf 105015105904807) (.fork (leaf 131404458746027) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 26941055115281)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849681) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 7084346957107568115856) (leaf 1466419)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 1482805) (leaf 103916265447603)) (.fork (leaf 101716973740197) (leaf 101716973740181))) (.fork (.fork (leaf 103915996995749) (leaf 103916265447589)) (.fork (leaf 103916265447573) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 66524279021593) (leaf 101716973658265)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 9150449853405433495704) (leaf 1531963))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 105016045559979))))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 68723570860077) (leaf 68723570860061)))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 103916399599773) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 105015911243935)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 7084410014100092207262))) (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 9371810785588483047582) (.fork (leaf 1613893) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925))))) (.fork (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 53331750395921))) (.fork (.fork (leaf 53331750363153) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (leaf 63227757748243))) (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 48933972369477) (leaf 48933972369429)) (.fork (leaf 51133264076821) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530437) (leaf 121510330785989))) (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (.fork (leaf 121510733373595) (leaf 122610245066955)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 139103322218715)))))) (.fork (.fork (.fork (.fork (leaf 123709890977949) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))))) (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 123710025179297) (.fork (leaf 123709890896033) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 59930162520133) (leaf 59930430971941))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 130307766132933) (leaf 128108474179749))) (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808365639) (leaf 61029808136231)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 57731273498665)) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 132506789404901) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 61030076801099) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900334283)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104396091627)))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372022478413690945710)) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 132507057856721) (leaf 132506789224625)))))) (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889492573)))))) (.fork (.fork (.fork (.fork (leaf 70926889492541) (leaf 70926889361469)) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 70927023841401) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70926889590881)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3490053)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3326221))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3358995)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3473689) (leaf 3490073))))) (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3440927) (leaf 3490079)))))) (.fork (.fork (.fork (.fork (leaf 3326241) (leaf 3359011)) (.fork (leaf 3391779) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3522857))))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3408175)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3195205) (.fork (leaf 3162439) (leaf 3211591)))))) (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3211601))))) (.fork (.fork (.fork (leaf 3195219) (leaf 3227987)) (.fork (leaf 3277139) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3178845)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3228003)) (.fork (leaf 3375461) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3424615) (.fork (leaf 3457383) (leaf 3178857)))))) (.fork (.fork (.fork (.fork (leaf 3359083) (leaf 3162479)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 10201653272) (leaf 11678048302))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 14228185172) (.fork (leaf 15033491552) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 17046757502) (leaf 11678081070)) (.fork (leaf 12483387450) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16644137080)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 95667175669776)) (.fork (leaf 105562780467216) (leaf 100065759117336))) (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 105563719991326) (leaf 139648580960286))) (.fork (.fork (leaf 105564659515436) (leaf 105564793733166)) (.fork (leaf 102266795671606) (.fork (leaf 105565330604086) (leaf 136351656640566)))))) (.fork (.fork (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 123159530176596)))) (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),⟨(m.upC 19 0 [18, 23, 51] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 29] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 29, 53] (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 0 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 15] (by decide)),⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 27] (by decide)),⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [60, 63, 53] (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 0 [63, 53, 29] (by decide)),(m.upC 61 0 [63, 45, 29] (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 1 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 40 1 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 54 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,151735020720141,46182978195470,151736094461967,433244361363472,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,59379802542107,332092513292316,340888606314525,464033908625438,464034445496351,393666775060512,464035519238177,217713235562530,94568470122531,367281180872740,376077273894949,499222576205862,376077810765863,499224186818600,27651248169,57720213547,62015180844,53959954477,62015639598,57718050863,62013018160,178140481753138,230921334984755,195732665831476,459649822396469,477242008440886,512426380529719,442056560644152,477244156055609,512428528144442,459649820430395,512430675628092,477242006474813,512426378563646,28725121087,398961164933269543421546561,58794086466,63089053763,55033827396,63089512517,63086891078,34536232497912903700552,178141555494985,239715280654410,178141553659979,204529834561612,169343313154125,239718501879886,459650896138319,486040249208912,521224621297745,459650894303314,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,408630210234900743977504865,32174977212080062009442,208931102888035,208930563919972,477245766996069,490440443531366,543217001664615,477245765029992,490439906529385,472846644777066,490439904563307,543216462696556,208932176760941,204533591281774,208931637792879,490441517404272,486042933760113,552014168559730,486042931925107,490440980271220,552014705430645,490440978436214,481642737930359,552013629591672,427975384820241810414702713,34536448719079703908474,230925093933179,244119770468476,230925091967101,244119233466494,244119231500415,512434434576512,525629111111809,543221297156226,512434432610435,525628574109828,543222907768965,244120844341383,239722258862216,244120307208329,244120305373322,525630184984715,521231601340556,552018464051341,521231599505550,525629647851663,552019000922256,525629646016657,516831405510802,552017925083283,31947657364,33021399189,31410196630,31409672343,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,3664450022650534889795930886307,66311590052,67385331877,65774129318,65773605031,65772556456,67385397417,66311000234,66310475947,66309427372,67384742061,67384217774,67383169199,60941766832,60940718257,56645750962,302267762492004626020765875,274910391472308,266113224183989,266113223659702,274909317206199,274909316681912,257312835670201,556419732115642,547622564827323,547622564303036,547622563254461,556418657849534,556418657325247,556418656276672,538822176313537,538822175264962,538817880297667,279308438048964,266113761120453,266113760596166,266113759547591,279307900129480,279307899080905,261711418069194,261707123101899,560817778692300,547623101763789,547623101239502,560817241297103,560817240772816,279309511921873,274910928015570,274910927491283,274910926442708,279308974002389,279308972953814,270508584964311,270504289997016,560818852565209,556420268658906,556420268134619,556420267086044,560818315170013,560818314645726,560818313597151,552017925607648,552013630640353,3723878398533908715133967536355,295012731564574974149791973,24015403061363887770891570612670694,2416686261896018120986900336871,2525699939344351588941450088681,394127675786517427570020588,295005647204103767823323375,311907879299243541086212337,23909610725211147210994,2416152820,4026765558,6174249207,10469216504,36780085498,38390698236,40538181886,44833149184,3490025730,4026896644,7248122118,11543089416,37853958410,38390829324,41612054798,45907022096,129757137703185,120959970414866,120959969890579,129756062912788,411265941475605,398071264547094,398071264022807,411265404080408,411265403556121,391704363136410020340699418,31289353326164871090459,33650536567599693697308,33650680682787769553181,394124871286943072905269534,33945864629959086248223,191337842970912,200133935993121,186939257491746,200134472864035,191337304002852,472847183614245,481643276636454,468448598135079,481643813507368,472846644646185,481642737668394,226526510551339,235322603573548,222127925072173,508035851194670,516831944216879,503637265715504,516832481087793,508035312226610,516831405248819,2525699939344351588937154498868,2357267556681259372349974155573,2476167837747515523381427867959,2525699946428766109927489311032,110874169657,2476177510334501902959153615162,37635807919851809476924,257527913381994995692802366,2079954478262363281442927644991,2079965361398734984301899256128,276870726549865660946780482,111947911491,110876397892,114094936389,4209126706414113260082641113414,473913975381508598435877191,2476177510334555939557612818760,494455678061052546466845002,24339961177120203982164849943744843,2367220645020199975997378335052,295013469560449714730701134,2060145022143449308805405741391,2476152119350389026202514690384,2476177510334592010144664064337,116241895762,301056917940763964056211796,291385511383846930658562390,36750364204313750999384,20771653705709708026163038458679641,295010370147117758516138331,278084965896596592349352285,33650536567599694778718,3268312835528038054057002471776,291386101679666085457367394,126291426936989628764777006963582243173,2198811229291259196762999066983,102823137641,84567363947,116242747757,102286266734,113023684975,102284235120,110874038641,101210362226,309521760167592166357209460,2476152119350389037211321176437,308311653576219430940381559,232141651959884456358908280,113021522297,83493359994,83086161844304760700203810415336296829,478750269027835068952154494,484784271504135513069195648,3723878398533872666537954611585,102285480323,3819501137640591749,3070237586602510439716137668998,101211738504,37783490022612003590540,232141652103999644434305421,267200943162201960253231503,2535609512110016986025940717970,232141652103999644434764179,2198811231504886504404969623956,162185370026511246986551563982979010965,113022505366,102285087127,27747218134252147839385,37783417958417406103964,3783299521305122794240196153757,170161387127468202615645079795671437731,470287788290532664729211301,105505984934,20771653705709708188292620749050281,67797605706495997883648211980384342445,664302963572076130396118206641637491347889,3070244840157428127491185906098,2535602259293131225968621687219,2416744297419774144189433156026,309522645683402684265075131,229719520423821929511358908,83086648552810605844948581005076337086,302266581756288517379789250,105505788355,3723877189608053071708579172805,309521760077484981921518023,309521760077451992008266184,170161387157184808187556202357419348429,70456386216624327301416111297609929166,461828407236833154376339919,111948763600,37192869928888724754898,301056475002715806500065748,309522645611327497235796438,309522645665370692764242391,309522645665357482517565912,84411008364206417289128929221346529754,10304702166201142054406405964435934,2535609513290716715134036709858,170161387176991852063163601292348789222,37783526058004213338600,83493163498,111950074347,4129922732009881355041239863788,3793203041324257920268678074861,3783299521305122734857978089966,25151445801896717317554086385226223,3525797111177821447951515521520,114095002097,102820975091,3080149578991026791500423827956,116242289141,284125610047548079492993527,295012731672674566863458808,3723878399419406515654096589305,1881880445346907620353327534586,309522645665377284733538811,2535609513438380752900200043005,297430878405763610013012478,2535592586705838537843216519679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3587299063410363271653408591558174279764555118903137384160254759120318305151838165353699204233612673388134078507101868241432116166294100407305352930717728531608345665346278655974957128065579683645316216860330340065897317589596144564007336707318824943761397563125050923007006550796532597215258161140065566417430036322058881175365117956675595778793793923605647278521281096185893268696555053041423107065727888778561870317010720125882037916493707492239079099048874324162291242462422637433220839613432608655799673231246054754686716984291108740333124030857757760213489620329697387633710299591676389082487730526775802155244209398205941868752206776487953771323527284447732891864587226939399354606028990909881158263596827811010059100885207886821607698315681776106078272415694114891874718974978922784206843991130914601519718674933196625534225331572995480801357390418916190002279261662719474502064515984942064818835750089250004589498912876704899342468908149202000608490419319142061746974542254508002896692066650937265393428863833761739916454635524307565757422733182679744350556424223562626022855688208403886923747456964315043176469963866034149446799923862864162693480671688719047451992887364250139270907078843959777912865323698957346055291390009250943787221015109413413788005959141715573957576809659487170580436943761799638973428340167329044790135904677289280587480293088005644726770998711293974226786170065040299723415978141361413255424452149265668162386722488101501670789565948186121349096812854138897905800811736734978152035203776891321351371824876077924239425030919037435428732935016948138654623846896107269492884265091489335597327984306430246551579643179924717841410614818959463562351544095801702222988571765027290383389594408543020089185619695436806813317432119132497823924247943894794092324834237814552708683578479544363728884999222288249880420774474679014427064952827567445201300136232918071016777287876205720109988146193273286239184503851257795241724766810781306360509677171890578603074008670365299410306697690313176504727456446971274782501799890460968142214269000569537436065410520571889266843876065410353296773302184526688476696142965203150496482977362499034641635470472794915173927474499963446381087734976041136781877185955127100247555073000762136713748154559489286756020373602507111180986811264058734807191687205123400842231993706129917866337157052090611440990086316649047526386733579697722341877163862263160461112906215380709863836937394110723037838052881808795392711107573211366004215878193300133835267846320151214783493943001917627982550025793018753963847975287462628831311323919615565194730644560229223204296627942201940968085535494761156839517159990044620760755984383014006144357681031241893066997155634946466282973441093522364942382481113779200193507107100084158233733189497895666908206797328903310592349632553794941677833856934588732144680282055493294953769736622514205111140025773547758293379224434901469388394830514425152933982947553673548293171716438920557372757434869770772242267621702407305741446285638354028114541984306437022629751429625026311700372753585336584552704548869641979365547511726620567414018756792026126454825535837820631487482513651487804615683792583716101829024282704882539665645195359541355356356384592092571102400689988083388119900910184682239884042767896366183061022807567326794943903680781518116030538216764742557920555582829633301925435739147731094497523575331771653099957103970275400607939515706008940829087517463271108470874749594918707972321524665157346227181137301889281635917510403667642794449739422650189457166127666433902049828982488908909144074655885612685450391639436707062355211259800362719073441697321168684341261639202789068410487766125221163548181917728382668768320291785227314466751072560264033767428362920616558057438960772070313951069451245759366162490530626915122597101270951319224068116731084970546842258392426172686312084937872338915574271775510021153204290480544864505657376128148322468280863036186483294893431941606742620051879300922153779137720230037922846326558137416897663310722938226648377625191117535381961254225432911206000474332244550559677876903192338067509134350043980422879356989108244249917653249380625296657403605183680480091935606245685231774306689392989963257254684827557795318447352225608410225411440602062861090470210030405212573467308432542509155673631741705287217578659898041401069785090433043580661367548647534781098334335904796625765261140559874)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535592586705838537842948084225,309522645665335495506235909,2535609513438380695726400180742,309522645611292299977789961,114094805514,101209903627,302266581756288516842918412,16815420743458435572145318164672261282710884886,2476152119350389026202514788887,75729922594317519256485578309858745209281148339661022053995043,24501695552863879513411458949485093,23203690671332491853376231406244391,3070237586602492414317411734058,24501695551654658545891650421953067,70456386216624323759461067773664432687,115170382384,30992789678531565930422283925426737,3783298311641415349487571767858,3109892780192018727675566035507,116242420276,285332469561573088397005365,479948568225676996370371127,479958604479581744309408313,70457359891139638563532955323616924221,268405146651481279625531966,115168023103,24015403004544226530929624579445313,25475914766627096899847914417197634,3733752895034952956850417570372,3119741889989765757008772010567,22716853402797709424417319644861001,25151445798269497118827035401425483,309518217960331654812439124,1257898213499594034883698889303,83492639321,3723877189608053071699988222554,27585315141253940271372237661835868,101209379421,3723878398533908723922275439199,3723878398533908688737902826082,25151356598886822673028008880935523,116242879077,3763492480676610742045980365414,3783299521305122734856098255464,3783299521305122741453168022121,102283252330,3773352469772257303686535320171,3119763659953011050723554497132,295009779797257605868327534,3733773447659456241663342318191,85080734083956028483959120700346536564,2773092081588683954088936247928,3367345621852282965716307153529,13827757944633161430636732442040208958226633339,2535607095586705459660727423613,31289353326164871385726,3763492480381408725488492253823,22717170333585490824875045145940608,3763492480381300654490599133825,111947453058,298640689452888005488022147,162184964378319173067663356096038965892,309521760167611944681116294,113021063815,374776154674522877107835529,3070166259093691429063660081802,127895220370994013727906730510039206600894300590733,257527913670278155382723216,257527470516024240295744145,4209121870120538982411681272467,2476177510334501825987165655700,114094019221,113020539542,2476107384224384171163910050455,110873252504,24015403004543193405159708329284249,302259497341767517918794394,302259202175810550217937564,30506011840789780320504639868670621,4169663750920776907672069608096,37339633152170875228834,1350402613336522240233946066489203586142885,24015571418791378817272311907095207,3723878399419406482655862362792,18256367490790653247293427181458089,25151356598887265412911167240442538,4209129124560900398920001327787,1393962083753946957825938247001809552675500,3000909317625070300434263118509,116241765038,1383073708244919693518825412262762254242479,3070273863969513885511768937136,163514598081719703039442622885966910131,3819512132756869812,34831632655246777520822,3773395996563080669823899800248,111949288121,156867484428278604078075700368811659965,374784861591768861665694399,3070233959382329738058779628224,454574557099129818909020867,3624823851101936661010415194820,297428516934256594264888006,374784271350003903954096840,2347400303698572666690706477770,489630011036498777707057875,3466348180898822679940456747733,3723878399124258614864468775640,3783299521305122770042350179033,70456386216624325530816945786311742173,9317956058027188911068416241286539404453251273538647954145,32470161148251430589155,454574999821002989960434405,270827719972512108541645542,32470107067659619963623,277154422952952319776017004200585204461,250569863037254002317940862994978312942,232140618113349487755760367,84416120135592052156078966266611766000,28337117550869238256370,4576057476125528822,295011108088938300936131319,127895220419994674564521869248765150071068923040504,36601258895891119215354,20284846164662158320711406885868285,33059484033738884518655,3773371812585659403318149387008,23909772878986988360449,32321614270791040504579,696982703574187872805471228394173193687812,307094610216265481500693255,224887063195659512342090504,3793203037191682791817545257739,3773395996563116707419159270156,3763492480676610709047746138893,37486702611429177889551,470287197922664710911759121,459410703171527897864082195,276872350151616307126080279,295012731564574974148907801,26861197825991664505627,10385851581424081578169382155883296,680637185043761743939122031412482794525473,30506011840789780536690616122512165,1125473186451626877995780006771354576774523099680019248,3080149578105511013972965069617,4130035162553881429715332240180,33060384698677232177974,30507259758095331026126583596061495,2416724951802412891149093475130,374785156793719442012574524,3783299521305122770040470344509,2466254643221995685269370573630,468280382616925646485327670351186534470464,2515763782460643948986347033410,2377097571032919215550838608707,2515783127635229254868411618116,301058983453634264909747013,308312538371322039957984070,278084522940520851268703047,2218658173032152683010557219656,2387030109256474025168583267145,2466258271770738362762127217482,2515764992124405432545580159819,170161387157173928150219507070226404172,2218641246004390540363750708045,2278072040624667082946726859598,1393962083348219515827364241484561250259791,170161387157173929478240947597052220240,253900693057175954452616017,1687964714027935174759746394394301533066068,2466254643222374073399976661846,3763492480381408751883483222872,32174472690159508329305,34535655966782998516570,33945288098829449794395,26861594246142497985372,34535439789602838221661,27451890065298370401118,34535655962384952005471,31584104822205959607136,29517817271173190390625,31584104809011551474530,29517817253581004346211,30108185121534821667684,31584104822205691007845,26861305980577678693222,33945288085635041661799,232141652103999660541088616,406215605132538870822867817,360275537912893099765470058,340930363327552033328272235,360275538129070279925764972,442483380261475680100225901,336094069753274360757031790,319167042135229309839872879,324003335781555780356019056,442485446314837330271343473,423138205676134613663028082,308303831273901293110203251,253902021312832249476518772,253902021276796855387788149,19554540751508868847492566442054529,3070244848864345375677988148098,1257898213499503969488221246339,1257819624170995367112986006404,3723878398533872686328894493573,3723878398533908730530352501638,3109856503562975099229216084871,8600633083084024328786146398638984,30911660032861337989466484223644553,67796956609947007405797159546214552458,493256788495342665231176587,493257378863210619048629132,483583611051007752809288589,4278468282136083506145896502158,4090253029095270880087980479376,4090272371908672979719595070354,4090301394983969988251246465940,4090301396164705704361229620118,4209138803052015969734732485528,115168220057,4248692427096181505826641580955,4248752881947676631531862561693,4129886453165805148516367045535,4129915477421837873158001595297,113023030178,4169524721794883800937960510372,104433423269,105503953830,105504936871,475112864947218479671546793,475123491568991181428036523,475121130313705348586345389,479956833592163865285170095,479959195063670864927069105,107654648754,484794898125908214825685940,109799379893,109799576502,109799248823,109798790072,109798921145,109798986682,109799904187,282920816586847326348252092,282920816586847324200768445,282920816586847320442672062,282920816586847328495735743,282920816586847322590155712,282920816586847323127026625,282920816586847330643219394,282920816586847320979542979,2317687329479453339226283119556,2317699420803901034147696612293,2515777080644479565913584047047,2317687329479453365614562579400,2456355958758781312716815471561,34536232493511633540042,30255578934535570723787,34682797512225863111628,4863953572553266127,28337333750042583897042,28337045488880106607573,28337333719256258319320,32470161148247404024794,20284796639806441709977091107197918,295012731564541987458782175,19797969280834683930549271726265312,2198793095403964970727503336417,166173459780896683451945461498086233058,295012731618624756815860710,2416697142818690463010056737767,3723878398533530386369204687848,3070237586602510439716138193897,232140618563834795087664107,2099778444294981667034041947117,302264220284781501363098606,302264663006639271734514672,30506962616218127946426125511300082,2436534410725430145565474788339,3819512132756706293,2416735833167861145145346495478,253900692949087332160214007,2416739461273719756116578145272,4576066273292424186,2476144861072528324441068770300,156867727846912868221825426867213046783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 99054430452871631807553139894583959572654487513319811066825774110879454549393402579875990674986110218014866239660048121713172218631974100654773547684379419744092239925224867344354562757603247646944269331455084124386863718345098296646915573590615852894554129820150943437912031812315277950846925740757097116946077387504051245749859131466088941074583593727056223166327684875978306170450592700306420102195816681698724064013087580485768514828153504172644122536002301523481398952061096008697812621863448819050111007529991242241103608616232529872552550209450936959551349399136820864275601029749689925201682109063733594645878597447395562809569313813823583350361844765316611803328769883142194515426691450734550689059462049954051281984105745074143475383269971835611597621485853806621734137261174392664982238960614208116564220780077371667621669722771556240290367249114823887559683097790956071371226304618988261259261312393366007683976581556652042901026803312006461567444059844417423056243811071258642661207054674507358929090226633335477644749563383246217741453972462200839333722248778747314057878093210905906140653245199744610087268239286239601469783529261477168959165421874097924897292342092492009338526983554903245095410902190700514562679730952197605129044558323159671383356209078429526417385076636677746145933629527134414062834197971273329916963701547428001427561942234495032633534184825618626293711408406950044710190394954902623637621757721221678413495102653279123081788318221548840250368152799578886061119614672425168951451007351902196439329391981760766078755708511878175813342345283277050636343384200196595740197719993435498999871730868651976041880111192019056829596852338644262984601168319783492990828001793524508943056440956945272764697614090156936275871447652082111510031423639352569597143655500859329673942847654225092759209884946119055395869177331134525934259131960472232411626151980891345789406899110566077750769682134397345150737760140628443915176255995134540352759324443499348298848631132741750373352237705628953826451118169557349846728297927048642241788218172745747421997779381216168180680861424995466203244732677441082391204566968893406771259308685357986929146183253477618949169375634132294766293003748167427859940962874583204047018888238134023427177967848532155108443004516879832245179907588970641924677760107588636757350392407246516626362928904155977739885883781768168305339327139352218437675532203152304977564578290689108144040088805459924544607909047382378670797935031736151261170958663690545308105454102483535449887111770847391219149359730831635584911077473442230714589307649452696387190031717212489606237284910313144710737295000306806145611305593666212137583837837422690598921444206077950354500312825245936993664336593295408995003311011935233549905609300959902693462212153016283646472388148252233127505326159694610384196600050563914670793698051743155886429191623739170607157725163207691385404206858015087987962657421842477686053136649722082249244979411453171314128581571379475437448294194698731993231910604359103000722181756136164704290861494857727443144985251229546776197992185174708405700279051219170202823891318760072461278593191405541305428433109191981936531488455889746929289720812780492998441952297393402354954270795191773606895403889648663585749127889493622281552165111847967391932293592699936544276298656258223380799579893130298138971309496974501410798456162854496237737549603094788866110202791185999867926346013343727617991376685007034338654022671722176428197632116134535056721445590388950022161978447186210320742081328668335798758646208951372420003380764930762760894457001477983539336690600624557125400840602446130881778003901226778082880599036250932437260038640375082370157210101160345210139125565915617029722502835718892178638248815837708175668968482637777592330196704276187953701167960007607017827194958686417978575082734501189879635864927567974627998760305009908856335212544975112788858076136195740279307952457848713704552017601621681623953644663917166988470)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [162184964378319168934655794120283395072,2387034944959824541287104648194,37488252071820866032644,2317670402747001198388252251141,30831778316589461103425851427263496,2069044412102195597138909847288301928584203,162185370066125326029605977209815700496,2387034944959824541282809680914,286545674791597047582168084,249913038346299138246847887147439756311,19797810808792143628950065310077976,232141208373131048906036249,155537688445777277531608459808732091419,295011698492852656843920413,34683139858365310702624,302267467019816075650634788,3070244848421623515705372251174,2416739461273719753907621893161,696978715322273227600782983254887592301611,473915451030958104606413868,63810651965122397204138449283530167346,2476164203885642158507327034419,2525624985795799388758018593846,2129510768264001333967905723447,308313128739189992433128505,3723878398533314149815147074618,2337456890013122228009368130620,3733781919438559667073521161277,264782796933714012697236543,229719520423692168885670976,166172485977601756558102564550025909315,308303831273901288814613572,34978161647371867460677,295012731564508993519981638,2456291877425353621063954338887,2179001772729533281170834887752,3109912123005168592740819735625,2466254644403037751711425893451,411048357058066173695497293,166173297343346817027320409715485774926,166172485670591416561234960056685761617,10081102089498557185378438078499934931316118614,2228558066273847025726294824023,2535592586705838537851002164316,27585226001110549700297291700278367,2387033735443474937917381448802,34388838702500582397027,93546855044315599650320927039564344125836698326118,25151386309447765522154606459917415,3080281352052992790667670197353,28883389355890008650011861386040427,102285612143,83086161804701564202666733377900811380,25232347580763326756366459656606837,25151356591633120091309052928169078,24015571418791378763220315990955129,2416730997464582686614689027194,3842681951956134581177951196283,3763492480381300674281539540095,2387020434898185801986774013056,2535592584787124932813792482433,2387020430027524740010880668802,2218658173474874540779586458755,28337567983399742739589,3921925832277013384419533460615,30586903770529177222913835043853451,37783490024808610927757,265991427046891336613336206,2337458098201018016701543388303,2387020434898041664810073986192,3109858921414632362678089487508,19148892559436573398894741836928149,20690543862242339211343263950509206,3724005349912121789189585638552,309522645611320897482626204,4107742508908418205,295011108088942715088802975,2535609509748491449034037269665,309522645611320900167079074,37045314008291889779876,156867727846910454503139608633998447781,291386101481450518387627176,291386101679666081696847018,2347405144715234071339262284971,295012731672674566862410924,2535592584787124932802786137261,309522645611320896677319854,2337507670653596706381431477424,295010370201160965587342513,1328615238961551985241418645183443440243890,2297893588806168727225953850547,303472260534549017392714933,15578742729772703643040896451089593,2387033729982698209565729756346,36455018197933184128188,1285060426603059688528929517060357298853054,2317670402746496790831940244671,34831632655242214118593,11419293828651806578139780986464561771097101509,2159214077718472558389831406790,35126023839124121130185,32764840562511371801803,297428959638095568348845262,309522645611320887280112847,2179001774795568621825156584656,29518339723916216669393,2535573241236033231804097795282,2535592586705766480249178592473,309518217906306051203831004,11240887867063642683024573263847597223783634142,309522645467170511610942687,309522645467163914541176032,276876482834883922386097379,696981374102832883206426034821534257517796,309522645683378491520423141,3109856503562993133419739550950,3783299521305176813237878625511,28042438110221288936681,27156489905753658496236,227305653569578170133058797,227305653569584767202825454,272040040677724198036313327,2535609509748473419229479867634,2228556849082877147605302121716,1862070986719092325309359887606,156865536980183764192241651472345666808,309522645683378489909810426,2476152119645536931389383808251,67797605706495997293460516603259196676,37192905966481298560270,2535573241531253194588764149007,2317695794469416249623635301648,1274166735480272073760805750426476581229842,3783299521305176784648696468755,206045917742718942024021449646495733012,390023151208452508659740601294537956783275658289467549103781811497,86239034576420326562845653651558541729221404792108,2436561009897618968197820126510,309518217906306064357266736,461828554846816746537981234,1393965405119936693077053932990426079302965,2357324384901914691888170341686,19311171596153290128352630305920313,309522645467199112336872762,62276107467147748232643990811998510291053158996045869745509697,2535573241236033231802486789442,2466275195846841309632995005764,34093618750726335108426,305895130084535885419648333,10304702164990592849198520632841555,454574999820996384031806805,2228556853214911784722152953174,167500902667128020416826783050263827801,170161387157184804940532860442506171740,4143813095423579485,273244834714925284021343582,2218658173032098639815028774239,2080011867345974132072969990744461946951009,10142373488557809100456557798528355,37634727000958949561701,305892768721132865795921257,3763488853161210035830299432299,3119751561396466806824578520429,257529537037775644066321775,2416735832577565334785567102320,555407955725550533873889756378362844353906,2278081712621519810338830161267,2466267943767591090154230519157,23204334450932379557535878146889079,74445774203715787254945616538280203640,3783433726238289540885537297786,27599482034482358162811,2535609513438380730910772794748,696982703330798934589699265315005591983485,32617663014660034663806,374785156793719442013099392,2535592586410672580881959851393,3070240004454149668973682398594,257528946742000473762338180,303470489268775985860318598,135596834322724938003780128137981990279,1045472393785732161168188804388404248712584,1045472393785732161167450934625455866647945,1383073708244919693518825412260563230987660,1393964741398543099841270834990641443771789,309522350535433719547336079,20771653705709708188323414859715985,309520579431856254428026259,10142413177601617588666006243120535,1393966071681293525720833335011433152255388,2822654423304230979103673423261,2337456890013122232409830593951,3466348180898894686956422927777,577178715886279451109385750502753301632419,270826097397773511752160677,19797493857452180447155474391045545,95841326506,631635859755516942799583184777927449515436,24339485793635942417332290862618030,265995560126506514535552431,422248705955250,229723357652873638582654392,309522350535497504375313849,170161711735163212030488837863302501820,1901671769201714720458137408958,2535609513438380704522493203903,2387032521352242679496432883137,2416735833167915194939288622530,2535609513438380717724418381251,309520579395827449620633028,1393954107331098769964994128340561229256138,2535609512847994848568916415947,11151712112846314364934975364545932863846323662,2476167837747515523384649160143,3070244839271966386558696986064,232139585672315835429426641,2436557382677474330519436203476,1546370692859918862853756888927043240728021,2535592584787124941598610724311,2535592584787088910602568504792,2476169039441184532649277724122,302264220284781517201020379,2535609513438380704521687897564,2228552017806835285576793920990,20609434034498828371778074795054560,305893211515041631793321442,272040631477986096472167910,2466271569364566459110237279720,2248773312146818621128288048869790425093618,20771693319789193838515605217482231,20771693319785061695752510596191739,91545703932,302267762492004611255801341,285334240503053958726718975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17970278582707331049421209364572147844204340712967382221315836996182193760283653760041266026216226646545802684751861920356343933360521645186693466137602562818973193254466760758022177424008096415002900919129471793012249092307959506136635329909669197297093689877432883188521411974281322335258874556357779262475419333579773587680181371117114169238673861534498095215653202405149766890158529366473322314611975155024740560981287853969331432700987296950831094425574398164395761597958162881924653056716752905870577513649374543668303254601827924447403512827628290074670849654088039798742025238148698870461163537965120960179014206295488339076598417161840468128048374224624403659918019802841850292110857430171124956524992654472409904394536848292089144178479987286896323374661640389853293909475628300408906127251716468716491593759098303565361853062042120963599658666219086438902768021784955284371189575256047418518938892933648231037720985078814975567563241309988882042627128946319523286432159186491654877319955528465130280515563645216277736840407965957034889956807445825220953049931926195992457363004251022860806766444647781022347296206369688664478969248228371464399698157873600514390948381881989731317489305716735285644090270094402563656158429657999466138561351392092689716837107182257569455398795457079572857728832381796307747561957072961096348820946660201958012707926548786495990065040742060031950903705174591441205090433266594654150621170500106085991927079225272088167731237649175426520339376981620770234138485253622578391043454347746295767311038756409984366763097649806604511616204607745662139095234509889733891280182600406427314152553005920448952955369227822721353218492322168531278984885009725185604381153183406342163071549248002814093521855422001774824388430479955288918864356695434096754721713879830252900165691038293148026642124642651705832209493716322749753963111818575057696235067829906256852600945575628283789716773768820207350535852037583453396745545986294564869451282203261200037511812215492127150483174504388900882141854751768758318056538599667869574624347752949172298506406010629529898459839249776217295186836844551550972624043084114657887098040982923306667906089158306694292825312206642784922276354017282914074574262523619735348660886967152768943361582738599622221544536786696488516967213596630729268447923467179202833677092732119596188059627655428960394262834988126748019628167950930766739165715590598090828606895834188749163061939462405297127496251283610142980129686755209827692730843548211219810871345621099303618748170641794675144508651079946723020323266743169724071432639977106410677139028989346503732963496014931459151915939771819842127333886036655601169173869742472959698710840413583817846394323721901907216398975612646569608998763388073227318748086596970516301121684543138487814481196008461314453270905112864874303123303412110784027083763365496806275568247466345827054187601385094835575946660303152499433342634167784073880002345415756567296805632430571579131929959185813324016157690571401776059713855442229342098471894725764516698975051314605633252363988998855886678592541371270551405344670505648646629937424391676893308331397568184666510904861454018879476506361995083618897153945935593754133757941064856227094375945537458782431177532402914922178733828498613649630521144155642075312899972532553346254035460555135249391280244782793082480740233935790699040518379739117163590413638259426322876699950129773735910452745145771184291547980832567866711499326958471056368739539549844609822162172205014008066627113590479610706073469897353375691151228981061268014921639510016733780992543873064171237626811901317696009156439464406107737009508732886847888741898440702729687826645741884429778064029710889935371642876761032253716040107741650253203127800065658125534629605)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2387033729982914386746694342145,30992779768966032055331598674662914,285334093019179959473772035,2515783127635283298063940064772,3070166259093691409269766526469,374785747035484401603122694,1252388663997044768903163283301146961122824,295005647204103770776638985,74445774203715786664649797383481398797,36749301299813494134287,10304702164990297935546492332054035,284125314881608709078586900,24014927624686742370886763183379990,2337449635720280714297320445465,227304768017763046341252635,272040779520321841877620253,3723878398533872664338930374175,67797524626382444011397843746247808545,264782501767774641478080035,2505882025615091126907235735077,3070196483124643542324197758506,24015373314535170207209913720804908,247858867972308196580267568,20771574459410206982190074934859321,19554610058014967582968714897659450,34388009943404070901308,162184964348604985494857252019271505469,3723878398533602450560311924286,2386999878141017369512365004352,33507511276721658901699567054591553,2387025270896468041701338912324,2535609513438380711118757664325,58491062406781639478676247560183125577,2317695794468947829082900403789,3109856503120181183866148918862,2476177510334736138526879454799,475123491568997776618755665,13381906321692209088226983096428712546957137490,85080734133492976262689068722957358683,460614315662265969858451040,33797822254624552359522,276871759909884328860096099,295005647150023189973276261,22717170368644487329768272528840295,37634727000954654070380,3109912127876189892110710281837,299840317068524611945895534,227305210955804592599897712,9817557829289806056218067437393522,247857539806734889492551285,2386996253282290156061313078903,555392667169343382335576779598782557099641,3882326258719940343936451810939,78432889818080562102233055728447395456,30698553024673011177090,138255290195436806990606803145022510723,304685908918776304995669638,307104350277216629134726792,307104351286161486278301321,232137076789023220387845772,680645826161727554313344410589044968658573,3549205980934084238,3927605124642084495,37783526058003408852624,37340443892473248224913,31436639006588096059028,37783489989615380240021,2387032527107716926675613652632,33208084958790971987611,35569556421802632582812,37045295993893917234847,1901671767873459075158502282912,27156868263103848158881,19960278086147424687383575307228834,442483380261466868974720675,459410703171512495842432676,291384330359841057743476389,308303831273890294772242086,276876482798848542256010919,454574999820961199659194024,264782501767774642820322985,272041074776381591135360682,272040630973543352835118763,309522645611327484350404269,309522645611279105838257838,309522645521233511772427951,308311652477198167364376242,301055737187024657055356595,302264662988605082016061108,454574999820965605759784629,411053227052551430178739896,2931588307957733810748174931641,3525804362961725590651708675770,3367328694677325181649181906619,3525804362518949643505245525694,127621060600771239709948209184481744575,2535602257226753569969767323328,170161873845860643408418250540420437700,2971128636475674098945734383301,162181394238419629127263435800323299014,2535607094700324881042642048711,155537931874327154347719162468929377992,165508034338067274143738734399155345097,4090256657200985375872209491660,8600633083084024112648552952436429,10142234890053606314054211425572558,20284578701906152033814639065142991,7789386226204146541703005213365968,1312287004208619690571254432823024769504977,9087618921352024811390322480584402,1197921552703522932728223795431397799237331,85080896432395979681468193672747456212,85080409565416877166995646704291878613,206050379892671439265848464571390039766,253907698650631607918955630976775788247,10527225900441934384958173226517232792677390040,57163132643667681455728475384666265305,70456386216586847059251190246918002394,77102688553871819059429653044181702367,2052663664323876836022251746954880496637664,555392668548685893131951695983097139042017,15612209517943605191394862202922440310777485026,15612209523925131172426983630989572082039035619,1137445807864647083870656279453923267145172274601891556,9244375313765968602896380110397918853172734368122965006053,2476152119350389041610709866214,37339633152170874705641,276871612173769171545462506,2773168248785530329362929555179,9724170378953137392157761085451192270042699500,226095842306254599969642221,10884048715314325628384766451984207245547149041,2337514925536680037839022495478,1393958759304575370659509454708578983220983,309522350283243140362934008,2535607095586705494857716995833,279289906552890390252820229,3109858921414614328486222698258,1274163412410282578828060271914595150468885,3109858921414632362678088963862,2535592585820304712929216272171,166169078245577788972813620563861215039,696982703574088819461061451322750323267392,2416730997464690779602815686465,1393946128636462205431366037300095572776776,272039155828466208938661726,1236237474771948237645946701200454775748410263541094252,297428959638095568348944237,2268180609716298340578940163955,28272977357811207853460480903059191020468958170580987123562958040511846399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6062792496168437713864576937988705755657201011419589542850406565212979865695416735522146449119889272638462432478830403214232825817250555363700898360033242166600908902951085500283197901734534746534585872697751955252526035396563979540265258106436819605723383098971043837713924310205116128007418822371371311348989292139033772245214990349550427309497329741286968883362274898265373018576482484776959502577172192014035080851710465776383164679202843564118555118214068229115852151632120585528001523142404738540913920775969925146013743230373481888059595496895962269175075882518086751490226442099442558092367125613878431447724315192131078625279048515800279327859287774537120426231519602655263295659886775696021846453767134307811039304525554657398007828236795056448162709366684417630349920296793580852485019950930466878599097214212253831097370776329952531196137513132460227025978904656101635959499789068585943298977469900611301933612877451496873728431264835564549967062042524865164492595740488051819010158649572366416204339460079807338162791048530097853921560607267791719335124944514253542284829459304482049026018474544444952992806273758784857974782010758269361395312867222774046362292905092574368354814845707081057254316404812516995811820268270266746132885094734420991229954886437713681906022691240557238733796673753750495041724072822736195385728740456439401514578986976311603429809061858297186874005613374680146051993650785778052951973723309381091156116966918187719372812694432560607668040071855934188389283903479313162070364738901131088412904347629937404072403988729841091241177624131703800960486383785896414816438335336714829085703216689985283641278766155022497268968287613460685867026338776268056409907982143305325375774492286706650625554022095313371495270043115030600282590079177994418054539299131910519818933226533115120061039850561960518115905424388313081777790750691312119598476096288316657374185657237341643117926389394955811700466003688184560998028552350308404682884476567754757272735978564134226914854633530577351660637022806086309025009518613457865041280374705608930556638796586631708800806943698140107326398191341382146150699262653953382837527593527074089812037381882305208026467914054617840239850596748443563765546838008258451692368820282033126626726971676234127836938452563633162692521077530813184351344254651662097392249519478521550924898825963247631708225365123312378381860048141313318881801418885236438901237404441637498603024809977088640483110832808665643806814406745366087688907330559173125375037643109663026465574702918064720370901206939216572572750386777551127501397026290304449502143822828428738411440546227448914114397926269800375608471146791625368250869557177137366474336187061551384636808498921921137301287205309136839158575481442359898333260941214513649765389936241336526817306605641618965968051475016890962219189974054555656882954632617770437558079410772152691068257537481031957096961337522733700890140709055759180314599826670100231324082605305525484030705137556834924985977221475213579740559317348574627714221748626266055462641071342379697579249013085153228710517713122148110359767476688349667707462048869428086287615882929414073751982153071557267664263662393010686445940669523796195149825825646487332909742540494790260190723251584889742284247569546327253175982781128926596989459374690175480219149230332655962416035841844347960216239085541170077187661189284039226116183659592807420683820086129931801343923948079602173106717704)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766329988464521471265888410109311438298424702648719375,3070244840157428127491186432016,2535592584787124932802786138129,150907894869622587603185731867889738111368883312661,11419337386787721877345768135592088859356174359,168166490329629850858889187626340849692,430393531643407235837728799,2179039255333403841418693580833,19797890041790804217986280237176868,34536502762275232356389,155537363669712743397447774189347936298,374785747035486605189781548,10385851610443466391306522017339440,295010370147117765495494705,461828554846755158048348211,3080127808732633588212000036916,253901135869125508853241911,37783489987422799665210,285340734711847580704872509,308308849382854663074551870,309522645611292308568741951,309522350535486500937537601,232139437521728770345244738,379621450331966117467985987,276871169560024181851691076,165508034357877941549763662685065451589,295005647258153567937763398,160191284663678515975019082395018631240,17201464286141474253042658635290697,302259054493771569484634186,2387033729982698209564119111757,2387033728949644492846276319310,155536227854774942888634960038787553360,696978715322273227605948756215245447370833,2387033729982662174168150743123,91354602577423562093234733380797353001454745426008,232139437827973541247883354,206050461398655715811387715161016571996,3793174016920651210045037746270,1132587337281018326495599367719795971594335,1230603282409491843918266367004386586007648,116070898748993955215153251,150905753736704127701821282953430936052896224909418,19554580372846190014905901355571308,291385954105731089848113263,2416716485041508486718147172464,309522645665377289028507761,2535609513290770771524779251826,20771574470293638699976293981853811,170161387157173929478655296354956351605,227305653569578170133158007,304684285785520993186748537,2535609513438434796092506740859,25151445730569651220407800007071868,2030447760270347919835995936896,83492837505,3842681952546502449131768649858,146232605647891251157237260398805653636,1393966071762472687780312526587237726492805,2079954478262417318041386326150,309521760167611957567559817,309522645521213707139389578,309522350535468914121021581,3070273863084070169973710461070,3763492480380958365525756188815,309522645665370679878850705,20771653702077026978595050094598291,2535602259293131190792571590804,257528946850100063522166934,1257898213499792219662293145752,309522350427345129734838426,10142403199118751949583155377510555,295005499630151179220687004,2228539928253725423486414690462,170161711735163212030488837863839373474,265991427082939928335194279,91354602577429544268510369184872008674293646891176,291384329783294536016402603,2179001772729515266772325406892,85080896392761338715454327031082391726,2693850619857224027070871640240,2179039251643928925887216883889,17850382531872038398223483368839348,23285474029140240649479316111661240,15578683321949887404290549089310906,2416697142818690463012472658107,4090275999424091667344141686974,253902021709162212166834367,3070244840157428127488770414784,291385953727318742602651842,19797969280835569518415182232164547,17850679645947489401656219202361542,3723878398533872686337485445320,3070237586159788581946303748297,3109815400085126236027799640267,285341177433676756256200908,24015403058946036131662312263227597,3783299521305122741461758974159,19148912316906225125729595191335122,295010370147117773816502484,2535592586705838537842411215061,2535602256193555731454431828184,11419337386788614432134644633703704642472384733,3723878398533530359980925163743,3525783811222792113366019250403,28883349732136901950712539292801252,1109328481019049873395005069541,28042221911050895464679,3783299521305104727055732283625,12489626120434094049226979559127368649496860906,1393965406418209002295562893294806182664427,33832029835215788906932443680970988,284124281611710407660214510,299841940742086534714661104,1045415228786829455761797949068030960081137,1045415228137732917650324074786775141325042,75731663524217719672497119274487340461822808748589907410360563,3892315606715947087957032311028,3971543769230211425550576261365,4040868417629307667988055333110,3922026173857911161597739407607,3971543775429326372593704376568,3852701531657929866203388451065,3892315612915062035000160426234,4050771931744475763144120211707,3931929687973079256753804286204,32129238419872409224308235301198077,510165874185390987582451842734663111478814289618127530466738739454,8564041564191484836883591034997231456145348863,1045417887567339584087673761923824240171264,1045404594313766638323340970448673308809473,127614975214273275823576868114226682114,3892315612915062041595351144707,1045417888541014099398050326985730058033412,1045415228705749342203498732358870035994885,8564041548904308061391455853815049676640098566,8564166793420803048093654938728425091928103175,8564041548903658935135530177177711047948409096,574723100131062676027248107208826841140151016480708873,2387033736918908172859996248330,1350402613336522240233946066489203585358094,1045404594313687399278428258183578378344720,302264220284781502168406289,295009779797226828402891027,232140471368281353145555222,2535607087026281187995864275223,8564177683784798918624673400602329491743906073,3723877189607782855722345994523,430406665797251917004544284,299840463885652532904368413,295005647258153567938287902,2505873560772702131741129709857,3525799527258447132141183703330,411048357058066157857315108,8564041554221706822344680990775962739557996840,156867889700095795934810904442861426989,30505942512520507732433790361704750,11330074483727771000319548026841715772445694259,18778556076390728457145327486825172222772779316,2169124849521097465171565713717,3525793483219752968948070619446,89162350132322890733549659933254594159267023034680,2515719046891646965199987906873,15701118576531751539056114727752499781868460346,8564063342928555449361483927105906330954832191,2476177510334664072136748505409,411052931922660649335396674,285332469561573054305704259,82962884888031202947162927147052161703287937823970163528866119,11419364609377968146825804879554119413826328904,1393966071762472661178631184192247465711945,302264220284781517737892170,2535592584787124941610959247691,2535609513438434789491678878038,150907894869629232363822154123395178905048761047388,3070215825937757376390993779038,307607415238895803786696540796118208073830897204123077579794092416649469827427,31879288760580645820773,1017742977359174497359061725482584700300035361186453864,85080734143412214383964900943617300842,1285058431381535315335934931806830628706667,309522645611279106643564908,308310915688428876219193711,31436620943808122165617,232141652104034853771549042,93181256529500320193071226970058096606464763238783,232137519637010374876731776,3763492480381300654490329717121,4708209471102550416735126259227589863053792081779395598742,1862080660191720613992047614359,2337507670653596743769121790361,31436566948994058131868,26714002281350650698141,169494582143972959198101776474941954465,165508034338052763786771932746946189731,162181394198801919911918657419404646825,2466208699761007570070867548590,1065608983126449843043044246157962888101693704470960563,222469064811362123680356791,579274657343784501690655370805927760746330578144090486994442525114,20689959498928633422456391489886651,1901687487893935094991488358844,20689959490466152685153987266943422,8564166791426230838143274624473304208562002369,32026574465197689412034,3763488853161210035821440047555,102317246523476110492938757676778194543122105964998,257527913670236370182445511,299841940201654579430201809,102283647443,1274166735480272054415926547206359570454996,1901701995003986619152696613333,186099789925761307277362402777020766679,3525783811222792086979082361305,127621060630484219685172311939134527963,1393962082942531727809469752223893293111773,70156628368618773996630263210554365191454279801310,1143432118660357440357986791319554726185114709613681120,162181394238416001906830512773964765667,162183098000445252827989659291618384356,730416145228296906974590359208388392578268362245675493,3525793483219698919139366246887,156867727846897155285727877211539642860,301049243086313020036258285,70157654371702553955906098218579770770646611663342,8564145017343892426934394942305363962061167087,259945322245334287285590514,85080734143368687593267697176254224883,30992789678531565876379096182626804,86239034538308701467591607020203508237276247235062,760343313363891992106192396237804159391348605891647993,291384330431837069465754106,309521760167611957566511611,93547479525074178317845304780331628294472409815550,257527470606111626542815743]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 33534930211510397057679167338424142408549541586213569972057876047997690212878576333926968385922313235644207908526572857469293387111551739051138155118722568936982618778701255614957773266001514443997329533506543833630002911814631876952543710628140071954976049987200931807033532605393011354612969964852000792651818941897422625302947078745909123621821458547007278750310790933405531076238115013432835890672894915795634221268285842644396869106609992399648770269383956740014222886767368177105735750980866818598900547533139827292183627184387249224131987991940578893263204970568631695757013912411707037567137484772905463810861274835908270907982712329296978358171716853312571046698318309925562314462179134600881282943975739839451721732193129971570277897343249161877285556518786139824248212330901292367761447347867546383593725872334415844913587353980032556976946967674507365399838427724130994729406220608282265759993136835346696728881909664433075978383291358515935510487830175948477480491114646152695837222331716095201243353111821577146891833240109276554283976642798619402803044400128908744989909992761533520850869143238931690574206891371478690568167214882844779214152986914827862569188901220223451617866620179720527463366047756473216308461655026138450690984612589192761941067928593244769122511280896659391486098556756219801970879285366675985442785537511764977653610130806333139138946695784406880708151930606796941899789192019775908383912386546659016673527062221499844352625619365706157114610964449249843278126195004019436770914822226351681757300964648791123628736562985421499587318369129519196510763274091585992677775572937914350893081755048650231464011190280704220005746275583813680879951371732575185989679395602582850023316517677039416928639828698385020931869542234684472231589071577140547905390605446083775946458216235901498701293666921489884750646511239388376182613455792803399324041174353122363747030240564787679986420887799714020345749304593930408215754074286586246298819521010680508135826320526191958647448111032850684884395846232224907880114710156512605364438300276432934122056420671417342230184963211189204648503719117785604233359504739183133074432105518954096897423423435462600418094004480252544631110673353593494906323612955816611601876569428699527511435488038055777263264664316323988976487844709811906981834670758315881671064374173907371998313683614100521918708165998215008293277857872404456056818459233723582908787686589022772958016461122326936985272265418208348339054384801653097488733291042267227384101535273327429355321676828982857219779578667080273938922670370932352047865345279353394267402788789458109644436481623203609655544631797369850823621128849234128937914082714767821667018038433706902663770815320787345738292835741513057861828024591121599935595192555276409182520889078556692312675371995054968269838624950558257742219205912902892735462160701615038559842265688908090730987294435856955092905039324021763476366507177120154530828470450470221256047093392535848166360208586021953287702085786323785681546332126072558385570714023133468206428665584862190539523307793543715418341187412143915292212708954424461858399172820520590869528725120306179473937682270961467454659764117524243972016186483556204788350463795616237156843371043356832893106096341560867233372942504000631747750340313913342797110730849156473886105755329561017999267508562902616414175958173454664372431797469329783722380649797602128366571251427047572506230387628878119639491078149494004416671395869932057545646042123360742076771440841836162412879209966968950833873842833622079859128017492803779589420859305323305912540366018155237845149930183865522407075583364983424484568579240569502461219720884879455044911381565120768726907713536147193023793695575294704676552985739531561511279452975521494574458770606771528807190090084336383869577564254778637694337556910335275672934823797851028194328)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11419337386788614382577146148751693884979943938,11419370059212750448990713754027893514007747079,1393958760278249887178221021078019966638602,3783299521305122723869572930060,127614975214276902601035712001750800916,22716853391916786698027702912457237,8564145012689565923378682229689880355033717270,1393966071437904593545410573048994940852764,1285033838554094122257387581832923357125155,18256278296236598025810060658612775,30830500685095894815801069962926633,2337507665930563710560560650797,2179001773910124906287098075695,1312285671329393991452745141802250553793076,1285033838635223761880920083193927930223159,4745371913611649502242492536764237973718994343506356922413725725497916,318459167814672997362521692557355454492445552441376352909011781679748619704902,25151356648452781277227803432655431,85080896402656396549126187409244199498,459410260377588336681720395,18422593422227070910214305196627728539778095698,16530282385046878001749,11419337386788614382603744878272767907004947031,25475944474770040463735069931805272,85080896432356078045114555475004660318,37635303532075701672545,206045917960596388938194337033578912355,1393966071032097905252500882256162694634090,170161873905296274027121170022446144119,18986563948293457916916842629175928,193451303023440110635883129,2248670961509706490331322045985120718822021,7601938225276440545330873007948026076234724813181925301034,2535609512109836822241314642732,618759534419423417384926662326857878973088372743248872956063161151,309522645521220304209157022,9220067925817678120273034323798981175496781030680702000038,37548937880144797175763857964144451283595244754170603739367427574814284721,31436512846421143690191,170161630585714130017548000212505598929,1862055270683437321935680576466,6277844124151448780232363071360046105184678628182132562899,6277844124151448758453626325246332962355125790148794817513,18256070345281507152023085996055540,11062329428398716276880192998322806485715786750,763340852240814002868669962637123245463008367242714111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 59664078600869885613804409090243879230515378584364837331729585328296962447723695675010522612904757875167558780038934883012198233883789021732935330756775172399081789691988021997751348741945618667839622880772806664209150278628466967903142200887735975986701156064252966600481996454581701182054025116631711732864171900496898197638741243739304821421369851849032458409915780684070664217878282844060801426191932431513878839278644805188251552931946687958946527311922913995778540397596095938322119270602360906260023178172774735043199974751218228955178001930148064739532854493454220164943878196031275768052820766140211651247526824709816821114452191429672856882854094449310801270028553201001029949176037130707133572418969540499702258805387580146831900656638800546919270315805189781883001455460221694113065797130638811995221252957321971402666091417718734577677421605729435674523608590497402246373920278480676701819088673670018416572462823952300793880183615968105803893822561096755087592260702636551154984573176847884705967531403585937249172899761733161819498779375455287645845336814141066731208560152650858455090639743402285746754280668026477921437425570890965169901254888229886706065532732735419162156440372402465999266751332981192397347812441673504523037767219491662156858630038051340696082973615235903212535654286628725828801660435504847938245955599474664477664830921238096595310679836375223401504964868312560156895014987963005741469377048240089630944654346002324881957382137794247457216177386904793990337632402074073053895740186228070516408798503254859494284344735088609388730947859243346020485534253017740705136299684441605692723371684471015957323943163391869472492349720382962689238378134216691458941988613565641925072527719663324497472239039262082070172462254124383177312246762118421016055926464036416642664850026172360626122333569847509533135817470165881971231486491731474935800829718055302550437616317311355013954891800468507740853785527914983643042397653294258018112359746652956346270357757978795798786303357877343454209631207417106723700774512213372054312142280324170117350427662718235088717683370474381518166041796578771837414887452381612776584693665656780097628421121485438535603442863652847131298209099276759494167288712505053172286572249243167945287645628870555004019427784025941032058018065498982739698328628387579524720818448360615379016935946949186397637663420722239963270758459213708436502828063147772606501427626958127446506471631282768430367184152393932314923089750155037696616761825488808485659968398816213947952946932918726438203553202744508701267887473721885964085532762158519040335818923950741052272952241629888708066975743224486339883197262872653024864531267700040466864319166458709797473878465905822963661722712183027938266732028208564271253275029228865173060874770347634173363923444733181440560586185442585326255475192137959370419179971438956856680286320286512423985802628891157674575509451064853721412341950989828418544945431665146736995506425497989182030764848277306046688138120510)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766338394061456147272171182281046504121654746954374237,36749967916137334840416,309522645665370691153435745,31436620998791220075618,34831578539479455079523,499298908349729660140624996,264786191134557596234947685,247857392611126455057882214,20771653705709708188312414103542887,2535609513881066546688106077288,461828407164722774384024681,374784861591768865961188458,291385805793076000358276203,285340291827831633759870060,20203617472906831516939932925959277,2169098254481609867387779128430,160191284693422927726531352298708737135,146230658279083817792557353573640313968,2535607094258377719380438391921,155537525928989572463237199982736972914,138255290195436806843032850555346099315,2387033736919700929538910526580,3070237586602492414321707228277,3525799527848742913905338260598,2228549596708515042955090205815,3109856503267827205044978916472,15416433952269241792575318232865913,1045399276914926429127296552780604568116346,8276074915343749669611879468178555,10142413177598518121249085675248764,1045415228786829446086997191256831389113469,1045430516531522319109286453182776123923582,85080896432375420562882314983457561727,257528356446190115056688256,85080896392761338567880387636350819457,124236203214690940100156617822187967494631274519682,18421373885451976025779508284618478049950407811,12489898257260267394153936120323303738756766852,5811797840008313565639099139345200149095518897971180313734,2466261898843615327814699457672,37635591797640520965257,26861305925578472135819,871576285513700948363704835213,1045415228137653678605411398568069415869583,2248670961509706489121953486469736703073425,4583707678897616323630459902308471247567559150175874156180404971969683,127620168135115252014418095524299447445,1393962083348219529123186785736290755157144,309522645611285702908026009,139215881770982009018192675461664914747801300704410,2079890907517208277407187772702642121448608,295005499630151183516179617,10127670449136593311019204895258464452118898576031705799842,170161387157184809810617479259624578214,347239639440480535409945506148170223503041106924543394,127329866721650318232640449601635020648441939485761835401909985961292774055129110366330367]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1675136947562290201042493515352413215274406700743096231329149685384956920615642411965576221299780791603203409308832015193520525607765444720342721872611652785993173611295354091763444361298768616456939272692426034655399674639880384207753789194275425866842925778717173873737303912421247925331403441810685127449586370341396415503808968128319072969298991753335137954746285923304440388532168355771477909709242280554198825743128230153366770826327323674552944159950526350917757923032471114022477235794781170836127320987685745524080012211379015979227084811185580722310588150143368885650149754722147071717609437651540185693101375872914059671623997996684449521996536144696068336096021897058495862831361023653589493677924511739705758070295752493870201045336850387077411062757798199146640594094180102084201892493098302787219343141085173088694376070158478703645207605551605807796999236118753930697584879256018035701703415702060673257076733263892239240685893578249766613519474147302511091032296800362962497451119346120796215564150120750494394295900965458259431518314032336194573271146777344868274410787395116343514294432379140249099829848123652059335122705216403763038648777237680215782295086315661710770871245950664002605810202343394494168703418700971772341599266338658122837818117465401936371115762628160706768939813556215543517138373552454485293139950916336597408975551190573933662519362179506023893405395862355901582492470404846478897982784266523215396133222905544320123913561406499773877611933297245881071355335538800905669499967044272950497356543795814183394516043939475296870797106338310906306930032495429192618947284289203282853754756739838968133671242671660011815676870413372306892820595200746592803505101372033054948755206885812913991605727030026323905973123400569189394664859538394314661196236098823873432234833178951084562081537641457306559668003711131817742309029539936871438626421808414231963286485116116917324732318820793813703356411679424969206292296988222484851637379798915962420485024595478142102732089227385966977670378422027071641342073561528308819372300689805064171661540818532589914246067574353978773872302902068433701191922682005646751733321832277310263477558940841668496672750570353142782659641914219811542566861140681378569601590591732969605353907798627463504589324634208147683598576381068632701418447473182683567229712532071412274142041516867840099392654335430216824001131951905107019385981732100379054298487686243753582266759659651086425114290473813260772920295559870728707294853514618108626515222385819281834936362988531466420035989736721126841144384302079404938763538570560495080879023714778587100055211970315820255031265798989750278833582732246082273837537205879406394839237336975701145789804249555266447943708548882847723082893963779653276415660528354818624877029555096529007368821112422045710355441323386350391877575403704732925279991337491815349754804401309201766449412634224539794254132806912586185678276711270201989990393972104892249475200524754094104)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1383055099052919267855436436452613795814928,309522645665370678268042777,766338759660101630313072249908399851528744542880669218,1393962083591657961968578390149843958898213,93546631786379898834076075557344878324497727659569,1393966071032216787391119726156478481964594,20690375466127450329217009193066036,1045472392893256610124430724168982758170256,51428123608940470757882219428974473647418762677604210886844066,51428246052918102012681805713713501760967155134890367796944770,51428246052918102012681805713713501756129532530348260756594618,231612230420775295732539080608278102422693928146192851970452132706985169428443,10884005153190320713434165346983912170620526558,3525783811222792113367361429471,51428246220538455593626779375911992539093774286691820025192434,855679834650123505249703008169445347502131847730813836314081913797110410443323894689520962093666665701375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 13212974945890214939400897766692003852589931333587042783551577389659841331416679275256799330572601638138940666266452005081782865788307966895445739125317003068606836175604405159045330733264272655923228167636484128494727622878926919172754831957193287436127512142474543045606369509354824657573720526564593709446007955572841770824123209608138205468603238268801435112270241591787779424749126899917680943155323377410158217032048682430526840880815772615511536004433834689743929903447782842413595169916022683664922049944349101442624868840633882826177327685572254350772202726024777451864337264881692437174836355910677773728347841146018128546570432029212410215411864954483451460447704556790276820390555787491809997456532813570892828561024923340782527977705146970332483285806181802787441700027912200420911272789445644472535752490715796429463885645457773501049561204036706214678378634830971191889103491722957433265532128547467424455007089856905377753115652249996072953925122705712482754866225307934180291123125801347923739677226800101721111959824248929736356827402732480130679315988148483622057198156787463693485171904425940121524409989544822211278072109563237779123261592978420193276701041146951587333732534064398049796595211936027765226581710081088457449685279336608505507241843608944739707800809561669030899014699442900547332149807895474882816496226391533691655553780710362158737539029480112274836191447358907977394070370537404876439863742801348862456415246246886214080704397968978911270941126526773178678433597842567326596502214562525263975466497978040527892605035128417656381896433984489863115582926986813532887749399065596868016601909569394390602322421264140723857891832429412147463074275339603229607251647749525271433151149099749758398576794775929222343533519326197838634282370074199286658782389263662481433131484422335639099087505441725441684354518403914409750607260821516095174639295190658300962731874787452991479353432499509869889992712337198763058479393651469511759115842848933451547019122251640168245566011275896262740370693667907004941820433683172618524961654743301388225535877768139937774849023718312782913596403516988448586974585181535942283503814381361426430407106238383767913657511820116040406885741292861450129458816010851167049879222745277442051203244243552850948314851064569169572396702772148024771050823718214820451817377755882275468989931087449036549015952399882657550616467921024130707595161621363955606421378142229474728326588580928171016450601755400667716128179948408825723695226463307324463624883926400243363575453312364789182622999575101946761914545861449497146425431839784557220286208235815781817533115229008720638120826513022822923412433406757837546599231792070803927749988859950732492375353081870882170719538889010944406041236758996608042796023241516139227346391495117927480418731245950212719088501245)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30507200387757775583611032619196480,309522645611318701143826667,286550102550648480237822188,2476177510334555939558418129133,25231872200905842596323598260543750,2387034943336042646653680754971,301054999299234111460876572,270827720116710870238634269,232140618563709448882528573,18986355939303434069415758684758364,155536227854777360888154419647360278883,309522350427358332196889033,1733309506597703723539610968523,1393924195563146236072716337089441923637709,2248670961509864946656350574660313175957973,303474179122051077823406550,295011107998866309462499799,286547594045691218167341528,307100955878227854523048410,276871759909884330202276316,2535573241235889101223127458269,3525793483662492838916586086879,336095397918854265183117793,24339961226686310358480019850043876,166173459780896683451999504693614682597,70455412472758985807693058785398694374,309521760131525973862293992,295005499630151179220853226,295005499630151179220656621,1546370693509470987077466575958852003045870,85080734143396498348309954738367799791,379621155166037741365797360,15416493386689754300513593473180147,170156762153704371568269322944962142710,25477222188486942923629927127130616,1393966071032097905252058160389597572375037,2525695111463303382172450365950,70156806839923882990356292792444952942310613721599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2721034365210190380437857853922757621334066658843128074284253334276561436311651688060689521147224509619666629980487700708142153470036651131535082067553585799050274538222818668050321324912086028690519099116439269520135784115995429499949828561800284101457899958020333274780225150555028318861624714805158300528464790044055139052096929599079667480042900155184326296983340255755968516459761789432471377503509935396071139083257021548008984989323188566798656869449793667401110414195847292455292962405573981660500193063691934797664383370884148637859257537394971783836179263404652388013016133582206079181269351215767373882900634518658513952852277091513915863909003980918838503675280970142404723167357062664520248633265520602688231505630131904079203201166250971039118052298013827085288340431744036474013571429355717918394990490735604099654311094394698168761631930485394955190639623129879019890941413660265979165028329841588822079136927951958158917397025485857789927233813736331511493863012399480052983728078135671630421736404967781116016494150941404996473291851651755572118667941878819676454094619877762051828104307900807199986047628945281991901512992574637233526331185341992576855127467060024603476595921873100944307876955977018309886688956159559805442320760399650748945453768005385398102740693733041803570116190538835582619150614046688169489405137541953972719884750366841392286504524260144664695600252204879305518089442294251314556109031507259585887816109596098873852749588409058601543156401125871905924391012997311857295334133458991887073334186753663584441615934266312161837705411124850225631433385621004447498031877615923929438849319119172859189466935249306811457769799448252653504778340460745914598526220330935300638275226688099565183675810205157703275766027362876763894201490056175774636902829728324683045051325615398239657972063757561478177721464688648630039159363728054750937527390075482796378764228479619395164373563718288293156051590881414904547611292648563318054538158151404659197986648644850826664220157000690684814257356570439208909570291098425281962392123038464856312084717485142975779025450587119030919080112771165100939627413747905181609994264113029109156545423880183166845203915129766594808196498171019614063656921325194936361224979180915712975892853535777552761833585730789703157380968893650777395596774440103715981855032204187325865333249180845964599155772718816384474270790931769097172405621310440337087748355335709532856478689890333227905998594257097234327597160958986518883837427912590517016872876213199850720764012254510724742225964860305037767621219966800332752789346375463434948081029299545101165291966281808478511638563843852561946897101318274756699117411046599229691913026128327936316192596723456328239322582510496555123598011718352959900712527062099059247197285094215627771718521805207469849784422464151665856816990746616776475358485525841926097811360295458104548152227845902483075184574200396924391331294433691991341406757061998225487658276118164161808)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20203617475326897378009158395109892,20771089130090864931258857451463173,24339961177118580614634365438304774,37783526007417282208264,307100218206544119268909577,20690494353107233696700559842615822,302263925118853128750178832,307100218206544118195167762,76738991254134389039796247067680256345210323833075318873891362,301058836564314606005330467,2535609513290716609567498674724,5567650274504257577395517707626861508035956093824555323169752472101428,305893801954967178574832182,3723878398533872699523302990391,309522350373271147880817218,3723877189607710771740029985348,85080896392761338567880387637424726597,588075060921531483399199931770689956389448,2416739461273719764912671171145,10142403245062212829662548412047946,30586903716127367748288533996118603,80427868042647220530197195795442475606,170161387127454901184515869781843255953,10304702164989264179208858186850967,6277775265501359892599523869350269163451300119968996434596,232139436386788674066752165,301049243176385011509764775,15578742752744655471068462803067563,156867484299498982837296319194938221229,1230602618687999219108479152696937492259503,2525701150631444534560380756656,295011107998866315905245875,1045421876549520001759171447147550585922228,304677644092602646525289141,24339961177120203982164851285926584,2476164204180808097878546817721,20122418503805838874157909256446650,10385831803403870842890248682513086,19797969280834093634738913020617407,2159214077718256376809477120704,2608821130959529368580968495391678189575898640693039251356774705264303996530369220,3525783811222792075985041007301,232137075798055372184134342,2476177509301538271429877998283,2535592584787088871020418605773,155536227854774942888544888046240146126,18256278320419099347183525222589136,3723878399419406447471489753815,36749283285416058594009,2228539928253491229706305446619,227305653569562776970371804,162183666115914681584691928581572010717,309522645665370679878853342,308303831273901293109584608,3109856503562993133414639051490,166173459780907564964967657078699664103,30830530399284500837738257286865642,37635411631660360901355,23204007592447390921342438517285613,25232248552812557963737163645887216,2535607091896960275367265739506,5709682305021128763554418481198096366590894837,2416734624242149623488997401337,20771713137706022620371765767971578,696982703330798934589404045295049274860284,309522645665315703492354813,10385792145795528748373012304929534,22717259503954093588206726867985153,3070159005391055660314035692290,2337507670653596796545680417541,154872667908280402805104934551107150599,85080734143383199721572292067951682312,85080409565408413800796561580231369483,257528799168047884085928716,2535607087026281152786527036174,1393924195563146219147458903825962713260815,2525629821499131894841713500944,2535592584787124932801980834577,232141652212086035491201810,2515763781869951747092836786963,1862087914927247936883016475413,305894244748919932557599511,2941491830782053207821417980696,23204334450932379989894637319299865,309522350517454505678578458,304684285785520988619186971,276872350151616285113721628,232141652212138812049335069,232140471296223737095267102,232140471224095774313161503,19148496369050663838468216095908640,19148496369051549390322921769411361,19148496369051549390270145211278114,19067366733056565541563028217406243,15578752650219602876309153001120548,19148496369051549282183754154386213,275659882268902548737270566,34535439787401395217191,34535655960183509001000,232139881090491989481661225,30107680711777067639594,291379459914890260707156779,232140471224161745010828076,232139881036442175408579373,291386101679608872731812654,291379459914956231404823343,284125905177403645358383920,291386101247263308504245041,291386101787695263788704562,232141652103999644434309939,247858130048466844135072564,232136929016888057851683637,232141356848038860350169910,232141356775963674126197559,232138995484587469735076664,284125904961230863244600121,2535607087026281152786527036218,232136929088963244075655995,247858129832294062021288764,232141651671449569433363261,19554471397849644947996303708005184,19148496367843361548555433010406209,93546855044315599650320927039564344106018644828994,475136182460442759760323400,484807589017359793157972809,479971885738901276459148107,2169098254481609845396737532748,166172485670591416561054809473175429965,291386101481450489127510862,166172810664572085596799311810810749775,10527225900441934384947292303790827762112406352,37192905966481294402385,155537931577180436718400016866520474452,156865536980183762863949772864917742421,127621060600761567122745599630171841366,11330139817942382129306217776968309190312731479,11151712112846314364934975364545932863573762904,146230658279074145205246684014941971289,19067366730638566166198817048109915,160191121988451415857702555994817962844,146230658288971620890539735061271815005,160188606969660561279592498860156920671,1901698369406867165797894464352,16633477576990554415985973850940257,160191284663678515975019053803954938722,160191121988451413348621129185427333987,2525681811507679491046239511396,1285061752747723135504578959403377468253029,149554783003381232082518597138470282086,19554471382127853062145411762234215,170160738060650326442367500825853829992,162181799926230619121082458471507829609,1361289658724949391381285926485934153802604,2327604149305917625493532058478,232141652103999644434309999,1901694740858520934814718501744,232140471224124361615483761,10527225878509347926051091508360109577377031026,19554570417335571225578017457054579,17282514677053410013820765561299828,19797533475160657814053705651463029,160191121988442949982440111243145913206,156867484091520222305033430161469875063,34978161645170424456056,2387034943336042589456795313017,18986355939303433889258554485252988,15416493386690197022331776322151294,232135009168210983774364543,27451890063097732703105,304684285785520993182589826,2525695109101831875172808467331,2525695109101831875173613773700,170161711160691333218178080950634685321,20122418465115489703475776383099786,164175236232097002936619146390743819147,3119760032732722245079463240588,11330107178752272332156403765509702805257986957,15577900838654786720336648629003150,127614488228432588200567603598845354895,127614163531601055678312773031934698384,1128489725652601117975966919561497952188908812475802513,9318147621066057212337441963426182932530959131411150119826,493270070439323704448000915,473927257325489637652702100,479971886423562783526232981,470300479866645750128583574,489643292980479816923882391,493270070511390095652692888,478762960676014545556218777,484807589774087691429749658,470300479938712141333275547,475136183217170658032100252,3922026174300831204135430169501,62276107688646360788797291378916106859656649901971512473723806,1045415230003843352996321075293932646802335,15577940457572337426774320805454752,127612865457386421971531758788262634401,15577940472081513693895267054527394,127611729563209572565275752648602166179,127616029879760787607634872989960807332,1045415227001749592192094761126699240563621,8564041556880811969901554489672825284503675815,1851263690213724078240344193877598519567273,127614163670250338012240014369685283754,127616029850039345594143042645309072299,127614163452362010765636554326209242028,127616192158830149749253019072460202926,127615705321573701272928588130626446256,127614975214273275823504801724095734705,127614487970920505485937615154801189810,9220067906450640319957992560607993920520423635627527283636,1125496570611650429681804161941666457480579656724161462,127613190015554162245758587489891787703,9342667549354536019291272486007612200623694487225797223373,574732601274471323885123275316276327865635216873726926,1137523270439758151420258140726912126762348082235057112,127612865378147377058819493693332169689,1393966070545310197842390874564317914604507,165508439986249675770590333693910328287,1355839822887437019949258499388484027491299,20528284587834667214339868825658342,4090275999424091673941211456487,127614163769315770942289491918337090536,127614488287874265662590552745855296489,208713946784002256839533280177427555307,2535592584787124941613913383916,2226935420860184514475855400867840923935727,3109834742898240070094595466225,10385851581423638838244436716856310,249915471938316951766028972818628387831,274490611761449387114373332245171971067,9220067906450640319957992560607993920520279502844312462332,2416735827854622320783062639614,10437973916328519295567635906889042512610075647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1366886886435987178282510948298229363136564173256002056446366704390806871252400262661040475459040622873476824218340878301927802272003695421099177284552198377788943807953156455615349936252350364225268392437089963784229241035644010438273384806805928409804640819272562034969835233428415894626785421675408411197907105592164166505499048113053489736748058876692422691692237597196414818236647444480798426658943187529359760003545735296736128196733697810958927715194159976372952945176653132439635396717185666360138658472670477419031357306713799971981344855238899771843123149550496766671696078855912132256396095978401214188574070689471065788948078442365527897930509838965231453690360914392238316928146289106254880248016740318400687238853325409573814988279994616145309276131282672070658803762701920335358226785532372397155881115646268474377788050247402468324274503579772234450149785785410189263872324465907495020448512012120773848738665501916536694448520329465433522619698263730675960328239742810151843649208337251473907574933388203340906124016405141458220087998057984432889336054496591684900913306694326148957923934235238491701520963008472240127169939427286983670484273220155666537798582819005402193384451251076763132269486802836983043540172129316592302736822314192411777972130587260148371852442203818912086122916313232673655342214698319965633279891484197266133940187972306794961088288002388622147674659385868610327639827964952920194359875978170523656264896747400082161005333818282425904393888261185397373501901609585783219592937999089311272720344290066668754291341594986706610480910495741395636716022565915836396295197779739604525720251089856236928510248737560573958569311169004434018558756466473342566430557631540768482759649907835629672865221918090489552412389028441618054744951419714197895672980235284726508743829479148686205221244381474661286506597313880158526972476343822829030734700091895128753618079686834469915806466986864270039875581171531187414524125091182532678417891560114777061029113439090979315900357298770372833466373426977516348384314032567023132176102671424920796986011009974129827362505263602968584927036541469345086709397324026098671025771892744185382840533093543395008384746942158139086928897828427855156000125931202184387039772630530733952710657764283891640558461533816502241937081847841777742552306017909538188075726286038752618211955725967799093738286990542635398617238189411478646830046770112812696892300831933672093015574242591226405391796820217415375314161876734128249108261818736449685209384866960751137982323908791383552995513102487861888908359499585137039889778402155234456063053375847359649026835659455732479719758216311035958575937338174353184991060800220652441057189502501769007283194245987328019251564050766139341934830580063311148789115510588961454762446340872876174292313845738946187371974971390469495614680189796831497781328962576430984714698680384082538310177454777846915282685893849052456838913957357224576805075489386466627217822421870102917386833293366067286325760867676124080145967510814634360342308557465138138263993032553512503504579923215009310011942617208322658190287428226908996423900734619414771209163284434593215435698091769376317612811623226509644415834875633363182185463863576774467551179410452366795872044051289739709667225454870066512672928980966731154796756186943476671818843543014340070405324049654739918270790544552646357054586470375887800247674665242314011914802639163719894615791068571427817764634881317961683010563114543281790423939535145799337577014753819871278892885470348796578737396559935083760892307646754323357132934412041365051946464579831656956525079987071130572425475488195846252754555021194483312185613153080256659965823613178147740418083616000285912265784713597640270103541149981035735335173022627109188082752195949589442134757146381841382946722376832579758515674746456598953293811987533905816858657776)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [82218031609713181866742317763983720404512853599234,160191203236936909938843096685282206723,160187552234835107488025829386407519237,942914093929354585170684347232398487802884969391891475,2387025271191850134064002114581,6277676487720903706258320654127573740500791587901095060503,939920938442122170320848718506489311383353746776007706,51426725787409643161668160139751444365012240604506265536996387,93547167004264663568892820708199749392615880303663,2347385801311392010981060584496,10142294260395147136065585011696690,4543804501660824444815410620572725,170161711527161480136567683631191958596,295012731564574978445976648,17769292516004859024898828516992074,144901105754826006109971062850874385483,2535573241236033231803560535117,309522350427393520863945818,77103905656923706592079835640368342109,170161792290321280915913027745988224095,51427510538870490343485862644449096204365575609245757292717155,127614488089768795952467535344506643557,1110809266771762682453641791405649229653095,93546855044315598919896670435201166447038215234665,2535602258554324582348026291306,2535592586705766480248910161003,1393946130583821155288763442581584533562487,2426653862805210472367416288378,4576211425201857661,93547256474062061469320379119990485012100666500222,232140616978440181561402495,170161387127454901184515871980866512002,309522645665364093011076227,2535609513290716693142194070661,2535592584787070889605378647175,76740609760987851803560341701909681418725053524543965073187981,443704111907190299489739918,2476107384224384182161173718160,30992789678531565426005931521189010,1611704907308857890081905914276365579068563,679644808899445505053163782669294617680170421609442779675434427540,160188606969660561279592536243552265365,309522350517454505409946774,309522645521207120807568535,165508683494020462136343461355526825113,3783299521305050683868794791066,2317687327707719158852453016731,2535609513290716679936242853020,297431321127621364546643102,36749175161640532419744,19797533476369583633666135802913953,2436561008569273250905637692579,10616428886552806591494512167110823611964236965,3070215825937757376390993585319,309520579431856258723259561,696982703330590918345087158075689385370801,304677643065920479614215364,766338759660123413038962654765652987352476658760459496,2149287585451821041273694201066,1393964742047649535427101728661033808045293,160188606969660563050570001928821286130,33945864616762796942582,308313128739189973910889721,36750202129710532732154,2466261898843615327806377960699,2525689065358411654156267824380,31879811257309774587133,6277757306569508012089242643669332618136872959652671038718,302267762221753456221332735,766329988464521471264590316082796528741613784175781120,287759176754973586400716033,276876482852898336198141186,284125610047548080298370307,280504588657459513487664388,276871169560024179972154629,461828406966557793710744838,3763488853160849721467804198151,3070233959382329738054484141320,3763492480381408760679576806666,2228549599512852503118748755211,2109703731620454446423601915150,421299389226349899766413815344852699092510471282490682224443434255,421297581519255537004242836098675675574922519879848900454084027664,9817854985674709519345596144854289,33507134947786305012396238086382866,51428246226524766567775773201371546456880765447683373146613011,5567650274504257577401731186035266840237828909227567108559279786075412,70157788241512612778945712318881369633724371543317,318459610712833174875606505785116966500964189537724517987887537263708178523414,301056917940763960295826712,276875892503018385898579225,2486041130340668893880459797788,1361294976529536858080047013021757680985373,2773053392567967126222205527326,1377619888780327749116352601582060596897057,23204037341696174039784774274164003,691536856231860154286297341609638661760293,2990994923619346664105025152295,3070244839714706269717056496936,2080014540567569833150925644613477519566121,15254214270175963456093280316826924,137389718092242484092017103567390354824718275880238,3070159005391055660314035791151,927948316984571254773855734492373895525141450774947120,70154933403088011342647488109593751670482595784006,3801447146244121928,2505894113692605609086530790729,499301269460948690666628426,84575241884386138639855696992425690012784971163094594630755661,3783299521305122719464814519631,31731660751601301824850,309522645683327904588473683,10385851610444499336897261821273428,1901694740858665034627885835605,232140471170105378160518487,1274162083182286819300072355935505721861464,15416433952269241792575319038174554,156867484329234935945426469988495009118,33945864616762796942689,232138995484598483105621346,309520579377813059704038790,2179000564984305291657923143069,51428074545123303199783726110456885242476271671920685252650440,51428074521178060373754212698607712943252690677877886468531672,28272882986481751846984586253729710147380189374882885323476757743542773247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44564315869512456613829780590221010703535312560918079739897446224494948347943106909795130883281891867864291697379367105393332026002628060767360618285881403380499615216429411467064696971021375616740407660232763121634747781933466510705830570925158857273025870763994094565259820721544320955197410222679833240454858059463877158003857370022027663976354449728713422746413221743512407965846920629601048462012404180455448161104839976439160955367774375126915245787448679703078688762444324181315927192520914115071102015372019464070533988587067536202762199238217260740462423573064379718428718875270915241383190901175948337245749916956241322408761833056437460870688887920093896166424704790438171105150407944732265320794430371857373193567333411697072710363318232894507824716620870895012779351362875076298485774382656782409688682392733479520546650694646916875482040089946596298756428226397623481273018835483243481989177372725285166639234488206069959691952045726644347914552856743948090162543293033639767382362857278401393434871373669064560822788203503429760203594738827937563005441493628430070446569028921946088368535714654827924508461261818999071691020635363747701295077850110668118251266733637805879062456841713630876714502498759458523344523076688497231855927904232775756952656080790994952682710806708591102463201727663915779808787803471182998127044616816878342893408940899444608392465127138890656416654609327928047149043874146979427643675640221751578650099417466213443691945234175508825521971704553829879821033999354472577885378995495133714919855754807423115687459106639453360440715018666629185850697393001018546763166347134500190441367976689118825364282542192101994545794068233312170265815047439112766849478643968542399526073210367249761726324421699714317915988282044171450498800671629516855650299848177817605280154627778127839164819889647063706559702889928945388669856164708443490713589641074081704102589994265466223967528340149424573823906693421828503301334321423784700887389047827930674797620046942855208903939768701557800865644332661051751712582758897819096244808753835444875419658972517224362044163907617057885311083439559325805219493719643870502996137820373384016522275648493533163261833632680962466630818016882326437553704649728401470796688426554070917958805489291841463205101601235366528283277343091785225611669253053764176297234721147506536142177112074663282023391608986368095351012351946973707877566937819245047190217923378371575760687742581352152672265300337535692231664038290866360242795448738234476604348572627834016016737519398819162354442162868815880964486267453400249037913898415056099674996932208960882295941880946600324918538456969917058657663325652117743082419177287327383972406269161913819121423984944239216366571591383181340078232489361717491949617362634150968427971734845816340844364881125919416966467018204570348646054663876504747788409744357493347243867633090745338757387680937700191081747413711698123807699993416389984785042144760987892396971057869030777553070621218673434489980436710822170490855304642187948670380279335544209065091446777164759541092453913395130725427139188284827715556891740968946144663199555329548048166545326468743689763444144132312261014683341492203443077387010618366896760001541130620051338736898662481325638193199951577273836486373896392080336755021656337289867322271392721949975837564101371402987248448059884621005137)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2476109802076077461209436988932,2466275196732194972976966968847,1897311298298370045135660531695792001316669638112930181615317501762252640837609002,344690662761939840326512612600422123830793785530823679069018379057481577702968,626988664610119987074332184724825744333486241273036714386203649684,766338027124994652643221213996288976267258500522223278,276872350151616307126085296,3723869935610197326985517901489,180778902095102863249432230046055278258,36750364191117461694133,20040922390404477859130102515771071,232140471296223759107630784,81091264709727376477944521111415105220,127616111039120646293735596204761294533,127613189896675646419822737164685420231,282920816586847323932337865,305893801954967178574833356,24339961197672090489566136931362509,170161711735163219262152992901077935822,170161711675738470008826186249256576719,2387028900330870629520073467601,309521760077504773130823389,301056327482821820817909470,766340586804528537994222058270374406341852527374116649,1393962080102598188069834418054717667026731,2831169084378929706235390841396615404498962513984790133242757877257095275965359927,301054556253070959705073484,766340586804724547283789845268192769783397566425376690,6277841128438467639435368601408563568895812572333078259644,17282514677053410013820765561759677,28272141490852386039602535499523127634385670127756920834330967770911254498,766340586849429483520395056844157072209353546973620207,20203548144637706665039233495869428,1137492581448056649430685499247645241765424133618673655,170161387157173930069149284901900658681,927968417449535598626222736954850798484092868028508159]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15991896195563028483409213938669845091852103120476574186237199013216067153917966762609407158176425455798933876345058453524487405777712280064083346960770235276196098321654420273272013519342598111159946173452495270505413217724890860271424169295300142817812578425656707450071411726914804677280192006388875200398959308562503035084789568182480033717605508287247702447212375110343031402592374869817709007105019653064067427851951233065625033682074470303661937547661168105555589458673043414617270674291847980298149072468175764626724389055114551879478976585835096821623058788774200864962461823501423289977210743742920536759286179045334598154135064048912944910224803545468833568906699478461263409250484630371983537728758217987460226837996014784616870087128615615492543026855705543197858975355664666737556122832371540561373401408027884742803361799028413963562957475265606248977982145813231608101471441678687253226713801437441017436899987823132101875859057566893542569276940865277717846641235034434137526884885461820773592316379940324733940969892676760177343884410653503259922481558900169599656652982348571759192332151671343697944261603262355220588082058954099081397866511251463943168308457506192688100629033859531259192845027198931305368496151549162551012644963265292061397768807684663423907621943583953071592755388100999395061404448290021544261933726028115370860228483636127154975036263623687633245479225918303842273602362949730503983091782847056853614321127907820039065602544972078466651624974857578103682596575240931876805237033218266427747120712921359472869703752004268600508054882455224953809893394618633199312504171512550965559935003357794150598271079761609492580992232118671280671925001440208710309803746182589592192743584021846041735479755981987355996186062262459532132395856751395215035693023177778591198366960414634272655154612037774245000527402088193369693185496241452550718876589359181765210050894664821867519322729666846186914586712437571936337661485674835392144902974600177624442729713626512650874506572069839173043046595724551006685115128296561416470419985845028914521464628125873227519259505784030861422111244224419229378292715534540079396851552847609499226279663753821035302485897648431475669203877500626581880109241078121861842695905134509159515401972172065913495493384727560966662173033299424529636876677034113949601882635691267771237636412759998332075205973794104093143602000737882628448606258087649135078619181206186457808238492716891262811164237345123079065716009821588147497096885899983727958181763468595544202325315379228481958351551963933027531812883258365644193297531490328176168626818973977149201146442055128662446125111927859308381044271690918766359057182373002330827000692649813022355767991770104922196112878292686549662123656990496655302634834518258832195124340353068378379523962318133624676317620092830354686090273041081908465951325052701196343796964948)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93547434912662175048122809847457813274151919855648,2588363884236639939532600448763585185827443867781717259747497702205485,34536232493511633545262,2476164203885642158507863910447,1045417888541123042958391472667539313535031,160191040858812998741939433396422191160,1377618558740758251260843593342763967457337,2416730997464690779610332047418,232140471224124361615484988,20771693319792293486003939354617920,170161874024150609417897127911006152770,170161711517222899349769894166601410629,27452034149688306280520,10884075913310933051335554579268729427111323726,291386101481450489127512144,2387026481888719408321318103121,305895277352188717333227602,165508034338052763787078203909886453843,15578752659892632746753076316088405,20771693319792292891519984127191128,20203666995345729974527075442239578,301058098604442271745058907,6277865080990987383078596149045553665649576454758759442528,2317690958323325861345359833185,309522645683363088961087586,170161387157184810844229640143780194404,309522645683385090199988326,766339125392388233060814461576395689101772027098572906,2505873561363520493809108527211,2535592584787124941598073858157,20771713137713253834120651922745455,2317700629729882789383269001328,1065633463234273643274803904032114844185176068890110066,2466254644403037800105506777203,170161387157173930216705258279583885428,162184396074659886977672723665241778294,127611080407234622579482164292705462392,8564166795415375366992430854145365789535316089,301056475002731210129549435,18580796878912343854659841780230268,31436620992189586909309,1125496570611650429681560773026423375539460013047949439,2387030109404047977767654926464,37635411622863194138759,680641837828534723941344348956077952313483,232140618005263095088588940,36159077547030301649037,18580588895314337353836856132774030,276875449727126210991499407,170159764049362128217023424203123370165,11419370053896001111412327219179936769216882882,24849212331798897208418521006106304753167812156096410268953100892811733230,152214456177241998339687957629685999942,93546319575948448714556756430615792022700311226827,350531041685647932581923559582047565389141483581384674936989133270,37635807906655520172503,152214456147506048331223300772145932763,15057492331198511899160566209785502191609209100385990273733985230243585090225951779327]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 252580376872115366787596626757075588168817577084942026927644794097901602753961285091030375389872391530218698008554360198224615618319581605483415155013973612027964606764998082405172088988660213486419207095133243724576815514216799083049870440911241959441108753623019909660402493529038846647385317200123785821898391933302086157345295844727949179472246021526289172915797727855274188363821839944504202370765134369971497836517743150971467861483124818903823822132926111259872711180435795039001982239934544153250845398901866376587621366666917558125148224529366136885239244589890350775328861305821409100845697832643204706301509979361337325532611551795388991911866906534897737851996066793708037595639717632155613357018817870878628726539433023420529464884841063975774082054493506436440624152777958074826388841909954307472258910657049598390487449010448256215098041054627671222576168314409302515957911674331609035623082783484555576069435496001820879851741207529777840544796414681651122280769504086721455630633998936948982973601409205465704457646404827520178159157703112003332586345911434397868467845554089654235483567383065056446877381753731308530163208162189633156876318876345025771081052253515132507763361453307027353793919825421275882115378623404697994252115323444948844165385544887520616329973280647560267326148024919056470950907685565316475531049639435215145042927553911207144858410116151111272104553338734339512646187687089968223013838253818968197661783696959232329072554723401319892735763357272337443716145406104786538029267561630183977194873962811312181403826304529634433200934189367562511695141638681013674484939810900348131444914910907205059739707635981371898368765875641812380645733132632438803817696697085857244193112785353450741856296604025714734082107167774523487946855035778389598577832337112426671138473955493302709639383098758607513914230229029339246633573524837444561619266940163157125965319545814559406405917082390220743157572971823034889280960058978386247610644181730556775494723707012404704216456042934862865932197923927758895634142729053697563881732371835235556217077151964244038526361697043413274175947713527219697648405148819575008757401934102519899812950873933883216615278137690560722208323782258840594594430028279558049929806242648650213136162513557278119501875878266882615580042087845033204730973988076136622714004209712124283574996176232128741502809457574221587816213510819845607614376994356834895339805985224061072166961408416873448954631446859751816759185495369412528964655687730562403935251675203265496480182301849478877656232258090273928376352807349527460822052873734823370348198014800942283244653439579807804852111283391018578458448669718026146420426228864868080324166638490023576593404217159228733650301019001764332959292105985166189389903446009610471279846216412325271750339379889581544304986458818909561842811325464252533384429667319966618167048160792042445537814469056632193756940666245573030621300594660316412991641016793324197292976286707138412450971209851452534907802960208584973649940)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93546319690288640911975219817801275348015551654564,252568897931919159744657111825641810612,17201464286145606377764962173070174,93546319575947119405302574037276107313590832507824,51426725805370403184201932311864972638081811433411325593955250,766331451438062435103401201896510372317436812371209171,295013469470373315278416853,4697649649035511989969919187560049959139655598071455817221933134289432212500096100238728661893395100172856319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 510597617797125326739950410844303826295746962329835396715237282450959752519208479335366434019787931838219187084872904220440803647251195781417364832564950188328918082374351634254494437067750680737955086182711353034105504752774402088147946881756998755042561080034366991244977523596195226480523124810471058225407382772486664695427736642839070468696151610362246142247847513249629839504621834964133027928191098823740155308127499233997353268642047405775062533468928212884274924582866241011061296835869254006155875180673216719319523223455522954963307495327471116479132170996046562316594163283021131285545429756777334527391818997282636147267877903592671892457244509295568137077931172119872050674107891998971341141738718358515576908909342866041746201631031801205221320218031367024245311724360836271632572897221665284703237787576057695469034478606385581966594738446057309855760234731336067561503081755532476105382872244121208820866051329344039067413069380274524978385295893560042124590536306138551386459087709246065941542643548983595395384452318226349076098986938262387075699433350170004061262696386812372367886161469994849738860623792902564638019680482087866854014629671695505728045621460740205064876243493479843463250494080381421106643919158730917789260623223019053055660316425717908157029171723415229141579247570089339470096483484163318171729077292717782670996438152459644792397142429179428567652627576469179914685365069596756602379650156957156174680493499797722347214134967295868503045555858009203280234078712030793447447212251264164771143705757406025909715546389873180022607245788862548001812010258036497144606181503262873650355524787218664391604710670292118176569053493778721594704669426576362104489293349859142561924280522172575828917766386825516934555780122916036844651626810317721295752873154375971221138683840965642927928005883113149745008226259726470614935431070165736728638991923561195653387682200436963866953349716712262923368248593778646288381286238759349575658826826480923894614589855014530171031279674313680837697945909469559386939885289565931826013850496701372441321985088698668145841422437065972834613415649184664343010427580285139145306039027393313469525482383833042186612346286635426772825012961490740203824386076581368097899450766936430294486619360069206632275727752525303245804606430234962920315244265053881056682978789960681044660591683021547587141422528481484944892110109697015602127844487707504057845566386794581833930386374267413541267558720576514051285371860615839605385176804445416205388048764151387060109685196083305810285146662117299476478261627718631617488887957426970238453746660688599600041062895128378552465015285570827037883014932934907712684689180777004744353504955987067983485836919116226409664551881511790267604026972802251057331288852172241)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10750244246118282175332815999264336001076571160,162185370066125327062785836501350493212,51426725805370403184201933641336446472344103030298469769456742,295005499576070600296901736,8564498919646283382766630910420094710625774697,1393948787092374554353857494474406361345205,18580588900150483408231524714163382,84416120145490741490026515558602419383,1260188559723674671934364856853163904830174904330038460,28337477783860356852925,20771693319789931708278537224989890,11151728446399520941594979980969392207455857866,2466271571725911845522662108372,766340952269342305321512623790302344776664833175366919,20771653708129330769009348372999434,231605383146984289694411319977774526518013637869816603112965217190377492720926,15578069222681302471749589926653216,3070233958939589835101693488418,1393924195563146216729016968865515864108323,20203726411631174452483617416293670,168167139366703314837716312158420086055,70160553898752438912587034520657414494123110444330,3783299521304600310704133352747,2535607094258197599580035001644,170161873984532899022122865002236882224,170161387176995478250344712992152628529,1393966071681323238697856935936217258667319,93547479525076172565863550316538655289600863382844,170161873994446093547750743328280325442,170161711725256067742724143765826579781,2347389425580291850014549257556,93547479525074177425676806393992012968961696083299,2387037363106611702120870587748,3909590726132739435,170161387176995479578258060530851786092,20771653702081897495618820637732208,421299188530853607703699707832333448688621343457229186186356239794,93547211872570335180266490109681731512058888859077,28272977359459926899967206361333942313668242553825563489887046650515729887,1393966071681293508792772771373450656755179,748378731548155963617667630597172458717845322288508396,4708347156248041986338362677350208760436209381671340846586,59462445953471515741828245527894924864924781983233836076641791]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 70740152158173702346421667271488122798041774772670057846982429985301377183496731641475093223668405451662608100281351938787793878228872438945637918363192446247129589267454941191800378499313580260155935476648828596333774218719120063760339441880157225019085185262016464423204017973520046504822959824411289433634799480700989239961538303857403441151181094233671300078097909037500354211784199576765243031092511199581597356569339701923361565887240009853222783140009870406550343866858830432912067233021393031300417534809680601803969240008443778746331907009769609111152587300508514316555663427201189451516432705003389750370819209737434522627761818670734234460669332933434365386940301186351299094490308591172162033604671026515825997042328135628095940334755007529012564004721643863865880984318312834548857844988833600695620833857950950866504732439418387828194874777661883799804497544361166387626758595775315822326694517518253058821365744225427720332916163913030415671254273653254262406713577609962027295807794367940121116899888057368165383932383504250634134538107085628593533241822545309098614008795036282731352393652273591385652487088431794121043978587015105763423252720636862679675832194365157261012463678530024781853194855187726093403593883792595971936363277657079961382158846766285393390957178943993784568050739256499826839196609276629070131681782499897901142748632624860773268823226409477540224138918450590752029046856763582885387312086360657650962119202142771572399294992502000113586400673201574047337137151028083089694438892026158992671949306181723461963250013301619738058611415563211402459296883062764376065942640616577542874566549020687628894461722545458628774958423660204746434208850928156264141190484861249510663334584321515504245700297465520013702406175895807519757252771544665897238801466130823158023656360306150175542465251714219684746767734184583834855807569579283326354057034378601891367514130942143109179403954007563315775133501891038982210835988250592664171512171285136969751764667237875112187926601580235212079525624091641958564430896547522219747562267789702111838464944370729795187997513898015075053763800984833726168582945501578238942026815377559774985219568531147943806778430347702003634460017686168415929131682787239185991369658199770113172823961475593293600824686666086790294799229975061943392966949963110833795051571000673769467459589554238180728299568104610532291789952526689200729057939080381963530870053722629768767536215604257580184709041120223364984107011824391479792029436885120926889693679481565050262144025184135926007166763776761991092681739897558042964034852174255333619401547250226998739106793215187914688276850254654810338669194074992373705718418179540511446111327617404044689837607122839081995603882011588048189821545776024072589641994032874226603123171617268387933109219886574176331747867817849366738508003088437147193105344270332162630063196341358382859125288607280)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [138851219713233850817270184896854463065119178763942,165508440015973535340555447336674799277,69124399585317286805828675893178707630,19797533475160657814014123232865969,270832296386564773354942132,307103760558005563345088198,169496124042949619099103943216806112972,2278081712621916212873046011597,291385511113582564570312454,31141382964436661776182,307100070975003648596127571,4543804501661414830697761873637214,291386101679666081696853859,1393956766030548583309242237247358872072040,62478746394136387097333625545495719788,642526221317092234733374724950148107415407,73112083572673243645525642276173033328,2387034943336042406931690860403,11419130462539464777113931300811829499871408008,5263574805029619586935805599109574319678205834,25680461931753281728396,11240887867728256740350239982470165299008548750,282921849910760229281214352,8563834643931642009600523450860122518078402449,229723652998932797588090770,6277676489913379294946524940413204665815756330649615904659,301056475146855194298429332,19148892559436278196900187464544151,124962523350801512203106679185605832600,15879981794533921498215212696322271226161672089,22068024277871707647563658317737883,170159439738765468329713115976371482530,30505942512520507390133830403010468,30830500685095894941901859529306021,71786506460147886157128891323620044710,1260188559723674671934608255677972668256390811356835752,1383056428280954676523677755275740563910574,1355847135183015624615099445338780528029615,6277847114750110832557904956143037941374295008819247624163,6277853108369039150437125489395066053835683365366797742063,19797533467904150984931189452058610,32026826679974988853235,1897368297227267873831698825453184262339788916324966215536055298293410039624380411,93547479530522019664485402253699752199500912865277,1393962083591657975272223380819492516933630,93547256517625516731036646997594655806747180019711]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1039703500414783419123812610114328822961151708219431253850740675233941634846354434280148511789727618059007493470154649393135158213224548369755531293471893318061538909817662469829934205162039092226373781484205980095271255807450371746335506884326211750639510416668860934990022351482396383251683654399526211177208886459150282396618962709277238682108629442208364389194109100135862401368507049297745052128431364697693650291028800119776220221242647825179088541127980134256166219887354836250562060888637474201351003612981056086509100293675826196008275392680163439649348424548016823186416379510340767896136921652651285099780349754224960935280218257821289491831579475180454376574555669398625937381942337029607463565065262915099039695526790653961216236580686695510451869859633040651098710992025776602185040475306861286020240491376573352164425182900698321740040382162153490646424901353924033826946130830181335383118924818080199403891517292055935015053798704918607071613538799942183377492775764432864507288199859819968156193487688331742140073535243592713954980982948707123358093219279322221342526352634831840384301738356771988781183285741171711966968557045832914268116302902984975255489794861821849308064564555509612095327026835427210865937477736643542199642783379484383639922714687224728916555218899686065804828573404288629823114901898157579620237163087740091173425933862744198285497505771234848491390268898238589376793511752212511018387911621694009188197741117774283672444625457890569429067136367327262143698813654603203676477046294761095759551056478233477031273619168563665974582334076888916437636902565911338679139476545974282465297351205483668104736234750021785498780522118699911473519873830795935529158593004382460158169089982888476090396809637638262355422044888151469466038681447113945869276577891697091061201724379930650905065240898146844086708354846584306475008541167423070470055345423563149089035057807428924381764824083318276157126688860686623744954103316355419576961995295544315936442916656583306844538374620082160037427585621710938345596494928234212874999309243001494466482946958139050654663821396158988062886990493923705467696299723503816636673652341325665590528136588405199210665873664243513654845081982371928191356503794250971174887036453900640486755519562187615891361400062972956628806857023253863088892183276375743654399241240595000164726620361572345914315036907780313682703147269793589902528718620467938303772838323428910044965599440141314520717838732281966330826067594100374566303634332160047181866133013438097382411954220309181656962923662178335271519028950172455231963632496809225873119200139824136081726665151471073332587825099866033663069714795300686565231124244345640791068287180087745288538561801712673269926195605149097047520036921151368475516257339809587565507903981671855728225712381953935659105431693570582817728918561685539702760524773280030837672955387696038776064532320293761086478818156745009316975864302917719883566848145006707471491239957074610503287422)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10141789177232341224050741014638596,421300193087861516945124785716037212128213046212895855527313027156,766338759124655047218471920086652471449197652003303511,3525793483219644803374728196185,6277676487720903706258320897516488989781162993078685184094,7258644265289498357532347596540919898724554578978761650279,170161387127459740430145723778363043947,152370109858544702486135700224869746948846577299570,1137469191890811705895158504136203180194427238088585335,20771653702081897117250475066929274,51428246199602081181376245100031675085663842904911911060811906,421299188530844628603639918538500243378752153089147058410259230858,421299188530850616010472632135628709753846405126855027944681025690,2109681967413458076209518751910,2535602251323002685486620749991,257532193476997654453530792,281713513864487812422709417,462425349964935179768390749159491132264940884047216010052919439540,2535592584787016844212437561525,4708200488347220045324920868473251933547585887449691861185,17850630121091625162952507038216386,10385792145795528820441601459138755,10385792183277394244725372342644932,2268138293475400806665931469000,2268172147087842946219788742859,3070162632316232565382242414796,231611678348548057516967862036067027068426604778528578706824171690728155820260,32800549829095591684545184776380031693764812619090304020480998432123433203,160190229562413135014478439070388498680,28272950399513259724816463967178549192025254993225013785010590579739111678,93547434939921318982988286374077492450713830469887,51428246232528982855069405492411530665632683150544833646866690,51427927293847794427913217874930599183124409001379419156427026,1393966069733934586741554444799797440295195,20690444828251368827495073099165980,421300193063317640490638083491853354771595065520220908029918622011,1393962083348219533963760292908999695020348,15543196621295204714149241671045008612047913103452825811291770131288489897956773507433,6277862087835634309065155623322506667597522666624327659887,6277847119135150962435378445640125963769291333831939633637,127330231031360398356904942513268497326569162689351585360190695440529025567611695333159423]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 73353685563433667287658007002051053334159495612556750951290903267798188748241517763453572681632631273077913650370167250712233096506165432080655975425961065435029715661536814878954037311041154937372328963999466041075811572437128161746486031593132279238747660172689307093637411912976713172587163497695688952023905522958867821642073401299601514172633664957069148309912174671044547305489268956395221996281725701646725377747900368763743879925831567081863807487126378750709608294564653371081631231833914597293635035396537968712929434457543370573234639706526702511240743333758863280473013546805236458197950803405514299973092563347913131338166899473847251670792996108015949805387453757203459728679077074853498212199331675548644638813886364340848228602913977980212639809465376806770295553099965308782957896380616653382556184045384483114591505934455066528814330302581130919607742314410939051527221611800101263080575539515987878182775764039082724185577599951918839176094612186110092111099937103250143251150311094538994275148787374323260499970592841442126547213775201548669302363556672335547208595910184371199678669205856927127577082684961285878259771687902125146283514674113843655256489183584378183984872593172452718881386891594591285921929406937369262460761903037440229266807106659238950561825879368189017176576516430835324438698177037805772390301040953454433553053785761063822041915864905105588366033935937354053085872397225368561131702240952951886158541254609046049444254413616526058829367481942483803757391620708507609162732357373329128334077623787394268957372191799077844215599752954787476861145679162334101662824952377064733806695189003199711644924175307894315924174385516744620040555633051520093877002608679697068317318120542400450729398492336003274196310687127475982245488254285325890045820399120802314900826452400013158205616292896652500141659721615410558027521766081556606296596878606688082043403860279722825170777689503894607444896868447484418174352457171759949343108026370705061181879302103299017729467346881537828627825624682732862087412012112964945551938824273680061404590268841458040561333863868424301839844795668401321524971851669561923933077822999076616653874394786472426981697277921086195276943788795622321478770538997126858859045510342453308113341593332681772097658663845625852977738995773001595438837299971607134850921379061882030360668417298537053869004147741853124904497286617981160995967605202457116276855373109945725362424305121467614737795291330588108091037761014683296918525508939881761735900275414708573831313671143203627459153411663190522630006250454151002997379695380788842643401329771806954105221382382088808627223447279332469049843234618769381094715902649440505931769124376107697458678471371617574555475820819486748204615820898059018731984497235875403770751587171566098615771770694509723725241773713399790593096865982569400856394901758824811872179893658261933590657056020656295450528515595630562021104826749736226951805968512)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3451282952444899873881727258126324031182537075784725746937692199105140,1328622551500202574362265596412996525372211,93547211872565015590718067372442934522778280571702,156864482255270291719955710545294144322,170161387127454901184515865365274702672,170161387127454904283767080928237597525,1897362868478950268591202473466172445844082430988167980362718569560373002102420346,25475914766627096899858909533483899,1045468405046722655550257748967649251734398,82218031577037433281076526378179061898147649074048,1393966071681293516047655512288390123893642,2535592585820304750312342205323,2535602258555027240652827571084,170161387127464577461211380656019354511,6277823155987234964537473794295994195131569251170976576400,170161711576683920953522681025149285266,305892768721132865795928979,20771653705711036353835141508903832,20771653702081897117250470771962779,170161387127454901184515865376012120988,170161387127459741758401369076655993760,28337549850251561546660,102309263014591372829056747714823865281369575011264,51428270743478170248067635526949749667584745288210980314854373,28272977359459926875456258634193636211655928610559971203090606459551265786,189004444102312876326658870821081414888370804832797145106500769387916870119135442773947391]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 25055025693378677530001053963711138128977088298045813799826511331160413354090752745535321961254233841888845802602612331847835764634499918691524127597548117570839485724867503423900184684949897346269956792465596599977932949945879418099061331338678565864908052189921062423924143436887312796653980375615568931901167486294674811937951605283782929264042632478072085454294617416992107456493427007831772079199905403898331787448016179075000849015009443368617818921039007979924267818364540381453112487434697640550549126258029623171979039336694936467753435145558092614099104730545599294528847433210401014632423389834476869253097470161421643943662747849108091845178628616259717265447744811154512753404385933242079348726413497182696379888799697225008526464393431066535343407267691786493664375510342754700874127621877522334854967763286072469469277314054235101404529843252358487139421574173938937133936238891502560854916042642472586948611701068274535325273936391059593885776598121921017312000678718453186657264367427704017550510534014735096738386448751228743056881309462814857891922571058336838023146620724768698368251053802143775738391947998614896942078554063834066690764322887347058931074904045151257744972998020373949523153763574647441195627952973111423452826076702731936176765580054538708230946384656904643714492159021855548929052889427822654182644087034676930813009929432064900871103496235542785839740022589726032233398353503875692386556290461656316984616848032096444112222633123846837732325573971653068068764422461309021917195697545553018304075427722555536098276498251715793481172152675910745122675094166642911845211188738163505382769342494976978908453939947686601271608319590991064512673674487288268429601902876349285219739904498467771905264995625223239683661215688804574575928829598249556643467971237745150770674287497673061204313203650149005186799670956719726036509420919283581924964823115091303444717781482892557269228465546621483304081678533994888790200166250053658091536895646159200536684514899729837712769336826725987455082881453911041156212140505928395325151131873143680959417031303928831602637080858030522284774698837782652216375202659287424664864290923621472858438305563687742391509856668744020550040100822763933929918046921872049305373508358154060527535589260477887586183719537606221545204336772082417333085959044744138966670355700191990896469280922658979255427156832062266831216568060052426862371761054767158387499504136388654894504272830675916077442496741482439791679962995391210582421221806675748096075398040170763701665699907528543925168777792308947795428413784632282741085834124429952116956411501652525797829135269763549674525805658527364373330870344515169350308378627892285768814276283039354546264441904432034626154277137928529122281720102120178353185265018378316270572262580498803076540298797419194698398525858915899764789629956028123156)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [127621141819551010027527781891325310010,25151356629110853625134670737814691,4543804501660824354739020026656027,11419337386787721629726326583550162905611941349,680643163324260101222610276660983555012071,19554540751509311605379132490266088,1257898209957602933970867893739,1045389971183051855557457433984719930308076,315962388212480461368368790680750067383738548601570707459157931501,3763492480381408793662777603567,78433376566199279135784717488564516337,170160738030934930681683699419355428339,309522645737428285728437748,20771653702080569330045513550018039,282921259470834682499708408,37340732067866298299897,11419370059213156552800334341222062759119697404,257529537037775644066330109,2079954715734462179022207181120328359196159]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 36862057281880354729651798994275116566781524219580340707422465948448122992955710888354031934583005136340482027361593885610626886216787172213660464033101355281900563242902855578794993005023444293048849623380619763901755257915210564603955090223459670207887393451064964789470244678712752641668974515257725160032378172266044455476331526071589251218736340357858214313090249616218071299444524890422415063417579612840281025420387167416533403376601748991164422761422524944286567648458302406698047652139100997326035614353000546658991027461375002787642649471073837822267168842267336388528731709653134598477349705350328669783684593923866011998429343756731634974075286184469147878068597490659393473682521427695551202595060052048918997285856725216190504262089255003753858089895914995308601141999759491346875718839495366145148772056642972440186587063115422521175704369908697278226520192160963005415167569655957197590520721772674610049325145363226239782722787045792582041709788146597278099478638988668595496751575009739768707008273250435445276922686048434688752284270677243191376094013459412064718321450953101366061028032367996525866366582823852705334166835130441714372146870791965442711091632065614546338677424885408751135748359012970634030174717080485296880602182114238148683429810156073547309840689695032673294171159833996368027993077554776709702713965919440306937946140987088741082848416100785248933420207511310771554490954248129304048303401004107079078238823882027956785148882620281672109179135034220592234888920724549594826482325455649751612239665763468209449722346786245935922253211170041894048344221615057383869350468786705861377612985642895013333288561979936730859191265954967914727904364005970631715917350563212275579168718488824308991971863410418829285388131483405591544480509480664564796779458135717706524228484309869725345279460708168005520216312001352742937319375330749370989683141345814286611690177482664690835855789083697175887911598875612906196181748148939170780541862237971125990955550503771119892945388740877002786729127205508872509143775866043987486963475815644414360677283970719945981479296077468946895355546060426301538108082496015094906753759548521928425330597225445104480391741069929857949228625820483534563526728412532051828883337858455096760004130309386479996316923191508278296976889677903921169344257488861321804429826147501694388963992471693275373142460201470970448700127890753368764858548980612830850980620628692321424333433275984676669633372446419771826922679365375184614457876323314192143820114354506026802433311231271674989569883063031854933683014229814827962719575893651599612218108745769091385097677965570161974550836768823039374973367753037917703937690264164339565022619497195315252518817349065148597089263256878442419657055666022795882648290873981570343865473335284001494397434652515701526417024777835453136888513000950706637956549258076150809780493)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2074510197863727163606793187401420067812865,3070196483124643542324197963266,307095495732091390424757765,20771544740383979382588650083563015,1393966071437934307737558459946718817498632,696981374021673524558879597248357961184799,18986445070986262760897520392877603,1328611914187622227916126225173267619395111,127621060630487845281949458699862292011,19797533475160214785946788879676981,1355847134615118054397020884059606810113591,272039156062756743654946362,252695752418821783437719099,20771544757314843923370255388259901,20771544757311302148508103154349630,232139880567951265929508415,286549217142820971910411840,232139881108383221213967937,301056917940715560309372482,308311357635548745169909315,308311358410205264472979012,301056917976744357328336454,308311358338147670435051079,305893211514984435713848905,288967363930093960963307082,272039155990699149617018445,1393962082049709507610217525462413711029838,272039155828466208938669647,232139881108455801866958417,20690395310649797412246706624411218,20771713132876665111966376295151187,11419337390111684411658355153145591398190298708,93546721228954042198784551079201168564445506844245,11419277493768641779502618823756221705795679830,170159439827960020023282948350639355479,156199868277198174367297362387844216408,20771713111114525105770312188835417,20771544752475156238298994345784922,2327604146206774641489642272347,156864482255283591526852558208940521052,170161711586566885986520914227554694749,156867971265543508688106223113831724638,20771713132875779668237644097140319,20771653708127116943503717828671072,18256070309009600186567950853355105,170160494651914738938953383382495934050,1361285670310458566373899392167567995319907,19067366730636795026473802821678692,20771653708127116511140561415059045,156864482185931141376905152511509673576,1393965406012540971747468137274878564775529,2347397888650604250475376555626,305893211316826052109547115,170159439808130009804162217988629476973,20528215261982212869516766518195822,19960188945996359045709075285292656,766338759526286265433849065694342355069276421665109617,170160494612300657682361719121661408882,170159439798244623377047276845304657523,170160494651914738939493887918433384052,127621060630485427135108182110585108085,20771713132870319341900042313152118,2426646602904306439923156006519,20771653653719994248053072729224824,93546721228948058563274448136049786091220668266105,136261448320602887649570755840344209019,156199868257370579195352232150768694908,286547593829342485469869695,305893211316826052109547136,154209028436700308670614851157288302209,766340952314036370469794182516557746779995446592943746,20771713137706022512232585536484995,20771693319785061695717314144515716,1393953442635971234255861840186426110523013,10527215014066758554417494817388586562129770119,286549217611371267902944904,20690385396244133148085247079233162,170161387008601780179994042863269721739,169496529651522775172101748681758226060,301056917670499582667142798,281711300255198967276517007,165507709819502735237403802129311741584,170161711487544981027399942411187664529,165508683375174589669098846564892292754,1328618560327601152495490744129404183918227,170160007824566649727988502188437550740,766317930853006039331588286388823243577636954662286997,170160251223392667417252261347550705302,20771653671856981081751415217469080,1393966070626449728895798564803977607001754,6277847114750110832557904956143043987479132607861885286043,18824344281917986357102609252234908,170161873746816974537376789081442236061,281713514260855157166192289,20771653708121656076668190062556837,51426725787409643161668160139913703641842782133440358403061599,11419370055889680845812871962620107563215107941,152214131628957227231124483407156885358,170161873994386848507825188154822899567,18824344281914887105900260024661921,11419370042593830698542936812057161711821830081,2505867511863815371085806843847,19148862833158561516775692134528969,20771693290774679019859309297153997,11419370061867636637424216969162364085886826491,6277865082086399987230420357599329399008639193553457952767]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1120305502604179812121939631986583292180102944542574760668078700031658455121181088015762682244771890977001810850403098379250689969238993869319112625094776235521284027930052908462357313983998676604148070933013901117372359778041026533721798481399233229131844368799113391327915401506379912449445792592770969330887292799475768582013100781247800055896172992414685952954457552449456784309731099441684921859164661432626303579960465796544758029224400591666453959238108941711028342601231649626004434583238310199280451145385978900226099752932198098499951848287498445265756802790169828180441222726682567304417130462271542764672646612977820473107321617385193444790364705758428314507516653982122153810387648038140587171099110448057143763513895068020448976623621455683625462933787976794697002491928259652902671957286586330747677287964322525234364411655344528349215930187144984244323246588613037377007273683494218055022710160356168086655577918378248720627878531031762698855465016548541050534606609992065835563538858825947125973891750715887109829088218062403712966524896340297817656577621834272283253649498823420614135944599677377678928662130315488575542909922222274781306627570608958982657294453291234594137517136273874550383995327586126131550464685044201839409118591503078095549986520497472850268832410893907140065966088413568353465974927526177158495532335833731771973117842707912600149704791785677968216286515348897324209232497863190235687778772589004615347539589206355345050283484641302662504219743527086654707387231051722137136989140743783073468997964995907958055381195334453581440437358184562369168424673320704776288314912874545901036487359371666593699946426868367608589236621506881857302985382515625793647357598550965934857405427816148755465900336765500350365090085835732706831263519262791608819441180070108662958985760970427934418359692169159096997819136359920734368277900642787688515815678014158133062745095574051392908583401462767173079709222409397387150942703814501069228711622366562474030220851767677965599076644285127408830470187420642014923276487488185341042206817920972329811320310548052579444549083022062285150622882897411768229240578236281645081910237049338477477815197763183753830141689056178659340094964118292447616163464045518560357654528308544599719177718200469204975621190544722407850993476954694446843493249764132089939178481522155467771710110296270182650962945256032342128942094061760981517713748336942293576163441643101921816321793326886360307061129350235111726145337278827694684748819540821403655789715515257647824719304089847138861910517351837437094832313189020983912687833531510606403916475895005419781377392649457402211131284926653241002070609750675154936770494585353358489453550102642229673384938313105344013500190307404514909876543957564338145523116108031593927245704556444122273840501523498480666131695231700601483238357528020380695102870915265480067712597813973400112251577472576904318692733638209566166071850617335593167727958197048901849397860639183817460218247013757525631881770418220385640763997053540757118732084624809033957275833623279039433518774651352110917790105658088013960802070943903207731827701927961617257170785733690573662982744390086004848684785987221795195719357489029416245870464954548160717920375989733889126951193209306343698187033938268669200)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393966067056319758260500463928963396581390,170161711606354582178317273959338358799,2535607087026281152799412598801,162184964378319172034213272031303055380,295011108070923909943048213,11062498208452303404258849969035896047967549462,1285060426521840920852445484724933495896088,1328619228187190665770298213200332681394201,93547479525077501388201225129297448691221737060387,170161873746816974537448864276256143397,17282514677053409887695786739120166,156199868257376623824450305296642226215,1328611916459499692742634096122130757990442,2931567749578026538715784067116,1383071054008045698544621933253134452275247,170159682919722501142152882046556452912,2069063686151285674116052659822456345737269,10884010579096484231150570349249894295028119609,1045472393704661953548202597488146803341374,78945539573823949880464422037093555766985434099731325893818434,5122906593759272406956429611017176959865499710190178484893423737485382,2535602251323002685486620751945,1393953442636030662629826716599300529338455,1045468405046534488664729363259405149878361,28272909954655941833354085923549013761716827875341279795812215820924532839,93547211807208868068661114588329633728744016263462,1355848464086492851033743128745995084511534,127621141819551010027509763091548092728,139216594991863583988881249638007532835391474022717,1897311298298370018807185168892669636869123679805938145128472697341010288415914369,2535533340927538763801319979402,2535602251323002595313781062027,16994213304364656054509244061933495600173332878,7725358991146407072244027820032595729368297327889319205702938357506028882827622682442958667404797668850416127]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 17893078104381814491045347638214633698107173939554691385163269676473931506620125810534140864641022467802093926521570133233572209897784585768691865945447385786679589176911872970297202209255849773430640234101146938834146611950149698009009687264746293338075591562667825367469430220071934196188649272619994091212963194236867551944008786150139664114197871852627910873154261650917779603493279024106182136062286974229082986053422699891622765794011657646367792422831766187249352854436977073962267516950632810507650763461597771597382670645966503813548254574471764253112304028692944841867829894104438504652921916237546846090534712638903533923062314588184020553494051258795381822890191707810458246429960774193506774652171135547248151151583554704025436986096541174086572217947476416094871638577142177821321064804088538324630804187365323274489097975196783173641096147495428619078017112362594856843408871307222836284563585972155392832802281190236241015357199957688138895362434381987999853831556670241752602831175158681829227238339667147350211507758110355122979775646677809231399053435448352857836908213084360052645905300530506652954234451704947207194667773979045142386119906306401160766413589592538507299697929971097606184337749330006290052920669075240368832666796493207540904663125044310739476574911424636605289118661607241470147211520047014653511926134097927533836831684415667401382800437683899947992451650880638803417293314160204634146422051561633834543648252006891647136371149171649671801565100440674120105958098463689620866561266180673853491022102289674721916872100113635448637410402332129893216754305890993507159440924440999671216486913039294262927466080052742641319801489106698584774055667821415093289979145693884508999398787428149365697432323323664699233074572477833059363447328832846195665445776178450822387405191263295843554527718040466138656666614476736080946919732047697940438515627777893135485708528485156745957396779492323127910774229063938314430685699838105432316333653266444638629736876672211773293913264839861948366805635520733461253596112575714972102111373205729453703837338860374224854550084992200649813361035489354252988884196684976447872055807618057100381482130593477262680864985805478251675766975665450160739306487043265482237228837237054554217919673345664995262175495775836666818894856305138366147570186084680049475810093818503456193535549090375832995691379759718177616585790183532640667608154996181263509725099263786371312925496562036029066866439090463419769463999679484768769833303220257258614145110815853722165264837850199636892296241322805718804738374715684531680142482998583697002727102785258387030684077883149836857821618502572978370738706827811613584255601394520978845205363117989813134898747448340269396657780058314435757810319525814306062847453017728775691880927128308943016206727644659531531368450734033929340055314430410336168987759759656724793887135365742672186432872197)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393962079372332403512585793849110985390717,3486193909219849949115162049151,17282702857238008381442819311942273,315962589079661152798970705278390025311324689986474618250756438660,1393966071681174652038349224021455900850824,11419337354218147049575105332833852930204678871,11419337378809676277912733714702057575156071242,11419370059878176040375346660902856042341219149,11419370057217935087821670110984470372544428879,315961986257248126887256726201356809485780585701859765043692616552,93547301119080019605853989041992220627291337964429,11419337354218147049582363020128563545580551099,766340951689550161389863435511488298003581042492324799,573444381025833855623305480877566129534945552308068472322380688343402734212354594982545402794702508538833,19797890045418467174492146741427156,3451282949430763013419602623129387123922904436407109104375528946973695]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5171107360634036432779047260217344865573704289899346327897347809068418040128761963048982933153943632632881048411327786863836688834878250612850234261599247231246728505222732846195875083896773900668536047854933537600336872795123349200297890883743712706418975184216581653250551861020119175048210971267468082749612415258850645224383301895182166830467817752850236005492876239238642706436244241770290336145116272287998906839149202187109182696746872809887039858343345466646680914907379375131033897350214467103025281728072254120553628798450417595559624240027394104280890516984104154581767535715638552405194883152445260219080459782862175133881589093395434028005190092693223179456546692052062396657580809405387898741897631485551774169504993326115519034509851544252953475350216621505248976288661247557233155962201718810750690377009668185729406377349560802908573028020236763886807228372018845975133791200188789166577819053166560580414420852245712003538719508693423052457092160114946969168120813262603825911491153325615216447695280882986735899162932499833472408517478001295464006780177270418543445219071799492608300129626071421512848721153627030560502908401625931621599393939227690071320602636218272325051822960289763139193126375980890372024560921813994942949738898600272023637394541716958684299300570012758618604763728868741004273642888797656166875826449589960707096957526526305488266465716491355250330766848475237223439159586060984848754495234809837563726460052707106502173501116088060473491828253197410410211815684094137159368302664729081243974119993846549957324223983708327517581350587317532347765790032715039177456579158677427705810649352855773881857227479980198716862180680166825474704155121275443958716541569414814540252546057708963114594189679289616815177923618060416134557687136278787658432247172734599621739057891057180532826993154238625853519490116651937765019452258915457525053126832572995776132095957433715610679680221560155161549913137019246931148727766255227066377948649147748876197735496421711533630387930909785422845956319080401668494090520432413721633722677851129899212430406987838989927174409952352232078747487826001620987167614662201896787589570295333571386949469365140273592519747764988226144969058331836301205256204034509805392907754030060214140159826023513990792183506323453931643603257996325110300434169458777550347656376051600522752986747247213226122223956803851315333543161231206815155046138115638299214355596764952263731844449044592663049457374736565898155914728964875440203704535579472649889738839992419349213885400549654486752473543956531935071456980839740474722801156900507584812104202716935476061046153411018020504356319708216627333418445921663606737212117864224310377918538415571350299205671965954210217204217415393869306007101)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1393962079372332403512586100199444937227390,11419364614691309910838969513636665125378505915,766338759124769388739978632333212232468493491089226958,838177046122638724475351149730877683040473897785146701,102681909359850148150858434603061420173397270510946,2535533340927538763801319980438,1897368297116839932279634031523499043704154068168362978470071184117193642041392624,579285904242745141143807614049553785425024622723676586131161890295,51428270746474249407526286083881379407764732095245824399785471]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1015167102809118027157152757218852364110903661865754655790318299113478826280999434051800086369806003441563251253143383610978635497429396211432181203206944662635165285139919534149586822974865218119578174754927252619996135935316347890669528238827006386962209494824892531022644697332517890622639820817145992523821063709317751479064439460840868828947016544171682277296283457944569753225393750682002838472987676709664509041417509186619784172947810203189582204768611492300090163309637142549143416754566821467045992782287066027690533534362345588366337174415256872033197582636447362491168578216345096636922165797971147004037202947301702560757962176537471710325286831572231293662180011347776967178439749566302724736294038174507945235926679275320632047664307505688989789744493901270106282561650620633122080980949404599186982229323391933133135042027910493892221693644171714826359804842095082724313264382741843671330131008833265754940352586101242595536253815871526049287756482795539053153114673730143486986106685921275098773516074351521758627857472097597349954321077434650579654742670015213988177229851504219148497918791206183853638308491208215713627498422490203197414629889335921558643281940977355934590389864574095601584637209867991496727435001351214797498177449460912229130363696052208253646381436852181847181024838978000522867935706340322322911609223914218804188405764937222945617478145353326767861514393850793336530957599807920885107583991696128639182449348099406238347392478723551219774878808844348193142258850000923931947472290098829244617899893372345300950470756691280671302909974560067411616292544304371259887471896581464703370760489185503949022626394089391441650064466424363617531128779141791454292793759563067975900882591471355285355576180476664986099187318405830092344758566274290005410750673389056682151641166713066834887290934595315543083994282748003937248124389552401020267393103496392863453153692718436035819933071688145575807294613608098133677150157459281503543482092426337755354584181217341121250043350105219388368657814695763043181393787177183226666617208300763473646326263325002134422645711432967982890684738481507812305005470713077516813980841673318954300063706760082163238247028534937216303649463347106750810119896099434872270982148249309858060132131513616787731895169417472531524497473551036562339815445550834891472575283901860629035870400237210640219319903782448449497380193150093604936827363653594776790199394182048065248530717048819191307764066567945677710155745820380624376297540728568966344724694581917565301321174462056587000288812505370744429423581206502412915101024647429277326098433722926611549914517902971990480613007903767179458981422164985326233386309582360508023774363160823132133250414734054848506703985589100285)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [170161386642130420350657445538221571653,170160494542936118421035442415115189830,1053660842133491104067797110923852409497521989729926732,1393949454384026888165474459756906850303565,11419277492438277651847902044858085296622157427,33507808469375222360948313726893688,1393964740506008098660226650044201711976058,45200453894043723525482106853141207348980047735728656205463167,93544669266356582870582124611975386065895855275767,155537931577181645644219631516096937721,2109704938627686523795890650877,89161770214931117896584456280180905394416595124090,19148496360589511482949284469817215,516727000503669520513061166924811902992091882564977706860347899780,93544669266356584330955279729195032776979204325350,15578752650218717000179880994160615,19797533475160214785915977588948969,170160494651914740858261584528608870378,1350402616338358481700427147446932149518316,18580846423115005920092534415048685,170159682919722501142098849849365512175,20771693256920181079897269237465072,6277676487720903787927420539297023997785000303964806496242,2476177507677936498795610750964,17282514684307407851529116254748667,766317930629993128205361685281588622032200719018541055]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 36546435670871580292616653782013038532211451274420601165311361454322014844930893831439713063267326908440120792138209055976901516820202947552431051206205729769173277563774407198414097155777711886091459332471379044640414159850108126862411239160237289030930090814363985624007457384457406083317762428457501739699646051786187763287212901505864983766380728542113532311885351448653330651111512768104513949811749393513606878836485732673637529726659589959242560215990273768401469367512183340925242832780626378308720753836331245144661200699540699137663415863668303068240159599476509809102036532740121149521809766691996383911100780968978130052648189566415629581069446489762973068887663864126485922834103622977391820598741974466118663899250410399808125856811231860004160098406796354356686878090661178352328147558769629932350192250579506847724235424324402055469537439578393203723443451709414639749191033967892801003706397800836100762187184478105340748283106358748087799503229609857488671399015374181787235815459011243462943873020362799674367547649947792792367397828848709577709323306321989624342696604309795303815223789004972471186311891402185352738530782690767071440247049236622050521328456654195181532823319780287901935173206317461218454987011735350838533445856478547001767029577207387811978829894993765993487942009808229212020620898620803757291968860942025105584008164367053172485187720064128466441951592570528270975544545818678783395199353790873449874362252036527820705135239399960120496789321039168601377720640395876057195853334006019656058240330174251174853983381359576324570957585161440642975955685568171878441437674433263570583236782387215919522380726399839941893487934186061475523283404645855345653143949991850019644336070312552609433207733779597343845107961781862917827415524882154385999039619305529721733202803582776273707986386120632382800424398557361212675405072862623573476566252454941444320925610940980607953916084570793151606418177186104543390400331166384543936354139642461002344015040639580636764265052767921068938009363837858859244760801196912841219792522608908158929997015837582896123683402681837517611938221507746636315273845324181614152154337884372956313586320413204080516921966552074535973076191345447700220146888810614127180584876632194449448502701001661714002801594903566060214955715746060616699529006898314365110307931464756176843430436966154630004692338337325193263861141432789536817085842794287157557946018182676705780671839609696569611798959683983283603399175724337455445668632327224249651379200159217393677157481070359502267856710783116369998325624517215708723199741500593373335350298804738783478734232246150447808044554284124059943367014506230150484434064263705948381197406684034509014282402538668639305410130439719736643381058032412145697688777097746233338900983696565039415726272711971484847722089875036045588)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1393924195968804341337470585527619540009041,156867727846904409283745786709583872105,11419027010053293827255983340664748087958618618,421298986461971897444558236935388082415888172628563917215142035967]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 507255431756532037940304627679497186629318597785568839592004163138711532326863670633640185684719497757168460128276960471600318283799508502165584067962996273001267485764302792394758103635459042210546144090282389769093181796062283505817933177494402403424688376335073722865243454788161812507895916771446300050719560225970958593970189826569131881842387429802431565309933919768635953290935563893771479324604718820556580905379827436435583419698372245116417576365476592650484934954204243151675603783696626863204060254455706193043590581009655184377085602241484332693984224180567969790854174784945451432670997880866069458105584560940332443501754329842060104556511568102158050389344931420357956203850714870720686711002208144951740505425704423182354324354847426202115912951228895332255315863563009014065465373354840529326182254978146383934903688253520771968874317122829905266449954851312800211944095363183797470467896180430785316714972667979733223217058081045362459148734239244472736774401713873655485424119452340302416448587047860761328194943065431973149055648245284695793193592708363884681797761182208842078439314588480055257602276605913651177066875591458453687385708244376389707393324579499924227736341190766911039431861861875916744349584625336519187205476861256647757961349143817428302944903525089324541619306568850250828831410345798943543389399038742013169822060343287174738433092048405931708151174407279974486029741898086638143563604646022789330768640332713198938022118687024291940149329157692987962415362030756394215006184292055235752840287531808673787519581969503793782208237462607714997730633744044028983078800996871511925841001821444965884710074972370619671454135125857241852259605612063225891950836322692250913816267198554372695163292849091398781203860562386788027188125910460344987429340189254399089010797651232216076525246212695474583228058904144275226775798473096339881527040259239183016576848348937965980307043049543909660220182338120814648216578448864684840853744815312950961598605695879906069576538748823849154733883472847668561250202405365640975123121513205679242480420337403041484003241315474521769838154540667169865254671920198425392119426453413420966654338635467534091623997126067862369455519487719919096107633189438752876806213956784711532601635132281932694415327192232589075995421402371064218481438646567822725380291097981847129299151671701939627510423519141133966475038772088015896052076552733347017800974604231366604033242145556541271014215601669353644246466590908479328233359880308365302561568848320010663621143897011902782174514267773493449034373950604763407513146177755994176303594547549862445089456699409777161907955881846454038815681593851329589373232856786594874388353361221168989432849114215095868264360449184329382805540841462926485905146225422425939291837127058951447515005)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170156762153704372158709354046738973196,691536856150770093680450711038124427526675,20642279942563439893422251339915189292787527627065280872402862446133256338763294523944,18256308061203925556432177976459823,1393924195563146216722965572036845473415729,927971706675647909372724299602534195748211236007100979,1901701996184650253465426477620,11419027016035225684290168401059168105954329143,170156762153704372158565133299372474937,1393924195563146237281346756597312612778554,51427853865774187521563103276743359129792972502063382361588284,6277835144320013620724466791037895355384266481283649290817,315958169485135910468706895679094459294665087596399616038038749764,588049140975613677539678271499818350264908,18580588900150483408262311039746640,3723869935609855027025559208530,162184071556105019181972056551126876755,3763488853160561473494902555220,15578742739443815034053726894965334,33832327020622881808973414771343959,18599866926090909042312441585580211020085117529,83086567591551385888401228096664126042,138857821098603289968144666383566168409527200399963,9367379063702942695413090810615173597707644627734492398174,288961608239590436782490216,93544669293579838785584347957334852042520173789804,766336930597331460827075251607891861256575183905669741,1241496306889634532513819874398901175206511,170161468306626638268892821909286175346,11419027010053293807412674936987805058533212788,11419027010053293807394533965981683343294186101,11419027010053293807394533966125838121842295414,11419027010053293807412674936987805059606954616,11419027010053293807394538540936343210385195641,41634785152987513332455672815204265998346129257185344805563779971061793402,9367379063702942695413090810615173597707356397358340686459,7601944200625438730584274223893010341435124751880529691260,280466656243512707734124919546037593823347377208275858812361943667898675937917,7601944200625438730584274223893010341877864635041573552767,51426725787409643072307288327052850358381356916492750467940992,6277676487720903695339375740843535981685243801766625165954,927971704177910001292025602617163233295309270871229059,927971704177910001292025602617163233295309270871130757,9367379063702942695413090810615177224484869284441393250950,3451189146832566649226915629313542381330761118038902325238657306641032,51426725787409643072307288327377636346983116480583431313048201,3451189146832566649226915718516493930084339307955606054963446083601034,7601944200625438730584273736867591846823420263099163525771,51426725787409643072252837166657051911677535940230384479421068,1897341154811502786149629201445843620703251771968705729448418356182933667818128015,19064335816263264878412729106013704172769840732684635863426989021381514578908064858768,6277676487720903695339372333220449530550773193434515161745,7601944200625438730584274467281925586140631580177618027154,170160332352983931555767761564621357715,15578742745488444150077499603567267,17282514684307407527166564025909928,15578752663519410403676157642162857,20771277309066981083965932227805872,6277814190771039218455041095109835834985240250067054805691,343792442748117877788761083186006463219225833765311067018173863045600843711169,85080409416856818012370565215232901832,93544669266356582870334554747008570134434290123618,6277832135453339327095400461062896895518749493507606758246,170156762193318453415697302101513651047,6277844108074707740361708513106330920375860799494886835062,766329988464548694520342950041014109451378098236081061,2047301565404532707468899523724317693887399,34677824934165353322818453569436369354696344469226384449322504529238082485,421298987271159476403183102680131320039761885398998206552839865308,3451189146832566649226915852320995032062286809999202786769771256988654,766338394150898720751895805096549635055138458191283184,2535597422408324285846259778546,2535533340927538763801319982067,93544669299024356656358981083292193968137260286968,1263069738803645090173383065820546625742556459951957216958316256851780237073510709552537486335]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 231985287769422960879843339876488153981202392135112221192711953195009067932805651708878510148506278997542331370019872607976185725295424696616219465479245497080508926522877830801986744887567528354906779446220919097047894380741794037434583242899195341936085957507477266459464913016637958816385993875712405344036880954967395387772911978851022408880188156596660389499405421737977452080565756437745965985459771652255619507044550717556649923063556827344662110128390947855449858679937536229594947733401053643888989139977995361152811895149638044206973860203224581221875531520133790751574532382489744047169520934660362406249961681131655008701446005492640616046955231795597457756901400764079431686020220173123047359721874362822161241463624573796645392471879205126200709658929926136439605868544672281003111068227985181648815665337616062310318710562232922302040060507595013486537812158453663184532926704104366013116359968386553277490198487434962902474245237686987008752056251099055282441866253319825641783206267865827290258791973533867660627968146634542922468120045712533194921550111113366687398319609304150729710076873931017956271604132509202393746096902486414457453548458964932498315115570091680502441859024627318865464495062957748878397272934729847638165357771011429382357418306016714150673409730423832873719802280577322715679805948053908921747769382246836289590523174842471874916163922445538242913628275767009032337754290267535710291794225106524309124175128455723541017841801821789818446373532308881721247535421034486607818223733062582286691507945018676223956864365628678344229791443886097392925399200009514753572618016124393348092612936885154525044227618101379033171156068027971100941460471486446391338942967720829157699222002770881605398091440357835053303691030077919733222576429833806586156774099679530085361214328859608026596054592047694937676986578138211187796361322402656421873829777193931234707691880875992319857105234288501853256104800595384411477557206887533593474812467671738782404864746111142482692595066822076747163843890449972277793614298361276961583693278676551620836540176489153414692141053237750845494282218649182656709328189684493579767274950004086831226518503582010141760347052667860047034993923852142943029796703897651326820163335427016865625948757204426174492604343758542508894169200923131105148835700241277086453447949360952821875750976047147603682439623449459407187106450891993075022450885949795191064962577277020432291750074408388230274831213838101538458310016811443391932174021343962008190338849904832992798077804324334078510583088209457100512174012744655673191369683177775544540337070417130015392742045404037567090031013892241277586837343206940837689768705632259664713218439156103987609898322698872134240278236164707272224825150699148397306702640086633272784496768390510621468763529301026440775949965333108143851365635738621274891001755608166913252286713169250892835351551891501178735135229386283975739336369095581333402728422196969825183843780600726153432405671511276713982862560836933815168932016763248297106121805654796797313082276659104396921500424798488636120320654838071959863877340871223703811798073251033426148207362140732582397770550796488560632218076707661169488488817093310482408)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277775265501627534224301530370287623912301427042559509561,11419027010053293807444109075197814999218439573,766336930597331462156384406728483327977259142319752605,11419027010053293807411466011168166237149906351,127330048876486355743704695345192363214109274020173123242161142284137074591784450397095353,93546141169985531160208465545320377225803730306559]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 656927837749702501782617326185923039689174322703541681857579193420435772595079929855550448619255032321835506479795153287668172437088956586864526273368860499200250333679286428632884113488888109867901725783134008711348299181003708536631801130506399445165983454847842133849088439350661423633653111506415191768851006742459873594353194169577449661399006908395461638741689670167446096104523210630390288108989516290125170838075598546607786200410524632746512445857487116135537098897941468571291494723754756793369911979177916261930004267381931181843228983403593137260100921545110867999362860854493035784049465601948022910555285461713579222983331414420216310842482345084056588615280159549652559098454425137565337405757380975676121721605954565889975315683888136886008484907178285638891284777753725510988952540714156511354214899037630163877465823276525962213767734554281599071360552553511847757439485836121685005347219948041985227507549275344676756877159825777533177734287759750058924477025833737103882350669328345652038406076709598935503089475318050870109330211151247084532613085863754325661960155160942819203010084072228321223040934283263751584971651304575920647335100186436143571249223032049680800831787028034447163215928575848018952963350088026967240922985503946466750615504591150558125716412282750672012070686105470201638266464823806887531946659613327184674981292327798733962270455557436284178168941197768355160565082858102790685853124174559764929888015773838440765906826056691246273767348956418753410383980501276452265604259023296518140107810357107855752382518674378423260674016509407052155743325692714905348535534079483406756099318744845530475198515352314714278446820068689991334875763391254567168044956744607796781538304876998707827881591857174432322743772538639960050679441209653965322038790740609127415558965551126003559028417094290288963447712906399073234263860904562317124989627044542083289105752672861777326039140027725818493593782499351140900899252357107984149280931740530603207698832598209884674106390107503977191842371358683403867192127891470443918566773237437055315479043543435568274426284395985690896524580473098988060355750230184021851412288604265441736296030884602759115193059225784341691419487851334196961025249409050548883003143777548916789586796333164642696499162007761884622210001309877926850265053788651135552524402270539536449901948485877905893793042473949317749931252739714507481986651816712452657950909266987416106543602138432895722035611433445373578842323598193132773648077797071720665890185300754995840308749747954217418790915367099441197249723246723189629842287110120199333280798870444025125238837547673546685309618691297451703877139264098949382123429015169525409515926314646597366268509841886488920054845411968947648218649)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [20771089130090865742012345373476541]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 190 s27 17920 (Replay.Compact.unpack 190 17920 1785877434259017988424001122067527659835019691020309910173087109048414468728405544165081980201989693356971246752741210269216454478674298428409171780945245162306967422752515870595293239369695425063124336181274499445237616021770333242480640392052012185775785052031411018968594746925801720254822483689847610009240505873558300201788245096549418003041043200439164090326506577432420521513409201481934172270826577803829043045881406029513855866700072863915884790633996809810650904443095064459876238321888560341304710212650067632057836571257907625440888220628581338576089240604595513527251877931958660867291621633148533604727669415528560120099488288104919744812748076596798518220312873847615321673848803418067205525663511033966597395774162673071753613700988789193046240929213181579008151476611755376650022836652594260735712515582127399638560523681987409332387618175803570937815495412182376694415478486443571575469229027662668147917196002831675923900282284163418608813532480671435097345921796393686967265970213429418747856872359107172069)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857281717502471654922292228083451449597262541336319361024 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18109
  rw [show get s28 18109 = 115792089237316195429857281717502471654922292228083451449597262541336319361024 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429857281717502471654922292228083451449597262541336319361024 : Nat).testBit i → i=41 ∨ i=64 ∨ i=112 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857281717502471654922292228083451449597262541336319361024 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857281717502471654922292228083451449597262541336319361024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857281717502471654922292228083451449597262541336319361024 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=112 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
