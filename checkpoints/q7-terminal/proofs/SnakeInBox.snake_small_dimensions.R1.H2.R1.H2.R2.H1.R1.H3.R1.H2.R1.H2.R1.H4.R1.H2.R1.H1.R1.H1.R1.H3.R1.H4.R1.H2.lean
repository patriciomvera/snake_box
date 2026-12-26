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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316510998665))))) (.fork (.fork (.fork (leaf 97317584773257) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 116008477155459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (.fork (leaf 47830433718291) (leaf 30238650343447)))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 119309428072601) (leaf 119309428007049)))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 50029859676187)) (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 32437673615379)))) (.fork (.fork (leaf 50029859659795) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))))) (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (.fork (leaf 120407060603027) (leaf 120409073885339)))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 8043618172539877081226) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 88521223348365) (leaf 121506840682637))))) (.fork (.fork (.fork (leaf 121506572181645) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 52228882915351)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 105014166282391)))) (.fork (.fork (leaf 122606352326807) (leaf 122606352326799)) (.fork (leaf 122608365609119) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 105014031999119) (leaf 122608365592727)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))) (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528744465) (.fork (leaf 87046201075363972919820304) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123705863905425) (leaf 8265006124671624741008)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 54428308889603) (leaf 23642117529603)))) (.fork (.fork (leaf 54428443107331) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (.fork (leaf 55528357404707) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552483) (leaf 99517145063587)))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 30239321546787)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 96218610196643) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494))))) (.fork (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 31338833174565) (.fork (leaf 22542605918217) (leaf 57727112241189)))) (.fork (.fork (leaf 31339370061863) (leaf 26940786663433)) (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716705222823)))) (.fork (.fork (leaf 128105521225897) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (leaf 58827831861283) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010))) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59927477723179) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 97318390292621) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)) (.fork (leaf 105015240155307) (.fork (leaf 105015240155303) (leaf 131403519221927)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015240155279) (leaf 131404458762415)) (.fork (leaf 105015105904807) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458746023) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 26941189333009)) (.fork (leaf 62125695688745) (.fork (leaf 62125695688721) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 7084346957107568115856))))) (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225878470707)))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437907) (.fork (leaf 133603213615283) (leaf 133602810945699)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 103916265447603)))) (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 101716973625493))))) (.fork (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 66524279021593) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 9150449853405433495704) (.fork (leaf 1531963) (leaf 34638710399027)))) (.fork (.fork (leaf 34638710399003) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (.fork (leaf 105015911276699) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373)))) (.fork (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687708)) (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 139100906021045)))))) (.fork (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021021)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971869) (leaf 139100905906333)))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 7084410014100092207262)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 9371810785588483047582) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341)))))) (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))))) (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132727140427)))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62127843418185)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8855378520966094717072) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 48933972369429) (.fork (leaf 51132995625029) (leaf 51133264076869)))) (.fork (.fork (leaf 51133264076821) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 119311307530437)))) (.fork (.fork (leaf 119311307530389) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 122610110881991)))))) (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 135804653068487)))) (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 8265145767599913156766)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))) (.fork (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930162520133) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 130307497681061)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307766132933) (leaf 128108474179749)) (.fork (leaf 134706081079461) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808365639) (leaf 61029808136231)))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 57731273498665)))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 1925227)) (.fork (leaf 59930564976683) (.fork (leaf 61030076801099) (leaf 61030076604459)))) (.fork (.fork (leaf 58830516477995) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979)))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929895)))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 131407411994799) (leaf 140203773485231)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 70926084202545) (leaf 62129722499121)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217)))))) (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 132507057856721) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 9445818464106941382832) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863)))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)))))) (.fork (.fork (.fork (.fork (leaf 136905775325369) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 70926889361469) (leaf 68726792364093))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3178761) (leaf 3293449)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3326221))))) (.fork (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3358995) (.fork (leaf 3490067) (leaf 3277077)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3326231)) (.fork (leaf 3375385) (.fork (leaf 3408153) (leaf 3424537)))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3440927) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (leaf 3326241)) (.fork (leaf 3359011) (.fork (leaf 3309861) (leaf 3227943)))))) (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3375401)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3244331) (.fork (leaf 3309867) (leaf 3326251))))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3522861)))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3359031)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3195197)) (.fork (leaf 3326269) (.fork (leaf 3350935) (leaf 3547567)))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3408201)) (.fork (leaf 3424585) (.fork (leaf 3457353) (leaf 3490121)))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515))))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3227987) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3539285) (leaf 3408215)) (.fork (leaf 3490139) (.fork (leaf 3178845) (leaf 3211615)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3342691))))) (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3506533)))) (.fork (.fork (leaf 3539301) (leaf 3359083)) (.fork (leaf 3457387) (.fork (leaf 3162479) (leaf 3211631)))))) (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545))))) (.fork (.fork (.fork (leaf 3539313) (leaf 3391859)) (.fork (leaf 3539315) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823)))))) (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 17046757502) (leaf 11678081070)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 17046790270) (.fork (leaf 86871082516496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 138548129792016)))) (.fork (.fork (leaf 86871619387416) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 116558433779736) (leaf 123155503644696)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 138548666662936)) (.fork (leaf 100066161770526) (.fork (leaf 102265185058846) (leaf 105563719991326)))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 105564659515436))))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 138550008840236)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 123156980039726)))) (.fork (.fork (leaf 102266795671606) (leaf 105565330604086)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))))) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 105565599039546) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 125358553464916) (leaf 125359358771296)))) (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 30, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 27] (by decide)),⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 23, 27] (by decide)),(m.upC 19 0 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [20, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 30, 6] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 30, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 0 [29, 30, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 9] (by decide)),⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 53, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [48, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.upC 62 0 [60, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 4 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 1 (by decide))⟩,⟨(m.bitC 29 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 1 (by decide))⟩,⟨(m.bitC 35 2 (by decide)),⟨(m.bitC 35 3 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 1 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,151735020720141,46182978195470,151736094461967,81369497767952,151738241945617,310099059052562,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,332092513292320,340888606314529,464033908625442,393666775060515,464035519238180,85771840229413,94567933251622,217713235562535,94568470122536,217713772433449,367281180872746,376077273894955,376077810765868,393669996810285,499223113076782,393671070552111,499224186818608,27651248177,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,178140481753146,230917039886395,160547220000828,230921334984765,195732665831486,459649822396479,477242008440896,512426380529729,442056560644162,477244156055619,512428528144452,459649820430405,512430675628102,477242006474823,512426378563656,28725121097,398961164933269543421546571,58794086476,63089053773,55033827406,63089512527,63086891088,34536232497912903700562,178141555494995,204530908565588,178141553659989,204529834561622,169343313154135,239718501879896,459650896138329,486040249208922,521224621297755,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,408630210234900743977504874,32174977212080062009451,195736424386668,208930563919981,477245766996078,490440443531375,543217001664624,477245765030001,490439906529394,472846644777075,543218612277364,208932176760949,204533591281782,208931639627895,208931637792888,200133397287033,490441517404282,486042933760123,486042931925116,490440980271229,490440978436222,481642737930367,552013629591680,427975384820241810414702721,34536448719079703908482,230925093933187,244119770468484,230925091967109,244119233466502,244119231500423,512434434576520,525629111111817,512434432610442,525628574109835,543222907768972,239722258862222,244120307208335,244120305373328,235322064867473,525630184984722,521231601340563,552018464051348,521231599505557,525629647851670,552019000922263,525629646016664,516831405510809,552017925083290,31947657371,33021399196,31410196637,31409672350,31408623775,33021464736,31947067553,31946543266,31945494691,33020809380,33020285093,33019236518,26577834151,26576785576,22281818281,3664450022650534889795930886314,66311590059,67385331884,65774129325,65773605038,65772556463,67385397424,66311000241,66310475954,66309427379,67384742068,67384217781,67383169206,60941766839,60940718264,56645750969,302267762492004626020765882,274910391472315,266113224183996,266113223659709,274909317206206,274909316681919,257312835670208,556419732115649,547622564827330,547622564303043,547622563254468,556418657849541,556418657325254,556418656276679,538822176313544,538822175264969,538817880297674,279308438048971,266113761120460,266113760596173,266113759547598,279307900653775,279307900129488,279307899080913,261711418069202,261707123101907,560817778692308,547623101763797,547623101239510,560817241297111,560817240772824,279309511921881,274910928015578,274910927491291,274910926442716,279308974526685,279308974002398,279308972953823,270508584964320,270504289997025,560818852565218,556420268658915,556420268134628,556420267086053,560818315170022,560818314645735,560818313597160,552017925607657,552013630640362,3723878398533908715133967536364,295012731564574974149791982,24015403061363887770891570612670703,2416686261896018120986900336880,2505885644570463920013420826865,2525699939344351588941450088691,309522645737434884140306676,295005647204103767823323383,30506011840789485172599468301488376,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129757137703194,120959970414875,120959969890588,129756062912797,411265941475614,398071264547103,398071264022816,411265404080417,411265403556130,391704363136410020340699427,391706724463775439332184356,31289353326164871090469,33650536567599693697318,394124871286943072905269543,33945864629959086248232,191337842970921,200133935993130,186939257491755,472847183614252,481643276636461,468448598135086,481643813507375,472846644646192,481642737668401,226526510551346,235322603573555,222127925072180,508035851194677,516831944216886,503637265715511,508035312226616,516831405248825,2525699939344351588937154498874,2337514919485463383937099796797,2525699946428766109927489311040,110874169665,2476177510334501902959153615170,2476177510334501902959958921539,37635807919851809476933,379619974628471217820340551,257527913381994995692802377,2079954478262363281442927645002,276870726549865660946780492,116241502541,111947911502,102821105999,110876397904,20203726429766389912307142815322454,114094936407,4209126706414113260082641113432,29856974723800339790458176694391129,461828554846805744978694491,473913975381508598435877212,2476177510334555939557612818781,494455678061052546466845023,3109936301521524854325854933344,2525699944067294602927847412066,2367220645020199975997378335075,2416750342639204063090515775844,2060145022143449308805405741413,2476152119350389026202514690406,116241895783,102822875496,301056917940763964056211821,5709682305685905030576451060872606052309700974,36750364204313750999408,20771653705709708026163038458679665,295010370147117758516138355,278084965896596592349352309,33650536567599694778742,3268312835528038054057002471800,126291426936989628764777006963582243195,102823137661,84567363967,102284104065,116242747778,30830500685095895032031022117589380,102286266757,113023684998,102284235143,110874038664,101210362249,112486945162,2476152119350389037211321176459,232141651959884456358908300,113021522317,83086161844304760700203810415336296848,478750269027835068952154513,484784271504135513069195667,3723878398533872666537954611604,102285480342,3819501137640591768,3070237586602510439716137669017,232141651671581512439763355,37783490022612003590558,232141652103999644434305439,267200943162201960253231521,232141652103999644434764195,2198811231504886504404969623972,113022505381,102285087142,27747218134252147839400,2535609513438380717716632736169,37783417958417406103980,3783299521305122794240196153773,2466236504464184582819367489974,470287788290532664729211320,105505984953,20771653705709708188292620749050300,3367337156862788469287586763197,8600633083084023788327799076557247,470277161668759962972721600,67797605706495997883648211980384342468,84567036358,3119739471842978618173023195591,664302963572076130396118206641637491347912,3070244840157428127491185906121,2535602259293131225968621687243,302266286590364541470970317,2416744297419774144189433156052,309522645683402684265075157,20771653687573164220604610439746007,83086648552810605844948581005076337113,24015571433298488652639064568369626,24015492190628864552925920927945179,85080896402656397139494066357909393887,309521760167618521347166692,105505788389,170161387157184808187556202357419348461,70456386216624327301416111297609929198,102823268847,461828407236833154376339952,111948763633,37192869928888724754931,28883300220580992939598538756723188,301056475002715806500065782,309522645665357482517565943,84411008364206417289128929221346529785,37783526058004213338619,102286004733,3773395998924588214412358717950,301058984048140202855830015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3023069172665728076769416481084811721141207767453838834210096174742622068769826811759659683829025945215573944500110140888669318671269788361149160954501730218409175286750395878309839883660618862105845666586062593175351344581881042046161413073342371059094737489757774235761930035224704746183376892783066082816237512499992414841265960830531617337913985964780982276983302530571881529385113903957030873051350228878339416204138853757926122329371688508659678513521228977424735760717719338138944246475976605850622275245069596417061807544095009676627134213881496928482574603484354748795222554845688056688640640457949248959167619713586154167684369451447270761366298197352730440558043603736832347544601512126070447209989822758427246122761698571611164021812597263709913920292895689635236945399275124056628403546405783796273274267926599470128535494175917082347539942535487564723746025560931652182598208241260577346357885804944686021175041643955051731942022560504303376862903197964510243369518245411919556335975114016662331916923759068147079060101976866405938057755685723494715710723877253218877607129131428995610849327951140241755378966894797385055133906039894147151654409768255887944061504263069717472106542061560587422013116295446127279401653340698317450448088783804254635024589260501079866751459896825146533519800505596099425158856797681771747483603196722269285276889799104705383411738392297124910987970885800670926225355712727942121890247689644916017737550001252337983462386167415364423453864425011059528467280691734273044158536659621719908993185215421941451064149508812787533425639690700380000455881300224436876050316534925404259277920952106608778576202403988633203479069930639270844562103552855712318333900117582119921899731562227551237687190364205310258287412685835958537959141180967469629041557214408822298201939260910123684907233681388087610653187907086799142173161318483292608830163486962168285785656227324675182194594186677927173553644538837732349287776102730187157950601350897049004174003627298125673984624590985908213229799040130126350203253506076853340738577058628443601876278539061264298121554275441266979395202522563614237479232970836222269597192779794579157557240732658350164012499769478769393271634241188339954662553388180926854788142960395103924649814722406097519000257096876164329150591431360876836405282805884642802802348593539321961062934318010910986106657736320221011709599474421336105473943420699291130998383449807126201008610927877696189632949962891569566272882156051747760349887923722760784069356692442421426497096483430679655962283093721146601333391600944088893252174581958436583003841101628691851167458026058391836248501865862674953378980297261354850656187864516998754758737369492359076824271420870484549661403838566590068686843289915915559412344887932920611165117407413479246887402592992792416367977016563227007000668059298075763266285663968802593081070239712883336574712546624490536206031614904675870279252457013708764712801636409125170859460245752357079041562739166445366088586860319752501712893158024647642505517530036731304551223758896576065760808688863902995883708561870045418526415854617510431751072565353899572667407132227274890432257139306233345588820750062461893247629998477004248136513163181875804428692793264659179049939728080539513549379963970317112800079895875643597083867761245589669048421205442767242579117005242496708208961603837014267645908567210372715023888996672830237298932605510202966446671928154860122220445752909560712104190488946092856231500880078624199276777533446031569808991103459910020311102408689305117981742191487047345267622113456142114153763198092660076230716369655147994082037857679104564926236870405135414949942176052919304933562990217991295890164646168194595230858597205076567959253186010793198852201970376223779775493587888906360654323620311298743386788131935087884873727775771648368602192006421011107986565578068860420083262238471879296440466179359050996843903635046763444401361379989566726381633386900564803814010286109235720826963687801576315455883951908638708379159360325777066627778328625089723356572275562678380780393195039479951862589038962057233491048648593001259538387869598467190309471326599228534854814592153069447341877084031352363809857025261201188768344870918051926846593992496993129277377895211677903923605467244379441376561258061474320109563936872767447578438524096457533838285242533836844320434142283778359461320373897267433653761015721334619422654866834558422091778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [83493163528,111950074377,3793203041324257920268678074891,3783299521305122734857978089996,3525797111177821447951515521551,4080405130438466144045274894864,114095002129,2941500292524776632087035253270,102820975128,116242289177,99062419995,284125610047548079492993565,3723878399419406515654096589342,1881880445346907620353327534623,309522645665377284733538849,1733320387077744279796490441251,2535609513438380752900200043045,297430878405763610013012518,309522645665335495506235946,2535609513438380695726400180779,114094805549,101209903662,302266581756288516842918452,309522645611314291016176181,555392668548685884668290331002590109766199,16815420743458435572145318164672261282710884927,2476152119350389026202514788928,75729922594317519256485578309858745209281148339661022053995084,24501695552863879513411458949485134,23203690671332491853376231406244432,101212262993,3070237586602492414317411734100,24501695551654658545891650421953109,3793203039553154298817187156566,696982703330798953933988280747377105998426,25151356598886822673028006196384349,301058836456188620449813087,70456386216624323759461067773664432739,30506011840789780536712606355067492,115170382437,461828554846790351815905895,3367340786149004507199608328808,24177890131257704209623073411109483,30992789678531565876414272769593965,116242420334,479948568225676996370371184,70452816175774495827795735522111001203,479958604479581744309408373,70457359891139638563532955323616924281,110873776762,115168023163,696982703006230821012279327862065770959484,3080141115182015798610119889533,24015403004544226530929624579445375,3733781919438559667073520112257,3119741889989765757008772010630,664304292800062000911049284948660000199303,2535607095586705433272448357000,22716853402797709424417319644861066,3783299521304960605267365433996,25151445798269497118827035401425550,114097164943,4209150892753042071183292895888,37635771961429442106003,253228318989209752806616308309103350426,4129908222390964493305439720092,2535602259293131190784249074333,83492639391,101209379488,3723878398533908723922275439266,3723878398533908688737902826148,25151356598886822673028008880935589,116242879143,25475914766626949163759140548285096,3733780710070000138483015848618,309522350535497500080345771,3763492480676610742045980365484,3783299521305122734856098255534,28558900509164714133691705498047152,3783299521305122776637540635315,3783299521305122741453168022196,2416716485631858346873209131701,696982703574088768684406086027454928884415,28558900509164714133691707108659905,24015403004544226548948421135438530,30506011840789780536692826153063107,30506011840789780536677421714019013,85080734083956028483959120700346536647,30506011840789485334709255623971529,2773092081588683954088936248013,3367345621852282965716307153614,2535607095586705459660727423696,2337507665930509660763399033553,295012141268764605510226642,2060125676673734074760981287635,31289353326164871647957,22717170333585490824875045145940694,111947453143,298640689452888005488022232,162184964378319173067663356096038965977,309521760167611944681116379,113021063900,3763492480381408776077034001117,374776154674522877107835615,3070166259093691429063660081888,127895220370994013727906730510039206600894300590819,257527913670278155382723302,27747218134218052375272,257527470516024240295744233,2476177510334501825987165655787,3723878398533818651929728488174,114094019311,113020539632,2476107384224384171163910050545,110873252594,4209121870120538982411143484147,24015403004543193405159708329284340,302259497341767517918794485,302259202175810550217937655,461828554846790343225611000,2416716485041508486718147039994,29856974723799011120428926998319868,309522350535497504375313149,37339633152170875228927,1350402613336522240233946066489203586142978,24015571418791378817272311907095300,24015403004543193405155310282773253,251480184924657299323392774,18256367490790653247293427181458183,25151356598887265412911167240442632,29856974723800044570495402229895945,4209129124560900398920001327882,1393962083753946957825938247001809552675595,3793181271361012626553895588620,116241765133,30506011840787714231125196656087822,1383073708244919693518825412262762254242575,2505862675569808703868814103312,309522350535497500080345873,34831632655246777520915,25475944477188039748974511996179220,3773395996563080669823899800341,696981373615926283982748220930853237166870,111949288215,156867484428278604078075700368811660059,1246944813012393125806699218289617168831266,374784861591768861665694500,3070233959382329738058779628325,374784271350003903954096935,2347400303698572666690706477865,2198811229143649199982066996011,3466348180898822679940456747828,3723878399124258614864468775735,3783299521305122770042350179128,361484464525216039005655867,70456386216624325530816945786311742268,9317956058027188911068416241286539404453251273538647954240,32470161148251430589250,454574999821002989960434500,37192743583977506771783,37192743713720954688330,696981374102783361978372380764608531010380,116241961806,29938104371886057809117016161915733,696978714916565614411619260651752140182360,277154422952952319776017004200585204573,114096771934,232140618113349487755760479,84416120135592052156078966266611766112,28337117550869238256482,302267467254038449236808548,4576057476125528934,295011108088938300936131431,29856974733472189105270564448539496,127895220419994674564521869248765150071068923040617,20284846164662158320711406885868396,2476109802223759500190170059629,2270441056083287990353557031297974744519538,272041074722333990310548344,3773371812585659403318149387129,3793203041324257920268679123834,16772098722737419833344466591986353492928369531,23909772878986988360572,32321614270791040504702,523482737404368250154554240,232139437269527187454071681,3763492480381300700669818606466,696982703574187872805471228394173193687939,307094610216265481500693382,224887063195659512342090631,307104350097061633353290633,28883349741810079809523759948370827,3793203037191682791817545257870,270826244341085788651361167,3773395996563116707419159270288,3763492480676610709047746139025,37486702611429177889683,470287197922664710911759253,3763492480381246595901639005078,459410703171527897864082328,2505892906980809658449489990555,276872350151616307126080413,295012731564574974148907935,696978715322154376894088127588318923494305,10385851581424081578169382155883430,680637185043761743939122031412482794525607,30506011840789780536690616122512296,304684728561435151883965353,3773396000105323967916474635178,85080734133505069652937873131429991341,2416724952245188739340851319727,10385831803405642649062245852812213,2416724951802412891149093475254,244598398151462392337370587051221881785,374785156793719442012574651,2466254643221995685269370573756,468280382616925646485327670351186534470590,282920816586847321784849343,2515763782460643948986347033536,2515764992124333326563903804353,2515784337298990773607721866178,2377097571032919215550838608835,2515784337298918632445968389060,2515783127635229254868411618245,2377133843235266664079709705158,301058983453634264909747143,308312538371322039957984200,278084522940520851268703177,2377115705658155273135950140362,2218658173032152683010557219787,2466258271770738362762127217612,170161387157173928150219507070226404301,2278072040624667082946726859726,170161387008599359229157632466894197711,11419359170176116552926439706195669357109973968,170161386850116436651447357371641238481,1687964714027935174759746394394301533066197,2466254643222374073399976661975,3763492480381408751883483223001,232140471080015775978755034,3644650234838908650420291539932,32174472690159508329437,34535655966782998516702,33945288098829449794527,26861594246142497985504,34535439789602838221793,34535655962384952005602,31584104822205959607267,29517817271173190390756,31584104809011551474661,29517817253581004346342,30108185121534821667815,309522645737445879256585192,33945288085635041661929,232141652103999660541088746,31436639013189729227755,360275537912893099765470188,340930363327552033328272365,442485446296811935570007022,360275538129070279925765103,336094069753274360757031920,319167042135229309839873009,324003335781555780356019186,324003336069812544786797555,355439244482743809409618932,423142632912737698656752629,423138205676134613663028214,20203726411630141056451534640911352,308303831273901293110203385,308308554216915279507526650,305885389230775280165753851,406213243949297436000261116,253902021276796855387788285,3070244848864345375677988148222,1257819624170995367112986006527]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 421867824775859623058372233867857028928296730303735233844725492237462594299717425293167278894967167829782876103796467256556760068341271243987583180566050308770267161972520008513478369404614024952587313620568924867813156587229094584303765324253575414044281954635917041802184116744836382524733228143624539113914034578921669305566650358789714840636608538671855534186325737914021181233537428492039732290866948136720806381861715478032482419759010903043971349277747363532773842501409878420916140783049763294421802476173161443275274291304789433301769000185353302349706161490922459557083326873506773824636767550441749367441110509253056576253415012727954467416610951344116421868296977829305873695651746002855071424805455784664033058477344373445248122346269393350142059638874515185189448780119095412994192160253471035868138629367126908330442919759358160913982967700010569327620087351165306021609969086994744665622102603904924665362996505302355642954790979682634386426936892623736448248201888257215278143523967937097241374586638457361833050802709745102909281940268018524950682690981290315917255398599989346564420606278818970316986948322114615278685445074321013359464129230478011718323447916617138154728138485493751902900788935951186900419301551953544145208869340617638381166139960130135384851117329717874919492619113834358625977668725791875236465399374595444160565359269500828283416541146571621830376284838295058195768818550121822093363455083623399703134761679037042860549897344404670214827786371012458219502767507874272743504246152293794142911434317619323868667453003807437798318984940203627921604575316640492451359433305070738433650994919482528907571879349507854165753778348667611319275408498649370128876694050777942610321500111383712703713490784535092091769349947786681193583694074291589897982143801240831547720037126008344067063823455373058624780235989450619474631234977027166438555464901147487698266047964710010484505328297281197989573318249508618000148465301835535715948794227584598271978736479855809067324168948607968935194706087787579050720555665496132485889745984801378718241914849081387659655970663550983613815055363003550397158934764562811855639283436918858297252644142840517265232403379474045899796879093781620666171793876610637271636400007767678456087891029606854742499663070878909615180588917823799483808816226675906716894936000837550981914390346533733853020780697842487783309670248771997931485442255512263405686872846242091044089932526628034512555521648202727521179597572732470735187493588028929863327264359482745585130253975867525701892189666961355937863275869842824722719743949496859520575535369400940979108194488229371490682787325019302910660945047963064946350684626037502236108391134719282813033440836188050829187876449814657293736052639622629951701659272317037011047954219826704427503648508466262234325066706199867468264913408038698701073734783445687235194425226682859587769553223040788499507088586430617829870751349331040060237838087739710373168071849867633147000121559832947621760186212836542057567040824308895047407392374470602303360286047340750406461621216251194306644311022591568391672652508266607967739519117498765078345911193565757160782998797330206338140486887837524184623094227162950673639651686295437094970535489183438472606994393934664997409200270615732122733065123635268099018567408160599186253258352714487929009611259670949008155536142711240160811883486509809813673822690775894066804339735943920714734683710530448217598025254462223671172936130217086735456028566373824952617173059994102710107960843257583838811704369540087962292415497226802231896599998557997196833759059580458525920473624188589409471767349300094386500643795247329207451892242125222860220194447755596428397619893593527654425706634540298485665929078653120608560428628271683279298210883341063356706336018703179568611132646611978341517889519605055951671764132862350465966750087068033693864267066710380369908963861867875426687311746831538898368470157)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3723878398533872686328894493696,3723878398533908730530352501761,3109856503562975099229216084994,8600633083084024328786146398639107,30911660032861337989466484223644676,67796956609947007405797159546214552581,493256788495342665231176712,4119990192014934616617689289737,493257378863210619048629258,4120007117861997082942353642507,493257379079431785848837132,4278468282136083506145896502285,4090253029095270880087980479503,4090272371908672979719595070481,4090301394983969988251246466067,4209121874843481996410426233877,4209143638755366494641562391575,115168220184,4248709354123799555275068380186,4248735956100614165207198209052,4248757717651027156438692467742,4129915477421837873158001595424,113023030305,4169507793586349827613654258723,104430277668,104433423397,105505526822,475112864947218479671546920,475123491568991181428036650,106578023467,106578547756,106579530797,479956833592163865285170223,484794898125908214825686065,108725048370,489619974782594029768021044,489630601404366731524510774,109799380023,109799576632,109798790202,109798921275,109798986812,109799904317,109800494142,282920816586847326348252223,282920816586847324200768576,282920816586847320442672193,282920816586847328495735874,282920816586847322590155843,282920816586847330643219525,282920816586847320979543110,2515777080644479565913584047176,34536232493511633540169,30255578934535570723914,34682797512225863111755,4863988760683451470,4863988756925355089,28337333750042583897172,28337045488880106607703,28337333719256258319450,32470161148247404024924,423138205676125801732084829,1267804147680352996499180033119,2505892906980683546669371757664,295012731564541987458782305,166173459780896683451945461498086233188,295012731618624756815860837,3723878398533530386369204687974,3070237586602510439716138194023,232140618563834795087664233,3819512132756706413,2416735833167861145145346495598,2416739461273719756116578145392,4576066273292424306,2476144861072528324441068770421,162184964378319168934655794120283395193,37488252071820866032763,2317670402747001198388252251260,30831778316589461103425851427263615,2069044412102195597138909847288301928584322,2525699944067294602927847085187,37192960029468036306053,167502525477800362327216208234809529480,232141208373131048906036361,155537688445777277531608459808732091531,295011698492852656843920525,460619628919076135833965710,34683139858365310702736,2347406355559875410397355840659,26861594155954623845525,2416735833167915194939288753306,3070244848421623515705372251292,2416739461273719753907621893279,696978715322273227600782983254887592301729,287752387290192760381084834,94230647971,63810651965122397204138449283530167463,2476164203885642158507327034536,2525624985795799388758018593963,2129510768264001333967905723564,2476109802223759500195002422445,3723878398533314149815147074735,3070273862641348312204681221296,277154422952952319775800802829289526453,3733781919438559667073521161398,264782796933714012697236664,166172485977601756558102564550025909435,308303831273901288814613692,34978161647371867460797,2238410805652363463629657445566,295012731564508993519981759,2179001772729533281170834887872,2466254644403037751711425893570,411048357058066173695497412,166173297343346817027320409715485775045,166172485670591416561234960056685761736,10081102089498557185378438078499934931316118733,2228558066273847025726294824142,27585226001110549700297291700278486,3109936306392582184694204404951,170161873954818711302031084893849523419,309518217852245263755678940,28883389355890008650011861386040542,67797605706495996407872655087577994466,25232347580763326756366459656606947,25151356591633120091309052928169188,2218658173032206726206085666021,24015571418791378763220315990955239,2416730997464582686614689027304,2228558062140731386156382819561,696982703574019444042058530777271878259948,3763492480381300674281539540209,29856974723800044570495395517994226,680636517184281176642360187802761217316084,2218658173474874540779586458869,28337567983399742739703,282921259308705095377491192,286549955535177423356171513,37783490024808610927867,10304672454428764718536550725424380,122302606976214152304122268360259015934,309522350535433726526887167,2347400308421443552718617187584,2337458098201018016701543388417,3109858921414632362678089487619,2337514919485481402737951380740,19148892559436573398894741836928261,2832520458062155433599218324743,155537525928988365603506984596575098122,309522645611320897482626316,3733781917667456045622029194509,287759176754980183470413073,2307797108824925572868450817299,4107742508908418324,295011108088942715088803094,85080896432399607344587011642351162649,22068380863841420033864592078935322,309522645611320900167079195,2476177510334700109729860490524,37045314008291889779998,291386101481450518387627297,291386101679666081696847139,29856974723800044570495395249558820,2535592584787124932802786137381,2179005401573027461312218010919,2337507670653596706381431477545,276877220776704463463421229,1328615238961551985241418645183443440244014,2297893588806168727225953850671,286549217611371284277499185,144902403888464179111295630985744356659,15578742729772703643040896451089718,36455018197933184128312,1285060426603059688528929517060357298853178,2317670402746496790831940244795,2535582913380531986983375869244,34831632655242214118718,2159214077718472558389831406912,20690504250582623067170107717326145,309522645611320887280112962,2179001774795568621825156584771,29518339723916216669508,20447154954256206821151155791467847,309518217906306051203831120,11240887867063642683024573263847597223783634258,295010370201167567220512083,309522645467170511610942804,309522645467163914541176149,696981374102832883206426034821534257517910,286549217611371255017379159,309522645683378491520423256,3109856503562993133419739551065,193451598171349688572155226,3783299521305176813237878625627,1350402617231220314772601216797487557383516,28042438110221288936801,27156489905753658496356,696978715159984189434856885181354175927655,227305653569578170133058920,227305653569584767202825577,272040040677724198036313450,309522645467177111901934955,2228556849082877147605302121837,287750321236831137860654446,1862070986719092325309359887728,31879811277092125316467,156865536980183764192241651472345666933,3733781917667420008022474757495,1285060426603059688532029074533869735122296,67797605706495997293460516603259196794,37192905966481298560380,2317695794469416249623635301757,3783299521305176784648696468862,33101942368427631102561061720888703,19230042004891513066336222298772864,30587141469531504705757496295855489,79734543746,1328615239529489181629569740785372501120387,2436561009897618968197820126597,276876482852898333780481414,461828554846816746537981320,30992789678531565876414268742538633,309518217960349229013046668,9367738265731277411833979673708073549715410738048250156430,20690514167402745472228194331530639,2535609511667114973284484846994,4209143638755366494642367698323,34481304692310739782954165007095188,30506001937269466199600823354561941,29856964820279730287453196325000599,301058541308287839143499161,28883300220580402643788181124978074,2535602256193645803445099730332,36602375944750834128289,34093618750726335108515,305895130084535885419648422,10304702164990592849198520632841644,170161711735163218228666941607145117102,454574999820996384031806896,2228556853214911784722152953265,167500902667128020416826783050263827892,170161387157184804940532860442506171831,696982703330561207783996320649941906822586,461828407020607583086941627,273244834714925284021343676,309522645611314290210870717,2218658173032098639815028774334,168167626213903181131345639724951934401,2080011867345974132072969990744461946951107,10142373488557809100456557798528453,37634727000958949561799,80427868191265314913304215336900892108,309521760167592154277516749,305892768649011490688341455,305892768649057679571949009,3763488853161210035830299432403,257529537037775644066321877,2416735832577565334785567102422,555407955725550533873889756378362844354008,85080571794990405781694210867874371037,10304682357950407239145874806576611,2278081712621519810338830161380,1393956101173092447338212755824855945844200,222466703393909317098968554,23204334450932379557535878146889197,3783433726238289540885537297903,27599482034482358162928,2535609513438380730910772794865,85080896432399606900892277393736373746,1393966071762393435437805589955222802798068,170161386850116436651951771525023012341,696982703330798934589699265315005591983606,30831778246471320627713809648096762,32617663014660034663931,374785156793719442013099517,3070240004454149668973682398718,2416716485631804297076852823551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 718709030148257276703361703977106272782394739257071448226611620454085653038527640271197442656595711542718475546912920007402331439811069917103463942876368916094613059880525984180270587365650744141912695252841061665416059704986103372004441250078255751336145304433236916422579828766913236645104527016525327004476697745502502845702908697631218022889207451774352237379503118469057300928902773417710260820952014420131372690602605208820508839136670256757850701778290288605650723174373518624145516725615373758001028012682609846694273050652072371114165661465504650371821973578611289120668186582751379282956132177159659293269703591418004413755803854585685881332146345773377765718673460400783399973629698312097332710693144976774736460189949665466715637030209354632547944101923545787420203550784651833486182584829315722014762881831450134622110287428681465896406537154745890914301038125597228349072550329346851678155510051074975522704392945244622809165246328271837855990308406053436401027176217934783941539290533499192388879534624459732418820655499665653964192845588335760836183047184618494252199890754642293129301545648592939240500802188853759723606992800010726878830620134034129159028239086967009667081880431367880851471692934438342054702647806356585719423971523188912398759733302930282717586518312357910100451759633972605923988959553561312268364798901013951323030096477359308869439709845493810190741384140958010328056740142027718224090131165440305219186647140222886102490198843054588478376392080428518326064406988649221955766888230735602451278162978627787967158190954494447576115013684900307943611228370994899782536635671275702838506198430073691776985713591972566730836744056548583352215056575509414469260454572251370240235110822778921242996241228862227419157659549630626200897631788432796021075515331996917250075790489335799413929514605716220123454509795350599012014406002070998316753865847737106166065422907328854786153061257700339254070762551568326303416762879013695163349414559706688722774063565035993710934602619780247821358585020957735615723774926471651503233139600987406105660653565377426290096402437731809711014638316271965171271358421083404725470370128235193300674007265187549286047784149268581278131774893218164891849950525467983629287167921571820154351580490334369707063821218977846167509503529064801175229960002231989536314218815101898643358451663379143364006839216125442215387299799498366786024718422325026915324348673204793605468260466666901551074878569826293994708830261773271498499206313350746493713717548405096754530796641621853595623047011767598278752272602709165699121493161507947485200776978491059676965243340623712995267102214412092397969481360153005109284940664731224812515802396306023471761286144667100005887762294645111285211062674717143077367057827558253871345614994573715199587354170471394854313579126425190588156152890143452965807629564604928372786565352065175665217150386205406315124451609990050872218323163780421341842524628440934744090072498800096389193646474631276390328032356995628893236936116753207212984990944354966526344901590537730165204205902894886575667462676036926096214160338726646797422448356403966621813705249709985857939194038588586323508970203227261093754868675945329120568697978147694655086169798050904700671625707258546778583912829419472335286410369341425511462620029476023821367629342087672176411577160939127937526855886310638176214813604179504581438649074576034246969291820041544718670751808500846952165692859017272903917619769435847257027049985855047501540101585344316834091918718125842321896109926166172868353796765684925704137848498021181825319956310213615096089177436183323973128628523252644070451874051019821733149521793180653861737876403140922653576083613791785161003924696307160349040864817147654002380350526575774497835806652903557705745771916968819696994508541735452591034394411955365048881406058075760948802567605183120479582714552029331827205101795269498176816923144693322091688581669385106437129724129243488470605927548995545321144154614811731815227476758)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [257528946742000473762338304,303470489268775985860318722,135596834322724938003780128137981990403,1383073708244919693518825412260563230987784,309520579431856254428026382,3525804365175551058874964514323,10142413177601617588666006243120663,1393966071681293525720833335011433152255516,2377133843235320707275238151709,36602447773617727247903,232139437269527187453941280,3466348180898894686956422927906,85080896402679367025142574303210149419,295012141268764590743918126,454574557099165003281634864,631635859755516942799583184777927449515571,443686401555536114834609717,422248705955384,309522350535497504375313977,170161711735163212030488837863302501948,3070233959825051595825124316733,305894981537693609132594750,305895129976429699126924863,1901671769201714720458137409089,2535609513438380704522493204034,2416735833167915194939288622659,305895130138592277502957124,2535609513438380717724418381381,2218658172441802829456323122758,1355848464654430051048671629087049395476039,1393954107331098769964994128340561229256269,11151712112846314364934975364545932863846323795,2476167837747515523384649160276,3070244839271966386558696986197,2436557382677474330519436203606,2535592584787088910602568504921,302264220284781517201020506,20609434034498828371778074795054688,2535607095438789189509510108769,2357267556533595338971657311842,305893211515041631793321572,272040631477986096472168040,11419364598742845947864640156965162319815382637,307100218206544116047681135,5709671412662073875523514545575574218505492091,302267762492004611255801469,5040545601560716992998840440027482803316921982,1393966071762413254568725784189608730302082,1272149491666300458289085926913464087531104615779210887,170161387176995477069626962895728023183,3070166259093691409269766526608,374785747035484401603122833,1252388663997044768903163283301146961122964,295005647204103770776639125,36749301299813494134425,10304702164990297935546492332054173,284125314881608709078587041,2337449635720280714297320445604,257528356446190115056555685,227304768017763046341252779,272040779520321841877620397,37783490022612004640432,67797524626382444011397843746247808690,2327604145616478826740408555188,264782501767774641477981877,264782501767774641478080182,2268154009510857614275298367160,2505882025615091126907235735226,3070196483124643542324197758652,24015373314535170207209913720805054,247858867972308196580267712,10142403270453787094221273487939265,696981374021653723560518189300762537137859,34387757689040325973700,30507259758094297918360070739728069,478752777568851908727477960,34388009943404070901449,33507511276721658901699567054591692,2535602259293131190783443769037,2535609513438380711118757664462,90989450219101622767268362187481719517346709640914,3644650234838800546445638768340,2535602256193681843239114413782,58491062406781639478676247560183125721,2317695794468947829082900403935,3109856503120181183866148919010,253908023169185270478725872963636598501,10304702158946406833337084407158502,34156488999187795608453321167869675,24339961188000683932649102191531759,196735561181581219042491285537764316913,13381906321692208969381112104743418109030962930,276871759855834540557342451,253907698650631610280138872415893886710,460614315662265969858451193,455782891505949016371009285,33797822254624552359687,276871759909884328860096264,295005647150023189973276426,162184396411408589521477366148541585164,625363248862177752031207093051114491096197287082891502167722694424,22717170368644487329768272528840479,2931567749578026543114636859169,37634727000954654070566,2486015740241567314530686474023,2515784337298918632445163083560,227305210955804592599897898,247857539806734889492551469,307095494705136548119058222,75531605638874186625728054186433606664068735176385054102558523,1862054061462415769924861597503,37192960029470452225857,35422018535405181605699,78432889818080562102233055728447395653,304682366567314857698268999,138255290195436806990606803145022510920,304685908918776304995669835,307104351286161486278301518,232137076789023220387845969,2307798318193863412611398244178,3549205980934084435,51652612997558112589652,33649959941898096777045,37340443892473248225110,35126834603619243169623,37783489989615380240216,37340461887071689807705,1901671767873459075158502283098,27156868263103848159067,459410703171512495842432860,308308554216915279507199837,308303831273890294772242270,276876482798848542256011103,454574999820961199659194208,264782501767774642820323169,20771693307695803481609416015353702,272040630973543352835118951,20771653668227104029385433202825064,272040041236183747312162665,309522645611327484350404458,309522645611279105838258027,309522645521233511772428140,20771653691199793853294324052137837,513811036672437910421018478,301055737187024657055356783,302264662988605082016061296,243019918301084286475343734,411053227052551430178740089,2951402603913293970901254084474,1238086335987392001253194372987,2931588307957733810748174931836,3525804362961725590651708675965,3367328694677325181649181906814,2486073775323033812326495164287,4209143639198070324804252407680,3525793483957514632296224036737,2525696320241621097392370751362,3723877189607999037300553324419,127621060600771239709948209184481744772,2535602257226753569969767323525,170161873845860643408418250540420437897,162181394238419629127263435800323299210,2535607094700324881042642048907,155537931874327154347719162468929378188,165508034338067274143738734399155345293,3763488853161210071018967537550,4090256657200985369275139725200,4090256657200985375872209491859,8600633083084024112648552952436628,10385792168770284481460194453002134,20284578701906152033814639065143191,7789386226204146541703005213366168,1312287004208619690571254432823024769505177,10304702164991478743359784409110426,1393962082617983458752626010424546877773723,1197921552703522932728223795431397799237532,10304702164991035931339861804750749,85080896363065285472934564519535351710,85080409535713575534448336886492698527,85080896432395979681468193672747456416,85080896432375420415290347995272288161,85080409565416877166995646704291878818,206050379892671439265848464571390039971,85080409565427757499354152972433266596,253907698650631607918955630976775788453,57163132643667681455728475384666265510,80427462463830570631743914838069909415,77102688553871819059429653044181702572,83085512351595613066579389929799948205,169496854308714830139764693340192053166,252580904514281318110729845164036495279,2052663664323876836022251746954880496637872,555392668548685893131951695983097139042225,1023691663359497750948041213714282748483506,680641838234351290371258127511000225191861,15612209517943605191394862202922440310777485238,15612209523925131172426983630989572082039035831,1137445807864647083870656279453923267145172274601891768,9244375313765968602896380110397918853172734368122965006265,2476152119350389041610709866426,37339633152170874705853,276871612173769171545462718,9724170378953137392157761085451192270042699715,226095842306254599969642436,2505877188731221047675273091017,10884048715314325628384766451984207245547149258,2268132247813176961412035647435,29856974723800044516414816594991052,2505822781313395774426030544845,2228535090779325331316591237071,2337514925536680037839022495698,2228535088418015971499210840020,1355839158516600226704341780665115432982489,2416735833167915199338140571610,15578742745490510257565925365520348,2060180078778338590842872305629,2060180080992452322434877003743,2228539926335264039821157898208,15416364608281867225941056737023969,574755257493913148312802449444337274686785209520625636,20771415987368700022588562332882917,279289906552890390252820454,82218566849378011764471231375939130781517284906994,127619032151815184474087564376008562675,1393962083591568830286930578492757469304820,3109858921414614328486222698485,10304078168249422613473980783990776,149555107502112133697378280161702844415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39938781047812377053542516548431004976047470579556446802874899320576275832424104419320159313538901589497196988014532641452465533522891369779186260216292436610870642383272445521725176856084374630028558601372360872309547795759993919873199941174072985720938291502989540630558830059857733760713379022158264797562932347105676088095383372849705321831992133397862787732096960357175343689830364263740777371859524024126822947332779927758014162346135826295539131994247017253685578362027062445308770546083150259555791963776437438529137582841037863882827407790035923449081067146122805205290720585459933562675393235711804214772200050980017706974375725273060632300866587619684157076335181145165961534040666498245028016580935241743852058014049439586693835051164406447154209692895598467743538315752898208201106310088948455547095712107840799188135979672747899937278997767198319529999741569197212370645638923571442400506601507194349400994787701332690027725899632758447883448989742984032479925418923640099168757444385875731850450780632400450663993453647393011964020263634701675251963868896589555576511928792727401941234531098617414281315396005717349023235869643918919468287415363328240240410606259577761736439247801762308254672920297911963189424103074980402813479904033869346966461239579625863662521178632280807149685207638847153324823054034930786308163241630869700467960461293461189557834573443249531829884266045922027845576947565097572417511053991358910148022119154074294597370213603735018873592836193045159472363006748094666246505939622692506464236702165262282483690058579973584912511921625625946567145735257719940592114195935110980878017153019612020449726560489890986589202187408065645089303450378430913055983025471807704013605218397074694580629540673839686816243842238500055732200632488032321744529321535550444957771050172341055038856959335826134268711100457729355216510176321701702376703019316884967677715146577047093293618498105760763389689383417508145535751882744151819285341147724182759336344161417407779636284205238686530119186050753563580108862002301434215993145295537064510906179509212231859070514930433846751545999818705962228802815993869010571494646004379400293201531578440112693250908157181513334114670940426976638259197371290256022134848416063503649236001869718082279814284331147426703615934097894822550353511857272442123153882314723971284526045462895847002940077333474102559490327017681265373178489411905165093388250917438507344528113206999142788059393198201733316739062438878044056698654236598360753016857998677797677631154251525337767358901692620727807448560629355879780151664704769007945274796505602762132457394370246718588964905402249576269643677737176220115636310422452991584478181996082143115247659192005237168918993100974851640007177058399135215552285583062075823474100059403592573926661318152860758501594876098206029662266577029908806120620800024773539274046733421544296527358705284864159380301976176669276127116427073037635418538971389930558400675214486750685084366113414011235008388682464780776346869575451535197014159552158197277367074171432108027378175503920574918206019756891250239271292196475891739992746031053517536037874151809288976416066976103230200988318613863971258414361088847683016834654158793521890631036496695663816765390818877958069494086197576060827907780799356603211561279367508728115356696646126556587875894193852596530859433667893351400771182798343064949126481004350343635570519630743009419235048166432036824330917034238579146508822002748948721435282429315117023622278299669403330640844473517364328713756629723349485946197042299993618193651724255788071516355992298855748156431934022067572347242425573267565010042754030446724495426583526553282534941163099254647195998800812004256948799364002127389244111466399208934801465279101533570285633455426617215899217673533889762313000)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1274163412410282578828060271914595150469128,3109858921414632362678088964105,158196793197129258453795472420391819298,165504464227878291589216115819995469879,24340129601038615233457584094713930,696982703574088819461061451322748981090523,696982703574088819461061451322750323267806,10142403264408420504685349713516811,2416730997464690779602815686928,6277775265501716709981841198402150223381894462112436853208,2268163682245922360590442961369,5068886332081466240845546369530754545542295215480798485714620538165739,22828234609915208347718337180764936479945118306536506660222306971878098838722426149375]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17357183906400683702622477388338678780272480660944245963193044818363007398258459202571594144366765303338993393647119061656246411404380621087299818453073777949884035895258564813821617647570054682421120463831266575932289803783263213388009180713885005425140279868804220905250181247762874106336773434280600592751661102381487204130365928085429333150473235646724117458975046789798041690791616262423019577968328979833988864753108841685392290724273827058523389597985197482199858303359385922356442471279420160894068056698225521387378749963870007406061369797344114226908294732229110622129542351065974103775658250545620473463454722839333691245165725444321703313873788868303241970499130328881832012547473434207827953173813429858258898763620395890835870287733650313284319927381016282537492988669314017818744905283420386222605268995596459219042087783059952262009789340092174334994302341196499086567782136078549467699402905423021857464787827304775649686627781900495155228574944814512446061382182213089894607546613017737967522421988110242296767406308745065044692035118760352620107465796375090675832103873046003400700132390108744366696920419874972959563760980612586062777744636379747287529135794013234170225333562994301256119280789285301111842309343169538102390099976212684807831057938784853590839401365390281295767407971581071918164008393583040757761129188482266804869343147266052329570484638411406525560387899905910133989800583681913254458599174177234032201911129337097719390760600155184622314732724042403093459312309338847534055307289578110972197117849452419600672895919893949596742763614739221237412535111372228736594818239222345844194842170298611409778049653916688324014235828611168010455079639431360168183071290723145080885787527439817234239942803496969484574729899664093461889518713939134986931993594820100155244240866541801514057113762930681988427928146421573350362371683776115621035181769559045419077721300784955740270448603570435439044699098254968170529613651367830156650633132746016847346103269323370913188825541222404211575604432684477491752077466884208407129929755702285380160604806907235606497942609235729224437355189364614298556196143946792171740888830198730636423780404787731468121522565379563981293818200565171196668356751684041186000303211130281138730660600555869745836264038117118319495865608396292386764563493142366924106763880426041878422240560380613569504005840551479133313988078448527485652599732883522925508280919188863487958578593467146022364987173028381656716666598583528146157087091759582236849664397634080017677740657483501219477446937218694101101771589285263915318604004599274875863564696843461656055113553270344779339934203922684589116440788024257280060056982065624261414430655542528613804888390477831180201626333228168008059948650228716911707842132010916537772372993628916855134460715426187850455555439132167931083373268244409852976224579774051045974481039834902252304980495714481101062)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3773395998924552176819246733940,193451598099274489729489540,766329988464521471265888410109311438316439101158202187,295005056854228226041060172,162184314905402554967696391214505007951,3070244840157428127491186432848,37340497948865331534674,212794558696989149895105364,2169103086495197200199435950934,272038565226472660842093399,29517817299764519410520,9317956058027188911091680408669123405163299161895594728281,305895277099960736231201627,212796772756690750714387293,170161711725256064938674854594491718494,309521759915322405422930783,374784418923954293264587617,430393531643407235837729635,1862074615858022673997233527653,19797890041790804217986280237177704,34536502762275232357225,232139437828081297414200171,156867889997223168684656622728185387885,155537363669712743397447774189347937135,1393962083591449977164745266906540095314804,374785747035486605189782390,295010370147117765495495543,461828554846755158048349049,3080127808732633588212000037754,691528875508913310793031386910261880494973,2535607095586795531661597350782,1822466577016127052733388954495,253901135869125508853242754,2525695110135119790055116446595,680641838234351290371258073467804696746884,10385851611655196043942966307625861,3783299521305050719057461844871,37340209683300512242569,1842265156787323341012868406154,37783489987422799666061,2505873560772702162530139642767,3783298310312817347042902776721,285340734711847580704873362,299849025319003227543575443,10142324031407546594694035724639126,2377115707429132776204614507415,1306833179064279535551787825961109169380250,308308849382854663074552731,3763488852275622205095306238876,309522645611292308568742813,309522350535486500937538463,3763492480381246611295070231456,3763488851832612105955277446049,232139437521728770345245602,379621450331966117467986851,18580588900150483408262311039736743,276871169560024181851691944,18199259295180862886298241711057086235334220715,2337458098201018027696659274669,309522645737445878182714287,165508034357877941549763662685065452464,15700770074212332343911093436341554752039951284,295005647258153567937764277,17201464286141474253042658635291574,302259054493771569484635063,37272306354354142867972021413906551431710042627001,309522645737434879845342138,155536227854774942888634960038787554238,232139437827973541247884225,1901701993380420958878332623811,20771693256920181079928055563033548,1355837826611247120556491958693208275295181,275663423106890615898807246,1132587337281018326495599367719795971595215,1230603282409491843918266367004386586008528,20203696714369596246749858442812371,2179039251643496560531780017108,3080120554292272171703679065045,116070898748993955215154135,150905753736704127701821282953430936052896224910302,2832519253416520878227651763174,309522645665377289028508647,10526997206099347379422238043349551516364053482,2535609513438380717723344641003,20771574470293638699976293981854700,170161387157173929478655296354956352494,84416120086088964778120943507185507312,1274166735480272054416074121158949246868465,227305653569578170133158898,24502240263407307255064124298730484,2416720116099134307285116034037,10385851605610567035968202602879991,696982703330798950301011905231397888138233,2535609513438434796092506741755,25151445730569651220407800007072764,3080149578991026780494838078461,274510732585297806310147881850239228926,33507808469383043726390169877912575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4689543566690452853544208915280794130611105449096741098272646388165717107217641862050661462327840640047531776543152761734096497755696051246166978439088503086377911338948289830727985297233794542289792841380549492868340420442119103022538087474680917293103227760378767095013763264717222398688982012533806875263091434852682156443410413522402253574187946694377681159773486053599073224262158407630662570758391004570337912932306415541947218985663495683944017359625167854719442721815062014378256195401041517939525706857035580351035352575793581224143081688418038387042987025251573345969629168692582666596369021477899710077945809716308557786521384928377817940557297847270912239827142153159905196010487616801463497518986741168442448354475394705076130665988892441522852143183578785427361092029307062953607182505909765349905874776939383796930145473632025199709176328201091570414441146506080208405866598229031718114533850284127075410419699039304933691440725079776111564971899385363327319767433795472490394756006743319988686909146633758048400774515705028931768997540436630209064206045095347104996342063081753935700155444803201021707280846111852467637776866484047778672570212533154323236122276989041325372185093561663189628822416080581898097847333725421753388534211434047027507976833583607972575338978212273243607358880626943166994342146791204534087012083771192288923694857615392647282557086684464855109257984650407305776011935626818449043382591383461998491829827219810733949894654158188413623180050206779709863034068899317016057744391339801258526958345595374184231197159802225381871847102721964435956788642208254971245081993822953278745171378110439347991646851307954871521998117032465758102940790517496761722770300723250601784995966710512274809522101419404772475588496367283252733754821457500041443757149638784275863066170736529799371325826682808843175385277985082772147836110238037546463127454104347176896613373665179387340541807621683284294784433823457072739564587634003566968076842815170242655398863206666555540359271163362105992384136431406181026941515013758388464206596893363908080538428822854539379376658108616514766832973492637226134572296564101424663218043683723290903810218575377230904254868160920269266332083488923351415936269536089519932783537879257912644878834469983248316253947398834029070899769358918781851880626462632757872539242680653117675594097203742679850942145401450345283866972328230874087307523090143329201802273026397586233260863093863264755847415541785429276752148879710656509854982774488415516356728889480643261385161361939459935440637865201255652842190425521497153682468429321196067589140171815101327307360248691041734855143964670295599994089424961661239446440026644179927181093632511713694458201470806480873978046138652698247379310178457102199624871683424692701521289334809176952594150085217262723026404565722153275951809508590696685238965860269176500025705952550428903279993525350289470388185540671969372072897859437490174122075884930633885008517467002997026808219431666766276442665726287947376906566159461708490523293196957596792635934225965678805000044968427607329858257123195636121516039109640834020831884498058798156175579929008688993541536911851764)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1916655063575693999305181991629208116861955,15578604080488008370430735510674436,1257898212318245725861173304326,1393966071762502398335942136902668232170509,3842681952546502449131768650766,146232605647891251157237260398805654544,1393966071762472687780312526587237726493713,20771713132875189750676890151984146,170161387008606615883272507982943886358,227304768089831635495459863,309521760167611957567560729,309522645521213707139390490,3763492480380958365525756189724,305895130102515090966092830,309522350535444721643166751,309522645665370679878851616,4129898542128907441620381998113,20771653702077026978595050094599203,257528946850100063522167845,1257898213499792219662293146663,2535609513881156653861535980584,459410260377623521054333994,309522350427345129734839340,139590177919436654624849254991234444822585609559086,295005499630151179220687919,696982703574227486886433140666165929942064,1045472393785682639938364190805426582854729,2228539928253725423486414691403,473913089847716669783809101,95841197134,170161711735163212030488837863839374417,2347411190672353560825658612821,2337458098053444077306006510679,461828554846766162560097369,2179001772729515266772325407834,17039707665120274088873382851348301961787219035,2693850619857224027070871641181,2179039251643928925887216884830,17850382531872038398223483368840289,696982702600533162111968560114199327710310,2535607095586795531653274836071,168167626213910435128985185269029411944,23285474029140240649479316111662188,4090275999424091667344141687919,3070244840157428127488770415728,2991036020456133491182028397681,309522350283243135798516850,4233027589130396953784078759299296020976923550046038136068740934769784,1306841153458658967574555208856757248892027,17850679645947489401656219202362494,33059844266730003111039,29856974723799454220641849069542531,3723878398533872686337485446277,3070237586159788581946303749254,3476289180570295207458482756743,691528879971449522330355999681588249730184,3644650234838854613822638234762,1045417885457652033969117699810419135356043,3109815400085126236027799542926,1393966072005891313579762181990035247602832,285341177433676756256201873,165508034338052766886329406259382459539,23193337304020768306852325270504562205015861753490145664667353707868350015979102608542,24015403058946036005546125238115488,24015403058946036131662312263228577,3783299521305122741461758975141,85080896402679366139698865363563617446,5163145749147265687152754696900655860967540292978331792106758263217325,2466238919954514436863683599548,605605138510050872870511056527709496353425086527188446097259666621,34805823222997214465552374582713535,605584246746155173723923065945734052298986481368758649852575030466,295010370147117773816503492,473917517606792294112369861,3723878398533530359980925164743,3525783811222792113366019251400,28883349732136901950712539292802249,10705577402894577955255964119807912333621075146,30505942506474107692912768907484363,1236219568611255471001806895837006494341994658791726284,28042221911050895465678,85080896402684210254710646885443738832,1257893376614985299336512183510,299841940742086534714662104,1045415228786829455761797949068030960082137,1045415228137732917650324074786775141326042,75731663524217719672497119274487340461822808748589907410361563,3852701525458814919160260336860,3971543769230211425550576262365,4011157850487343594347348237534,4040868417629307667988055334111,3922026173857911161597739408608,3971543775429326372593704377569,4011157856686458541390476352738,3852701531657929866203388452067,3892315612915062035000160427236,4050771931744475763144120212709,3931929687973079256753804287206,8564041564191484836883591034997231456145349863,1045417887567339584087673761923824240172264,1045404594313766638323340970448673308810473,1045417888541014099398050326985730058034410,3922026176366452178438856744171,8564041548904308061391455853815049676640099565,8564166793420803048093654938728425091928104174,625363248862378294901733566702607489763229765853033193116243467504,149088332559911633486132620839815774515560327027953,574723100131062676027248107208826841140151016480709874,1862070986719092312114951920883,1045404594313687399278428258183578378345717,494466303890116938157858040,295009779797226828402892028,1901694739825431200318865022205,232140471368281353145556223,10346969490721905719381015704593678966126420672769594934453731083070288701242934553668761172516119,2337449635572706761707644034328,20284598508946780599894638062116121,2535607087026281187995864276250,302266581756288501004999963,5783356175912687723490484310580827963501645290987753025341879910341917,24015492194255641885658020816919838,295005647258153567938288927,2505873560772702131741129710881,10385792183279755500077183667576098,411048357058066157857316132,2208736510122649265711853346088,70156628412184222288647626676436686762459057495338,8564041554221706822344680990775962739557997868,24015492194255642137883793501068589,30505942512520507732433790361705777,2109703727635435256167126375732,4120019211990746222419983146297,302259202175828141595270458,2515719046891646965199987907899,2139417916241204947792704412988,34676962010157618431142320139134680340442638847516782684428561890644041021,4129915469156669601857227529534,253898125888145605391393394132514774336,8564177685115730676440048972730814321442102594,2466273990020326920764349259075,2179001770811053883106263670084,2535609513438434789491678879056,150907894869629232363822154123395178905048761048406,3070215825937757376390993780057,307607415238895803786696540796118208073830897204123077579794092416649469828446,513810151120622790387408223,1017742977359174497359061725482584700300035361186454882,16415341244740042831715561625322480507848957283,85080734143412214383964900943617301861,1285058431381535315335934931806830628707686,37635321559668350360935,309522645611279106643565928,1388479678179248478313523301285057949343087,276870284008211258962713973,308310915688428876219194749,2535533340927827066748460342654,127330230912770295874388848565903545491688573261019072458943961103023624450823199336701404,10884048717309465656657859517044012321408556509,6277865076240571843872385019623167180869841143337588891128,93181256377051160788532333064146149775968462446077,232141652104034853771550206,2525629820613580088514552077823]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 100303221677222178958432988894575120986309339879049865403207057695422044995283446194427165605124269607273558772365607369337646273833922355151934600677054063160764676580101322047098838317660094342598915058909232505826812287606755711178631829911015033423854149720770909869066042914727984355027196131392851703357840370375859501606124611369445032582350464817488135649574788925293137602659484713997113424866300213152158802250844734824197654532746493418820445075069316752153789175551959328774607821644273175337034656961985313088895404533357460159273408803612724312365387121200907103305574257611858500669665588036949763252009054198460786285805329600427419675765749679737876693857185056214950445749807604200858537151170887675941656272252429500035516737945754556140257090212209786061579508972558725132216279653156754974136940125880865996922308474558485830966582205871542297018902522412703531564088261077376449729786756673464340754886299960893013550997293150215807280361560190400036580440352071669668777706123790216513493656079509620679961476299881354577316934172851219200773438540858254052335837022788743535445808263308037141198453765706952072965661978633301252471631695941927754108068854457876698187025671465556981772315459835880995297439583838377448456308041173378919497491026154905950023558336899991135594106718464528655284576273182324298244972762870734288248870237767961393110456532890124980184395370669776413492525935617997525733337815066111954704960834369879425872697157936301038168056782416038544882304541926079737728113509889974728049211577687976331271920603295596647524039204880702448666033357889271470291346181004819731487328163976798246892071203247621302152911360259940878464442302233138390372351781540424374573072476874823891862134246644834554745962811743889888796643943606888336018651001836812295492291630783078644071739358844201996655196329760390444920726915111693522292959527295356483527518899878328896212725510750834605064259209614998491869270233587595828691143676968531584666319937644274249895562164654623877648992192132815666240598912225104182320161153655614613019257315765831385809127671269102626273488161761703031733932255120177498784162844426398878764643783250399322282482569361615242596529273006357486487881135819527604607570836649142097550563557870420070742463604898872533748514371112862240876875650691433274380822349737345559976760962676982949455874126059577034833559104905125731363204207609207511493938320873685208486375634682864106969709396923954501751714751045897126435069409512308252781904913295824923711063663521636280896535025133886552615401131921587315855181401845072392145149617018244961162108876386551782319827189587080090809301167759060554760064010565290235834794954657857069966217337033384442585576266789424592916239403662456049156717382397381348914529248812277829388372792596120854132790291704209570615996139938850639696097331465058982243348305055867257874234891720010737737320300656682643084924128119438749008772241655753993868662093928129544069464183415440651150553124813502401167185973444750507951725580763338847091110332963662694289574279039542812728355762976910388486907958781914875654045940490108242294629505123173776688459857652929253785067165772950782996651890122967495074172556176162173036770509456713428232598173695558966695636875653833345299847178049258390554530385011292021676053211734117380991762099400591738233726223853503128153500812988612280417912533262737321360014628126460744545336504175628944088470391691986401031445573522693618240133688283884993122654966213632413240431923484696029)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85080734143412216745436372754591620610,232137519637010374876732972,295010370093037186571705901,10705517505221739459450819668874068204174974574,1862080660191720613992047615599,2337507670653596743769121791601,26714002281350650699381,1792741509553738363145053380218,315961986183655411831991147991732509683763528179264126610726657688,6277865080625567611820905891757028705363421704341085789849,5709671416650001301324408101162603046240820892,28558900509164714169720502517014188,165508034338052763786771932746946191022,309522645341069722044571312,290176585582277488735952563,696973397598874853084086703286658026479286,3654524732520688619256872705719,5709606073129982796464839158858118672910163642,29856974723800044570495393638948539,162181394238419629127011203428690960061,2466208699761007570070867549895,1045472393298776047967650710456218142383822,28272909938191856007484989522145607639733747013824114751369130568823217904,3065356287976622728783988425358282967799826607901048577893,90989450219105611668418180277096484963632489176935,10884010595049248649324192289341588173353918313,309521760167576760308506487,6277865077702385691632079276836046439151109245825828822996,2743507250259114192850645032917,2535609513438434760912161185750,487107918251196480882795312829464148236133204229016674813092241372,222469064811362123680358365,1306841153458589642932355227561362897936350,4960946149344821951198343831640851385959633457227615577244056458305506,2535533340927827066748460343267,22068380863841420196011771655823335,1901687487893935094991488360424,29856945013239101721368796059967465,20689959490466152685153987266945005,127330230986844666019259208228982032084672614517629123390032435051201492266959050074005503]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1039661724134861135624862548364137880911279970910337430927743023025432433108922867770442043551525212923325518373649474714923215978253738855707363953024698533930236404899775626720180851874687996558061136693020834162917042673975630653287336061140220795909679747300848466951092746433101113457081508575274697256723630202327412640168859836965176915987214615452816565609039235435824083162905085217082208637023096736054005296135505779793610251421471420188920924154726577981963301119673968344325172794885343970180391381685736700514948697599048757814381609865626955796768241718934352248595974139690480359482087270737551457198714711817988917116687101670679470770651705522918753624740922218754250881135610879059065545773887317615661488684871576043010158087243073766330251512786229107083623918421744233487552777637670383636286935281844323883726965130654414646810320367749401229872886661458011431599669134515339104211552588288572687288992558022847057232525820658351628837138049047926894317339442944438404063220800710931287507603141108082341935205660781659924091117521679458732342108261256080727722733865064123159444895364243533081605834243121282035485992275291679548229583850648738945782740062708080083529746476733906967644477796474477181148624207524811337667692516276101861586111083692898244957341432428085860974490184365484338949854721300618073701979822464109460833240953803014149899319911349034040792380426548419783527869636921159378473619399987723806077965199917109025342199378264987268142848183701869316801967951015055278823399549843568629075400197118112123345988766133275177865140372968058846479631610054921671059932822547545172218350303859211646903315822594250008780782078564927800840395613267800088840983559813853716173328423745210264262057091147503566572504750056210684233084284914239565159798872606570390327970153115209779646841500942877720312614417827503102718122171426534233010954850438497557698115448319655996825431111808019691748498055078577870361257149441887977794147821979652303239716442965756627177691985348429244567784614840737690347442337829324092483137634728344217364156991698435600972618762321728992832743707848312635464623559049564201187446794976264178519337829069856985672429996737101079019019948570581605890110520084033433901032167941738000910539915412391045004000196176916818642261207745200746651188176672492117114814006732002565986200610213951364461925596024694718454455211852320447984495974359690131514040664393641601543967577214461487513014435971492803182481778341003918914959362227889956792908326435663186391001841481687269922085065884258829840153568574100493805185188405575308331889981057679451723403680995691668547041590124133662079036536460937410277515658335608048417127428461396381637204664654737367206571975700295321270100414125516169224545657975306673284873890274021776794177719143319712662478261994298387957015328233821403464215169998175199534221309395459635409218644460077778409488956485201255816570591736295712428322822704058)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3367337155829752780159707652123,218841106508680543764783132,34156696996081477097631646459928605,32026574465197689413662,32026574493789018431519,1355847134777367428912188948456249638264865,2377097570442569361996604514338,3763492480381408787072150282275,257527913670236370182447140,475120244689819433395429415,3763604910482632965180806799400,299841940201654579430203434,189996541044532215008562388061645870501869919654531879050569594879404663992408397289824303,1274166735480272054415926547206359570456737,1556407395304938752057857281384009608586283053949795784428557355101262058875596450476853502161,76936867078370992386158272700443033609741529343384270024515808,7601752614930038711754403002675001098338434813252111999204,11107099728096193977648654817502880219724259674,90986684550984061440086087666515008580734752530864,83085918386070918423489461105858224564,70156628368618773996630263210554365191454279803317,2466234086612545340366073209270,307104350277216626987246008,93546810431906919612589694203049447184977672577467,85080734143402544896157597950016790972,3525793483219698919139366248894,10385851600766894692003453246677440,301049243086313020036260289,259945322245334287285592514,30992789678531565876379096182628803,4107749086650343877,1901675397012191247867096080838,116986263029307291246060154489382937035,257527470606111626542817740,18256278296236598025810060658614735,30830500685095894815801069962928593,276872350007501119050228179,2337507665930563710560560652757,2179001773910124906287098077655,1901685068418946334281093358040,25151356648452781277227803432657369,93546140995724400983187529319353700881857415815651,37635303532075701674470,206045917960596388938194337033578914280,170161873905296274027121170022446146037,18986563948293457916916842629177846,2248670961509706490331322045985120718823932,1901680232715595818169282863613,2535609512109836822241314644479]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 42522714717733480826466928813820174269236368105916568177762831462248061878981844498246757643807054491745249026522090024603986801506126346344590528389578782881196340001050060006252408853198142066363685906677642748662664446673619560323033773657924946240548717259867658622306864144315372298753815463595988767078399540282905657399314431097428091484188590037736829909929559916296757553024720824955173817798551199044825003094743539895087815970410297113718172939602289747088337882324292828631317469881628169801599801751566122079842847551972446677728948881852888752931315049980323050014522786633153962875442547183552807927848583077881580437844794181152242516930308885600675415060621431784087966787543730779815530862829443756162975815894803546686384641845061209091052559092445410724622535886243872629253865635448477676749766796405750108409678418440816683192659001843634192484321022816460237756430601199982526496988186520678965931480089754892374150683994855415313306438757696899529411493053701149415988658524380777051086923064473364978557585095342947242944479557585942425946198074261179652205136446196074516668352695810581505435975289092806191923405439919255485062192318880958846361639543677234388847572248262163050465250903479720149337573976530521724753280595104250040800922293893152919812145247860191107215118708265088738704466459055571727187003342172819151472356318880317791242173992345371935173825810133712741197836151539575855696350784722531840430179803987463505040405351495396162604403333937832295316560664984051615720659733865619005836936696019896922944337318374782327597776973145134094724941191331072908167515366628279368869785181673553119242282378724163412896341648836190766282711134289976647858957854561428786775253778572473852756504218091363625493738174243998953788764976252769110998859483623260596003532450559851150767571450588651692471228211807337838450754450961725077794040517385403235829899851963663156722447102516395333422857914204869600682671677149692506132289949347658794523156245167906098502508460088626499631929034733280496798389476395534036420041334842833582584714231321374487934648529846573627205580073558224170291237951488192353007850476558728994980585967323345254560332353316123915528122263175710986803789711881251912393431583814303644400381075089455752563485219736837765691421204965439707475704744104886888323727879988984526970405805341780429362099167250936117309873311424638230841083565040550775636740787764262313359096044674367970981745924195096586133286979621203024570732244186107797135217139978976636440686828070491691590220559707387387232117723707946559895783431674892340187735388020692992415297763964276517741669975351279147119563862524107690043888250191675140908677031331759875657448764321445109743188545753506048124239968638786255907743826260670109272967780737293056461683471171758843875886936947881916533856217184510261096621723124997779010859818938828895421810235022619330748702823388765494745993540495942170445757)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11419266575485827494394052192058674566181200384,37548937880144797175763857964144451283595244754170603739367427574814286355,31436512846421143691796,1862055270683437321935680578069,36749967916137334841879,309522350517430324744299032,31436620998791220077081,34831578539479455080986,227303882646116099047170587,308310325320560923475386908,499298908349729660140626461,20771653705709708188312414103544350,2535609513881066546688106078751,153551437575069246501986848,285340291827831633759871521,20203617472906831516939932925960738,2169098254481609867387779129891,160191284693422927726531352298708738596,1257898213499882300444222693925,146230658279083817792557353573640315430,2931588309728621241824291496488,155537525928989572463237199982736974377,1257818414802435851724675293738,138255290195436806843032850555346100779,3723869934872273547237672100396,3525799527848742913905338262061,127621060551250010623204389155197952558,2228549596708515042955090207279,15416433952269241792575318232867376,10385792179652536075982462998848049,10304702164991035048625535794324018,10142403264405468647333385704088116,1045399276914926429127296552780604568117813,8276074915343749669611879468180022,10142413177600879592720896649568823,10142413177598518121249085675250232,1355841817297328240944187692590731202929209,1045415228786829446086997191256831389114938,83085918455395565346629861907813147196,85080896432375420562882314982115385917,85080896432375420562882314983457563198,18199259345691526726125044881401754537798804031,85080896313541645765621162123046724160,165508034338052763786771965735784686145,124236203214690940100156617822187967494631274521154,33797804233626825138758,2466261898843615327814699459144,37635591797640520966729,26861305925578472137291,871576285513700948363704836685,1257898212762012445133373874767,10142324030199653918879105344381521,10304583244158525925768669290603091,1045415228137653678605411398568069415871061,2248670961509706489121953486469736703074903,7258473608660645498078991663895011946965130588118612910681,4708200487250915346026288688059634394569523413934133158491,4583707678897616323630459902308471247567559150175874156180404971971165,18093989320935847619421761998266974,309522645611285702908027496,2466237717670549623838492697194,295005499630151183516181099,337597330832048561228486412655002665919085,347239639440480535409945506148170223503041106924544628,1383055099052919267855436436452613795816055,309522645665370678268043898,760308233443901561984200600576387386350048853776802429,309519988901836724865344127,1393966071032216787391119726156478481965696,1301324851839812090456060963316238021829249,20690375466127450329217009193067139,26046995269380353507308480947007117963619195357407043679036606290961448935482380657313,32026826666780580815590,10705577402894577955258381971483170388452582120,11419337386123107928985420651566400344881636075,6277847118769775705573745680920040249114727046483965649646,37487819466751490958063,37192960029470453768973,70157119137484900790769870810821612426302574502670,85080896402679373814427116549086618384,93547211899800236261612730756377973401354978206481,307095494705145344212083474,232135009168193386218562333,303466651949645713753875254,162181394238419629127173348415149974393,51428246052918102012681805713713501756129680104300850433008553,414717170277063821754519633564202482078543337510378066382380082101,76738893365982082008022644804486881275016909367563989677810617,27499428995908300185158681806714651847737115327683593397423922006574638034,3525783811222792113367361430483,82961315465910088550997001943995430036201525187610367925035991,1306833179064279534344780719964689866957787,421300193038651028222990576647471042880256199104153342240013722622,1045469734924122109823466993633809745617919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6885156201207731189917694947472808905276521198836587752363403849408227781334195189146116352360678748664782306497063670163218866704376948394709721180352565290209422729368921106508321840295829122008169090852490635759810802725966973210110684262630899503399258251056669557492240322955021126792628795064271715191314516575185837700189305571080285727935676825633729040786087277316068736825007674452772293487704869528007061100369975184197373979250440145253962210215874963731039084976006808415563131347559714851191335156121749532889661900543884885967385070850559415951505602896296162382692266703614058816685776782225634211894781323656850740918785510704646402536904444907492115012090759726957059227949107111087787262323150038618267786795822980485767495876698392476157045668054243860952646454989938401150983981129507406400292259798964263210673558945419930959191410585621818335947192953926859445776724448540020895114903997248406391910656611401397474260586069854261604376898777228166987302924896996265260782906546882219254514608321189337741687967771837977118229324457436330517594525417686079203913652234144676601664257617220155937798516323266164065067098825835524517998996753123377988973081648675884217721175247678614579562484781638781394221090104140398097837784006539744142251820075783002765326160403148779591877838730668687310469061796986905232502908094105110692634292088605471897631852762782845937604961639564809818846151901498795572266507821119933633013522572571720780714491627954009821480848823249198733617695070131735905095024016776277412229586463512430626523726060669880983054862562084682889473727776368255541438911285482895558970765120232528688087818990496504695831197763496603961841501142488280355638347634890550761147721302390889969917410864854549113382395980272165764285989934258929609135136474318047644006123186055572987503555539640176330226839419600677048166904077828654014973171677295700737537061545284956078616451165181230548501357311907042807696493991631332312565783426299936521893342982064253939261352748975488398897158917138012123388488333240323138861111217416790676928727809477106025938221207612625689177069980190616594445172984267760882614333782933793666556748744219191499293915915183367296865183258060746336439740183978586564761044176422522870541422247798295514970239246384343882831822475310503992816055301720127251999053707934220167464072363508996925653230434137149954259215685788611220865177834262369505258071954192146646684150763622446152502048286698659628951453667395281640062354299408924802139175436714714562302558022097442360630015743637739570192716785211087441438566282933798322988148244777757282839874571495883571703912539430741655347253326932574928390494464788594302957376496002362783983274341081634200172858181371153233031103746698387578460246592140190660748996228109121895823041109589194509824448033066525707442744002458361919488577582060626651257968188689452375551682767391784390722758876968051667458945082912259608637467681969521859221198584352163558045774530769749813294267831687027223013525716635311755411996118809981918516033684019553873169931479107033111529748207074406362979250318733901577089068101762951440664302)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277862067006604249594946986537292694840048840856768390363,2169089789344289188200529372380,4468072241212073182,51227231803541676732693314878710135163221630068209919750677766,6277823155987011951635652731632306456520933521308744197510,164839850170556241463864134187724613003,218841106688824530467464588,4708371121954968811596887246358752059275940717648903153039,3451281302319267629995272340820410987608174855132718855731813054457320,3451281297096473783870936823534112489636028706658494197904052348823037,1388504271493635853265081771225279476934143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 170158353829597444234716116965454418665956473075234038733783695487186429984336049280374738080678480137323759686530844290083055666301401504063342536760886466157170559573114566405713976792049695996972073133579181587086806586980139263651779837310286888981529644621574310771196296775783426130590477880874385040478156911495625848742060365930758382312426857398395407719203308614998528254897977099505087465082080200253637685841861280387157731364542868784201544307034213419785370355670456952048805877128003842195509224727026195230047258441172324413585419508865762016166603789621350373290288584902375137233032685135062869171454228241433729420215085269944740610814479588073475968991095761911001567666607810464016447401122537258057662648137440380580317754907342096748947699866152535552275248395962468563279034101274140323427727218018529169020458343274184932274491828487111207667768306023264657296644242399943350878775135774963329105311352550165054322299395482618897707459202556203378845896128487603426875299091477399474970039865337887566474064714902977496221773677010464801026550277119415019761866821961248479613337839215827311232961972156672705937388482634179903723792023400297993487529867300368544302518464683110745094933651652612098950471274854970201779259771289912944622217411621745156558647545674013598317923291805598879040887561167383708095220962989379283529229175900833196930891263350321765515433726228080897372317460464926029354689277746124288837395185783170997262618220571001997352678413142142075862844081086265429455352968431793778459973930024433898001903684596111260296078918599330191780823475340491742355253569440394763880656883142370213646213314399032087213061547413725881173594377180523437220122164626719976960374926729308315911314851865929546595112478259025665913116426552784125339976764185587372511592971118727283771416209657038789930882904951176582363044334989086133818806985473414826605226812000522198942719589250599174327263173422293303497067493384303517009986769855344039299499004269072232744792101074448830920594704120403857434490338678119000917976774182114139641000332646418491443626296066396826937549841662811515181400625940566124777289452574775148190506197625680513207834030448435131726526475492032935018174011632979079050574133881055202302370217898105987318515363543309458094683425265261892521086321177525888277411641311722706497407850332961749887089426790040719682535573406990201935772121301752602749869638328731398111193130491984886794176461622876411683100767175936359094586426327720668462379799990395140030170414955911947397991208805184317621880860227253437003009980634636416158748862239545210731728126263435775588574357721281436973755364524105567092790124732084668841007935161298900576089302315482732144595105101817440687047102827688)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309522645611318701143828131,6277865080990273900796354029383426364542426068060644615859,2476177510334555939558418130857,29856974723800044444341829394278314,766317930629993137510525622701084632941907092429907917,309522645665335493895432142,1862080658273259230326254086095,766338392098936123957505822020267392101358756064176110,270821816563978181950089199,270827720116710870238636016,20203181668442174176176545661462513,1034927677333227091612726365333933016034905374892472970731616562179036924617557380734735493119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 709767596071112310781939365888133937077331570234623729155999833622752531329454516595764124637944911183995896553866681402094020506746572688060353491305276009586216214814296979014863237226247714012334089485641890031943198085128547900078464145705056125266837049452648682592672644956823649118763838667381895315830033765939452534875475627569782184831302401280931312675989791303975907584099841238446208178078766809216304292526399536026456250033410428823206664045510383212360084414374580843946819020031312178688424201856311349098732067839425967919972262572489898013375899691019699272491490982027851933398984836655902349180012974293639646701060071417320536245806207296226087550983851444088290037982572927036544970044355352065988494390673025280326752148266119330682706319336394480384801101822530554936250412472722225881911564634446509842168764722779113990237371492552966968521007344931886475008979556907029221054202403489506382459008493248334113936719978347379408989271183093404092990559005108780049946086622389913171421957421685271835835543146834020150434310013425088454620784662283664692338199891321776540103331524431288507199879365449692758796689396955754320852630789291446856723264838888162958377829521786159344870215684616376404184707724126804204268344737867178974458446585957562209263577306264266630805741510456323039090954370535531971045035567276455988763867659991550066550037925182234725778240148728096853821669243159964740917637996124261288641844211864879760134600071069150575260870486215128242208855217191124503948842882551022518959259749507858289413476327065458716613315417639056978751064990771090324236960450459810634388486525424362307335203961432814424422499600653433238078516070768578806271433567332101932285699500693495105096462298188370608919245795411626744814820081008986592248582055243045842816718142389171356196202622821170608483793341152683935962145524898245255682202243182991825473739292606679924827108030500585247040202705105621295393144993202135637824783999397106090104992590930518755265997763608671557186065837022568435768762458474588198504947421917460856970570475416186521851374323753059325704851564799784952589551593318190845156298277634425025726512358962853813458166226996063359267522545556963188006885922616737618315515983076558818139902301687941089840744052892296431995599335035640933325848842353643771041925517717109225918933980672104821815886421953612431169218168574992090932529981495361496998400874143618199773890995779585170687191140971009275214956831517351104526793086075436427127652989165081413472579890369300244965378698680560046048454496850145227834887563287198367492369419626292557389750283223661099910507194084843344398023573721942688980950719461902793119188935026216037411177781649127998730438636411716003836200925527396801266158539596619390441061956352664027101922400)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232140618563709448882530321,18986355939303434069415758684760127,286548627387671304760993856,8564101457212512303560775245461622608483264577,29856974740725743986942751649835074,155536227854777360888154419647360280648,691536856150888963730401420432914172913738,1393924195563146236072716337091640946894954,17038460866539461556807138773021183730405582955,605605138510050872870377290176118937993670104566294822225955825773,93547479546857567037703042678316019206735167236220,2505855422015269322861316974720,249914985616125770868377612486201550978,10385851600766451952113692179736708,10170185243042041589041686881784741774662871173,295011107998866309462501510,286547594045691218167343239,307100955878227854523050121,276871759909884330202278026,162184396074659886682524567770393520271,10385851615281973592885236000532624,3525793483662492838916586088624,24339961226686310358480019850045627,166173459780896683451999504693614684348,309521760131525973862295743,170161387157170297830697484892409702592,295005499630151179220854986,93546676387870295895183706921807239039966933985488,295005499630151179220658387,85080734143396498348309954738367801556,11107056167299712949814788086460464057347483872,126956527791928646121485610054037186787,151546921076557315087465407751392012519,379621155166037741365799144,15416493386689754300513593473181932,8600633083084024526944527049992446,20203181667233248320511129235237261,307095494705145344212085162,3783299521305176819833069087155,25477222188486942923629927127132597,766340584351392120310747292797835641137604278269290934,10170185273614123024790802818960193561340029386,225278967157589504527189695585367032921003210553704757845826518414419560507883,123848300406180918592584559600517467541224468315199081446144174632996207990094956628191728,15543241089975188834486859400769665040067559181802222733516039541180853061101097888255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2685243826170899642733922705936479148115857247112824466367302224871111711296911966727192074421418668890778139907439632953624389994851736779798383297928523716622431416153399382751812008727449038619970034065835493805355991100561386462987268073026359898930978023956970274654323093827408738365130975531698821583922583852384169877033452138837463859024933296620024285497468800635409895081162561751966786535305714608310168086922871350891853084345211587771931626950918200027633272270682107068395079977549447275187711380133117461951534126369315914377373791481789537133809499715533263998533577521304557553801899054642724172456998257158235685362052038003596514819522714883930811869862978414143915003799655878612240282383046063440274693086804303997740107241315739999661866827444331238583322214297283124796526328832270631560574711427158120359162826895908862421904972556192346976442264562274606520538079930525920586823394186083596778988790428687055114581915307288453639386931676361507885137761715460809098274702709771794036628496928608562705754585170357688157202999070735313641747302267925800103195996617471394792402110716799959171168686876287539516348939978055212939656011466798527629937548152138287218577763326814870854023958790527634215842957594317543316486180861714416065253531169154162064480970811752510081149379777606379480270145226184680030181298953901521751297865708226746577753154040323729166409032175220455266368002207377789328997706287261691975874399860157236151290622702846756560548128891580092006380806735972415338923050928101397856456289739604973459101421089376234847704381174710818491059413787025225663929813060910609507789271984712996453505965781291355244860670348339020950616214853872911614116407620168591432405633063549887871637004669505074516407921004447436024872912890574453695314099808283494842875273539262737245085709285956699973071061198120591404723912991953732741174851378726636512099180320783202973193130844045328699065605844703236359201197944217523438280161489323699593775840341422677694565869880315982777468996277140880792825789934778145905309666475775891945746138148629056585242986556819543018657672589099679580435362153408065729971498026529369357957036470909222698469131302415418429217170351484937501075679981058672742449018135985859389287495896829896237689908724215291809128622724485514684562200059384023407633929620135318036560887749880468133342017009514036819697113322525157209447221587782935153970127550874600656653056681269238230450745454949483247961219602694933219187903675622944324658714384112036173783746621220920003200387097219860900335789584920046548101126431333768655816870237053588820724359423194609373681073752607336118842022515595000656905820765482466262750938934626672939576912994999412462233425688774429926328687381673625421350309503111399357550418309380016772117964339134738189877703519311422577824099153513279342931580783769242960183540040748948969345400187626740262721247465182919396534667824877311521043575638361030891653100780576130902337156138169143462526453396)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [460619185080217896071113316,83085918475215905487503445102160292453,257528946796050266359769702,8563976214690183759764965606263517004880292456,686083032467129923242922346385419213613673,98524637802,1257898212318335824243342092907,305894243776030252389771886,73923858245385385619517095773011655944573661146160788500851316,29856974723800339592255804840258165,3783299521305122776650426034938,24339961177118580614634365438307067,5442013464301227563433993512403014267075603306,5665004574754145754323878283365592629683104627,1393954106682012124490550177015929630534518,270827720116697672877878138,166172810664551530611238906168535427964,1393924195563146219147458921840364712405891,299841939787457569163848580,20447154954256502023191889649478534,309522645377118313494064008,37783526007417282210698,307100218206544119268912011,2179001770663443892922132867983,307100218206544118195170193,85080409535702692103018822832827575188,37339579102378276301718,1045431181551297169957852066296357021232023,301058836564314606005332888,2535607092486715556988159077277,2416744297419774144186211937182,14006555826428095419675884380261923514299493279,1638841090027471652714579095282313921342371,618748283204760743944977408462853621325039173721366730402313743269,37488324078818039475110,3723878398533872699523302992807,309522349724715409822100393,2535607088944868643863924452267,3723877189607710771740029987756,588075060921531483399199931770689956391856,32912919032622482009009,10142403245062212829662548412050354,10304702164991035066639934303808435,2377115707429276911183899667380,30586903716127367748288533996121013,24339961226686310160317237124541369,10304702164989264179208858186853306,766329988464521471264590316034432412083003348979559356,2535607087026443348375217646529,24340010744287881575528233358896067,232139436386788674066754500,29856974723799011120373950611499973,3763492480381246631096749009862,15578742752744655471068462803069898,156867484299498982837296319194938223564,1230602618687999219108479152696937492261838,276877220794718876200479695,2535609513880724191750686419920,304677644092602646525291473,85080734143383199721626390246577941459,2476164204180808097878546820052,19797969280834093634738913020619733,7356864657108652269365480748969000631875487073963955334104,3525789855851890149130914540506,29856974723799896996555999982037980,29856974723799454148540266781780958,232137075798055372184136671,85080734143412216007620714575462935520,11062323983880764115053044846946820626207517669,1361291649078012085359843089529713775881191,2476177509301538271429878000617,155536227854774942888544888046240148458,18256278320419099347183525222591468,15416493386690197022371360354741234,3723878399419406447471489756147,2535607095438789152135241968628,36749283285416058596342,2505885652245102110209297263607,2228539928253491229706305448953,37634745028551598255099,227305653569562776970374140,15254224195458713541794656292776957,162183666115914681584691928581572013054,2525699939344351588941449473023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 519567287183014717587114874665779902177905687066982171654623067670135069635686023637569730291513719837241688602188317226008968223492837389929415558481508737510261189698440608695140537467820599534652575387436455688229960084833537224336281604927128756355817428077268326389308809345951439255152397496378632491781724774068588435970601471325674273119395708878822070910628944201191482667231311189464222890842960732721557393138643687675103541351503691265000377269246820461265661920716917516684055075075614710548700819609634014117174273293117396838857620576038150245434876061558337691144452705806210729057071183555297854388773959169924640391999203206444480610810964250228575867560381603265820441891141274630206065683644182190101548820004818989148030462163947389524217820990539614696410458759603355203896068621411215777971302720803941309549407224882304877346054349242217730316072240492199500342929772267257968755247324795067321680964779651418415597173402716931532085347970159805025127752804364754173479561996559694843120350954207883803892980755935397713476955593527607802091525260871722155307407465365728336701457750873661979419867115815649086347219734603549877638423875542648979188931549525856605129011369595720127403872442213773394274079184784777131370108100318186701104416109388737954861150606124427912304174491597847463652159839219292441998635557534657949029442780327996783198107227688790945417639718515207771372823864870231934557686686655377545060522575901590263582449128274469142413044141750259194051094033744301768885230526073982949125483628562143638449215410700381235948703369808085117068165572225994453325174343330116380449695422734699819773588428462616003429325539813879707529246380159602482612524612908459722791021480265670754097191711837190317280625702575017402291293883255396848187056484300784820245925134914511916583625512683196438434367746123553325861658279197366897901451456799801489340988435849728478083137806050133648941817926087179047843463384423112239044083966543920708649787366138735149866480788226929442034182651337299899823091918644962562872623824677550477516172046376801944172724396790105595036583583169029623718380619473980340065146888016324189590396660166596414085703499566273872294604534083366425417911350544797325001519591948412896247184955791349492276088870346302268467030039349050367260941389252580296245133818872204995158929455167557101036592702328783173873323606704387165152115813046844726204427568450033496869689147551989853081219657973716707762581039395531024248603178378200746106269494393695887918344336929387312090373647729077549874178042638651309456544574248329356525340761572592687830589954459458496484109714622133181066149971896113914276895296701510321805613881455869113124134354736499536471217082044373106894345171235140027564546752766881946349203985975709360770110599266625399180620031109268432352868848731821133314466507864543434701526867536993821825733480088158589823865224651349146514788145538586324310902937596190316144742432916122527868127882810820743896274994299666454746782353598993490685629679958062530199632040602940527915786758996544023510808033301674404628937379548328)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [308303831273901293109586944,3109856503562993133414639053826,166173459780907564964967657078699666439,85080896402675740247755807804422827019,23204007592447390921342438517287951,10142403264401188930617701942733840,28883300214535773545715045989919761,309518217960358054099692563,2347385801311103747618754538516,1137533503806243035861737651977435468490087391418657814,25232436770474742363320628578233367,1383067065187906646401663890903797273209881,11419206664517138791893008950116418564679085082,20771713137706022620371765767973915,696982703330798934589404045295049274862621,11151728411836428678344911216620093459555953694,309522645665315703492357151,22717259503954093588206726867987490,190101509330620783361702694437496826915,3070159005391055660314035694630,154872667908280402805104934551107152938,85080734143383199721572292067951684651,379621450331966111025310767,1393966072005782350677788676242063166024757,696982703574049205384822085774369082190908,85080409565408413800796561580231371841,257528799168047884085931074,2505877188731221047669367516228,2535607087026281152786527038536,20771693256920181079892846225796169,696981374102783361977044017006524458642507,1393924195563146219147458921840361222745164,2525629821499131894841713503309,232141652212086035491204174,1862087914927247936883016477776,1238086335986851560501816896594,309522645737393087933492307,2535607087026281152786527038548,170161711160682866308997111791279418453,286549217377184074394119257,290177175950145438522715226,276872350151616285113723995,232141652212138812049337436,232140471296223737095269469,232140471224095774313163870,19148496369050663838468216095911007,19148496369051549390322921769413728,19148496369051549390270145211280481,156867970869350709797549678694103395426,19067366733056565541563028217408611,15578752650219602876309153001122916,37192960029470448069733,304684728561435147316407398,290170534095339431124184167,19148496369051549282183754154388584,275659882268902548737272937,34535439787401395219562,34535655960183509003371,290170534095326230542199916,232139881090491989481663597,30107680711777067641966,232140471224161745010830447,232139881036442175408581744,291386101679608872731815025,232139881108455788981398642,291379459914956231404825715,284125905177403645358386292,232139881036389398850448501,286550103253245176680164470,20689959498930699800160776639360119,232141652103999644434312312,247858130048466844135074937,232136929016888057851686010,232141356848038860350172283,232141356775963674126199932,232139585888532598009244797,284125904961230863244602494,232136929088963244075658367,2535607087026281152786527038593,232141651671449569433365634,155537525928988363684991537921494756485,167502525477800362327216208232658152582,470300479181984243061501066,484807589017359793157975179,489643292295818309856799884,494478995574276826555624589,37192960029468032150670,37192905966481294404754,2357321966164867800048237685908,156865536980183762863949772864917744789,156202870093627765991588760343109053592,11151712112846314364934975364545932863573765273,146230658279074145205246684014941973658,2535607094700324845833304812699,19067366730638566166198817048112285,152213238994951065304191844542431243422,146230658288971620890539735061271817375,304684728561435151879810208,35422018535405177449633,2268138293327772738289067764898,162184314905402554967624289635704155299,1901698369406867165797894466724,2525681811507679491046239513765,149554783003381232082518597138470284454,156864482255269083679579837842456980647,127621060521527359979365187686384413864,2347411190672353521218811735209,2327604149305917625493532060843,232141652103999644434312364,1901694740858520934814718504109,232140471224124361615486126,20203181659977184393423328617311407,17282514677053410013820765561302192,156864482185944440594154826910047546545,19797533475160657814053705651465395,276872349863344127520156852,156867484091520222305033430161469877429,151546921036939606610116493107076181174,34978161645170424458423,18986355939303433889258554485255352,2495990595001978371716375030969,15416493386690197022331776322153660,167502525477800362327216087286110661822,170161711160691333218178080950634687683,20122418465115489703475776383102148,356661452138209100639120582,3119760032732722245079463242954,15577900838654786720336648629005516,127614488228432588200567603598845357261,127614163531601055678312773031934700750,1128489725652601117975966919561497952188908812475804879,127614488228432588200351466005399153872,493270070439323704448003281,473927257325489637652704466,479971886423562783526235347,493270070511390095652695252,478762960676014545556221141,484807589774087691429752022,489643293052546208128576727,475136183217170658032102617,1045415230003843352996321075293932646804698,15577940457572337426774320805457115,127612865457386421971531758788262636764,15577940472081513693895267054529757,478762960982228530670447838,127611729563209572565275752648602168543,127616029919383331345107970243504975072,2221589275597110196060186142749233854950625,8564041556880811969901554489672825284503678179,73926408509527694442201056704880285000334638813244518892350692,1851263690213724078240344193877598519569638,127614163670260012812925781173921721575,73923858245385020244096872681988051324480975205861269779557608,127614163670250338012240014369685286121,127614163452362010765636554326209244394,73926408509527694442184727804701880139098445539153551071423723,9220067906450640319957992560607993920520423635627527285999,127613190015554162245758587489891790064,127615056294389252417695153436982521073,127612865378147377058819493693332172020,886067529232358352821452256088009328807140065302228216,2080011867345974132076659447647800379878654,89893234766345910418460086647940982112835218091265,307104350277216626987248898,29856974723800044138097054733085955,691150483726899796475744159287423042948152682998654336386920131850,24015492190628864552934718363151627,4090275999424091673941211458828,127614488287874265662590552745855298829,10142403264401188930626498035756306,208713946784002256839533280177427557652,2226935420860184514475855400867840923938071,3109834742898240070094595468569,2179022326682076018710340087066,10385851581423638838244436716858655,245252951073917751644234977377365830949,10385851581424081560124197320830246,51428270755453714664177382290520496108321856709594467989237041,82218031609713181866742317763983720404512853601590,942914093929354585170684347232398487802884969391893828,574732601452948074177169780344109969943006784928066909,37783526058001260555615,939920938442122170320848718506489311383353746776010080,51426725787409643161668160139751454268532554887548464729992551,10142294260395147136065585011699049,1393962083266980948361444872962785218145649,85080409535697853300669314743524961657,170161711527161480136567683631191960961,295012731564574978445979014,17769292516004859024898828516994440,144901105754826006109971062850874387849,2505885652245102108008663395724,33183923709588528220074443371785625,170161792290321280915913027745988226459,1045417888541014087307906470913724274945436,51427510538870490343485862644449096204365575627260155802201504,127614488089768795952467535344506645922,2535602258554324582348026293667,4576211425201860006,232140616978440181561404839,309522645665364093011078568,443704111907190299489742249,2476107384224384182161173720491,2129510768263911259776335064492,270826244899602522196094381,309522350517454505409949102,3783299521305050683868794793391,2317687327707719158852453019056,19797533476369583633666135802916273,2436561008569273250905637694899,3070215825937757376390993587637,24339961177118580614623372737949110,309520579431856258723261880,309521760167592153471823290,22879449416242717513855260326342075,85080896155029703065822422508480441788,93547479546857567524520502967971803527839548976576,10142234890049179077453326530686401,421287737650459796780385524300721603774432412444163717444939165124,51426725787409643161668164127435441623276631661962513588989390,278084522940520854758370767,278084522940520851000274384,278084522940520859053338065,278084522940520853684628946,33945864616762796944851,34683500108955326229972,30256281531265033842133,36750202129710532734422,37339579102378276826583,31879811257309774589400,309522350517430316153351641,309522645737445874961624538,6277757306569508012089242643669332618136872961851694296539,302267762221753456221335004,305890554319074137398357469,287759176754973586400718302,276876482852898336198143455,301058836402119036642307552,284125610047548080298372577,15578128664358026624839021598551522,280504588657459513487666659,3763488853160849721467804200420,3070233959382329738054484143589,1862087913304042560185091042790,2337507670063300966395765468647,3763492480381408760679576808936,2228549599512852503118748757481,168167707185055042546493860363374702058,2109703731620454446423601917421,421299389226349899766413815344852699092510471282490684423466692078,11419370061872261601263971830079812711844163055,30507259758094297359845538634444272,20203548137384151657264068176784881,33507134947786305012396238086385138,51428246226524766567775773201371546456880765465697771656097267,41210530464960220437513503869441191412,200053681728310121778990834621716147701,134466714812128183962165196836142137677095854681590,691528878754138467503184884990361801272823,70157788241512612778945712318881369633724371545592,46773717464511157989380076038689789189992381033977,20771089128878397354895442410745340,2466258269999454564346367061503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 650744366656160596970731570213213629694920614693440946600345183789558330973943243659500799045614565367265747125198559268842995746198564934724748474914383996664359385794867145354217282982343494670538212531413220580927917190437350220124690738404624302368466408167712706729801104876468935329508760953584583797904748302255693827624678576810247360132141474416557347748161438597296331834556510157675431854574279198796679455957855286206239758415803926003995329089663248475460978986578697818082780709786689426129552837535019301435965447481037601899931030156404582441311424509557559702308588417963465669963985235179399905764631115533298866503090380433969246518429405942719438453517770388327460001727497136466919886468826333443279612443586745603701953608207503565915695232237349973571662427303181697431744009094013184273159149037877877044916439576000622619423004028161665111625719168363093172133170892834113931382069319280908920641760799261954264239700652568989063549494856964069024558443335671161540108752715142316829536069496269820923278358477221297522937782393508045812589824736701524856712630455823731190105906427335456866045864960765690094305464943921081622442365450041620599302460723210422164632510254728551090998232310108652072453511042520516618591987200906803192405781542549504857766825803784701578492162443631148713428716340828219504201620237484222098411913152463801545138760334153532834470541574030703674943168934904736302320822698938334431632919673926466306734358779686628298846725516311203756495937214330129416711650192812894375862419858907262568168597188670991311809443260719555599024344700140519240120492370371910265730607100029312370753089412926261124429624113055190078338610413972510630996298237042480120575711617934056315632171675947915600253198655346810548437961947905597200801874829174305800950076043839872594020674446138324872876971353227822206161585685570751798158939565434492515817881961450454204642503428976644934069610173874635700725095615104837341960217165922520598351985159010520632841009099566532375006474278416412164885429258088730609450988092843558707485506547049005273685174266311235075714334455417459397117580487931965693726224890937486826482703589979928055874863816124446960227015576409505772649544168179470392056257910613528419356309714837518067041280008965542319298124763744808683684755632810484320079621914306423968652341257918571301048753195056874394574146315362201510983262781831088970696219969375240711489227319715906934150753477844030962846604850708189788036122599049696921717465379357269705529423058664426502648158577081410484070435660130100804831746924237625514135022321455663517722863639596871421361964807225651586135722784204277526564704241931451908504911433906725973008988320959237696535552396325143796347827274389685649253512426624882898510677854925359979920949073823129052158736185468474112367224845730336537833819436580346161362931488525242662149317508479442516677640562914709613483312377550255083224576654473620394263796590530731391757167747985067619769099015665548057460732001354483735965319554600863708816706405311693089215416872862968634194175750106719415712573318530634031058941911515529112600323028458880341706142728507251231948693827070669696720957879649431980743558046826869754787676672398738887269592623439097259633869302374581630703848054661686059536684875996952837510509821511278458936255098047214921418572436862627712793509701669132319685787612345657018280127775375842427495901126001271406476592139475882002044645360574098336249951600897158355623048092025007373163590701201692298777481108671392649612549933105628188550501610204764748559285185569016996587850461919218771533505024789550344518607031675334537927084083145425350134491234863157882293142124900932034152238353852250369978029412267851110452417083037030066194292927060800990679239547780630120065503575771824173217676857777150467657964845167593344010364552121480215940024988542514582417670773622736920609929605442948596455768464042983520727836049155418707653328211182262286834347132752911470967931808)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20771653708129330120396432218271234,301056917940763960295828996,276875892503018385898581509,99061640710,127616030018395562831330351630654778887,153552027870888401300794888,2486041130340668893880459800075,8564166791426555435939602675299800508223008270,244588336937356662952553453684469837327,9024180877741112590006032126649421681012641480494059662867,229721734231295559160278548,1361294976529536858080047013021757680987669,1065633462877461723422600867810887837658272879162011161,5174360963117194438887455758878790776087784989,1361294972148001547649525294997565167644190,23204037341696174039784774274166304,691536856231860154286297341609638661762594,3070244839714706269717056499235,2080014540567569833150925644613477519568420,15254214270175963456093280316829223,10214966463680302749065745340443648791373033002,3070159005391055660314035793451,2515792797565920545211183803948,70154933403088011342647488109593751670482595786306,3801447146244124228,20528066697087207410053971615690312,305892030635161947978444362,309521760167585556402056779,127614163670274521694351237299176615501,499301269460948690666630734,13203641920893782702312004390577990345501224531,3783299521305122719464814521941,11107018049693010733660097408244965062859566682,446111780150982563320245852,31731660751601301827167,93547390273088070411992541528747732599874067541603,20771653708129330714983746105257574,309522645683327904588476007,766340218975977327113814473195192055385947577294761581,23204611749505902407712652103822958,305895129976396709213679215,30505942512520507678364206554197617,1045415230003853275860186504062730112216690,1901694739825503257912902954612,232140471170105378160520821,1274162083182286819300072355935505721863798,34535655960184314310263,19311171596153290128352622249684602,156867484329234935945426469988495011454,33945864616762796945025,249914985616125778837641376060657118856,51426725787409643161668164127191933846446227106534689462333070,11330020038548739052325535355869743740246863505,85080896313541645322899304354017488535,298632719864896031839661887,361497155416667617337945928,766338027124994653972692608626565647255085099534036809,2931578636551375060898769284938,430394269459054414750068555,766338027124994652643221213996288976267260699545481099,276872350151616307126087565,309522350481401517523775376,1306842482686674560739539740471879649374099,2505809478701620937881320566677,3723869935610197326985517903766,36750364191117461696408,3763488851832612072969928617881,1143455502731183454441371067261949032744701708780646299,20040922394031845721925721826275230,20040922390404477859130102515773352,232140471296223759107633065,127613189896675646419822737164685422507,282920816586847323932340141,305893801954967178574835632,24339961197672090489566136931364785,24015472386006087626070777938882484,886044141191384386445313801312110363031685885749604278,170161711735163219262152992901077938103,1901671769496862649829161971640,2179012651143394379373404663737,301056327482821820817911740,766340586804528537994222058270374406359866925883600873,766339856053709873872072299731158016036500462812573675,927948316850766778265597693804335331360871101696880620,421298987810597905326429671216255648600567982600410922646871781362,6277844108074484727450582935463153626342816166446953181172,916164972434289127525637458559062337646736216726807947271712728281881289129882597447355701535134377095167]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3456501876398746748902616121431390041314127142561319910708643666701980999287605118005633827589342814507135492613071716740126814056930565817421123189657150578875335226322593353856748658295164877609191347840194170214061444877052127247892192024945895247011842988538698780156011268335043324033231132422312384670568160574826830802569434094332399182970826460330397410289149508042443942535293447223946751844647128673559723961104128136349020845321429276667555139615352732150333901130122993782228447791767540357705844809900696330141796577220132806390567258017499426668229953515448283989138760605124596084289096765653379614858644353376509053474760017300471312416948514478452137894958371200196070543297308709508398700795184173406796119156415233565424222142337521876000757026425912897951534827086107717932674452053410799062992413763722398086536274413677735547123878715238902106853737011744457716883836460419356801285453732684280768682305706292511327218486963200225461170940907929638038770816105259930590404171073366579907688754947096947424067628777483796958877840723439262729860194099117706297491017903175171968099351729952761990813132190307816900751378291773563896562202933762799761590435545325741431837799538355335053508353212171726104856041007237528024273121155330035009161614957742451865836260200625160766675758800412869982792732258267574085507535826615369876818932304638362368681650788677342004841788943407532496519312011745493265778175870025620641241306418231185796414552245832836904821633306848774782548166411527804602461838454134112106336873285969902557174517243905557496550932485848272619809736338959778772564485943466819054779960558458964720218633071868302526178014647343873576905831054047403526061626912168817961270586228245414346773771124359981465039034719309762290252328990871346160607513512717749542676279060548127374298075144193116552828846667097991901754665831697076945792449421646627368660426566764079817621052062015537364023716470989297589327481218356934778240086950456047723770752259611157548755972197562817319300065498292919059521473003752841074485434214067687289903430542231925659694632248920219598532311641120861851799708674000841035730515542936047395727828344302069120536379214877109776031525472809420784953891495206586255571336265370029293074446370753530609313753414102306839066041741767291819446937793912306297252682449506473975045721705196867093667948056789544828583744260483795956957914781653597660151572106704288049543400677807063590655819452722343712413615553470212890210606384045310605841062548153605414888820612299059346789528274477733183746535141896336733124202632078846484205499611224663952862220850032840989210997661406113958301839306738222736633468149633394977305547143394890805839221535424592600264995019117258485007010952217298066102363122474099247215819312670925301923301371134655594775249352166437306404780647232333443794763484133483470783037411962757098441180841533858051224699765225875806404394463436356502426882315164082306790911585510193173475480920103464320601541916895890084050369564197569382102543950805864913290931315949950082080837904376075558779856691982389615398029)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [17282514677053410013820765561761910,8564477174141454544058284523454543496356475001,20203548144637706665039233495871621,93547434912662175048122809847457813276350943113393,34536232493511633547442,2476164203885642158507863912627,10883809129276729854930277397723856292332056762,1045417888541123042958391472667539313537211,1377618558740758251260843593342763967459516,2466254643222392087803586425021,2416730997464690779610332049598,232140471224124361615487168,162183584966447463175807770439598878915,170161874024150609417897127911006154949,766340221563206829940380081576651560845925394345799880,1393964742533892522623410977904065637953740,305889668929450179017224398,309522350535418324773155024,1393964742209789926490476193593231960715493,162181394238416001906830512773964771582,6277859073851474008807590026115890979251230706571626721554,27452034149688306282773,1225144142057198019477585764651891361722652,1246922213540138081139094165596925083398435,309522350535400732587110694,15578752659892632746753076316090665,29856974723799011426673701659521322,1143455502731183454441776784789545631528675838464569643,301058098604442271745061165,305893211515041631793328430,2317690958323325861345359835439,309522645683363088961089840,170161387176995478250362725197010448689,3451284599556591455653251348267760972199495443020955822924337648120117,20771713137713253834120651922747703,2317700629729882789383269003576,2971186667128732985179490136377,127621141710598986763031004286020890939,2109681967413458076213276848444,1065633463234273643274803904032114844185176068890112317,170161873954813875598752626377150705982,170161873954802992167106913147186852159,282921554762881447602696512,170161874024156653751847280484364071239,2466254644403037800105506779464,170161387157173930216705258279583887689,3109815400085126236027799712074,20771693325834561184662868291760468,162184396074659886977672723665241780566,127613189946229520045777292095541129560,127611080407234622579482164292705464666,3644650234838872560057064108380,301056475002731210129551710,18580796878912343854659841780232543,17850659869130892147970825136779616,15578683324368624523270720794800481,31436620992189586911586,1197921552703275329003150310631536123195747,4090256657201417734630576599397,680641837828534723941344348956077952315753,3119708038295532744567067095402,15577940457572337426820509152194924,1938474340558784110688535874320283033809263,18580588895314337353836856132776304,276875449727126210991501681,165507466272100938962866300661276881292,170159764049362128217023424203123372445,11419228463860894618476164933086030245351698876,152214456147506048331223300772145934796,231611567893626813936274658940600580027669157740441763998817352775603485716972,5615701273983012243693319385712462286033984407046070776303,15543092858012206148285507693723847842861047681437295138463095656840643161010276905471]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2485796406242255300639803596082656018409038710133556830876853098741515490760883914357201940852640238162437131704510474981116736868074232086986342919599458572360520422638281489015171849831259718586064078784102033821430352503188182232698272076296665894230903578101492318258818277129917958710146201903668476794895424045783154707655749956707126405347211130221442343970788204158774999836776683654533387110704881934420466132997482072847561562884846956970942378987650718440383661218083322913355061398271005025100048828286720169618384898750683170698926351376250578421691162462778420221146598407719827452580566066303964578993832549236743488018252564204836892521461079058909922627137236823235695688060472394200134443969198393482102882109954006811027382931231618203949853549803793395861730745758848742676587908323472529105414816310998914148939839427001794008691833715147984546629352683587968259106049031790039779931446613223995178070180128416514555834907066184013580915219821783295448735295539215063036057424262491702157957444499120067564855423691918941219922294623976010030687683330516748095903681437191330092753145215114082731094628281340237609795683983519610641708047720880557081472624596795443959383581868507876822230231572302831502852441024792797153248497266160992475885098126238801968386498571555593817201218811723978768124880869592190784187546808752407808179201589561447965250662492812862632669592307874988038100502107701654076014724176954841819708119197287489793504738588166532057010875611974510919693366165168173622779174696442995771014045985774717716544740458976958410354211303912988836813457665016470770665873209542552748776785097304849323173704078071642854577217688709758193206661331077352814781571920791206468989250356566179585162193390944607096373411770924546138837464031634735998958047890708815175229056815725949162268357883491501959227889288659888374704319638005714880062323737483606159078491926560950372454410665249257003359261528594606495916847934977524548028054780554603403278716611520892073308203445519634684532719440172538912356996579723622528961317044136044321447703130647863451909316179588906474405862881497109432552444924600695252178468022559834669345409811045088059872375235432861807094337704824180843933819832020225030628715007856049373348323404810127587969318553432546033656244252800901676330554279661797931214918866307167949668472935784160006844046379005529293847659443901341113876426924439824451534197726764370986588649435778447134436251883750672918430614447871543677307551606558904026118279555349415073275008301845969236729825826534281246684388928457230376077134616101922160717197407780049954440982467271370272806446232824583287815675758600507499585081014257627348289052107313489234535749432777680324589342415428665568645985110315813225239262927042648628255660763241855410899071515562140450943698298610792771645698411839336235431325256614102007952305429062932299415294002216404026805131644024875675684337260926084934923052749289784534058687972813932690651170941563064060539122329897588755762187190276028461569988216964522372689720117885733790154607508313825683354456)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11419228477818437611325098452029570690336469566,2505862675569754654075947463231,93546319575947119405302574037276107315789855765199,51426725805370403184201932311864972638081811451425724103439057,93546319755622855360795404802769199977114071511840,224374120267468132484474774705755356815670192360851327015963185341729695118153,11748971785325401777612746478327222326581333229261666274316269899980539621577746986471022730195791,295005499576070600296903505,70000301137008529805740090848360936378045098208477155904491065002779529835512712354831530110942458812,6277793237954243024111206829601815413857165508742353302527]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 37988939689385035725218874584517573436812439638124210958337296818649635011473558859372166106491295080180871461215850637854873044286842408465455219673480486326858159302944810516313066534111198541660596053704360394706733989667908330208735313729124648693269194735914826306295419593983500316891218143279709004741831891677283276529259664764717701725271679250303320675976443438049305587068143267293216376073929490974076167891046537023460382538309666674573569564905941631491893995525328832200819055511622841722676332804199880730655276388889621233867876581578051682215826619116385595410295389760402672101051932997182663286591380399228968138508997107530971426069725029939819981040294010122022760319987586992586983981890631391057963997251091813348358057221677959918920007216474524820895232925515021247069431969663600515977822926519316927268265694465067006564808904776788169102248887660718155919718268353207658655605077148029116962709020210977444625920187878245055581678124407917813472120150150243558521672252472410393296694979425291068351310597709988227769833150069187412355983552381635073307018461734102515797629193812363663186602791208509829613228603685459690875135837946461180359861139965858406908439727892947376082965543769953520573732268846417417175717638252067156102499912124232820230366572398449602731456065239844649638733497869972727397414370744250200354439517365028155275781210447447778078239376646631227198838256820416349596226730365145677287283924825993468262871441392633446722100521065052488919262010344411227921007977443507745111845232670517806205506615498739841422653585218878252375721946462766641421866288823692463931197060385526454130805255329083546423156713743656884980814059230858112262134191557948551128117031793168248356368427879356602394949109619019702817492690928428093944151402926878730860910908426090755647512587538828528072125629045987536445780010066411406811616151357195207645949540277870395874845324696372646468974320916610065109716746549470950988400314632475134191545954729549986715818080785209047568925180124203504258763016340700567800686712392864211516399958722833578560442412720172910309176712038584638531788183175919169043388508601674515423974575323056065334987703060805940575095878521164376858132704223063075884944667531920345501319394557368569766650136151688871325425315625292148242489314870883224870258458364775306198102985148684010306967360441189144661326406611371128261570104267773765093745108554608481962944943509091470132732792378308278284395791202305082777464236123103819116038574396987103475314527351415561973625873464329004067232855072011185956295410638986162228735475990508235288858047613868656963761807502359423445051916191014756711298100109402910392775336233735499706586602665590668936964182617016893262298747636152)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393948787092374554353857494476605384602667,18580588900150483408231524714165292,84416120145490741490026515558602421293,1260188559723674671934364856853163904830174904330040370,1355847134209430248242730217326468611093557,28337477783860356854840,11151728446399520941594979980969392207455859776,5122811165946759975994048287807660832123653845748682513947727976772774,51428246232511077006641526776672363952499783050847125467116757,93547479525066201084017659933143988684648540550364,231612340983610381119861018195406314675169981240819328196744996774465259222445,2535573241531253194577488557486,6277865080990452165193831414090156808411086939477167617514,231612340956642205523264421547869641212658370301450413675367968150010260141567]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1981264191836200186591938196040581660123466571611479585526193069957976902777028951103863014679192139337146074923292052473416555545590297286928869006429175291209305510879172994917369895261840264888746855970872052078349125096872069301303495905608851588787407872749280832154700167436900641450626009979623536656397377443476915216894226195477277894680668729166088600628498697859803430416226691344019540678654385921997923889342195487276840240832954778735544350275763300324917119943460557624863451948847737262319121937967288498363045234515030180242330915352268440383169449287137931829335318949154964090143956729702534183462823125933703893636006616951666775510377943005937324392850407008875321488038499689598179746268571103258843244015164212454929455353939210162602261756725540362076679975315886066254220951045942371147877216921813221557149469192945946169002975222040246853761507149036245650118024092367139403647158565245615072579722414898509887767973594254036568279288135608915133107766752669714052463886603527043364497998203373362625475271502855087809943029641610562123312318322728345255345179498903387154343643295630208378085036158809742976427389528045787551004869805391419726964160487081858670668103747104508874199719223166362910434409257611845074327671776572271715816045741888013603694194011586382571374615998420730769664434098789754510462968027678855587205808752406618955353952645596568841265031998993711949101069812012164869699329895268269744931854879552495223648845300841556807065889611364269260355045038882620710534593474133986021792877169063198711299226445339381612597741022408273868546249352108753658083715936643242736127134688577031337156451795005043898455576573148431389310175784823656744413561999870822463415480692175997871083531901563919723195047870997201089734616874705000236957706074879849942179303419427846338144166445622146279292757824153076366251949835289697464402052633424892447328043904333185390067533067662137533586926820043865509405092594662475553312985226339459376070497126771701773924683334628766781723667599900859592895254885681920152071379483276029088822393196378199991992291913913533398374548125485785730051269543901251794849879474963123263399048752752413832496078754207140938006998268858770724856829095312970339573091291220855708079622185561174937827003567805414616656106521651103311186840840508159432051804891469855423393913721367983315394823026379341259008702494012518042385056121106575868150756988879367717715460827659233046111943140416508813719985975796653740449555500179169778423561600378408024681305903878731855652196723206670862910367625578735345406033601285132100979197419032423293771393239408386970991167767865450603005148957766691694083435221486864707518467893173108283861129360156460693682229765863788227738564611200)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766340952269342305321512623790302344776667032198624797,231605383146984289694411319977774571119504034931062886184401762487100504684081,15578069222681302471749589926655541,3070233958939589835101693490743,1393924195563146216729016986879914373592632,766338757474345456682099538160362674473849350348125872,93544669266356583032881033665336159764187138275004,167502200899823163720375942702526019288,1361294976367129029654307263721905242257217,766317930629993128205361437689954135845893371684239239,301056917940763960295831433,152214456147506048921555208097591474058,168167139366703314837716312158420088715,20528155833606477321852210735232908,421297380651874291374514080592131431547256270231241583538168182673,301056475002685020172203922,277154422952948692408208216586257217429,127616111029211080317120609160298706838,2466258271918582579723526748055,70160553898752438912587034520657414494123110447002,7356553321449363542847442666971148205112353204852163491742,1393966071681342986495511954172059114813344,170161387176995478250344712992152631201,170161711725256067742724143765826582436,301055737150991461452953515,93547479525074177425676806393992012968961696085946,3909590726132742081,20771653702081897495618820637734854,127329927467111192523779918349597783521524238958893227493814978664758255078524221851482111]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 50355191164764617727119993929212543353267471244287423750947097925540158755078008416463421789495859051789003228081761688165937327673392611275004160726740952432819001003587090674945152149253414631896348041872959984674052445646733766553411393494364255902007982688812218281589679022868618505749156444816714193837246128650115273039184899133388050929105890547016068726720708464519635267491689860880221988006869935211266391845322924261199684094559756903665722633731085109419532553738644536592232231882875102206179093107458934496927603823188748787568421012045793050475779434411896012693330933817942703184174306349507207768117454817043562388115419898385285918360238188865918181100495629615025734289513691810671708520003570873835848213455855753211862102934681943617284698498877831005329101693092493411168169811048002779764635957572636321003653164068820549287283084815264203549213706987638694462091556397775534105198065527377771386193193130003047146360297107751666490143105831827166225123409977756342117007179023452207268577243009568838125857530258544182982208552360793865865233884596063407741846925894605913896999315021732088428229953505717583155370715572869524072327536016555880303552762916362513493219904423825467362147721756066464572276401836666058488396892842537513060049809421604827255335868182593873844306216780753978302210401540245729345294253971290288764904877993324596780832389594504588489481122952263186860623807611897024563248758616833778201501048631362550358552414044871088239389463062401742559100828727192904527322765822690559476755339300984433685299012891015008869738255541458846181041188186254322276794499760349372592843389672415059011017332175190859871609523497198717243927924799838679194406478940472922295910801451479066811062372643284554006653608399537536574183578721441887093695977402757148847838576578745939550634451583649100989683224353192066207792057066331638217577001927118009180688989911942052824038194154369158837165974567194961871537828835717876185199554897522317693493107397786776492486869286161181082792202719977030150399151018734944672253708578257673497953656310632285494136930540287317754139556697473623476700084672001890819123404041636617909053443926858673070360305779191624158904868002487604656763019728781340671120678878479620371901368039180252157634361198263781344149551298553946736725606785530874550290861968582174387072940882317951853535227387653067684542385057912074220388593637733019011874451055081603717797567795945110925281619503176857597675386660567826108137931161178384959702417874113040548609563289208521860233177070674444578166021365382588420510865327309478567906451639887037360945892879165494151613533186311807377186982959470455523828877195946770930303457910193870334512039422096227365885996704256639775202915200590493659125414998968607515952150081439369774459363171419795979332857902882840711886710601096911260477208093152031287803951323126171312)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1045430516531611470137142120123205565823224,69124399585317286805828675893178710265,24502240263407307255064125641111805,19797533475160657814014123232868606,13203086625269831150797376335921442239060064532,2466265525916005950286467184957,35421946477810069813566,1246934841530626495018627923723359604455758,1393962083753946955408824675698279085783375,270832296386564773354944898,170161874024110707634636080868386421224,307103759981406268281600489,307103760558005563345091050,304685908342177009932188142,70154933424867412134792208519126659641042314770929,11419130462539464777113931300811831698894666227,309522645683349901532936692,302259497341767511475599861,763345968968404734496955457756723718975686553404193279]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 57705584014649215866860597100426303280929174512161377894112375238891690918369755791201643040528684900591815690078977574986205555973565043023134818318380770722399914313082961475658848832563981707372826605416666562422586111595659598670639602795827558958258975894713912007254286633404429788357026856047364372186669699312137221924223015440195041394613490197468321633512997612423239542135781354977508787175503210618278423314091502080457255226614361873042401657899333476293424299993520640607178296066821873331289269486232915944734413634923977325796913049748308786721958620565806257993217173610877679399330440083141265567604064640160600723197412820374390233557313328143169685124032286775820069432522035252946478073511370748424853630983694512200338233327182989802539565622647085734245977214076371399472844114541574958128572513647242328549547508807136380182395931440671157052993884297471834318191771300703535403525424418287384438288338218314638221244771500149278276658789852712127856596931234811153610047075988148916922164628565044786822061968471748414212946995594456181403412002704916310211638168865747583907478045094711313839618400696473754023468607414825565930359681047671123727643688964271740572153257105398022389004610686958954138828161486002040035580245775620046799380030496785331173130580258882717339000083269246156737370198437765674142206426881268868896683377043679701837242097339821594246085034362729859904202010760060395488460108398030247529920046768035325287131585646546851035464782193939483489141009155804636543912337721742693777954577728374096279583422796156582031592286417846972349027163128373020258151834847605293446182161261738833730366150792595128837626900113802714793721399057006707376119267452958118080169586332819289399699962587420378685624264784396500057162186222477142908839404228816826288719977393806202904824352740254036913423977159568103503581474218936192550420650655709278026242524811016695059795517841950293170090997558646676353929420907944342945381083676908943301551485444491083458017919678059586035341909886411652522758462904764436166831370893163206844250890626983321714099731315742413822179955304058122860566474108996788945657471924203012743304296377868047407039201044237551213351991685012947628049546597781266873051313837640691687189502801833431606602170564852912801117596959803254964181147902806260655803514374157223734273028444707095341811931697626658562693465746052418923999959696534845942449652778668615440430551332960969047967525012211482689265561334511218409665429680593766616547840159466893047387194323723350113891181615110958041481235747886423425262296807644164205164652822622720075890306113612884368213232918603173831165281497711730463496751064866804179749598664775166226249252480279143915204504315759058474527122257365341226272682931270465066333389647411740073862147028060687685463440903450248789253215558870831390468)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11374605195392837269390298463443255891912047105,20771653708128592628986438391708164,24015492190628864679039905976957445,282921849910760229281217031,20771653709336485052612970624858633,2268163681507980588435929840141,13203435119613882846574069968035138553893894671,85080734143383199721572292067683252752,6277676489913379294946524940413204665815774345048125389329,301056475146855194298432018,170161873994417072833943271585253177876,2367227903445868810942252333589,83680068486708915656349403709605192228790890543646,124962523350801512203106679185605835295,15879981794533921498215212696322271226161674784,1393966071681343026392572956842415966140962,20528284579370858365524947104709160,168165922333020803450406572100442667568,71786506460147886157128891323620047409,2466208699613433593268043921975,170161630595558411342960064353496218169,152214455939526077101839087663285549634,1260188559723674671934608255677972668256390811356838468,1366737500395840636580868557600130926131781,1383056428280954676523677755275740563913291,19797533467904150984931189452061260,32026826679974988855885,10141789177232341224050741014641232,6277676487720903706258320897516490198706982607707859892821,162184477570773288781391506868415773271,18662085013551253731050830939830874,8564166802724993419901503262145704299237358172,927948317163091581813443289665890880585248681918937694,574731504256153617434603843798992573281206767331195499,10385792183277394244725372342647404,22068380863841272622072378266532464,265995560126506518563175025,2268138293475400806665931471477,20203548137384151747351458447637111,20203548145847665718494772519254649,2268172147087842946219788745340,28272909926677542588342897279094225906101502900480197468326545296150805189,510157840893027147900781932592945199348577180164629423565090634439,3070162632316232565382242417352,11419370061207728822108967822447712213288368842,93547434939921318982988286374077492452912853727947,10036380811732566145857075639035083681204419281,156864482255270291719955710545294146259,3201687483362091454049841004457152851674496278752186572496226343408032254456511199,356661452894936998910900960,8564509849892961302728693148920144084372306659,127621141819551010027527781891325311717,838153657412745866590975300921810077393111450156481256,1257898209957602933970867895030,1045389971183051855557457433984719930309367,3763492480381408793662777604863,4233221771724998440136974080233589364700889990173471107876643089988357,15577900838656557824017485021887238,282921259470834682499709703,277152800152191964793673475789429553928,22717259500327316129362839343872777,10304702158945668765415752420277002,114739297900533096851906968536492208879288851184397,257529537037775644066331407,20527700217264896795616728038750994,2074510197863727163606793187401420067814166,139581970548240167778537205173176538089241284918039,332936933519295867577078443129132748806883422747379817032654649098417403312927,3070196483124643542324197964576,1393966071437934307737558459946718817499937,34805823226623844278386078392498978,170161873954802992167106880157543054115,7258665199471479626313336881872972422916545234032967596838,18580866228943609487494532235803431,2466208698727557532165757877032,18986445070986262760897520392878892,1328611914187622227916126225173267619396400,1350392644126543949844584824725851092695860,152212184260121985325588204946034408253,170161387176978552846058154232874285886,302259497323739918826584895,19797533475160214785946788879678272,162184396282660411125807307862310271812,18580588898941114524470136702122821,574754526698525662230854938913301097627191497524132678,93547479530524013344318847672107262103385284819786,354243600498979842289711947,236630168525242201011784164345737689932,286549955661304589926710093,2070082396070606803121763007310,304684285785520988621421391,37192905966452840250192,232139881090491981160168273,2515783127044248857767552498514,2367224277700905151633784060755,281713662087026933195389780,232139880982352813545143125,232139881090491989483895638,3525799528586738812830344166231,1393951448226040374997764020761363065355096,304684285785505571028777817,11419337376153654551856922571598914539468372826,37192905966481296636763,2218655755032849429157904399196,89893234722787773367068593509514224226782166825821,93547390240416974854241071900045949920959471729502,766340221563206821964687578399094002797180536627837791,2367224278143627009402813299552,766340952447857187843148601554395549530737202696305505,167501714102182008230728296583543569250,51427853734062563393053781634384596880933035032704106594876259,167502525398566148541980957292096830308,6179704542045353915535107137070049732102930240745308306313,170161873419959695522648760136941714318,766340951198705081984604190964011571729950477972192200,1393966072005891307540889080630024785804235,51428270755453714485934775514637498418193899927227037483285461,766340221563206829275928025997591992687566354177342424,37766967698652553026215828079261601354586594207070449699175389,70000534679102678367784736750469024111613821405837322131451263164872543859499227658706720496378592234,3451292822257852695313911083314993434768750895996426607640975743695871]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2102625172055948962701557771176632250739050597996889426118757633484767458390942652870456906163204223639523937146695296260051161843290196683773732072229331870134680800436511685160082592936714125131430659211674303819106957367539635875392769825453657100167809640545394994144410519215814489149352748449407719965578292595172814290433530444962726155481178214379228977205302111216825635953493921398136085282531001029694037344163658811445423906463268388323248270337751201477349753549190283293762679372637452669330261537246095361235700620078146888984225651525602652123407601658750106862693605007187620936512245071160900121652727393144062685795310044866816536297780765343581175607921956601959636117560390997398430340019579263087943486893361101288854456999802222065857182684868095154641062685358762804124103112361820820955551290450712638137984394368525360358346150309990143864349670702678625385583190107233766936957048451136192501982965284778719824878133767620615365102883016049522562727365617115401026276111419818062706419809586942645481051919381302334464843886404808327279951871932774015837806967281446727635830913265040399697792784632010135825975918164522020940191760444798370812742638754831636248138503355101568081935009407536248073904603443288546999598442064744161810304776205620854475672252625715000314543828291163772645907531662638152326367661506520616697975839029236273380615794018503398700254602439499843552029574762293087688670713604882460297425072533027956472557256351016834552116612374421765489043568627633715292830305206228951173261023427421913179105956262613850712703805813007046343742869381628082202353001409273750274832531768528498803068268706450585451164078644069447017263265102367836401962423687202302352287089410571509653254753643207143820820016661066536247206465377287172853710838257766027980373380357334666993066712278742378305500048602292792666691888303405422476143016177648212648799058463611786042221928563189685388358702463135791787533754198176115383528284877067266965436655361500817660901291168723760180813681360687047592280189736465106162611672918270552864156205542685973515001007123963147334229580472924832944225641595097793089339039476197227834461421759385809297366554638396590555676350604154405351969568536917332264705727396521052870219914212964805200251572298813023504924384037473847191878502371390722885296633166961636070080399973975770671410589937403439432351390963902520106069909641801158984741885292757983813841729135745402171373355522197195790249933903319437842520196143755741633631079060865703208227621511365148575358645975166727859258977027404145060273393102663637506963098223170384179412633845726691691130713136689598100891817817504397492937983991242367051786178794439455083696371214930062215184047221429509277014935931391993702463863342995271407785909595145737904355997747169627114370132915475162020711048034444842591610860411448183594153793149143746988598415497454318649046722701998385096186076301717824547840660014992134929039809324231432254306374072712100406988861280194187469529892215891831368895370178580599581062338134265113940746297446752341630637962017543226059547526359343974998015138050152118057715028954875994331423795202525382896665458963102113943817408445164028452483792464648325540328745802310062578320922952828007097582712)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2060125676673878196547737533628,11151712112845908795969853706225105007651339458,24340129601038615233457583826255048,15166140162147820811601068781915054640019455180,42076496919183716377487540295767912998427407157441220467305224495284141272,2265164022562703782776309435332247061052636,2003710194002016743724296324674700803751165,51426725787409643161668154822190344889865839406439974049201412,305894244352561382026788133,27610328825392120376889635694227845343565261664668540142867808393994714410,2505867511863815371085806845232,93547390316640887386839877399457003590321240849725,19148862833158561516775692134530420,1393966067056319758260500463931162419838426,295011108070923909943049694,11062498208452303404258849969035896047967550943,1285060426521840920852445484724933495897569,1328619228187190665770298213200332681395682,18743194805026990252368949883715045,149555675637382558158418707287119379945,3451292827882920643600380325187173614146411871171051560484715262950895,10884010579096484171725821686092797190333677044,127614488287870637556822011567074196981,20203726411631174452483616342556153,5665004580070814318837735978870749604249910779,231612120100727836206202363074827060559424814850428497861376275092214874684927]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1087766062274899855501457612321096509220834085016499196012773792312080419779705963072918683801946954832249328851460388345156313427676586034713758040654831955194202075770849912223790789694167288947479442639787504455721320296760211886163700546190492080532607395886619139961720070765126269883406385711782711329436507663462699615361942468087911896569458349984381157554829221787382189530243413650464766951224486685290179585548485701902677879218918318759150825131001232971391693738143902532543661916169834302564577618401440971234852368457007604639926539881638607666099896244818319962020828915022133022740888815362667177291821587448192419186238172289047572591509247987114287275987693689071812412832272310706695514719963150285898412835553908374912889586701645520321576448338259154702557690300578936965828092177692999948187268148762899563018379761368633428745587328301088070728235961944264613898059832451803856318161821923160577542090662309872930281157944491604904459742288067698815449851160247042830536760538665661915938396502222442634787569972912598713856711426611412218596054036001833880302000533910594276860582905487744189478973938067520369008868166020120439701804040759147244766013926603362459156663071743819956867288303454483073893928059220733384066798474602239595273437345313153261965670969262947230854212625142659436759797120269792549499499952789422726089615534885466109545052435477594535809635315578936853044975848994621673621354879121908608111752623281796556706768376905462376165279448203455609657751651366325245916879627690126032225856442927689373842873048785953538462960035542624658324791524665391437235363388612555838227296374956098027725746698434339125437678684598812850236040062415841684489916397860943919969957290947190324639732222826885347307436251451571580688166697845929838701562598126327870252844693110649953980738573824190555776187159980069564931895540590197711973604638259714159144784624311156669394782941067011031040556717481846415016427349301664286267879189497003483342111241490763723833588987572665505236219126429025013084604219494480120829785811634682769527783256909104838386629135487747752357986982177365026982080440809628780601910085618591638677970713275315316646647896113695693718839993105307190064662999773579352973641697839390466763959768059040611246777020621419584271365502076953242833957156213877231851937566100888061809642712867297570571706950798158899247705616971062470096893014287197118347724131153322264219407630254783093087794293126695992947370457083946594283497254788696625339931013898008672779720654623353302276998266128405114572780928336053873825391322571260228875600761926938613801421337963696427474433283878638281772736954686956495786979022791854073810920113085468214699963538406726983250677434664876214563063820376999165704313766669997467000834465470798337565676585271322005284079382364007111685663798605501818994612624102276726613080576763319075807829898155418837735442941)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11419359170176116552927651731140268978922110676,24340010744287881575528233089515221,7602063926837115376914396289235116449759518863597299875547,29856974740725743968921741038108380,11107018053016080683503470425241652804753735415,4708371119395333650508918649478657272851232708909581254393,696981373372537377202736574239068621422337,2466208698727557532165758336772,90988691890312386961007698926944719298642448924422,20771653698450249627885929991520040,15543241089980269045530222305974078212352909720291402451016018961003436472064405192509,766340952269396773765198761854957481170271075372646212,3451282953449383271107480868253723344893172895091327129682168941690695,15543196621293437422192681307499965416574877438265417460961344975774986056886570500095]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 95974507164552218129578197138774068404376865596028213425444585416168355306852002003609445599853304042743537343493456967957626300702999481932201091571561528161545895324654353721979788708370899231897317069078148365996457439163041041537196538720628093894615809131558080797278281776995251124392165630674295845891699777577858215351859634239615361461692826283472993562243254951395261327125978961361976807791501118924037938540948894696029660434787650952032854234611613520869828896194366594590998094304878755371331457126142775426083299442936869965131298301874052746121644135328858368506520212854040367882617687366162848408682283517319308959717900201226099330817926690876376123129413025985206174188433879517260438943561938597261706773171947786893695619025720888118878640036236193488946454741611388837407994153698997031141423175549441683821288426228812746692149838689918253893357325231127981508552641802223610183885331866125426543970020271442969789733420628340287642813724764853155667553865794599233881070819818012878706531742662285877399640169382065300817597257827735205457694380666610655545334634921009565663024531752106656038665181889087010084665378688726199699793551944052621610536250754357506605153036808781311269356485455289087199955878945590489961833203387786642131551432850284747739921431858285795592753554445750433527962115153031575723372152148481470445169147942186237074268432639705388863354807438553576978372080393900948879441833874338538426459313299856264519446635964624327656322899498461604532729809116194067394199099198584731475309813571839920641488899426471961997501043972511006406870197006053043093636818327416407586111775772734687748776717805803579280831302302555464703563612912394221075378266805537655201417697409977646736000369361168998832855881006450864575331307754999893392114687469115882724684173323253614744469570397493016529927725108939681425946889855603681481961328148006948058249815620098308651745142022047869316487078929643525608108755739231016809761144918001718242888620349442159192229089970619469310947691423980906888093168106747100991430528182674187658566232331252741783514697665042819833942437161656432300670758492055455567567845721391675805238461245113043637544471385590820873170817752426403826119548140750155366991504057816265448227423925709683996269840700011932516603254564366798004753710506482627848713415007558139393247921587904523561589224003759808077058353226179793033958255908111910770480561032349552504821576584494933315635057107135749832003074477924063630745952660625413760428438588804144613558373426955795059944532313666561597578669256135849789269921483940722403782803473959694743941378405948664259588936794761951553898139437440158984616696873805519646325671808370269649993965978871280477610296841620291719018236295344571462132337604407796399781782269701)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [838165716942495660668761178941323771389781573106450569,2069063686151285674116052659822456345739436,1260188559634586027345242583135713181982788866747711676,10884010579096484231150570349249894295028121792,93547211785430796585721052926821232834288903569728,1045472393704661953548202597488146803343685,1393962082374554889528273788749255844839767,573442739686438484148251204905421798187718994448583668539458097204766916762228444976891465778469473567096,21156363474580685097997465668084659341436708857612761869802165128143457898915229717201010454944829363318874965221705517842943]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 14554829012014868778342764141715775215251687428928977389533151061526804289845977579155205025944818598730743318149732849648727853250893269794794975113437765755173476521680439934870184962374197178774512648458848400148514864036110968887735186051060520211527287835446200920688531890184635881110281383326433265531698586793590500105546812796079377549812898016251282007869109969604087579592156876980011176376675450578200896139560792218938478649003119838060836456553471366024296096607990352314178589723421599033449895157314860568388878463056371222454934210815868895018670324022513969372608697326275303345864774203196321173163194901136615690272318279435649132301139587547322396728458039078603797525130447872193477368025982688183560828931936882866184534683990195256656715412384688539907217251323102273481603736240892421708505596511055567865312641488116085863063268294412810216898393590316238274039981200001349678863392226345426938153699544900703853536889550802512362843327156431475913132693624681930855346692675346798226899861809975425231582786214798883755452667911354853339067157308871785567881786034705464279230532775350507655236404558292015073203696267027094673161922005583535729272412163791756736134357831037440856229418328323717432160942606255165998308195772104624201490541575658908865275861814834066111261230266669492739117602486237722940894775001532072143674223439905889762866335452533756742513588848440656138475567929136188141130407512044827800783558398035964585111446862076057214059095928621019398751349808873837846519977792458438356989938880103362407207858491112803982873693110678292061972360038194768402757743193253071827709999333026894527970626587550623604812133768078146588356750011132667267609974603411788224571224236719730067656877233799881799436486251082561017360577616406111998694757390435496396934358983731565799890525717274808640254460902990064674220875859208431711850033168799183327312248561994810790284066893817341782600510119457492781214311370645852932688725795178795366732629600260349642419850125385764358997032417746542280367521763851260923724215161779441525729880929726925794885418663455213540232701517465723405404944106189769527285843522029220717430076854440359349165730901825241119478132568744205058746758124086224823649202333588327900334967019588715310262873595368015250688344720676378781602793167846228497688861294707625643929729676540522551358901243239251037422665255221074929895472387947328463648594002046295814257793596502266393606089716771157807880352229941401865355292055881111690292847524010638801035731709692209684977337992511320252217552553519765630253891629946259667708426689330910352713138168045838563704871608417470103716260098356947064838321810144517269206821633764838552903076853704597466410274075100649041286254768409297680)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [11419337376151220286342901968606107520227132106,149556000185672166593826247514489504459,766329989802773087485859180202707035796765238724281039,11419337376151220286342901968804373661071229648,766340952269434896688731692850729654820272159916868307,4233132927136580985014431701556421546318594580053815885279243663622961,93547211785444754290983111231615440601697542783795,10526997206099185090432429297826153319904985915,51428123552052613376094671071543176612850873945701876174734303,1043089252426756923609586989033464337366034906185886136400678120890133185656035882745199903743]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 598527732066962739231286190968665013955834498501304116915280462492826167778222768852150553071208734968194829084046879507891215851795320693578373392759693751739881436091734078813337688580274708079163270052031875890233281113863017647364625322571992975931001348579447484926208782108789173869297615637693398208218814038310093120978543280915791819898529556852066506269392430339471714005506155346935855712490687214014454293724746471273104603416862082035972337554362170628072980693685428920067782182400095590459317465283538541209747078178253510481435312865551764880694637548959473240967654422904939025648530199396187050776164256933120234650071505210006865416700671210137129320217996023964556137646146576227761009836594299874527141519663026697932188138697539821429112518896423102871716369584859565650604414663685927531573186094051483350278298498847368470046190408703089955538478326871423038147863956094603439808363051439328619556676837560305355190710093130167318774965764767802527388815291120047325238774581049480427351445180278068741728360077084778019257885580173237033612385653201472722621228861974052139108738551921371428662786287998901800221004186723189614091760249988411955064088422400164543580287866045448647009664548484786365394610328437294775444213667757133057235444030007482775963898029958703499280953495475727586622506142701777634426502581782135035719405712743436473013327764658865751720434745724177453870694717079393023157288941736960009291490600058539615631262853744045901936734743331408486267001403210606657606997120478680653660083023750839213096720269942515823762507775018275739854177894037684441652815880614135753669510487211422888345035579746572230582999663958892317271638382372368171803688725531240181835047632821754990193112071287824579189413948340835287536632965774223245648462400435513365777056814409690445043747150063977556184181369661780760321027665050406159028394866556803444165811795549355858001326433134334723175171146224798627183371626256773532255192263550430998183361251416422114088304691891912973532005498877328316454885012999659832598438696914174633661005130833520115854764807148064768231995176422307680056730423391414994445879868442376976255613096697806723465053454343076223351061957783075546206162027332082986445920088501961618444047251611582681071367889966858515711353161842259519779704683368074376978271761823207348513556843157445090568024014895558628191173087337908515818175812990211243825997846478581644991772317370697594589265802929131615247601622975603157839724685951750525928535872729533817147245104393173780899873715066182054715189160704976084324510225206418143111384739814764383511121752363800934379130110244576225215409183679141152566578577533406503561848551618241596526940053882323092064622358996909268877245264)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [130087472865113292124792332212427265941573907301385,127620573803130084516259133762984887310,93547211785446748132976788604390985946854136792358,51428123552052613376094671071624355797881271713348762194986495]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 780880480263639518203704181809823780801080985681022487060705696139520925273461712782478675091273350089718999033015923942362432620677626324931844636881127890386219823086531740006222969980608184149692488638827675665091072074504964506773565705310801575165423702958845185523913279780960973340908100370398099052850596511114435118771965162560751062247993658839043303658230021968129077136992624342942988876399575857297207461395214502952689890549996007854192874312148596908279815251248261096121356304386022972284823681173139512920379719590628659268158369461234942093327814849366860728667162266425682353792334258650768485110483092003344593490704626804588958068398370172704344921947284099054085329363505732850590543313060515143320744929643395709602285924616363756654040119504507927938334452410287007675973250683437163552638038681488914571305942114715051317343439991045384634657029135441757551854818707338628336889103852397586101297596651777950030891835567047633514012175416049775935766501733255192775491475736466493518369916031610058211451049972258385366269819374188175497511132236839922726966154336310102771552008278848194088845158506834592687188601932178949863733915021026039975664241836669515929478554928388023568001506785126363705488869893131552415923721564282592122391349592751617357306727271765515292002703711445168941247672256437042204178593078121708912859882695985186550304278431866062934935535887812426708275619602722096295926373251541690807340876096581283227455621988662108299551737272201749880926199475483190210755621146798688291896029793826987089923250666264964681735650271892016469911834555051836316570603952736669675033824688321416375992666476117808390576269175785331939975881382678028318822317166881741512803012113387133283465962986753443970215059669931000168791640410133878565132755878328708235270020170420420866076737459029843677486111223728374013910738146524609342789408175767874645767411410830350038657864890541305773198851406768234808267787405195621654383937343831453752223600981749223199477873067679449945245482835312053922398508637770148759388676572839509585448707704742456850963570438358401318297477458698982633193522933626883934885717305543227756473325914327873846569808685549956626849432272852514421258950061133257982094196059015774210916790536265680340919669810306613923532694063525767207294061222910667506442515056486777905237917885132250754937738797487261041666144205746270059611618903350367066392543265281444493378873025822328053034016600974559181545210915721286677121830072522560764003136042511964773715048751000274858234005892200845122948828181802922562201386666515058091008284209826786364836975309488142314006827832566623395396027010496489670793932706269753461509811109018297791581868892816553407836605448472717999772249511121935832877036398616644)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393962082049709507610217525464612734289568,10385851600773387999962795708040878,19797533476369583633668359791330991,421300394028676836376553514711139349428852503838810039067597915825,170161874024156652276107754587599947445,20771653705709264871911314071504574,1045468405046534488664729363259405149882054,24015393155425721848620113070278577,1393962079372332403512585811863509494876083,11240817057753967067088925014479603983551809462,20771693250875109259975150430504888,93547211899765672276834309517673553138745752209353,10170185278935010568186708047302312320996001740,8544983082305545433106172185588523579240095436040104787352673769158069292321085115489524871645183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5180744094993227867482265179870572478028704892921480853313055323448213428150702410800392169257498792761488255804902779462903052201093252989850120424515474459000602212271600670764959288936202505391252180078012761852028884304281856424400446065221153863769174220112896655931289495086053984012021297919232172048065512465764802924178605565265030219778576361846917304559632614767915301201555078798677969782918529162293420916544511132960675786463059072510672094001594625794719537665156566007793700439989223903213602760842393074137594619881116213943060832747772872480480716917524637245006706859469231167003662920658292631510813676959821164514683214331600178539304466358527961190509343765647548742699096155642261948288789097756563722632303306750253641029772230720248084713381648653159079863975511783201419492804652505535813039047399097983491912011262424358101327416451562020464121568865360593905985105750814208942751473501331163815330442034486661261619839145685567828489071275271407570398302951019284935862515099628119830997192499230179029107866367314631185083633612687907891667902993459997539141559660027889153081820588496545105550833314806225733967022826324760813297851749182924676572725886142240453078568932743095388670113240865443452065846770266114745491208039012141669385251172354797614510774487043026665896490737234425936554096614059246528427132475615982198071598764899866923085365007087214940094888351291785196931304843022228230349313235794959034732986458332560807126387422521889634112279340367185445060223462661875373286383127378133898208727027686661711609061984276536614621839351328815572688166955861071654672747242798051098639094909965309762674050553408324553473002978226942262847055384274795160457649702033049734403010315844113608092884772133498858434418688556907311400520148457916492135243347106251336202050548092964888135428788737363643867190038294354944970145348586246817285375166496858475324994784832655138198254926980976352867611210661986036581193249458330985873743800846967146566989124840142750732169551972994749079921694631887816512635285146899659775132598485677072206335959792064014006611209843317845466274477106486691758512492093919167647359133984322405680807171486652914313113270181038506772257695919825042724676267455087090480830004248472509520470481882462511195107559592918933123707179314747060361762125137105605108582188064395328856910447375580689411032585288214736917423418407783086103254929518495722235268161731304166975535287522769270299441743709185880773926236509110098596638074084349708692205135695687666267559266543848016983462649766604859933934278407870508174789172957386749512931656405153498734309249786917522773168515892571868895734924457663213168479478528392149621135028091181697104097595218680355216847677453414495459157929068930958775679879887508102412912849323136681772679477100381369663944070798340131399441474171184)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [11419337379475994275534650873866331148494325779,6179692557730589463394694810992172304297414547248526444587,17282702857238008381442819311946174,766338759883163536785089672684261371052999802297010624,1393962079372381922326625614292579599567318,170161874024150609123307677889861798362,421299389594310480426645323843185338440959638092012066894067550687,93547211605755060630287657797408502669259962632703]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 22842236303509322031277102917258007504460469146684332085398135462088176504492465650883347685421449109506392270311885977779837799757244583679477069721825282289145961817676645738625699862384020461441002649520440363969111630805563484960017569270462209334710401889957069930007176501875585379239973453398722646896457159218742344965616109609254639197955590487095888717775655010801574764881881836096096198731941070119374938530424131546889605250057588262507728744953627995510166251486527958306002948808510278902539271396778360133294769687761778789979461053796770499101391648182277845203513625697808867909230901776301734871835023425696552737690321732570470723947419573611610898890051749482950226472852489581835010141606925855356000812962235674880652052633660244042941553443711570093697033328857669711986933987750196225263573148567518818595846040130980540572334486323199592673773752119561062591651626371494749668528426979804979084757341073390291840171742166088071805551719733257450321252809559226466235560746356370588946718781698790578818837221252087402214019065222603075361965849927975968100745538637390121200811266910102551025962246016405333531958368662414561821749347993433239014537338069929649218241770395720445202451355869267841587604148305355209979620452667437335484633946379186112857235768098112075491476453602932776265397665106489528553700327979486173845877311591041323617669578055161767055800620875413914669851778276362744296802176095605319478728941415712638459965034593311899160152694463340684955012757311809758805467565343320451298065696502734187908878380288758168280009833720285076784104526696831029410200782884742710914170407096379245383159534419570504978592758902378951997168203238993181693262440582596537637665726670464910701042049980304331841526910123272691836205427586853432679610496809331672879347834960707632406311493422095247947561864934372249825386229327638827390588477144545720823288894295284397812512189167881148042179976864132824260501270508460312013783672724102333364666739805010813785881903971455391869891171233698501444401832165051004527109175726320018781661353696543728484955397451958205606135785343430456917536946575956321666707332362842527802121991351837151159784431621285410339763773822574176927725095271328754827779645560811789219817247833644705783268853988058910499026509699617096677750103074833773929558472115644814978602706910925907634324742543201498549461687370963684503401352188546271187018077324626246509066824201386161303184442289801536505983794651031670487836307592982234055165263143857586739525018641759433017460674871854918928813603307906621927934362749225904434726713510980165325041768364678789367233540189460687646289063256392184427910466191199929808510256518728477862943265542712779828603501454497206943102449349)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [30923274916564326945935351243907450978052565321932052182415829198946749230,1393962079372332403515095361798826725002103,2727419359390071747191426606113855478448996451131841692546864068140718985560705912,7724543864721554191582750953829237310161938035139545451414,11419337354218147049575102970785911568417999801,51428270755453715377975455873819948692127058363012346832800701,1393962079372332403512586100201643960486851,11419359170173439175823554099426667880783334383,1140462345593527104875362394181854763286176817436249077,315962589079661152798970705278390025311324689986474618250756443127,8544987155877989096352689552640177042357396451586756042551063319766078121694686236490096241331199]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 33536906235164322873151442207231738586623657032417181208856867518002086494896782603193094721734593635930670498006437940442251184306695918022948344933651680989198819144014601612025498344423312012036835597537025316334253845216822735446385619553615126359703187812406112112299801330608281347684959902614040232674869633436703179609070399956414825903694098187445481290327049489292095194466220598892380504684780888855589076432732758964573701521555064398690176628034753724939288320437002694841101089606500175619486842260054629040405550177499360115794077615698872360433153442094090289867562532127524819763044887712067134640787950254576014914032861796078948329999401304245641157781241997280857683989912983667716291160193749627400474030144926121525681280607392891099565957492040865121312633706055895849478173064688154717649132878386724892676729712484806001783173529270112388647016682899742266731409538947290866041807054924437429987969948344436983842498228198616838311996008075664759802928181158349837346633611123708731846038651176797071575847372549626138718850788467758126247946786526234607028043186347023512326050739711330957157488447031503398259286462575888490493926530398028021489358549978259025322977537724352655297255228172266214622119408805894761233345422699614099911101215418901680808642104295657067071517788831615691050213541353351818227720332092422204601283558184508958827000263372068295739323577247908727257889501937950292801023754484791288349961335516795422308536632223327658184433646051512962276297136196909151088873742404517041001117364773322217976863148250831586196555087014725006314394012266076544792783790382710832536686243127171589328853036694223284625460972716340216349617007858126332024740717556346017421649651503660628925116310913972367438831948939044554142068263383581459744117245518185273167581078867353689534217283280216080389928599765652955342714951946375791096423797617558914936028805366895427255642574849003673889980649218511849268503614812933692722295432857891549365831851357809316690808466920910422343776854649840543220874886436664737695944406423694229602500638251143229469415051671861137733987195090760824465335334157265374329195388448631655218277596159198531805798306989318055399492741547829282696623649001301712803205781857192665506588297556145290150936136509126133640543336909723567503013191713158374432531021547304436416018458150268094817928040304980439360380811445385246856865922522003837981407396305260953465200484875210460711562076290101482380421961451867016635156144776665109605422467452902753322926024077484125934070130373301184889385699275083946239433427516865612638390710890929109083120664402507054190198596055997644881862669318131109104163032510291385819177702010007789857398449519648706624950861404486127382111287734330464879010241411307521940932630788309651344)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1393962079372332403512585811863514595511458,11419370059209180645854384927414105693339569320,18421809496065667047312015879289733849390828946,4961051485944322015872661902994598767872033801336592818562477968870816,1233314475110491737996854161989729504508927217649896959]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 7851934922564062117845058261709070719294063490192599069716576240876433890008804839253258071245051079676070205494482259138720679568460679782592116029321674868618502170472059325336508149909657129105443174437996910478511092912335102964535097970328686969581257442950484695027235983502437013751633536719693086476536481538396964099944687372408239380663502201333567504862912393937668554196550136371467333532929609832026728112480982121988609541348043892397081997832917043654529688686695882327520756709169655401525850198935813721816677234334924834550281532745017030491237134689094808669444743600781947705064594920550634818286266149637954079578552456252711216031074248228625557753895070706674817484588017382140800459857411746584509179302210490391469348379554280643769473812961115155125027921117225543710112405316539773045747879027237586309558374110973049664742910911130491715817455589663212496235182673187846417532559163429161785843992013750323744686535656991754617576031373480675035037287530823508207173564739646064721881027602221828765340756406555428537975917522230603374205820857594165556193922594681315929483302059647781723695935232433415996869060374087401176668364387999704906514896740943886354669145125753191752779267501173098984526209153838898406548076829745891531336783394706049878093295485306677977980951970825909179605537300824663949915166238703917010122311147037071214814602681762803683823186611131637691661094446336174991149439526200258913267574986010357385165527191020145340338403281623357940175190675751588983981893123284601338917275698860109519977822037402129971979033234946594915356723699671607541816262083093893764776557214312824318812149545272166825948005947115828129555670157414128669990681733311429153314432579161730924790136272314001676650237136573234267957514206040600622378307534079780155059009570836977362593949433050477480922274107580213934519345861326149398389506214989898502230858517134841510497693806469694973212757490021051141093547952956123141440325399965861281557281463149063150481309803898499193011324102962545828870741230639301108228169966196514876192303567633047612977176162617520694114547027812176172134047248604857237699326157796828794800348018921786703649908584636170276071617201918281929412229000198154672712353776184174732007540566154394237263118503744991943758265067211485835200457106166056259523648800266240990014039467648373083358778927581385484993199819437224447419051841760352884289351244975946219379112605544962273833671113008911114396604817079922466051344083133145002327719249028203125027226634114954078732511918578759556003430570978228093315180256282999892840397849813641672567017270628165737245145447749170779993389589358893221164372755036267981435621573940055901949)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170161386642130420350657447737244831249,10437794225303926654165788308146149083298156054,430395450176852902573919770,45200453894043723525482106853141207348980047735728656205467167,766317930629993126873537224136614307322749106817126077,33650320221073265675968,20122052022772978730348149336231619,1393924195968804341337470585529818563268389,11419027010053293827255985259486419725015371559,3451289535868979268076820870215736930406245194676502132118993732161339,10385792165137308664375173450354493,1257218793035815810705114426735648011803301932176822266,11419359156881159217974396994494817052050903035,658865096222756302694351978165274835472381,1393948787092374554353856773792906691235838,108159685307504821289025597998090787656970678292479]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 21525674221192888493011683426835090718362542168823501148907019726784964478299793281926897598697840757685533917325600047053641315101245829870111280500012095284582747243449490882396126154971377888331941749794683980630761114476822985749545188878590194403630011267614547983970070117268876902249812596631761968169365037915130478372206514104505034508810638071351239033449949213196406314483734422548960945467370534444586061013251716779530314094814016145909166508900585494490289323408834725350806497126005229314971284145437647943357491548430093113754370770427641966712847026066091001257747664780004067731598294186904453272268091906488411935244614544798656323352161111816697985990674887872264270659107797296258076071402693357056822099470014169774168374256967903147468951584153321746168213920407389743832393823210417440235608608813792565569214172679570744152108690105847022041311181543332299268381686810591984019625695747921913840874910895836500470226685093488495961710580331297013252183565433858209237856954796930690042238975410735170534202258619248859346688678287696426591568096771366230618777126766838909710031238745561267803378839413356044993865707581884420484492049394271455077774844244933326766896147378467675396828010758444409770004947995344202452724085006865941668695856295854646355757596826846356939560255798747832811523291968786384468836119557910242348016592915743464260747335931704213947403712430421465832000309750650467271118178135632689135797946983390068676129042622987275465969750139845863579877658467719113972450493389673333439253796754255532553027752448526920275085207778468291185669591546898578206531889711296788174971194122308130904844675595626227425926921623159286374465426793262933204514017946684961248905231182730186537958237691363921463057984700310264891965933434086996523098624702629009614040420670622864085824894615333113525516405434019769426722673725422804497769697763564020340441994322901771845615176617639627712691793946552650920610066008458192324691318778442022102897315597085691949968731425791282108832466456315976082266408767932661049368057656665883869008346089127405174952029222960421163014895873367168003266961949032740132420253702307463078661629781467086402243602189973948380111989253444558064939608522582154202304202639281922401994082855288270404901869118151498413262847724306413731420628320701464260825979488376609999968879637669609586974791330114272097575294442460579019917283121843369701456878686207000404184610122096489645573433713586740981460771808777260032924604501204128280468125108185650915226373930097371085132102156403196410596258745649039688570162264753454899606976083143211338037226822515327839520846021197954002927940628187148375708223882028748008627112480603833886496076811773690086219994690429430611947754530388249198947401592485904116793587466470992077806217565017883224039954239929223640198946012)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [170156762153704372158709356245762232524,766331084590749469442509135590944929317901590682980814,29856974723800044444341828588982745,18580588900150483408262311039750618,10214852110193959420770552565813597101838717403,37044521275773773959644,37340732041460302500317,232141947360030813906293214,766336930597331460827075251607891861256577382928929247,11419027010053293807412675084561757648209629664,11419027010053293807395746286164367912232276449,11419027010053293807395742891945452751017005538,11419027010053293807412675084561757649283371491,9367379063702942695413090810615173597854984393143545549284,9367379063702942695413090810615173597854930349948017103333,51426725787409643072301844474526557328086337848509603677262310,766317930629993126873537224136614307322762300150829543,7601944200625438730584274223902913862192147677240766550504,421287737650459796048341305975883430481894128000744993231473889769,421287737650459796048341327759272474561064356586190917485467062762,6277676487720903695348016940127144405588068771635812684267,927971704177910001292025612520683547578351470064226796,9367379063702942695413090810615177224632443237031069667821,7601944200625438730584273817997230261430101958888168673774,6277676487720903695350011268898692162327503782255681917423,1897341154811502786149629201445843620703257216486576464463833770176652576109515248,15542774155660247167060794202472232002127698563073707449429460369160617895769494409713,21614088767163286583425063455875312277825263272159224326222441460873738794468677669362,7601944200625438730584274467291829106454914622376811024883,149555999947957450739860026826723578358,15578752663519410403676157642166775,6277832135453339327095400461062896895518767507906116243963,16771494437087104917671797904465298689394266623]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 18689335501111081842477806928225539599564277127681699886650113242419098356456535257081911875259707696169807952065989103423859428149377650615174418013610567119607606824987453547869008997159378409987387058503625759464908273997774070165852240119316112139524954561861951391754109706204245140380497411473747435543835316718423747512965170490165707963141392351708113090448276204066601129585327771417177547089978964256337117257981418924910969032242309009153427825874008327084227900111321184351050670651202427333713534989941973548259150388093246448318028118536337788908505232623634576711346025146352703877004930316324046327248360980644127562174670415276351637037739174949917512620530243336608023755835078159892280916632709840926885556648403655201971789647656926346183987485064894257436596164905173016664172821719080647712081056316921672584155445771260297577790536308015714358413863565027191651185013193039978947108745263799024174199528933729421155908389121805429328806743581096030308043138957048834362849762206832854561189329696638883812902991178907978132190598741678443083013789805906495494531989492946115919696311406773511001203444217538260508967540752624882798093716465035035784172322877203765380483992717021216367216989495833784662341064401664298639391386788657683461079395335087845842192005933484819445811740576267828278105869063555378193558400489285934887720927835267082364273506042490647910133926205032411462296454489251034020962373503144827467162472187250155384063405173921900029513335569012965570930423711765808693685317714572478330677499071913635779737273698833933608911685601117184584054667121044504015694355733701454988055477011056997154083245917537121262696079909629718520059166415179672045044187165860063646939874243879447255532685912268501833296802367529149441680860592056423659259409323719308669592688570960183147294936330927323958566730094993958319232341776000649259158213339171390479693011044118112134658374106711978847602662939292162019217118008900224222311735175916884868710539419580571978696616256493577736921933610039870397870567359499035065541630366139069845690232122437025327899334861706132909932672042347485860251510041870226901112779170403046572302949836347330641746247940097191660469911105000323228992466246278382748324829549980716461151072021165131503532142553143212500444327074280405011042304697188275335973519187311803131594405335166598067494566206165049764767019850681787699655917916011060698708906650276628100358242667246799362804208068684164999516582299970574183863394435326921994911139709933612860603211139934343680876201180774649183640701882831620487564383104637124724609663392525680088770347704700518886442317043761164959695526920114733487057282788237050154657824417536346761940988234067047229506553298592215955280958383668717929116849882216797930937078841542582215590079697796412613425756013841645244531738683183301196221214340058967167149191123825465945737481221136241625800065017)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20771089130090865742014544396735369]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 394 s33 20992 (Replay.Compact.unpack 394 20992 3505030703939629290401036598778858449598682300352907059836151002478924389231753855717856152704630961093265089361718611908455822793184205937919913793964092181833991649416356586467071625835495792245824766316703119151540966205117141181668052669613548017764765578852858000365609431825352141772987239112336973487331189852629485005135997556422374674313774211349590441490054204229304296466645296098814788731840465557034057348833575681253474903795887255394766403793304558196330247614679760771919166288022190632469987159066549273971849799334055038186356577001604543423212653207667577012255088393857478875684469265597736265342200048698255681919973404008052641495110413526160647163184284915667567383109054189401533194584207343008113184223416130385845333556076453267195658028010766632766045104479953103639245270867283738776195082632880851758796269595338431326932735278881530115471875590367415734036612986944941348628714124419068121799627191517342698493825051735768111685086685893947406335048019804987253253315534664007262984068654266547304565695400701168052889270202047204522751373459039246568206055415837780171604221764803400197697659009036601237865663238158402514537415965831862886226031068324589121903797041480604947974379147306677147458591473004468984936952169493218171369167396353784278714630985562639041919085777137100784376843874562365770611619857493450871028358973035639661943202043243301624200443235045710709498846679478900794711666508278223773175468701852729982073627060721856121687890767571935900446414513764574276629741553226118100456433421066038608862863864551338951427032988913472571607908265151817699161023960246242535562216875145629496594627759523137369561322263933961158172042204623393319503334551484755590172535308475543341663488967034128550642506127406842901604893873294705271495725387202735147318802604442041725268272826092837808583134096097239463928090376026600946677409197628401137507135193364807858690360680508527750300334401255113501896078044881554215814028309716016426241326205765976012740654018674163364453453236509980202218070130259182269630112422596424171997712835456446764268515747600935755481439427339580656260309765912281896)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857281717502471654922297420380309984424891071832648581120 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21385
  rw [show get s34 21385 = 115792089237316195429857281717502471654922297420380309984424891071832648581120 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857281717502471654922297420380309984424891071832648581120 : Nat).testBit i → i=41 ∨ i=64 ∨ i=113 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857281717502471654922297420380309984424891071832648581120 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857281717502471654922297420380309984424891071832648581120 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857281717502471654922297420380309984424891071832648581120 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=113 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
