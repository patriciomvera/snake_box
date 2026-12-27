import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 39034206347267))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261243017)))) (.fork (.fork (leaf 6198790635083801870468) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41233498071043) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 7527046286980775231620) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 44531361882121)) (.fork (leaf 82209907429028706310520840) (leaf 114908697059465)))) (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 1237015) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118208171532435) (.fork (leaf 7896026202252887867526) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102815008776339)))) (.fork (.fork (leaf 120409073901723) (.fork (leaf 8043618171440365453450) (leaf 1286173))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 122606352326799) (leaf 105014032031895))) (.fork (.fork (leaf 122608365592731) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 53328528793629)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 98417767637123) (leaf 124806046703747))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528357404677)))) (.fork (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))) (.fork (.fork (.fork (leaf 56627600613411) (leaf 96218610196643)) (.fork (leaf 127005338443943) (leaf 127005338427555))) (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (leaf 1384489))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58826892337187)) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 58827831894059) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 130304007577765) (leaf 130304812884133))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026049777679) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131403384971407) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365801)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 26941189333009) (leaf 26941055115281))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783081))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 1466419) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 1482805) (leaf 101716973740197)))) (.fork (.fork (.fork (leaf 101716973740181) (leaf 103915996995749)) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1515577) (leaf 66524279021593)) (.fork (leaf 94298575369917379513745432) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 1548349)))) (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 106115557187741) (leaf 139101174472891))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 34638576082975))))) (.fork (.fork (.fork (leaf 69823216705583) (.fork (leaf 96114251527134608588390430) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 1581121)) (.fork (leaf 106115691421873) (leaf 7121298999747529801888))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))) (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 46734412161093) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 57729259987013) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 42336231399437) (leaf 100344827939109294114897932))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298454544))) (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 52232641372183) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 123709622395033) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 52232909840411) (leaf 122610379350219))))) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 1810525))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103053766813) (leaf 123709890928845))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 106390194929471084095537184))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63229100073059)))) (.fork (.fork (leaf 63229100089443) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66527500754985) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 128108608659625)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904))))) (.fork (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (.fork (leaf 132507192074417) (leaf 132507191877809)) (.fork (leaf 132506789224625) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 9372063017957162926262) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696187) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 70926889361469) (leaf 114852675792889672658419804))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 70927023841401) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70926889590881)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3457297) (leaf 3162391))) (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3457321)) (.fork (leaf 3375405) (leaf 3391789))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3178809))) (.fork (.fork (leaf 3211577) (leaf 3277113)) (.fork (leaf 3309881) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875))) (.fork (.fork (leaf 3277119) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3457357) (leaf 3490125))) (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3260753) (leaf 3391829))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3162463))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3359079) (.fork (leaf 3457387) (leaf 3285391))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 9664782352) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10470088732) (.fork (leaf 11275395112) (leaf 11678048302))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12483354682) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (.fork (leaf 10470121500) (leaf 11275427880)) (.fork (leaf 12214255627) (leaf 12214951990))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (leaf 85771570872336) (.fork (leaf 100065222246416) (leaf 102264245534736))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 92369177608216) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369446043676) (leaf 94568469331996))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100066027552796) (.fork (leaf 102265050841116) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 131951865233436) (leaf 136349911810076)))) (.fork (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 100066832859176))) (.fork (.fork (leaf 102265856147496) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 100067101294636)) (.fork (leaf 102266124582956) (leaf 131952938975276)))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 41] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 10 0 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 27 3 (by decide))⟩,⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.bitC 30 3 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 3 (by decide)),(m.bitC 37 4 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 46 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151736094461962,151742536912907,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,50583172648981,59379265671190,59379802542103,332092513292312,340888606314521,340889143185434,367281180872731,376077273894940,376077810765853,393669996810270,393671070552095,499224186818592,23356280865,57720213539,62015180836,53959954469,62015639590,57718050855,230917039886377,230919187501098,459649822396460,442056560644143,477244156055600,512428528144433,459649820430386,512430675628083,477242006474804,512426378563637,24430153782,398961164933269543421546552,58794086457,63089053754,55033827387,63089512508,63086891069,34536232497912903700543,178141555494976,169343313154113,459650896138306,486040249208899,521224621297732,486039175204933,521223547293766,450852653797447,521227842523208,486039173369929,521223545458762,21745864780,25503961166,208931102888015,208930563919952,477245766996049,490440443531346,543217001664595,477245765029972,490439904563285,208931637792854,490441517404247,486042931925080,490440978436185,525629111111770,512434432610395,525628572143708,543220758188125,244120844341342,525630184984671,521231599505504,552019000922209,525629646016610,552017925083235,33021399141,31409672294,31408623719,33021464680,31946543210,31945494635,33020809324,33020285037,26576785519,22281818224,66311590001,67385331826,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,274910391472257,266113224183938,266113223659651,274909317206148,274909316681861,257312835670150,556418657849479,556418657325192,556418656276617,538822176313482,538822175264907,538817880297612,279308438048909,266113761120398,266113760596111,279307900129424,560817241297041,560817240772754,279309511921811,274910928015508,274910927491221,274910926442646,279308972953751,560818852565144,556420268658841,556420268134554,556420267085979,560818314645661,560818313597086,552017925607583,552013630640288,30507002302834934255472677865918627,379611858025047785011482789,3723878398533908715133967536295,290175846595386509626740905,2416744297419774144179768430762,295012731564574974149791916,2476109802223759500190707257517,295005647204103767823323312,311907879299243541086212274,23909610725211147210931,6174249140,36780085430,38390698168,40538181818,44833149116,3490025662,7248122048,37853958338,38390829252,41612054726,45907022024,129756063437001,129756062912714,411265941475531,398071264547020,398071264022733,411265404080334,31289353326164871090383,33650536567599693697232,394124871286943072905269457,33945864629959086248146,191337842970835,200133935993044,186939257491669,472847183614166,481643276636375,468448598135000,481643813507289,472846644646106,235322603573467,235323140444380,508035851194589,516831944216798,503637265715423,516831405248736,2525699939344351588937154498785,2525699939344351588937154597090,110874169572,37635807919851809476838,257527913381994995692802280,2079954478262363281442927644905,276870726549865660946780395,2416740668871139603660973150444,111947911405,110876397806,295012141304800008190693615,114094936304,473913975381508598435877105,2476177510334555939557612818674,494455678061052546466844916,295012731600610359648588022,2060145022143449308805405741303,116241895672,251485055297462513474867454,291385511383846930658562304,295010370147117758516138242,2228553225847193157073919119620,31288614639056880046342,2387025268239992790898769662216,3268312835528038054057002471690,126291426936989628764777006963582243087,102286266641,113023684882,478750269027835068952154388,484784271504135513069195542,102285480216,2535592580064181918814509732121,2535609512110016986025940717854,2198811231504886504404969623839,162185370026511246986551563982979010848,113022505249,27747218134252147839267,3783299521305122794240196153637,2535592580064073812629827588393,470287788290532664729211179,470277161668759962972721454,67797605706495997883648211980384342322,84567036212,680645826161727554313344698854611398824247,233349544833789593105207609,233350873089538246833541434,2416744297419774144189433155899,461828407236833154376339777,10304702164991478401066422056653125,111948763462,37192869928888724754760,309522645611327497235796298,10304702166201142054406405964435790,37783526058004213338448,111950074193,2535609505025620494823520702804,2535534548968130914852006564181,2535592580064181927612213367126,1911609144309572040648746340696,2535534550886916610467797373273,284125610047548079492993371,101211345245,34536232493505190302047,2535592586705838537843216519520,2535609513438380695726400180578,309522645611292299977789796,114094805349,101209903462,309522645611314291016175975,2535609513438380717717438042472,309522645593277903078920554,36602664210315653419372,24339961175909654795021939850645870,70456386216624323759461067773664432498,23041728506159402222755218484400499,111946928500,115170382197,3367340786149004507199608328566,3783298311641415349487571767671,30830520495764186554687255288385913,479948568225676996370370939,479958604479581744309408125,400169500385016218778800510,70457359891139638563532955323616924033,115168022914,24339961175909507221069350174232963,30506011840789780536677421982454148,1911609144309572047243131654535,22716853402797709424417319644860809,22717170333583424789525594194350474,2416735828444972180940004954507,2535607095586705494845100036492,253228318989209752806616308309103350165,2416716485631858346873209000342,233350430241601706659713431,1257898213499594034883698889114,195868859424670205243167131,227305210955793596409876892,3723877189608053071699988222365,27585315141253940271372237661835679,101209379232,276871759909884336914338210,3723878398533908723922275439012,3723878398533908688737902825895,116242878888,25475914766626949163759140548284841,2535534550886808506484554240426,22717259503954093335991952253424043,28558900489821458297999871284515244,2535534551182082505856134975918,2535534551182082530045391049135,2416692306967892101700038824368,22717170333583424735482398665904561,3763492480676610742045980365234,102283252147,3773352469772257303686535319988,3773352469772257303688145932725,115169989046,3773381488715303467134850044344,30506011840789780536692826153062842,85080734083956028483959120700346536380,3367345621852282965716307153341,3783299521305122734857977958846,3763492480381408725488492253632,3109780340941191465814249509313,3763492480381300654490599133634,111947452867,67798417171261757632956485501488140744,257527913670278155382723019,114094019020,113020539341,302259497341767517918794190,241814238730091270764696015,461828554846790343225610704,2416716485041508486718147039697,37339633152170875228627,24015571418791378817272311907094997,24015403004543193405155310282772950,3723878399419406482655862362583,3109852876785534289526578057689,309522645737434884140306906,116241764827,23041728506159402222755220095013340,307104349844871064906371550,2387025268239722568324058223072,34831632655246777520610,25475944477188039748974511996178915,696981373615926283982748220930853237166565,2416744296976998197031158059494,287123632921345234632269049637967237609,84416120145519756447639098199015985643,30830530401702795198825277953577452,84416120135595684984141948115236295152,489630011036498777707057650,3723878399124258614864468775413,32470161148251430588919,454574999821002989960434169,379620269776376397172642298,5709682307680071592390374242083761383137513979,299849025120701883803275772,2254267011453377894367045850516894667379199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2494962831114047149341491690459500981778673471473482331541851018204833072876653828559615989806956092703181513419008440931201229974397903937431354803656103257077119184328405408471934338530312142646257026148750104263012761342258209308222355382965057260709479166879249697527711697698802193381087558792526534956970795226996461596702363926848836063389434253094005934804542793056156516883633503044695144644972177922579856290408862858800736518345392139629054210464264111193733331877187035313271031424886031450869472328178862599124889152962234013007210274025199498197178726854868712887495033091465960034151325227078702172442389405587066024884297859813572749886139980722863215760007210013279992408322606659548705862076287954552539835620443459694981136888750577248255682520154244361276528444396230750278373502606194863071685141874779174514882116107450633893681433871134209427663282028445736135557023864964498566162032379435311231970915458692988322395100049396267074139350685126429622255490949838308134152439657479996967365480198462851862646656708838574425057541525531035074931076149479451311851425017453303265532724624378442846977742430677511872217941916904071543011876697084386501849492934455369148939800987075050395033468089393377347405363396089848230167914195869280245750889229535634235215979359704809070293811233924419135020050616814798775539422629837003338968119874700270594138017238884369169935466803411263279578815940764671636907285026324922263011900813307017762800894077527213108243644139011526150073734528443480216333843593200692191168987379857440101695479719017342011254943714124597028179931026236256274478673906119810477728509513310287795879281445539453732880127322389121225885920258667301800040181297068980067298696297145091026693762797773137291712966821933379328831105977083183126058937690103504801356219947075337202023788383163276090563298489838060143080207742810867995881467306669272949563777099423725610024140613600121801201612755694568697466647560407338635097826295464420737711034275676465540488095343729699653922825377543654081774457308696915629294111003643512219138811577681147443228451622015833676147757450964689670877590870073052835592033394276073435339491383191561962161561034792780536516565535970495747393765874181446719195335318171076628234460981809326155015994257515040431878519194525994527296075886538877712178974036851904795207234061408810647723400963813615796119978995188516353070872465433351617237695365837000041581869726872821393508663803905509829733594025303331311081140483377037987265492256535528687384303003846143483922028404133180798925021883223169723676726333749676228551582036056218374603483890721453311572717399543389402289481368311181632841373652551798490979280847749348574801874018298036938704448891712386638710399696154823512478246302629474517162523616882152620644572960915372329155661540124540872867164862228450253756557576728476175187483278762641387158141617016167493159039137482669553019745553027742067974171316865211522092434635077542995292354436324348656412398115415490143766194859582296842754601850614185156573550737236866346928924874487555383973273966313408439240010829383896049808797981940327967956159507775675845602544790808423484715954118295408169356043135358276466784137601781004032999800386563859742202623159453444377183281945775221100063926322213269524575886688459600588294618491224056461594352324591419807598306009700009140581354607070026207339083980507796633484716707642406265591753671434226576897737912661487563190544509720560472934398465058327229396939536785127297675080416861337958595966959690628517108283549846915443440187232296236562130211667969170735497869230784523137689854778675573801173667960737967880899827751204618744517635177600380340997738353890394892531306808653901109347565042678735601915188296301438086055406755803171142330582367205992062069398645442038703828370117017847212704860111903116467019715094384474675942553015273480860719504482728136542815266075345556999937237928086131432892256264319423336931718486261845939492389522006612595862591226551272113213627074606102432400023241885147299605760069439031053919887670872738154524465485017788758140258859384942115557652194716084128028627950540038848098664171526833154078008423210995372714606482135136269665743625031230306747033324034439874865400460317735454064721309256501629459242685172606816622628575056920779559869378071457956866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [250569863037254002317940862994978312706,84416120135592052156078966266611765766,37487062844420294119944,295011108088938300936131081,35420667275173707649547,26861378024972473799181,166172485690399667443894345174160052752,83086161844304760257265753474571833875,2476113429001218344082526769691,1361288325845743537990507529104133618471452,4540129834176254494,23909772878986988360223,32321614270791040504353,3763491271455481050852513190435,256314707179050564649095722,696982703574187872805471228394173193687595,304684727102000548824912429,37191554706249824997935,34240472037204135481905,3773395996563116707419159269938,3763492480676610709047746138675,27451565702741574980149,459410703171527897864081975,220046932590523719081038392,10304702164986902995967419068748346,680637185043761743939122031412482794525243,30506011840789780536690616122511932,33060384698677232177726,249915471938316951766028972818897244735,276872497779647279658537538,28558900523671824005096054224491075,2377133843235266642089476821575,308312538371300049725100616,278084522940498861035819593,2387030109256474003178350383690,2515764992124405432542895477323,2387030107042288224993598444110,3763492480381408751883483222608,32174472685761461817938,34535655966782998516307,33945288098829181194836,33945288098829449794133,34535439789602838221398,34535655966783267246679,34535655962384952005208,29517817271173190390361,31584104809011551474266,24795162540335207420507,29517529023204852634204,30108185121534821667422,30107896891158669955679,31436639013189729227360,285340291935891636538872418,406215605132538870822867555,340930363327552033328271972,336094070185633119124132453,423142632894712303955415654,423138205676134613663027815,308303831273901288814711400,406215605402765843581375081,19554540751508868847470576209171061,1257898213499540007081870234230,1257898213499503969488221246071,3763491271455481050856539722360,3723878398533908730530352501369,3109856503562975099229216084602,30911660032861337989466484223644283,35049271596843900279592537636475516,10385831787687244639828752843969155,493256788495342665231176324,493257378863210619048628869,4090296559280619463344416559751,4209126711137056274081923863177,4209143638755366494641562391179,4248740792394188442878695838349,113023029902,104430670479,104430539408,104432898705,475112864947218479671546515,475123491568991181428036245,107653665430,484794307758040261008233112,484794898125908214825685658,109799379611,109799248540,282920816586825333967884958,282920816586825330209788575,282920816586825338262852256,282920816586825332357272225,282920816586825332894143138,282920816586825340410335907,282920816586825330746659492,34536232493508948857509,2317699420803901012157463728806,2515777080644479543923351163559,2317694585100622553639691162280,2456355958758781290726582588073,30255578934535570723499,34682797512225863111340,26861594193359493862063,291385954105665107338072761,2416750342639167902335458448059,2060145022143449308805405610684,30506962616218127946426125511299774,2436534410725430145565474788031,3819512132756705985,2416735833167861145145346495170,2416739461273719756116578144963,4576066273292423877,2476144861072528324441068769991,37488252071820866032329,2317670402009041363447322448586,220051213280179667255104203,30831778316589461103425851427263182,249913038346299138246847887147439755985,155537688445777277236316439441303081686,295011698492852656843920088,302259940045597691345867483,34683139858365310702301,302267467019820483630142175,2357271183311054189456251097825,2179007819572222628763344966370,220050179325580278501151459,3723878398533872701730917552868,27156778182317086839526,208703562655710747403531915383343485672,2208744977178269201178676368105,147559723966075511068668451731090903786,478748793378407555699512043,156867889997223168094252719378936828653,2525624985795799388758018593520,2129510768264001333967905723121,2476109802223759500195002422002,26714110365535969743604,1125555035717727387621891896995810424908734679542141690,264782796933714012697236221,303476393019605481078002430,308303831273901288814613247,295012731564508993519981312,411048357058066173695496962,10081102089497745888994292011682977041264349956,2228558066273847025726294823685,2535592580064181918812093321996,2535573237251068093547833758478,2535573237251068093545686012687,2047364697973484414159784232609026472022801,4288335526114975498046181872402,2179022327420179975438831588116,10170294133399294109311005329425288599973434134,24015403004543045831202720606360343,24015571418791378763220315990954777,3763492480381300674281539539740,2387020434898185801986774012701,286549955535155433123287841,37783490024808610927395,122302606976214152304122268360259015461,309522350535433726526886694,2337458098201018016701543387943,2228553227175809090344280789800,3109858921414632362678089487145,2307797108824745428883355669296,295011108088942715088802610,1393956766192847460916215370155852211884851,37045314008291889779509,295012731672674566862410551,2535592584787124932802786136888,1290506272971217660105521954373053313651513,2416724951802412882353000190778,220047522958479643224249147,2337507670653596706381431477053,309522645467177112707240766,15173045020098098819350955460072258,36455018197933184127812,2317670401270757264935175787333,34831632655242214118216,32764840562511371801421,29518339723916216669007,20447154954256206821151155791467346,291386101481428528154743636,309522645467170511610942293,3109856503562993133419739550550,28042438110221288936280,3549179592655147866,11419370057883928557015418173026235303224349534,27156489905753658495841,2535609511666448367955760550755,227305653569578170133058404,227305653569584767202825061,309522645467177111901934438,1862070986719092325309359887208,14929656121781454110424799922885483,31879811277092125315949,276876482852898333780480878,309518217906306064357266288,275668145689535280325759857,290175256083412164899935091,2357324384901914691888170341236,290175846667452899757822838,2535573237250959980765545141112,9367738265731277411833979673708073549715410738048250155898,2287990063768852693607158780796,291386101481408735602807678,290175255597023407560463231,2278043023158189261682402890624,2515764992124459475738423923585,11329998275099413182272120085067031600506278788,36602375944750834127750,309522645232919560387007368,3892234614885201898028365321098,2535573237251068093545686471563,2535573237251032038360120005516,273244834714925284021343117,3763488853161210035830299431823,2535592580064145890017490768784,2278081712621339666353735013265,15416493386690639870343116580033429,1393949454384046702458182204003189425640342,261155133526676654541411224,222466703393909317098967962,2515784337298990668047894385563,1393966071437894677935985523730891486729121,2416716488878863553430177354659,2387033729982806295956517426085,257528946742000473762337703,274454203490631046900323241,24339485793635942417321298967958442,24339485792427016597706669793252267,10142413177601617588666006243120047,80808416176,2822654423304230979103673422769,299849025120701883803276212,309513494747086293048267701,1328622551581698688971666663016957587690422,2337456890013122232409830593464,577178715886279451109385750502753301631930,270830820106540948193809340,3773352469772257303688146195389,19797493857452180447155474391045057,276872497851704879334331330,276871169560019785146930115,24339485793635942417332290862617541,308309291618259886177227721,696981374102783336583550101968689448752074,309522645521213711166444491,32617194543530491057100,170161711735163211440084941113539630031,1802636566058884298466207142865,2535609513438380704522493203410,2535609513438380717724418380757,20528116209848500105570886387373014,2535609512847994848568916415447,23041778062448813709110373809427416,23041728506159402168703226862932954,2535592584787124941598610723804,2535592584787088910602568504285,155537363828188414486059527181126276063,2535573241236087292592080786400,285334240503053958726718434,493671858133208324219337674613453370904007656660679965088390714343,285334093019179959473771496,2515783127635283276073707181033,36159095574643086365677,295005647204103770776638446,17688063810948987238335169693422576,2337449635720280714297320444913,257528356446190115056554994,3723878398533872664338930373620,67797524626382444011397843746247807990,3367337155682124784364033807352,20609315192253433013233070255051770,2505882025615091104917002851324,2416692306525116194132773704701,34978125583382422361086,160191365704214265367151148841773503487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 86603405688594971533073306884337285153764029737203558838799716985241394912503816403967047899036894233502049355973593542035160880601186821908995348821681131512330738450725904208606829365947086524517998891795337607808755992027623389446142538163881311260164979382534509850146193417526031231509112824196105142929130563393858977973140860657972864002407752044430014167566811787395429137724615679031832369280401821923329414093992984631298513058360997933242363108366007744268674304131144498318012770347113928817500147074341898206963818669645724670659621680647693738901486329497335938628763331746240973807624621823473791180774226412659547591540339432066086383289183528597834406081381899909988387833080412487871763414305198954730912909963555889688931850468274691687530226497891366104216179231220012888712743706228201117751868822039619595582873340830647986780737095592651249474670730453060374894032295190904125387638528720121420681660806302032022683969702607913095698877398220536703322943011101218579109813790162789913996686914067192366441847076406031033577031349658059931751761861160253709760068223753249654766309263682680119284853323010248981773645931712944011263325678015533050113546936497819012259425901860890810004675341702366378986978648699311138727650856919260237131673718458064902304868340588414159274458375214803679230478408092395629049251820911914720760568867023508674409110071956256045374314289416691132094893592970787619485982232033421603570992522464277988972614423966042971281706885301790789588378636237408676857973999241406929023596872018058593738940145767436241447485978551857501116084239171569027027227196983813662228899337646569234346332183385993735858763618139445005705505605798561625231508414769788058494028874955083099691389246363678860404650488839113214973130964700270566257259250382302576962968663211240926702102190823064580928091784319485642921032021781036567504588890133830524974143024726348155529636527771533089245325783002630188013254868076323841198518446408557422536161446430533186761078849691423504443877446676682468404176461693738810972098091136613180143158064276375707651695221979347803408177826178393879638902892191635149165161773380204071021491210000890987512800018105639031171522513960181281422859525727102782915795874815926796967059849380201140690751234251887681974776250393767606685087206050170416024155727727382548172328572564049950395227688158903872442621993368093275011874219438551661035420581470526529898682683206226046613632470003033093125765170203513908742886328198413096783608440508230225228159255760190148335349916987662574553681878095042096539055040330327728035986963898343802108784268348952704579404978726413708574144826412293181620392382412746834471699402499378377909784421535046298936386898865467075082775510465448662406034250323100275895465502318535301074582455129770852754178774585729263207125724459825436602960757941938069298687456765423868958956678217023371860735894948838532575914165395783027739121707424560908371615744981090663615590296978239893781690437776501909492631802598838336033288013187793058936630328694827958720780012444066406216021109199028186415862716798439315079292855163405450699086971862362267296699507354398677752693639313408661749207618430432186413506071207450119453110506316614643828392225300676318275956958529112295762229810445470745709781518642951937720917216418584613147522564761168120709473257443728597708133476696799963184578281166859471412742908423741607289284628237430843901084619522943526163940333274184781673395265293445734816382230571067799768698697457272741288264373768440033260482594565027902993206646029772153030512227912147213529959024143362933984628165553661124192231083136810129993683131791849598554478520016264216874381268398881032377247285705584391547847808649036801698915238457912524986816685821947739682138088435022925559320277744939966310990567843548452350874982318422152823377886390994624601932655083600801953754405739482548332499977987134138266792440991660570410649799684238329892853407189798932188012)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [93546855033419251531944579097586918639106564756483,2416692306082340262380816700421,3723878398533602450560311923718,256319135028193776497267720,33059375901157869917194,33060384775652712027149,1274166737914488073803958005190470376559634,10385831803404314033131170755810340,253908023169185270478725872963636597798,85080734004727865674042408792043951143,411053226980487224038822954,76513317931,34156845574283226654767691946824754,2535609505025548419637296731187,33797912333214169732149,1393966069733706768296149949383801063543868,2535534551182010439466004026430,37192869922289237234752,251485055405562098671293506,33797822254624552358980,276871759909884328860095557,295005647150023189973275719,37634727000954654069836,304676020346983128644850766,1911606725867474862646596965456,247857539806734889492550738,1862054061462415769924861596758,37192960029470452225112,307104349556640688754136155,680645826161727554313344410589044968658012,307104350637504599325021278,307104349628698282792195168,26861720371111921390689,3549205980934083682,281713661888828962607141988,37635411574486292730982,31436639006588096058473,309522645467177113512547434,1802636564730628653166572016747,27156868263103848158316,459410703171512495842432109,308303831273890294772241518,276876482798848542256010351,264782501767774642820322416,257532193801309606060921970,309522645521233511772427379,308311652801468337530279029,243019918301084286475342971,251485055405562098671162492,2931588307957733810748174931069,2486073775323033812326495163518,1881896165367509749794790806655,3525804362518949643505245525122,170161873895369779399718856000079074435,2971128636475674098945734382724,162181069680249471591765254589181006981,3367348035571725408464978875526,155537931874327154052427142101500368007,10304702164988674459868046803375240,1393966071032206895959768653522366495397003,85080896432395979681468193672747455628,166172891338591740477356867314714219661,70456386216586847059251190246918001806,249922448552422045979533735536020296847,37339633152170874705042,696982703574217560389443564147258583028885,32026826666780580713622,2773168248785530329362929554583,19797493857452180447151076344534175,226095842306254599969641632,2268126203183844676891448120481,2505820363018980639805076608162,1383067065512405383348055494694317602837671,18256347677705395673207877080126634,1393964742534457030535913208836696082945196,249913362567718171992340805548128900269,2535607095586705494857716995246,31584104815608889840815,18012899311112706976300097765577905,32174472685761461982386,229723652998932800272766132,2268180609716298318588707280053,162184314905402554967696391214505006264,253902993706008952314042989545632240826,29517817299764519408827,14929596692195906993150097472230590,14767198753991707143278959697532095,156867889997223168094252725978422514881,155537363630091408585397917617527395523,2337464144601003531920529036484,4090296559280673508740310439109,10884075942557275600637191778385393799734695112,2535534550739288608085522748618,1822466577016127052733388952779,144236167198785152926213627305126466766,253901135869125508853241041,1842265156787323341012868404434,2505823989943959364494886540500,308309291618191715114620119,299849023337186274900972760,103776518815936970660737555431400543907329833080027,309522645611292308568741084,309522350535400735809115360,2387025266911683102404143879393,276871169560024181851690210,24339485790008722218605243905119459,2337458098201018027696659272933,295005647258153567937762534,309522645737434879845340391,275666375576769522827924713,16771543445724932110229322492923101266637952234,2387033729982662174168150742252,1230603282409392808715123536582394655741165,291385954105731089848112368,10526975424040180452005828768663254702357157108,2535592584787088904016773518581,227305653569578170133157110,304684285785520993186747639,2505894113544869476309912982777,766340952447862637679229393916854755099464546982434045,2535573237251068093547028452606,257529684737870812538508543,2535534550739288608089818240257,276871759909884336914470146,2416716485631804297076852036867,233350430349677100989060356,1911609144309427916661892879622,309522645521213707139388680,3763492480380958365525756187914,3763488853161210035821708481803,309522350535468915193943308,2535534551181866324278196868365,1911609144309518004047871513870,170161873905246702903356607178482750738,2535534551182082523448321283347,1257898213499792219662293144853,309522350427345129734837527,2535592584786602453677386994968,139590177919436654624849254991234444822585609557274,126291426917164452625350996674257556763,20771574471503302695673425606743326,17850382531872038398223483368838435,220051213172135061398164773,3723878398533872686337485444393,156867971235811188851445485481113326891,8118048430981601337305962029167664168607880494,3783299521305122741461758973232,295010370147117773816501557,2535592586705838537842411214134,275661947511479904526177592,3723878398533530359980925162815,2535609505025620477231066158400,1274163412491412243841101056517070502171971,28042221911050895463751,1393965406418209002295562713150821087515976,22717170368644487329777069427561801,990970050079479301606182272353051282117964,3892303515982011415768521119053,3852689434724879246971749143886,3971531678496275753362065069391,4040856328371111521696307942736,3922014084599715015305992017233,3971531686171130226301956986194,3852689442399733719911641060691,3892303523656865888708413035860,4050759841010540090955609019733,3931917597239143584565293094230,31885750488768997386439084376757591,990972708859989429932058085208844562208088,4044291502392965275211297314364016287056976850771419152855613380367706,8118151889450190585262940573275435871575938395,1862070986719092312114951918940,295009779797226828402890078,28558900526089675608294316799989088,249913038346299138246847887142071047550,3723877189607782855722345993599,86236982673740481576239832533992657213444306179458,295006385145924310243317172,183777976978065778931406261,2337464143567985852795798984118,1802649865275917742887087773112,19797543379889602768805351981323708,162181475368055625882215775335736939966,3525799527258447132141183702473,227304768017763045266855374,1388477019642077752463976083285665977669072,8118026660220872423581359311187755427724137938,2109703727635435256167126373850,706453362241693431178753637141210971150195979210921436,93547390316645539766014185352349116193855460021735,1911606726310214734813867054568,748375075385331686491380591558042893770419061015647726,2179001770811053883106263668207,229800991094382527458154968175752497595704041418039336668518275665645188879863,411052931922660649335395832,154873641998784673253445407607472461305,4040782583748739252703300097531,162184315222353895374032518914072778236,3549170796561995261,2535592584787124941610959246846,66502339057414727658787678907967127550921762018815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4491829880841546747253024350078560589963859763753884250615798077725972572564584853364558985004355310598929430750067738403530105143026967330581098499289708205943068167510815978507970827180378880807365737593540563843679522990443323754178384442197692607834646094138677511123820711076108814422522540755769597548667715606727913516783001391327364252066230926088237472920463080869093607027171174009596764633533302026281260584525710616014578639468288198686006895710410532819690110231223423641479769565094432440734632186694313412147915335382311363513000742251189529242948146930611475412681265839605100749918520134185195580375483536671363928525509928812537342316412958195563538721263785849526197406287037879141270093954651910495507348538899764929601323779905714827033031183516530019208373316565783318458773597049120899324047040626324957005181770155440528687516526975713183659079832908783678027345982005119543732506255058243072007697161389887920775096445520846971209873677694841878719319944559774825716591158776884227925567690519194392194622771276438021688998530775975367714867536772789363632668255563659871984502063102174577837903061651714774075227657907073763144686789397824456214185294435202422296751629034770530797089827769103822527782570664999247860208076152287939514881237979067053921005364522192406648995372504951978075793686716249498735598433577315713649804763584084850013148612668322598633468099985780469592138426862650320081291097880598081378398642056945879037343163929396608924973652916391084789970153799569847733028565100913049332792856563072202081390010860103025269099301127984500772191809691451365354197026937887380649278395220318267343220413039767204393250356454604657830781613258296314775662078112589622626207745401843783079339904552587999335018023894505758139195409375924256238940455315771810795334396677786721047602832320351685443398846498533413882454374004045273979756826092959716702173098907010625750095050894532745646894524746729985290350439983932015823058571857602052282226144540479334058802370168327058358021388729434225040789062520904671248944444637449986811780166577455921924960407671643376213760111705997757733402493615731716983061116259639422519437717804499705154498928791691903075687550009549956673275093751710825334050728461103951098648211054376714440975959277087094239235997392487501549477299704156812823465088033966921975753992051232486760931257523937604131531239806560468826412317151473560064584849074356977381203676616115651190754868563602013296072010464550305441660043481787288615535422230605102002148196492591276250320650366522633870741307656972866610141621073910616281048002956638435274895534832861148496928564085701040789648713629555311844695792319080021578271201780810547135827977145714856216255918953620676863803709265818731187661442360191291655916103426135710779209799083114287597198352636686336534119182215774142475679997174365625015392117702255423065615548493262018326153355504224017769796288656425366425898161435699114289735865431344696609333212147182061534204847413558683240146799389439389146158587097586683468910222469986683973087764740612456659018095460162374679288746163635548895511517381012555851070981010533749730513119066144292924202379795621776707330486234583823246021965260331688359877427532151314296652357008650045339503840563856176094953504536312826092133180647263661674965180803257736973521665438736014526545067381513330477519484947288831075015952233370990646179716937705617599571511603108876656256826132579102204565868836630622718359388749083978560939346318802782172824903975747247786272762220460507931786863718154560097574121088448541771786707021628006413788331767593679861387107556548012887238842753765837780655695888729418145539652075331431219416593332831061)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1017739323605081170101766216270502909412342236260275722,11419359169512394990961274782758392871138301451,2535609505025350245860261008910,155537525938885841288673939251384751631,309522645611279106643564048,304684728327017046973355537,304685909207077049893131794,17525953113524103121370751722591763,10527204125030692258811785823924259755285747230,257528946742000473761551905,10385831803401509659648809564411428,3763492480381300654490329716261,11419370053230332051837135148267735119285655084,2416677798529620899475105617454,233350725497602075847038511,233350430349677102063457841,2337507670653596743769121789490,1197918893760694118541687762760823757018677,162180582872692704464125499089056634423,1001912262649067040732400818823764259837499,144901268014102835470890397018098177596,37634835038960754890301,252580904543996712395385896879654737491,229721881895335532666099285,3931917597977373708051632232033,66503052681261080638728192332850035871265646057058,939937018127372255671706914337405762911942410816263809,285334978318753916881770114,680645826161727560357973508662190842189443,233349839945800144047216261,233350430457776687796885126,28051878795694363452878394954321662367177609880642216887854833130733770375,1350402617231190600583404881035552682677897,478748793378398744574006927,67798417171256920748978227516539082384,85080734143368687593267697174912046738,259945322245334287285589651,30992789678531565876379096182625940,1252388663348235449807536015279757454939798,2069085621009909281963020679366527894296221,291384330431837069465753246,2069085621009909318234927392527706673256095,2367200094757114121987376748192,10526953645969103189850427276307202913035032226,3783299521305122723869572929195,287123632921345231827787419304745277101,1393966071437904593545115281028627511842483,257528356446190115055900357,1285031179692404840332742769612213706233546,1285030515078456467894671913836327630214861,1312285674331448143008023113130253313840846,10437935793404823867596037504928959032014345936,252692357893648656373585628,10304702164988673883365509836871389,28051204727904238880901153435442553701375010513102556082078551167448848128,186766351242962945871931991230641739524,2535609512109260266931011622664,307100217017585012958992137,2535592584787088897419703752458,140910500516138316243015288225541134091,2773168248785530313968424589068,2179001773910124906287098074894,2535573237251068084749593450255,299507543555572771189472014607304888153841832359338229102878594869,2535573241088459290209806161718,1911609144309518004047603078967,991005942399847299494859787196006361929539,218040856545874385267685478723159479902823517357294372606516775742778939217763,1285047795529189413062971928358150486038377,459410260377588336681719658,3424301603571239830256309087100397144887193016335239208202985205438348,51428099065049033961478812594556122881267492922854031549470670,147559967434228590875570129982128330708,1393924860826191149041293153883577774708696,41524087608682388918941336690354473691674761580287369680085783723166177254,766334007638669182442212365367162573013726375588861939,51428099065049033961478812594556122881267640568884020700190708,2608795797133049382507825430328002591814949185204902757509758825057423314860578815]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 203755492706037047797103723390577940569483672291783852042155882295871605221841757194303567610532656231622523651376746611846457409697768594634746976380314010462386279378985905955909128292275619687755482078008315873926742881257422146395807338477412577051364794454263811128635324081126145298134798803141456238402287919342210341655003795391334674752366358698574804164658482769095497033935329029337701406620845392350578968996179107340211416680408858844041861480229433977220984347487085357394247749926315970782033489425954403441340876357452056822270872313193539544019726706603848836438683097899857422237951829810268685219439969447692752581517038939460226425277296957145686866403661152165629135970851938854770775689052188563688704225392073447504728089418666026318928924018386228322965357888735522984972923896270890561596685920343055271283447576946716792224756762752710718799430275259227447743975986251606148492298449446616557614642043212930344967476493784104200610665987520146816570326644069252599161843930716157542275653367325159334698780731445536407375133191433500390974622585488820988869202183983783394856128910248173734276870972149692945102613103651271607617654807831015137736388699780894887830905276256454230211829227520629585046823877357017290646142880956929127982196386973979449704848306320175191497445959321209401568912345735869904003559577477115567814495588175312793074498630201325666117979457804290072029698033413464431193474361210539743507669278386565676455857771661900594142721339990758775740359372041412205489909093690472312448108328446243687949790520751311856830666463957985510946484520860642861356500740373748921998396411469079335591710749318689180890116059736620750638001741308497261086640493704465329036259096252372837856643536490470396988363926240800329397737541665500376703292970660946740793923915720917851678820450253553355750871597686683256395342333612380184486506518641043844853834613436589114426330791934450926488356371463301642410569374371366940191926753833903138145258107392853934158731143063253800274261960123312505876012836730558824136857353660341309616781372124072249209394794838450938258379659339318316132418029342278803967072418370952189839880295633578592390123412181279771111278977970329242496952043057336723967249891834717870254029319104098953073786856142835959517788306656915038559755665981845899257254126974392418855506295460773172681487599318939975150083632363057040944175523917731782118227505049886552790178609925364071895301708585339087965949941560647294900075172797642267766689123738121423885174314339899941792554909556252647137312703419320252926984070125750254190447289055047044660440437446806061329360367406763795542013728296563853190320801235617193769203510614163635811336383036865698197826663923849370856859053504089694352933082606502357206872326049103326079559745023347863203578209290844776716922166284513592917330602218818007732076147123615600312293580603530112121739527313571602211924253919638628169844046404375691801962723747614804195035179987506772072429249149912268944033115604595786181025564812967243908291410808115415657760409546527470551228389443392215365041732370907728077425208212591996303132734879179467920014133694320)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6277862088931046728100713689715037271744623575289092151324,170156843342765121119692691679273031711,2495971249975057064046244010213,20771574454571847300544948117412127,2535609509748077058486101318058,28484637436072520849850,299842088370339622551296443,11419331938944184657782940824277061157145745852,11419370059878176119613181172019923232916969917,1393966071032097902833468651406186933590468,2535609512109836822241314642374,309522645521220304209156551,275661948358191832534555080,11419359169512800639153347816166871816164022730,27747164064665387047371,28485033816619727231436,34831578539479455078861,2535592584786602458078922709454,295004613916182279050861007,285340291827831633759869392,20771713123199060376950009720838609,15416433952269241792575318232865234,1312285674331507567761261332993384816253395,30994017786378045936772819428776404,1285059097293785676124485574209504362043861,35049241881443711800614141754644950,22798626846204369433636498041346519,140908553385004486398664453036908517849,84416120135587216452368126997285968346,93546855033419251531944579097586918700684316187099,93546141295216753347006291965445786055588045330908,17039816640556232254009918674562183241630751197,37339687182169042688479,14767386941431188432074290709076449,155537363788557408267164521002075625955,4463010185294937658153057316024758804790119979715404175845,297428516934256595875502566,2535592584786602444880757037543,1393966071032216787391267462269441605835260,309519988901836724865341950,307100217071628216005827071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2792953193165540628755698712807860054216635033685127688032098800823025878162110096894836218227761998378977889564106862750301056669023242242710927849916745636163012943444087723750035563133206960276631456876778003112031770254598444099774742509483870739439142683266754408714905222654745239841231057357645216618304303303662526720524569842946986508176418745656195628338433157560329647323121572893192361124924727915554022437868543146771575376258377134309110357208942605334594217860591428595172217049014621723962728459123935561664736029565476591398035132201734850154127168554521320306159198999057140077594364603017318916714589808575857009628450582504985239017196537678377885178449036276909760869594196169877915003761002203725156250414691325066927560927353980313795596992993403824065546979854670385885100254048101117805648446813035627665183702874724188932241711702038094057401876982593531174135545968200810228614008071348039730135386375249825966052018019912908020050244288446710872440311217360679461728613742123285407056912263597711757962328307919525956661081099889838444031114822275670681678392288979591432777353928254787042580538801695870421589122448108343104741844630259005956744676500017163708733737696296883866491445871196509853454851078866403333713375530078711993420568038168391169048170535023084482128171400156590720729321313870126855719864352301024052429458397715582003564203678195847524352125459906562096139408179630214943258213178299972669981532712128891258385051971479902936422816006340365410945273605674863371528672167496124311234200026856141254170344979084337847555925346299156931413343736090478712791823988068238270938205973700149413874072296807527851112059707137152447665827328503753555306508572490797482241559706215883518398384853790816961008796472067943734532993262854597009916194168658649719422630849773933921602639416916543166003910408254907628220281970881419722892824243689605743487964931445420194537942231406949022302924993263600280541872490413208799380641839697436631282220344589744342636512020671986392862659139612043505247804252919486817846219075806710358338221991184662844569167889573479660472932228868119578689165791259796328370209638061033404955508344670455535230224209196520312479531342874573201581759542459189189967516321373880613116055012440812848980785796945170335436962346592408213837236281622794460966523609273151327045679644277722622088960053478558917828436434819109791307670358766902440314476183523222729024378930438333623171749248193004628535617246701174522780638248640557175571528389110042507945284863828043892966356905290484732030788576534247915351050659845623635659374534958239303786785064022467629021295650322221863216451372892060685705837650747193337901077420055239419112126823419083470655706775743619115866414134239401668753693371013722748079463723736234071078883869731693836840329676207746666590821250797068337440449721803279927520115312051927989142644211668639504947014422469760255558075103438159895063094084020198947612673492)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535573241088459290209806162558,93547479476068864290937742146811303899530872429294,31584104809011551574767,4468072241212070647,249914985616113687513409904506408999673,2047303561842684755108614097231221586860796,286550102550648480237820669,2476177510334555939558418127614,307103760846097399959526144,299846662153944840078629659,299840464750552572864699207,299836627053095747364756332,2179007819572727036320462281584,155536227834967902260285081408400726899,309522350535431527503633281,309522350427358332196887429,30586745294861335454268602926537606,170161305522395526058547125691539463047,3109852884902137712962876283784,2535609505025620488226182306698,1393966071762314178256939403981856867818379,11419293823334002050122011618590807047647468431,170161873905285388972198011505133427601,14006403423132898435764934128416279280176995222,10884010600364537782191946217299232210598697886,147561995675193791893482961208871525281,577178715886418113692707796806582042565538,276871759909884330202274723,1001911596980225380468667250389038479317925,2159197151871067814095174736808,304684285605361614123309993,75534425541414666474730559010630528828150398504162117535079341,25385530366486105660335,295005647204103772118817712,295005056854223827994549170,157530394208530304626563638535693736885,170156843283335533506215742388982979512,4463147870441187327870461570717005872919499749368900295634,11419370053895919922309263050659050883152288724,666507487540638410916098074712930155917864349782154082969188506610,20771713123199060304879221811944435,960957956070355266798964575765672960296085639085797754758002314490961060262602760031911039029250263030783]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 75495272758195169365444171671627396335405391823906921141623361098708630963430952046830038678808466488042649215251710097636166609740184600094498688203821698834205113622475253648054781077505618186920248393431990823516403507935997485253310223698683608815124579927450505188862150993429253353804321592180602070580580276911298094040788180711982330575061799929996911041649423109692235603349097470703168208219568613165325558395108727618355302264255315296917949487253479856048380063780214101987738405447706812398895953035476285763174842625015676281452011451776193010474408029536101932149787515401435480578631420829579289063453021640123617571244762662139635085096348734730596711805195611527820631559719176746616722432789739867341899036630986293052491693446874826817940110627022893262309265914785763845391922495230360682311958764216833732727350164388129703687086641344224238319227185077008676682896930239859275907107601543002239452758293327510897761460639853674340654283736516130897136061710466976032114249015199162408021474047994478046113053782302046611413513384079370203485539651669648175026020192060159318591986879999778356784369261578478011177400907652050414092162594614292716206643257034290043635198427777461468335301126732236867278965880529638044747545438457643327164654211159218452075479147270589520472888608193704344438785085604248722711784760826863244105951531361006292806031583415749783007923186144088014452189134355798951364379796714186363801190906560508006438929289292095586261432433652540741904787937806507211189641236545295026621849562725322445001580127655004729842036416061157065596863340856344585605712806823831412273241849659263279098640157060537090208472617483732790392244315166452346695046757786013087505631795645989660183228702096610465734572392510004548862719549179056880924796527627320950419607912846061594336039354230610460734722989773449715994414886421656970868819541814576345435957941637910304717218450104102305076995584503019871427248561661025264337860518990524943605482101257823898249846612764800354265647698268963838246401543231633887649821892777886488967812306867458056965461814662499230450898559742410765454700954140579452451294521230638028120476688667337635267327463657454811814619430508377379642898276367358897102520264551610033757486533461412841918396526185152835894363553819976951103434701185860307849460367341407455502368989205073384830097138215613881944791433096787888308155297505034207565265895014185473043799484699666318393851261236466856857661693356508382142415702257384098530219962136559778527692184877674306822838301220065603139631677414458446782435163872917283093357499819791697964704285510516324871684823596124473380210225074293206102788345576295390418470070163579034065031184167189126557272888329149430165984257938940440173543602751334780373970588465065417816054912532935337712357850329397774797917617594110374035631454502619884580721752995763195391352100670320824628938235548154784273779572768193334727841716193110363137162216809448528539766534160014579336855468902796)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [252573441568038000027763231499122252908,1911601889721474546360600403059,51428099080014810370929886129167191605854850889712357135293755,2971186666981141018193452113212,24339961226686310358480019850042691,1383072381612913844063028620911969246715218,70455412472758985807693058785398693205,295006385127916516320353622,1219692975449909734762021542517753649110366,1911605516498951404646633872735,154206107413159216345323129476991819118,11419331939608798655675396694081110280427478391,2069085621009077348776968584234575009324409,147561671156641343425593460808686706044,421298987737145876977159765296336743271495434185749829323251719556,19797969284462789194645507846348173,1361291651836667374627295466815746541362575,122303661740750168514241605513676725654,92816416131148715435435606145940953022091555184049,6277862087469678906128708550062078045010833797212169510328,51428246220538821325875263850390462821225069835949539138936259,18580598803670502543344328454643145,70000534776885874633966098588717719688903100206410113517454097245685517877825586195239028480437296627,28272990831204733254227904700581437191422196962461547279137412982429654527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2520829040482614639671417838988277020249837340276185436621811461317007116748235043000540836964559681849084168110645713161765046018582050416876016934535181746431629924214611651233728115940126050859452027708107203093262003060511550020721562708490733229637068518449130518747889221733212272786607540007417028918651129091412543050872138932940739715746905535372018990991994825063783834097109768660257824195672505815381568906848657366727183466560615094519971411318340406202029746828734629900583419920264994640517601172827730871385265841879878476617521676559131380893989429409380873906538189250054266383888969868305905856424460182612461044631581013668499534185272168208906675895274617920655001374475969613928156731807105274531118988500862714879419692961469128091499224314573162512675069039238594552438412909498214515512529333198831765124757232318659176709754966708069760181143565714920200045063506625790624397663597588185746203859397044594153950200135020350868407641080010632323451065046404089544433532197236115959896638157968943500926586581145519002649832721030139466480938521153583156680206217670415997488309050722622164824274280777855086249956979653903216638806072096261139852208920392107826940689703222529924265163581199478475647185558693978109639439273668921657673874510165392238209656281502224911713857133335126018485336136322874799119751657213602045374040489363116413475220517363824445973484842439878574924618264835078547812425874050913689209050352652630300375695891953839180227279030409527260625873024671426465750429321375344241939634994854378993776142283781515432463448291719763076498966933469024302300437438495270586540552795709990313285425096039010482494349712058582240724308474592002566101769159147330086546010177723736991722985791688956143905196934231638132570280236603840734962616201658100180205005065868135086053730500209373560744811332820264874568229272694271776935113546132106453161991114022774789263524633314405803170450896436628781061622353111645545760268177062564634109169432698329875048043998874762934239383789338276309669005072405103478935528172141093262176031010225496542501855973016763297074989623612526044780641146763402289342488909174053234020812527143992092214779922416661076871744234690676947570889526250833702984354678151558249902539771270214719836300569142441252245056541261268375419039369270376157533109444603643673485605950171106100286516434564857580667513014003352256945968765391919948615155668881304082632909382789992203545754712423382326868923600641130313264782290499702659465723630058175243693797547156098778574681819032004775922646558247121640523973159371177183646763414367207488686459262956757448158510217810511528610577917644642182521906925124844304525253603364847358417720175767796033014101721833255295944728805103759386317029809729835058407495562532131851739703550587379524447739808346937299989439688753960)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [86238811394742439840529898498139429016244890312248,15416493386689754300513593473179213,275658111003032741124415055,626973798446719183546816089285587349012563138159452113372996378205,307103759801262286407671433,51428099065062187610068264567412599213678606506936254154350279,11419331910364890312454569248940421696108306202,299847252377682207286140699,257528946796050267701944096,2535534551182010465854283489067,188614861694848129923718959,164841553952393749761747390423893745461,6277844108440127751184830654886289337678713560877611294554,11330128952835665101802556698125895544821587810,2535592580064181918811824889699,93547167178496546267737649317530537071454054686680,2535609509748077049690008297433,93547479394373843729465844722909389320244793384947,3451281305935687420148652268151546176412609219331420521206729328205823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11136645374566468701726805747626102101841967687773938985757467596966403091380340299732303095812226693887346121892453517282834290598023131299660756123352794669371431027487004041735601724427077927041353573652922960837464838959814325715886377789340667129835276584350756773025547358508027668480040965987561704129718560697242999873405651354459503882066831676863195829085432979588296793582335536876538299077610442659712320471020967289996830707251943806813180730911906001842330841596060148016456862404750200601865927792372234645089057497596917020873532806182560925032570589624792155638389578670675267775656916088948181829562834869601701996752270714823185079104880787916965575933501459136986082332166954776372379530907433509853516753190376981668368021954403097029391676835694120908828205717455507556804395292741974948835718235013323094297521901236200200471662743846172502819311362100601266621616370612163612641907402993490979763432816590557756512391546629509080853870455070000571104820117959608211965648433845557303277651435828109476172148196041805142802160412996841566339879705193090759253693328704527840707959017227651304042827768515334954359099316097096196913627818492300131303327072336902941436842282091073253193658323212773494570617357844198292200187924071492648953193561551058728638222922383331146846513455213331060371496461330611134972578762781441436966382201750755423751067121894484000929029589768611409284176249551767050215134399262667104035810007045745032789140294691473779361307678286446218281774728648692897013029604665307916897288566049748422190326212936914129410207923992841315469564748691449379988309774054129303270961272834132958813481314851327910391884721135071540187063419593350290582172529095169595137930939347725764314491508242901264155957708582184209192352268339375192643764844871136963024432408150133852935649392185034811158506413765536952598971720471554780957885454735708550477815793938292171693073816178498045479468975452003619127614833091414250959895853569984996524028105126250692718709041690609774682073894239323958372431633846457289992225542866494670542119567261884165999667868584003526743601236664786709213093176214917255467046639545533435931124221109110173097531296699576046383378167358646469585917811352456541259064640710843153062606239167868884774008041359560355944404425377479912146818313621402754752193754951012912257183861667681249465245521922359133827842542113515439742108018341325728665653843076114968660812157744154562034126121994271412111125492491809899210977365828827030465903609101181452553578037916516523680233872169136452741344819445437497218453407904734482932002053868231051906915806538551804788526156570847179745546005104867356323571426096130319443944723463284050534616483605270226946008506298223313522097286213672015367173759122176019409844373121184755110775333962917107463663939662388972402545177674284)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535592584786602444881293975565,1393964742534457034162543003647200189947928,2535607087174017294367827959833,2080014525801965701908995551081076813111323,170161305522395526058294820743549755551,309522350535479910310224115,25475964284228668315058909844971767,11419331910364890312466659393084686683373740287,162184802089320901988724384529624277251,252573928345834637301749856926650245380,766340952224806149803919853687522928862524070164111621,3723878398533872699523302990086,309522350373271147880816904,270826244377184972400435465,302259497341767516307955978,37191987073785223618841,166173297392874088971662289904080101659,1393961414839464149469551910242444698362325,10304702164989264179208858186850774,2535607086731241389005219766747,167502525319324692124102191981284434398,276877220794718876200477151,2456354751309061566943063712226,2047347418577496177410013833326671870894565,2476164204180808097878546817510,10385831803403870842890248682512874,299844891680778949317239275,252571494337873805696006026174830354924,19797890041791246993900453969011181,2416686261453242204630790316526,15416493386690197022371360354738675,3723878399419406447471489753588,37634745028551598252534,227305653569562776970371575,1393966069733706768296149949383801600418300,309518217960358054099689982,19960188946001376596152325422391807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2999537611509258034568570093228374491021016723606912145105379462760578170354675811418658719820075638092837017953280465467632138120511808223411765355450774330572304308873620018467137940797611569284484499295296388203741355372727220383853041618488836375758491052553518894081435247702508927296416360182595720481399999974770537671198954733881622362369293190839874959889085490075137133227720699061637500624119995611217724131018076539562398277140071011063895054962667358749300164858214435338491589270846259245903854935700870387396842503599563974650530684824256823498701175678974822959430550904410114383427162418306909319387855423947102592804489006329943548392715296852441782152923127399437441468008559120048216727703815239457145427014611168913193679987097967012438595123296021840695163929955235905076122273114949893437799652933821612976032690650245180280396824469275048187520072630619858164104520432597916173813028628866801714381535517666055768592154859918079432774985100165917411573425722702390994476015773053028411781664094279942074365301487665465959697123736285396588584067678205525708006304619353205069002771833956321496968734632376592838842612385358221665237010574448175914186317698132783579305172668028617873723207856818516576801591280480869140414859752704363185740888913671396282391765491172182401516548673016788615365462300199776564998118131984747835563968368656796240856801107118439686047925967088918979713239897551444810632220134537103684031886632406348039234009774563109521839547409912749987262701115620440812606246462288076887080383537782673677174822200675661019081890582125972411271089713146629613137480333546756135450122458324606096718861683640535952792165937101345254606930671014572183190789487125282066529269524177309598601054148883584362699775380307649145465600075184802277007507073348444729335600458174993044589422961102951494318717914470604635713315608440849375940020277679759048273347943763374443485844546973883827880669194932318506383081685785902704416194568103877561281853717326340741215982554776887233761802162784804340363372579486540475129768281859924469854328211054572735761759925923027088256444120743580121483370500368926420091694429083613971321887983660965764210040825159467783423387732940201697946473062112788744704176516098828934162910298015959327672357229486554755029388354384451896606323577773153998523068890171656040556229551420896652197359529003948940936517302875878433747087739209352572887942916622956621639172074237313074838715863055910636802935472944682507228993971564089377245210112407028599767993338659216011696909595584861419678925464530327219557788301553461977104845492792495777194148425830124370122694293395898210019411745564247901972429505055397428168536289215349037942829844158570850426484597865305502126712114892709395631329277985248894366869509571707567268895771879152767796734168191862939642246105791072735146847506856798104396605130690988972042241312942960352631172963283705252255065183223153712538576882888095167712228828)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20771574454571847336582541229400576,20771693258129106917574680264778241,20771713137705284660536824838169090,2535592580064145890014805926404,170161873905299900361876238717496861190,1393966072005861578843254473679049990218251,10884043258167166261410153625189545310506033684,93547479519629656958486310264589931056775812555287,2535592580064181927607917912600,2535609512109260299920655524377,680645160006108036966635900262053090828827,307104351286267039396143644,196746352562501594857970170831886393886,257529684611763422144406047,1393961414839464149471027757944908042412579,2535607087174017287769415787044,170161305522395526058294910918267183654,170161305522395526058294820742744121895,309522350535433721157952041,309522645521213711971754538,276870874412090385665237547,233350577941681445992276524,275659882268902548737270317,34535439787401395216942,34535655960183509000751,291386101247241315587334704,291386101787673270871794225,166172485690399667443894345171471868467,166172891338591740477356867312026034740,162184314905402554967624289635704152634,479970409909347376471089724,1383072381937947380777798065889466391536190,15416493386689754300491601089569343,15416493386690197022331776322150976,304684285785520993182589505,3763492480381300654498920669764,24339485793635942417332294083846726,14766604454508719723234773482742348,473925781585963740888244813,479970410684036886761775694,484806113962495403460600400,493268594771864198888235601,478761484936488648791761490,3892303526461059251267859030611,120969889900836208243115837685874729556,120968348249518890939240486636771517013,252571493783262160838746321667049923159,89893234766345910418460086647940982112835218088538,309522645737382096039223900,11419364614026777042584926479032376959420867165,424359822981763944725291617,421298986486491826098412213643882431079852616341621843535961039462,170161873905285391923875272260337738350,28272896438476485383681366014970796674028394136153572970516945342845985392,299846663108712359125525105,2535534549853700750971109286609,11419331910364890312454565707165579349847646930,1393961414839464149469551477925483342668529,2535573237251014034956995240691,295012731564574978445976308,279812878904908067903166835543838958327,309522350427393520863945464,4576211425201857275,3451281297297341039398192854170684875406142729550842371196332630647548,170161305522395526058294910918267183869,278084522940498864525484798,278084522940498860767388415,278084522940498868820452096,2278068411928566717983908307713,2278068411928566691595628847874,2278068411928638832753625473795,2456351122465134964257140187908,2278068411928566744372187767557,2278068411928566709187815154438,31879811257309774586633,37783489987423336538890,302267762221753456221332235,265992165457110434102780684,284125610047548080298369806,280504588657459513487663887,379611415068972046080713488,766338392143570282127054523301548991415858583603716881,170161711675680434190012404635031773970,170161874024150608384807388994556601107,30831778362528642248748757804819220,18986603561165494459923175422239509,6277844112459480304857596440771255691740797485709868606233,133602586621404143325651986901913772827,309522350373323933029901084,1393956765706000319089577135108058666181409,20771713137706170194326560372892450,309522645683327904588473123,84415795418963151149918903067333927716,20771604168764290551527236701266727,1802659537715834612635955569485,421300193136898376347376472473726178629869716134833973508081132368,93547167271053350394761395162057196314606868046679,2052752069669076651229665574414686745207644,2109677132153261833810714764132,1393961414839464149471913381817625335243621,85080734004733910303086432145050837864,280503998127444381971784555,3451291182177471534957033803164587138146035104588857911876215413351284,36602375933722696131446,421300193038746820156092241579614335582279117965360323940506674041,170156843332864018804712936321572348795,6228783310372922391151426221066871194949366887354912678799,220051212973959086413128615,15659872392369073704329194313032624,93547167113162332224575586529658042147656913593310,766339856098572727712381227923978178296453115372315643,5223358471740287934507480555375680607495370534081892393983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2346830070331001399036470209947057427738528669390169604102749546888593744312131092796998803079920612490315516863713431306352915418574507029668471791069453815867800973143599301099521994091593476102527950027617902139738538264246409053624364177885358611697697133700663168615070191881568482249429162602533318012059620094563777006697125144054365470675277135600711405432674761428854806087681792586783941010885678024093647743341866737668082516628046866689887275529970883602918621795610775817250364241317200495309585431091236259165172624613499673751407056106123359248608564246809736985203027847143142792109962001867910818004752794458638298642427725133174744479634914538158018690320984126058934880317192871943947066813008401949193508561043783157143107122581233424553518096925911703112366370116404951467017457371152488669920558750562253403238755922878266948111486873853061956573713230610119163136271668416368665151861433915477016116554165645613604042469343964053436037608130175784904750021857997296237639625322290676309460467116110548670768216865177144515322859418580957438218002623165488631206026936368566747821157218551483398165260260021276673751384863274011096421404935765494417840700891278651191738987630915780162049180072778576506869904703812680159678818876819247729727083874786526486348908456697939029634385385836015793195204796747245753224994090613193411954041579446870771243871544522084761488640859476308954084467657955625693955614082991343951283014391069333846309264390528964116504771633192575103837682834880732800094342133633911901654702373867647457246202051119649596271157289853468968525558182223246141717899966972569731726503113508113057264975946735297273223383424520417448726051501580117044381529187115172857804095118395090491805133092897234245061991487975539244821925095349364651682428665892473413741823156150160901622988184529211644461383767735440683486727741729715729137285766940870264052949966378737758072967949853129487489103337085438196382857107448382255870897801195009614715156812280743331941352536596184639104709122240892232014389602877226261624416755991040849783103970155328837658550362778962073328670014970428545187165694541711082256943801300761650816022515306139757464040261312267078594868311728137553137315040643139894781599596852773892343982718733232978852159658656464932443211135999230718692336276947225206956547121128272332088006306439062877135099851740112032882376089719716327536527569745550955292956184226577976301241677562195473400397948855476047942461688436864009732903010988283011893158702411623747102865633706888150981556007016473907471809775248120427914502014250249851026815164240219230609397549901099739173806561041234655294157124947835371599118578107250183384135600045350958356885559537186224328767317608930943870763539721899683448595161327219075321832660851209988472828687759987833659723431752424558859650190643901682704071877350520498770583001768631266678667126022218106190085717565537572186012231895557995178141330107819476683134628163393776289986908881593840238895977554949755899953186821075741282242172419501781230879051119078724779328378723568176369065578092196295736328120260508154873333607448136298221851548108264315288167525309457934747598889163318009004137444417587980706284350432916610584616979055067515690715669293734120502399283184023417201279041892621137560826799473274648586277573905966)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547434939921986193243548035057354721478613607535,33059375960545186325624,2047307551474239030014927915989943937868932,1393961414839513668283296168445179590288661,34535655960184314307862,15416433952269241792575319038174511,6277865080625612202422932312358532376699264701484230190402,1383072381613012893774461878268643149292985,6277856101159552386918199935211474622615852152056866088406,3451291181373830825428072399389569179512375396952872214178156561245666,1897367392380472151765702379559462879553501782944568581185819106819672334158833145,1383072381613012893775052660540329378391551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 28684059947282250518677901145968933882838907359350604603873344835021564721589333635572669568558290290204181667291294915288375299687301575071161374613530943326415937549713875321405629750671236447836923392447892067143246752484480612130533320319683167360269629859121227838653446941782266827000344582122063516492201517029565378909225851982745321065679821117622935200229218478403220230322453148083895812457801154510883222217613640831873167863169941560805465383678706863553397870120885360708910422288411940706335991537295715897023486339805890428136305022269801843165117936182593586928413213217691838281714218281208881225915056001708187123525980110112298971627291424918361467650789515629826242552214045094254345246500572643531630514140884491380188260244019609975965284859747165335109364863959051531443839224393510081527851904007008045887109041396819337414348575755073702398757577190307398147310116666667657298876172271424391051560989202019560614828653976632467465726355725163674687056797907678681058095745034668920685721362810808908778116598334029844900329806391446841614788645707693448570226434672756058566346077599879292324173180459346093533651567570670498340700931314369481875618520315366546370060471113049639989459619350372381602061377757113975601060183364839867468927717971116733530378379681766689519430109387288156403060993027825435342105824025986750189632457826095254512496604750650741135191678036719673888725032619600638888225555532689631231641538633826545179417685673508835330588089918450595483555539646729408475693740972833597507045981545680700449797715402566299335198947824991770474612262368420722794459057162461537442415988027038832880757430391294349698997926811827444107558612696511142918592040119567659492515320508622715152435423091249865389167899570560812878819533178499370955820546651951521984744690347869666961468769310366923956750395974390378252687968715718970332963251283154111224741389801597416367377735980032224782976812376824552222122488170947396617958633424800467364379149861187702584010469543622771798927666828185516476443889000956531274155782823564345388757955836830855933365836892877064051375353314436065465886736728947990382428227660763410853944669416284988433428799337965625847379195450321347106969763787726444778266172479985944382616606423165368257870536980539601495188038052499184733181908714031978522875624175343625159906796152229018454068917560677613768365961206371018281823171053489804234682176138605621395625520471527079208732035978353997450711786992500250638483320634607801003421710378151596728960194443704406871428088576524614343676685375533311132246894756588687856976851504041740151763340248080712651041717820383964934138161628140362144992108233705757381954088477105323859711669025309634113820272152318420495949618491563352018362459931394330546644754051439685814215142027927818687625748938634349226274526141868211424133040547404910838044)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277862087470258894301205195430374302369014167131930699363,33945864616760112260712,270826244863569326593746558,20041120462019246437595757253764819,1154358761000931089824656451860294332622626,93547167303725775099091807991033477964833700390708,276870874412090410361628470,1393961414839464149469551171524558701995833,305893801954967175890151232,34536232493508948862786,2109683177372655717315293947720,291386101481428496210601803,1274162082857708844519464728944180712908620,1897368297558578641965852427040709579975602852184872422424077544553384667147609952,32912270382318639196002,20771713137713253852135053656565604,20771693319792292819449195949401963,309522645683385090199988077,20771713137713253653976666827597679,696981374102783342633197795423546388785012,253228319048638126180440218127293556601,152214456147493959073027154480398542717,10750244246118282175332814523524810104312113030,162185370066125327062785814511117608842,2268139501810888582140454971276,152214456147497585998096047924338960269,255111833098654743228491664,3367343201196612523255367608211,291386101679666079012169621,2416692306229968269162208503703,28558900526093807769041019041916824,19148892559436278196878197231658907,278086146560290304743384988,18556267314056314627634347517102271824037423005,2265089593665574493246474007591382717048734,2505823989058515648954945447839,60264639604034491422950096457503974873706012474970003357935524,162184477570773288781391484878182885290,16949557338216481444340872518215886983559817136,2109683177225081764725617534897,281713513684343827327559602,2297896008576269410524477958068,1393964077190173592419281090435588833355709,1393956766030548583308651364941063222142912,19554540751509311605357142257379266,128285674658095702225694174377909069771,15416493386689754300498198159337420,309522645737428285728434125,20771693319792293269822359536871377,37340732067863613614034,20771693316162416397672924210472918,2268180606174307294660212991962,766338393526347160175686112876111820281909220996753388,12550203221958290782332900767292594577528348726113020171825638860874981188438970555595461699086334,164841554001911351332694018150597273599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3397104510369347206948700777750500609519675536267240017797603289277846311572779905925053456868318267630924485872463103784686513121564244401157110640760255475389266085732403885275228161754734572695026082069866981839279960156184202707866080145861655642389211834743631612034602851435164423905599952697116515296901959962896459001039484366566139332266605919671250520117159014498732826480035733363595647323349696165452332220031684620606505373218561401973755652968077744197974326860509060073435579456345111823357533252355413463252330208628755696991211865707495397382492076969023480564144891083295044250636138340949450963640487953428389678014920188183742741949630169615387553708803368137169867904997262936723564123668720694983243343144149415392164573835651431346374436483426442317391605795644135379128853242493153052781963629576303998125619266977315262689638116162961829564816772000536692234143988481352813915701674780660977480749394802002107901967562560248382219297167840881636438277059745932349679877314949498438982980386043393534354525356984422190737302379521507725766992504789759967241670506349944111867573975290188624879125815501221177176530757732274339531377349005789321056584936092332939601318280361294040609689966476391575144201383217429612881759874200145586821695966288044590516300585532083754514844636772169924828577637411484420051904238549049144661299881861597694300466177274199077859515713787223826456539120045925026187109805339380968119666981207999521316138720593417837367763282635232563401313897613342425088179613536143149399590816374136057101796745424685482325086524541825148645756022100371431769163844811743509777925882595352130074618714049716076165504597944722526465610598701351937753105715457945930859912401327735619881025869939653197742454766909473648827275815069492990492563327616226327542472389309453648398139926115381530354457227801704470022510668144172118215783995500971616662115660641954775886225458695143846149773958643778756181037549795477145179361085196251332582987827736374499970254885413845645462522479394624863919514761925469344143494753646044291994417350851788176852558159540664638935622310136637792905428116636335549941114982468368331305775822545178408157672848826363219154917240423798913808023408924596731761683054352019736408663016617675546257161077405184707136380058621611833413284572231888891341313596270631433385872548779372447236844556837857399075534777998935680019076464246861320964704836433114993581185217703952556921650087272815311733439532292475379041450479051642778513697728131459774843274885968454512831061555229937967052544256520426252707165531937838130486870304558795387385603149637424400503359744124800842987354291392618998904399268619494385010481417613740958693662647902192486588302065001642047890617824262373107575531254890073694982184167113397835862826330974866054456593017051608584878000654106289743846076107367970039974329137816701771928083649321959139049018360013270072675265396266006682024103360954941768905385859433355231194994825544726506414251275921805685547332378467272856)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9342637615973278762381799655589666917326069307431478798440,939917283796031714859003624573165438162797360061556842,233349544833928147140028523,281713809678954323928361068,233349544833914953000495213,170159439808151768993157723426314201202,170159439808144518242559499006184728692,1393946128717572047689071162801642528254069,170159439540719243807395791706164766841,170156843342767539118599595782859073658,170159439540714408104117333189465942139,11419331910365214840938347605401462769320667264,1393964076459937511161894198197111983122570,1393953442635971229415435907012464591186059,20771693290770989490885189128890510,766338393526243707025306823246692764280635158588762256,93547167178496546267737649322106050327223553697937,18824344281917986176958624157083795,9318258391566071811675239095095443410141582909828482410699,154209028357472142761951419229303154962,170161873974571343922620145868864170299,2535607085550541626902648138045,60264639660911385891968378158364674550317531314319138317248832,2535607090125460312947764701505,93547434945366501548850832664395839135943017310532,18662085013552287127023523980847429,2505848169198239460814889888070,299846663108712359662397767,33650140077088170518856,170161305522401570835363266615165266386,11419331910364890312456987986509783854338484699,170161711675719124833862555992153860573,51428099089007431863465256060390591690963757160113801793317342,5068891272410806773223497248660466011084459446165603903560725633477094,1897361958552132217852657778684621882350594963827810313917362464514197886474299903]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 157798046139122678255138916026551645760313394883064426666791429054133511877611718056040012316391738120492525914373133591999066947407123581026870353858616824166509278368128923853462323168662972373093917705466310736310194784483434932192111811220874242840923148435121419647364376357017940202717290240961607779330824249229249912928295257917578506166606391728839409913291531917469449263457311158786263170389571529923545935865371345369238105431988975200899331017667892768992532148551608919294421413718942153151689635353217503395449462563613991794452638696441681902018243585309318984169034561818652715199561826866707948153775721925222192647409880449030452400255880141842358663831470244690919178610777372638130702700982806975101966940420353769844888380551492231770239867385261804380394101211132479275928173363656294567168787651953021019824541345587510042872150397737426899046728574284701563978382262138963890963052665040232523157265385094544722022402860714688362336384229667408436083248626387323503205808161243091303767160969380786458897868429824634996017133016230108453951274638637189218699994099146847148244131133018647520036205661085137747498920396114529879602794401503005285196452585703413439199644911232929079567046123523777110825136740185119621829962914825329462875611727118743806389579215545322446055465615485571839708170235389653331542458201461055045671346564330090990176238925753842540023068387754095390062252728381369613912784749311350347137988499368298660096102121536301073558443414173109248564343488513977121190728594606550422995007970785597107580083742290060720883574826083963325286343484370220648059867838904477674644936850616226337183066445807655969134943642263442816271619760070228129320682473242906966497519477090781983116726787307460559071293468798209266105306327516104694292867203218163393272846881143503760467536464001855922683807336366772785786530756559164510118090332748529548043800540862893143579940848131659665010272634761320807749654035373085443967826751370108146532819775667443884120218084796228578147956331693803249643689515971052092161984106127016414995311213318723048897521139502933885611795021931068508128840296098764483609923291973048027595400254092618475226928092982865762031083077883343067292536889323633781957438614284318635129500420670654459627809051090756240542724916910576349591022087983449075847043812681601301141982405496615339415210389758482014327494995576147645293738188737637734752628430557120549314049184326747161858381054910740796099417770049251935626024781643120778740389076553278744784408237694244789626568588779474225679321524206219637712532243329678246631872545930534839848577977510478082061170258478442895314234678246674107833145233068586173902674284418775413547276590016782964855477687648347876375274708780084274061993145360152049668793173072725160570988573824993772232058206415053885357325435231583795814600527624136952218700921022664744285597596489396394116185374936287607452747446313390324000689148049350376107583331949074536042754237446104759315900917916100147134285560684619247428488332291551299285291781212625891556455745310175166666660415381)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20771643740526797614537941985209245]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 414 s13 10752 (Replay.Compact.unpack 414 10752 89262705045433786191074132123156079722334241449818515409475109626416159742763646980518003963264455356951559785602109035971805256786295824011227297619942748046085894221133029316447155597795893628101537814583526891610218546124903079665001765708451741909450134839752921808016411053112060185877973477856357565052876058701285582856827123186572405022437859949033870444206498870947464712548139852396482277805919944046165668854306671368498757482674694638728864009908305812899060319811302053768473435511968973166143047868143078851742882110121587316075284633763310375676062888201215095319564121641440408456230441776227392030880155238208914923466233881841305866005087989449910990705863958693858281830984023999901260235704781158764989195563705497205531100093402858309768483416745020405149695983935490124103374834411480570937881693291456992864902850342130571326501776955147188836986046324093965342023087564980122649114595054545808959791562811156360723396752158849708797349726722473684928965705211661858840146460079554617502994701920055460517893038014521835857248781939361122280119825881380725587012258421369354450120480215657789243003143131497869508654302152531888688766766164108590956569899842361188011437486550332382783377583296363780774295650227124400841876216744240981699997064363507580035301266511230586769846661214535729008148441346153224867782547131302097439213378609601000084901356381205778197409118005231916492574087271889102074291735826661169861418832830419882582159580921817154775354674727875764011256097507679036886501921322659523270611505497639507275271906621457328562057893683884216715614165419438481620488630141199560367587822292599274784923724232970444040065831890436858489472009165631943643811504916680819908347814752749316737583886756144887006549093188890865729971340379655381642656192277487503955555546612079459871298995438764707681235195264091282902382956455881829802944608029942898664135604898468984367137851702350869374287245573871846903882402973549100650051191444606743317986010320212488143783930502930329271786226901039795036369807305103885327675120127449110073089828488274981462838608593356796365374227638783784628788122249080370046835095179945574267902889893990692932709483448953220784210524)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461824507707613627402672809006123217658131228926573828015915008 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 11165
  rw [show get s14 11165 = 116244402085899461824507707613627402672809006123217658131228926573828015915008 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have bit4 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461824507707613627402672809006123217658131228926573828015915008 : Nat).testBit i → i=54 ∨ i=112 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461824507707613627402672809006123217658131228926573828015915008 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461824507707613627402672809006123217658131228926573828015915008 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461824507707613627402672809006123217658131228926573828015915008 : Nat).testBit i.val → i.val=54 ∨ i.val=112 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
