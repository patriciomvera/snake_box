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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))))) (.fork (.fork (.fork (.fork (leaf 44531361882121) (leaf 44532435656717)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 97316511015049) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 116008611373187))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46731190509587))) (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (leaf 1253401)))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 8043618171440365453450) (leaf 1286173)) (.fork (leaf 18143888236557) (leaf 15944730714125))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51129237020685)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 6936696433977169445004)))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 122606352326811) (leaf 88521357582479))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (leaf 53328528744465))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 106113677910173) (leaf 106113677910169))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893785) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196643) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342)))) (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402121)) (.fork (leaf 97318121808009) (leaf 128105521160357))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 96218878664867))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577771) (leaf 130303739125925)) (.fork (leaf 130303739125901) (leaf 97318390243469))) (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026049777679))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 97318524510375)) (.fork (leaf 97318524510351) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221903) (leaf 131403384971407)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 62125695639569)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 106114751766673))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (.fork (leaf 8855234388183685070992) (leaf 1466419)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 93091568025198314593337364) (leaf 103915996995733))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524279021593)) (.fork (leaf 94298575369917379513745432) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (leaf 1531963))))) (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 68723570745373))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 106115557187741) (leaf 139101174472891))) (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 139100906021037)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (.fork (leaf 139100905971869) (leaf 1564735)) (.fork (leaf 69823216705583) (leaf 96114251527134608588390430))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 1581121) (.fork (leaf 96718788228420168508112928) (leaf 106115691421873)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1613893)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921869))) (.fork (.fork (leaf 42336231399437) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)))) (.fork (.fork (.fork (leaf 8855446076609906933904) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51132995625029))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 117112149942421) (leaf 121510599237781))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493385) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 9150593986187843240136)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 52232909840411))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 63229100089443) (leaf 63229100056611)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132933) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 132506789404901) (leaf 128108608659625))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 9150666052579048063144)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 1941613) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 132507057873069))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090799) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 62129856913457) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074417) (leaf 132507191877809))) (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260759))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 66528440295481))) (.fork (.fork (leaf 70926621024313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696187)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3326221)) (.fork (leaf 3244303) (leaf 3326223))) (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3522833) (.fork (leaf 3326229) (leaf 3326231)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3309861)) (.fork (leaf 3326245) (leaf 3227943))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3375405))))) (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3457327) (leaf 3424565)) (.fork (leaf 3178809) (leaf 3359035)))) (.fork (.fork (.fork (leaf 3391803) (leaf 3473723)) (.fork (leaf 3522875) (leaf 3244351))) (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3244383) (leaf 3318163))))) (.fork (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3457387) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (leaf 10201653272))) (.fork (.fork (leaf 10470088732) (leaf 11275395112)) (.fork (leaf 11543830572) (leaf 11677319175))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12483354682))) (.fork (.fork (leaf 15033491552) (leaf 16644104312)) (.fork (leaf 16912539772) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10470121500)) (.fork (leaf 11275427880) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12483387450))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 85772107743256) (.fork (leaf 92369177608216) (leaf 100065759117336)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369446043676) (leaf 94568469331996)))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 138548935098396))))) (.fork (.fork (.fork (.fork (leaf 139648446742556) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (.fork (leaf 13892911144) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 136350717116456)))) (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 100067235512366))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [3, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.upC 59 0 [58, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),⟨(m.bitC 9 5 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩⟩,⟨⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395474432,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81367350284299,151736094461964,81369497767949,151742536912910,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,59379265671194,332092513292315,340888606314524,340889143185437,464034445496350,94567933251615,367281180872736,376077273894945,376077810765858,393669996810275,499224186818596,55572729894,57720213543,62015180840,57720410153,62015377450,62015639595,57718050860,230917039886382,230921334984751,230917037920304,459649822396465,477242008440882,512426380529715,442056560644148,477244156055605,512428528144438,459649820430391,512430675628088,477242006474809,512426378563642,28725579835,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,178141553659973,169343313154118,459650896138311,486040249208904,521224621297737,459650894303306,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,521223545458768,21745864786,25503961172,29798928470,21206896728,32174977212080062009433,208931102888026,477245766996059,490440443531356,543217001664605,477245765029982,490439906529375,472846644777056,490439904563297,208932176760930,208931637792867,490441517404260,486042931925093,490440978436198,481642737930343,552013629591656,34536448719079703908457,244119770468458,525629111111787,543221297156204,512434432610413,525628574109806,543222907768943,525628572143728,543220758188145,244120305373298,525630184984691,552018464051316,521231599505525,525629647851638,552019000922231,525629646016632,552017925083257,31947657338,33021399163,31410196604,31409672317,31408623742,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,3664450022650534889795930886281,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,66309427346,67384742035,67384217748,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,274910391472282,266113224183963,266113223659676,274909317206173,274909316681886,556418657849503,556418657325216,556418656276641,538822176313506,538822175264931,538817880297636,279308438048933,266113761120422,266113760596135,279307900129448,560817241297065,560817240772778,279309511921835,274910928015532,274910927491245,274910926442670,279308972953775,270508584964272,270504289996977,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,379611858025047785011482812,3723878398533908715133967536318,33649887875507965694144,33945864616760112255171,2416744297419774144179768430788,295012731564574974149791942,2416686261896018120986900336839,2505885644570463920013420826824,2525699939344351588941450088650,2476109802223759500190707257547,27451673835331179581646,295005647204103767823323345,311907879299243541086212307,23909610725211147210964,4026765526,6174249175,10469216472,36780085466,38390698204,40538181854,44833149152,3490025698,4026896612,7248122086,37853958376,38390829290,41612054764,45907022062,129756063437039,129756062912752,411265941475569,398071264547058,398071264022771,411265404080372,411265403556085,391706724319651455163306230,31289353326164871090423,33650536567599693697272,33650680682787769553145,33650680691583862575354,394124871286943072905269499,33945864629959086248188,191337842970877,200133935993086,186939257491711,472847183614208,481643276636417,468448598135042,472846644646147,481642737668356,235322603573509,222127925072134,235323140444423,235322064605448,508035851194633,516831944216842,503637265715467,516831405248780,2525699939344351588937154498829,2357267556681259372349974155534,110874169616,37635807919851809476882,257527913381994995692802326,2079954478262363281442927644951,276870726549865660946780443,116241502516,2416740668871139603660973150518,20771693301654273544629246379102527,111947911488,110876397890,114094936387,4209126706414113260082641113412,2476177510334555939557612818757,494455678061052546466844999,2525699944067294602927847412041,2535534551182010454857556201802,295012731600610359648588108,2060145022143449308805405741389,116241895759,1911606725867492890238977347922,2337464144601039569515252420947,116243075415,2416744296976998214624686018905,251485055297462513474867548,291385511383846930658562399,278084965896596592349352289,2228553225847193157073919119715,31288614639056880046437,2387025268239992790898769662311,126291426936989628764777006963582243178,102823137644,102286266734,113023684975,102284235120,478750269027835068952154481,102285480307,3819501137640591733,2535592580064181918814509732214,37783490022612003590522,2198811231504886504404969623932,113022505341,27747218134252147839359,2535609513438380717716632736128,2535592580064073812629827588484,470287788290532664729211270,2535534551182010452662828405127,470277161668759962972721545,67797605706495997883648211980384342413,680645826161727554313344698854611398824336,233350873089538246833541521,2416744297419774144189433155986,24015571433298488652639064568369556,24015492190628864552925920927945109,3723877189608053071708579172759,461828407236833154376339866,3763492480381354750471275680157,10304702164991478401066422056653214,111948763551,10304702166201142054406405964435875,2535534551181956409468373701029,37783526058004213338535,102286004649,3773395998924588214412358717866,37192671763905632932268,111950074285,3793203041324257920268678074799,2535609505025620494823520702897,2535534548968130914852006564274,284130628156466261864092083,3525797111177821447951515521460,1911609144309572040648746340789,2535534550886862543085429068214,2535534550886916610467797373367,114095002040,99062419898,284125610047548079492993468,295012731672674566863458749,3723878399419406515654096589246,2357267556681259363553881133503,1881880445346907620353327534528,101211345346,1733320387077744279796490441156,34536232493505190302150,2535609513438380695726400180680,309522645611292299977789898,1822452069906183584195434549707,114094805452,101209903565,309522645611314291016176078,2535609513438380717717438042575,309522645593277903078920657,36602664210315653419475,24339961175909654795021939850645973,101212262870,3654553756333927461526159757783,5397422868257550026249611619783533401472405979,696982703330798953933988280747377105998304,30830530399284500837764638853992929,308312391481982579375968738,70456386216624323759461067773664432614,23041728506159402222755218484400615,111946928616,115170382313,3367340786149004507199608328682,30992789678531565930457468298039788,30830530399284500837729454481379821,30830520495764186554687255288386030,116242420207,479948568225676996370371057,479958604479581744309408243,70457359891139638563532955323616924150,115168023031,696982703006230821012279327862065770959352,24339961175909507221069350174233081,3773381483992360453135567294970,1911609144309572047242594652667,30506011840789780536677421982454268,25475914766627096899847914417197565,1911609144309572047243131654654,30992789678531565876407674894520831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2566990889181921686683623510696742070743396084770193984748890489650061679658858244919074284304967197522896252467564592509971563794319292997981594772413320080310239183759868361431597213640686713008938274100008970695833533296905276382278662014833460357597674993266066196994749801323012283538689946892648480052015981662645963177442009005677418061868483455806309891929926319637561289414465460301101406692081495539472555443996462976731780352801530974296748451925510119843853282151559049785128919580753435941126064558243333091780914770126524590458519250833590405016563759239986544824418070482721658660481679780376602432935364577873424782863289963941720919700015691358822230046932301617466048487268681859873598820797151380478900120354206020231206909470418775609806194679665243744064826651817745886421817157872627274485662291566654852774468025951067822796909264458162570862584224623608380009147914698102372170357122801972528972560606988748057801276302084409195386911710158398366518569777111286049275410629532570530395903041423462717928137811328683887935278218534469307001899453731552344744871621710217398117682971193875174603139024504300808993225483910068344889244186999686380915155514599237751983610620075236278566102241540026144135932358899903308436567481108791711535042969771918340730915409716270053912335794265711228740303960846015445571444266740086687626144977010328835552174402114254351189213671917128201919275397524190417692904446013214873389755051551604064194541018738679100015228788758692495252074894649321006154590520650393504815522560384104144069279633180587897682914301606787763236850053120020308994524113145044741303307047414017831977748651577835787467198187619989625487687510375287505404544844618693598020393391498274308357220862038021013448791662416245505417998729620655183214410310962939611349862322752418729318852524944608513238623904649149442657590594835724037545577539445327335776934597342367131948557598453031052069677720315048536327847135897947749386582389029573318346323764282171814414349673959354072529930409276147270329913806140764681389910171723882037784363765880247453715948896244411241631729619697283807412334054483954392582525563299655666060861003977192956229174093710842747004791155579872149637954630604888287241369364988522469811334681031722157323657853831517742670784119938257009391254091445435056950615578358697433993618407381801535214551538631883669588778519572698222127498237469772875508645325631798167052225937725185317820150788024020511738578702994987820714161467637282810297891739572114136602362069185529309244917625393049685023439098857034380692244048806576128160880486653305330699229363151562889213003889757052021092880720828907295053978442690573511186060558150582771021647083966806328900605455474046149867056139149743086799370855457113315062398986411897689791840915643479637707697209009538705202925710886835629910817846797693173192597889918744803973618563546930322834417906010110719272435526329180889283166477147633015945814754369375656752291405432078743308716264404026200417280587285645166063952136936140612458834548072530107908234339891714877121033299961226249842547991901232033944393538225110670291625977859909313881110184034369354109879422391309057251521253299525920044177270446733580623985277757471603957621944686030750791560041243006151516356241583007690650199745631743917271488581529410673909323151248532027484795817995158653080923840221273248359660013481967234390463953578087255717020434918435545863672467888147571026081980408134350256912835217571517775581326139814766052786188663729053892150360628802292078741908338542486052933770960276457134972952500372387542357610100615343186251604384185013308026473748178224258140487970603996903781189110679513618823614673332636657043051801770851514694587012280219031465295750020958983123636382521709659479215561802257566284621000786614908091750647554886846831983261257963779250399983915837821124868174572140533312032410350323320488263843995289252059875893405467357799653898946902794958353288520877962087414155389239670501509229317198689245227555444122671993032417183603907059321956878880236863324321308629921893603448081709715016118845450600978642629350863589733792158845168592759685297871950080087183427145666668298944591981885500662955406250730466968918178884367645152860242502914161178445434465045258588736882152919007234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [461828407164757958756635139,22716853402797709424417319644860933,22717170333583424789525594194350598,2416735828444972180940004954631,114097164808,2416716485631858346873209000471,1257898213499594034883698889242,227305210955793596409877020,3723877189608053071699988222493,27585315141253940271372237661835807,101209379360,276871759909884336914338338,2535573237251068093547833954851,1911609144309427916661356007972,3723878398533908723922275439142,3723878398533908688737902826025,116242879018,25475914766626949163759140548284971,257528946796050270118875692,1350389322841654142445213969367670886502958,2535534551182082505856134976048,2535534551182082530045391049265,2416692306967892101700038824498,22717170333583424735482398665904692,3763492480676610742045980365365,28558900509164714133691705498047032,102282859065,102283252282,3773352469772257303688145932859,696981374102783336583550534367036677165629,85080734083956028483959120700346536512,3367345621852282965716307153473,2535607095586705459660727423554,1822460534600818436611307213380,3763492480381408725488492253765,2292419178002394448254877134422637060821579,3763492480381300654490599133772,111947453005,67798417171261757632956485501488140881,2812779912781391136855169569362,257527913670278155382723157,27747218134218052375127,257527470516024240295744088,114094019161,113020539482,302259497341767517918794331,241814238730091270764696156,461828554846790343225610845,30506011840789780320504639868670558,2416716485041508486718147039839,37339633152170875228769,24015403004543193405155310282773092,3723878399419406482655862362725,309522645737434884140307046,295005647150053944082469480,295005647150053973879329385,116241764970,295005647150034184015811179,34831632655246777520750,696981373615926283982748220930853237166705,111949288050,2416744296976998197031158059635,658865096222756314780510634852445407810171,3723878399124258614864468775551,32470161148251430589057,454574999821002989960434307,37192743583977506771590,37192743713720954688137,295009779797226827866051210,696981374102783361978372380764608531010188,29938104371886057809117016161915539,696978714916565614411619260651752140182166,37487062844420294120090,85080409535713575534448343484636205723,36601258895891119215261,26861378024972473799327,20284846164662158320711406885868194,23909718829193849737892,83086161844304760257265753474571834023,33059484033738884518569,3773371812585659403318149386927,2476113429001218344082526769840,285340882123624405648413365,16772098722737419833344466591986353492928369334,4540129834176254648,23909772878986988360377,32321614270791040504507,3763491271455481050852513190589,3763492480381300700669818606275,256314707179050564649095876,37191554706249824998086,34240472037204135482056,3763492480676610709047746138825,37486702611429177889483,27451565702741574980301,470287197922664710911759055,3763492480381246595901639004880,459410703171527897864082130,276870726549887653323346644,220046932590523719081038549,33060384698677232177879,249915471938316951766028972818897244888,3773396000105323967916474634969,85080734133505069652937873131429991132,276872497779647279658537695,10385831803405642649062245852812005,1911609144309572045044376441574,304684728561435138729612007,2515784337298990773605037183721,2377115705658083175946608382698,2377097571032919193560605725419,2377133843235266642089476821740,308312538371300049725100781,278084522940498861035819758,2377115705658155273133265457903,2387030109256474003178350383856,2515764992124405432542895477489,2278072040624486938961631711986,2387030107042288224993598444277,3644650234838908650420291539703,30108185147923100734200,32174472685761461818105,34535655966782998516474,33945288098829181195003,33945288098829449794300,34535439789602838221565,34535655966783267246846,34535655962384952005375,29517817271173190390528,31584104809011551474433,24795162540335207420674,29517529023204852634371,29517817253581004346116,25385530408289024742149,30108185147923906335494,33945288085635041661703,31436639013189729227528,285340291935891636538872586,340930363327552033328272139,442485446296811935570006796,336094070185633119124132621,324003335781555780356018958,355439244482743809409618703,285340291935918021595534097,308303831273901293110203154,305885389230775280165753620,1257898213499540007081870234389,1257898213499503969488221246230,3723878398533908730530352501527,3109856503562975099229216084760,30911660032861337989466484223644441,35049271596843900279592537636475674,454574852247050402700890908,10385831787687244639828752843969315,493256788495342665231176484,493257378863210619048629029,4090301396164705704361229620007,4209143638755366494641562391337,4129915477421837873158001595179,113023030060,106578547501,106579530542,484794898125908214825685808,489619974782594029768020786,109800559411,109799248692,109798921013,109798986550,109799183159,109799707448,282920816586825336115368761,282920816586825333967885114,282920816586825330209788731,282920816586825338262852412,282920816586825332357272381,282920816586825332894143294,282920816586825340410336063,282920816586825330746659648,34536232493508948857665,2317687329479273195238503945026,2317694585100622553639691162435,2456355958758781290726582588228,2495970040015913459524428305221,2317687329479273155656084755271,30255578934535570723656,34682797512225863111497,4863988760683451212,4863953572553265999,26861594193359493862226,2416677798529620899475105157972,1802651074201737337725053768536,24795342688717003559773,1733320387077744306186111587167,291385954105665107338072928,2416750342639167902335458448226,285340734711818994744169315,20528116214689959633060669886763876,2060145022143449308805405610853,3819512132756706153,2416735833167861145145346495338,4576066273292424046,2476144861072528324441068770161,37488252071820866032499,2317670402009041363447322448756,20447046011897116604632826269274998,220051213280179667255104375,30831778316589461103425851427263354,85080734133505068915752721102109676413,37192960029468036305791,256319134397610653358265216,249913038346299138246847887147439756163,167502525477800362327216208234809529222,155537688445777277236316439441303081864,460619628919076135833965449,696981374102832883205835612903788915725196,302259940045597691345867663,302267467019820483630142353,2357271183311054189456251098003,2179007819572222628763344966548,220050179325580278501151637,696973397598874853089400212283006481109911,3773396000105323967916475683737,3723878398533872701730917553050,2416739461273719753907621893021,5709671412662073875523515135925491547635225502,27156778182317086839712,268409573888093161519682466,208703562655710747403531915383343485860,28558900523671824005096053687489445,478748793378407555699512230,2495977296375096620248313238440,156867889997223168094252719378936828842,2476164203885642158507327034283,2525624985795799388758018593710,2129510768264001333967905723314,1802648656350098108466704290739,308309292086678227889591220,2476109802223759500195002422197,169496610900009478621819733398745977782,1388516236492808304884934251011050584085433,308312391481982578569745338,162184964348604984166547556927038165947,2337456890013122228009368130493,3733781919438559667073521161150,264782796933714012697236416,308303831273901288814613441,295012731564508993519981506,2456291877425353621063954338755,34978377824552296485828,411048357058066173695497158,10081102089497745888994292011682977041264350152,34481304688683962324103683634533321,101209117645,2535573237251068093547833758670,2179022327420179975438831588304,304684285551311819914482641,28883300214535773545715035251446738,3723878398533656513547049145299,24015571418791378763220315990954965,24339961177118137820708011818652631,84416120135610193865603353880189965272,304682365432396758633714649,3763492480381300674281539539934,29856974723800044570495395517993951,244588337076039802588686110220977738720,299846662153940440689710049,286549955535155433123288035,84415795537818699746357208496049624039,37783490024808610927593,32026574447605503366122,122302606976214152304122268360259015659,309522350535433726526886892,2535534551182082530049686672365,2337458098201018016701543388142,84415876746691321939933853713387918320,1377619889186025468461773578347266977764338,1285051119897362037173184425539148780868597,27599608148458812937207,3733781917667456045622029194233,2030447759089666167742744630266,2307797108824745428883355669500,18662045389796671400375771056509949,295011108088942715088802814,696982703574217585785151376724111201670143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 705150643556144012100094381391761774587838831226266905311876568817122362772444482243136073947126329683431313886069701984755005912098610056132822126742441999082998679233853137688873629111936333970540679302770581332282294272837941039584399865058869319444909316180051253885362567394299030857617268581733752974612333838880905597443664229228461173949081353230649807118362974850904190487105516102108549759170617581138816827121677289380302674670959930092175992803642104155678687445671825450158518559904066208975194135172826291063913080460992064055156465807796828346282182323687370485692039094225858246541444139697727542619763694023904004312204868836785502716427898656380815319468144327825603691779494498590023043350751875353180181675335725933613832118663600871831121234149731573807158546198295399241142899258262155447075166750644309937242928854850400377373156661393538554684322704404042672303243098597370483733902875471225126802363954445562064046321481465899274213257541173346053062881186757179189821911400420908145958878282832528153392372869181671724379792535475354366184930953601799822262477075500534694907721803749442190170362970895088760581630330625395951922032837120642463856765305467956839341376338648512201266642512122381486977392267916030825971581257464235129164523998600936714414047795792278468942359332715898896099754537177981354718862635348899007877670115341171998998568669847174988178956675644223564970697319564146785164939228885871950351137114490100632483231708830060496931034809854683242982152317339200822656892526540932437946434320896241015333866586612817397119375663001595173337636519439569910183576284185340671498487306646025522676940668082721465540983147404591028148232280372723479173656078734642699880563062788900250069260588315570167625581909338091927315929999552972612310943468356632891140920037035426469627951825018006697894199391238668340310691906020576158754488692863057948311952505272380402346352168421894528767691475349429120678077886086900377985750877055765706030080977619479262158367148321173598195265173034836035753767858510341107168841075028669562179700239994049588711583192890243161810387136443494933903770685346400195101712413907726674840680818388725636224202926566410877232760184463430592607762361241638481324824446746703245851198934600457746966969863808208002072213813957184872173812100282480330829002965174276245620745288341412356014084006097434383239779006227868715447428805736204751446216129730230535706824945826857061870603677990004029801455329458235213631389657654779306783029569054821703320388576470677868343509831234854001010689083795200324025004258403980501517510564947594372667416329708037038091262923560087129325785137379434255052846924693722500253527786576256837824748230443493471238065151705016219896984903550741789376318411917964560758116917618189185753732912092877285865415639611419653421738566472570680332077142393123126265112715614253478194273851990154978071057885434834736450959235871494099428990518013271298302955105087125056716974191421386398508570849423948266826012202248904481513481314476114129312805608432906695811566590913972181791822253829717002586510843922361362744044601594600988493692829883561525894689845943819783315648400807220541789598395419395661575090725197778265571965709671217849464157719512455804733465936143985713368151498343901881788025279885825817581427298574078343620875873923913799818375853176545333634176003689608391441395682513357482901618928451033821569577893455412087789802239627451751587696391928793646063375388280596122643221337359014432444484462123288073821563662824423992248371860123950741911637152731715853416778774501572752876450342674210253481856223145415135064916110672666923070154834121749799144034024460635234364360442393951792650371634500535207403807645245041718699694317531523591965294711849592766277339748010894659025807661379582880287105861101148130269116905022781570685549862653449371470308088570077874682206589546655802236979348531956871871718866403591458973605158973281971382344158587647222056929926427160343742771915692476875164002356695664212)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080896432399607344587011642351162368,275661947511497510402855937,37045314008291889779715,295012731672674566862410757,29856974723800044570495395249558534,270826244232986211777188871,3763604910925408868345193042952,1328615238961551985239942905657546675786761,2416724951802412899960487547915,20365995605281247586097345128961040,15173045020098098819350955460072470,2317670401270757264935175787545,34831632655242214118427,19311062657428357257328349210711068,32764840562511371801633,20690504250582622887026122622178339,20447154954256206821151155791467559,309522645467170511610942504,158197361104602996403881832455363662894,696981374102832883206426034821534257517615,696981374102832883207163850541287111136305,28042438110221288936503,11419370057883928557015418173026235303224349755,27156489905753658496062,227305653569578170133058623,227305653569584767202825280,2476166622032429292946103637058,1361289658887129437629985938505068908844102,14929656121781454110424799922885705,1285060426603059688532028894389884639974474,3763492480381156550297638573131,285334978570979689565918285,19230042004891512886192237203625038,696978714916545798906591495885681783772241,461828554846816746537981011,275668145689535280325760084,2357324384901914691888170341461,2287990063768852693607158781015,20690514167402745472228194331530328,4209143638755366494642367698009,30506001937269466199600823354561626,29856964820279730287453196325000284,24339961175909212001093382643946589,28883300220580402643788181124977758,36602375944750834127968,309522645232919560387007586,2535573237251068093545686471779,2535573237251032038360120005732,273244834714925284021343333,31289353326164872172646,37634727000958949561448,3763488853161210035830299432043,10304672454430092956116870290117740,2535592580064145890017490769005,15416493386690639870343116580033650,1393949454384046702458182204003189425640563,261155133526676654541411445,2535534551182010465858578977910,2515784337298990668047894385783,1393966071437894677935985523730891486729341,85080896432399606900892277393736373374,658865096222845462188230499495441822291071,30831778246471320627713809648096387,257528946742000473762337925,274454203490631046900323463,1393964741398543099840680431093891680900232,10142413177601617588666006243120268,2377133843235320685285005268111,36602447894566155883666,309513494747086293048267923,577178715886279451109385750502753301632149,270830820106540948193809559,19797493857452180447155474391045276,276872497851704879334331549,15659902110184014156994529723323551,696981374102783336583550101968689448752292,32617194543530491057317,400258473071784,2515764992124333304572865615017,170161711735163211440084941113539630252,1802636566058884298466207143086,1802636566206458246636898227375,2535609513438380704522493203632,2535609513438380717724418380979,20528116209848500105570886387373236,23041778062448813709110373809427637,23041728506159402168703226862933175,3819512132757787832,2535592584787124941598610724026,23041728536384761556596974963692731,302264220284781517201020092,35049241881443712377145271124759741,615300976753017211059428764651775691265215,285334093019179959473771712,718433657341229007581620692726133131734822098745103554,30830500685096632955841576960922819,36159095574643086365895,295005647204103770776638664,284125314881608709078586571,2337449635720280714297320445132,257528356446190115056555213,85080896432399606901774991719746802897,227304768017763046341252307,3723878398533872664338930373845,3367337155682124784364033807575,3723878398533818623342425707736,10142403270453787094221273487938777,696981374021653723560518189300762537137371,34387757689040325973212,478752777568851908727477471,2416692306082340262380816700640,33060384775652712027365,27894846130026611872999,1388518230496991906639430156033233550906601,2525689059306924797475139556586,11151723001881974784559180582499017573065757935,1990830052235756898354532095217,243021246520722781740602611,2047364698541441415172483304642159219184885,10385831803404314033131170755810622,25475914801685945668672159140975935,253908023169185270478725872963636598137,233348511491954676949620091,1911609144309572031850236908924,85080734004727865674042408792043951485,299842088370339622551819647,411053226980487224038823298,76513318275,34156845574283226654767691946825101,196735561181581219042491285537764316562,276871759855834540557342099,2535609505025548419637296731540,33797912333214169732502,1393966069733706768296149949383801063544229,2535534551182010439466004026791,2060165573882382757501375616425,251485055405562098671293866,92085665628290557839690120516523321553295796540843,3644784427818549221708359275948,8386082106241005575766353622873513864410600887,33797822254624552359353,276871759909884328860095930,295005647150023189973276092,625363248862177752031207093051114491096197287082891502167722694088,2069142769780992557964132143445694497592781,37634727000954654070226,1852178349983848807133800502741,2515784337298918610454930200022,299840317068524611945895383,304676020346983128644851161,227305210955804592599897563,1911606725867474862646596965853,247857539806734889492551135,9244743501107886287295524361774664081632241755830385645027,37192960029470452225509,680645826161727554313344410589044968658408,26861720371111921391081,3549205980934084074,3927605124642084331,281713661888828962607142381,29518339688731844580846,33649959941898096776687,37635411574486292731376,31436639006588096058867,309522645467177113512547828,1802636564730628653166572017141,459410703171512495842432502,308303831273890294772241911,276876482798848542256010744,295004614078322860752016889,264782501767774642820322810,513811036672437910421018107,233347625940143951204357628,308311652477198167364376063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17266719865145432738624194486454035316025710801417287930175742778929673197214511663203802181893372997429336051361386427401280332272957826967066534121959249276752189407733983316316638355126583358852917687288109204514359142008447223127253803945803952057522382175783556960956480225115190890986124032842117844609266268778327104075049092682349600498770238663218682464522552650797818088491538647402404832587644890698010493023794580499516243486922808337782408632051702087816084681757527346457284585895079354243251969306546350344846513561256915858809960216554103445224713462324414797614800151767377047175130644353564391541055647282576633479935408182682535224875844457801029153765144243230041724404274167459992315085126514131411562067823239610888260044501041191402422742048101663897255055829188451766821484248638085445713608309459569674635653946936627281956900561202361556952133615691986460542424827992790551354274625210662678201044021240486031449952338831951748981047332180520544305930483881247761755484065354469843259737857062756883272497033262310156701578553888512624361753393926267187017497938616937732430421395484792160101212878087458234365539645221458217571349432178263792341195647180065266734166204982970137723421050845960847722683090519153466864392528221765767952533737156954116875634951900858817735671172644057932982083810159027984408246610447548853540242805445598176232147777311795751451824025078361661525484570951425606376590366647000309706920826148055871541359099950616196282905562596031556495816337110340967843335733685192434461769598937227573778951421622217016792214913095199596567515131807572413866335211265457147341541781437775599668294474715618833468186587913109744590935680356483167777924194727287139593784391379135209214560022900938797899542403902748314754239785083478584516601017020450845399762883508569624161227405455384401251801263863896823206294994706083184722225395660617977288771295553778477474312416381202644886987460479420547073502761889753278792493296273709735862792992562569969925182993683923168511346221544550990842972097841222968525587464254384105226969508196414518577820212108023355297198729105199528186696368058917516238275431448067922259962360406792812144109761234617981574249496914933243979503495234771353244724920350640465244777871772362017214169670119384784286981360271658930534531496589635299503251447321977101195013011180000017317610840189614140396362431432080080994901965064845651535457899975907077504732590046830158732604422120857912128226851552811197421306458044786588124535035574874430847968677967151257994071282200253326902098027773874869385758417552716671548196601855967134559864806377144693823344453744763305896936070410652006058115199153854432749780618328650002427978041977062151281284251381443244536280828523459589938807954776440779957335973369367874289426079094045671395167330521259145301809875516202438497173325088991858375989137558726622104643328081866994937583276687000723885714109467281684703751407195047315636609032341848066862284077398310742163312128321168040935507158701156729629041396192804704009453768785956240446173802106393625373939803916617100783759685415509145113607980279548056777026660227971467130541607269071819689101508554013931910422792087465066973437504433616631485880582178508034730919743167255590231027160691488626024507546776294762814494479996417035850850980376866666388409373305740275414421621254886091428788477834725250477984857518837577034560152368746407135124994337636768339270069070813856325017305793842236566049872913287362550877904620278519428176162127700261223210263128535619793024860494250644)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [251485055405562098671162882,1238086335987392001253194372611,2931588307957733810748174931460,169496610751428861677513005044418156037,2486073775323033812326495163910,3525793483957514632296224036359,1881896165367509749794790807048,3723877189607999037300553324041,3525804362518949643505245525516,170161873895369779399718856000079074829,162181069680249471591765254589181007374,3367348035571725408464978875919,3783298311641415384663353431568,3763488853161210071018967537169,10304702164991035805239073043879442,10142403270453049909069244167624211,29856964834787577992600490628912660,10304702164991478743359784409110037,10304702164991035931339861804750361,85080896363065285472934564519535351322,80427868161551126159978609706995717659,85080409535713575534448336886492698140,83086648750910034172654521025814074909,85080734143412215417198796830121137694,80427462463825733600299865420486710815,70456386216586847059251190246918002208,249922448552422045979533735536020297249,169496854308714830139764693340192052770,252580904514281318110729845164036494883,37339633152170874705456,696982703574217560389443564147258583029299,19797493857452180447151076344534587,226095842306254599969642044,10884048715314325628372677193788060953799759424,2268132247813176961412035647041,2268126203183844676891448120898,29856974723800044516414816594990659,2505820363018980639805076608580,1383067065512405383348055494694317602838086,1393964742534457030535913208836696082945608,249913362567718171992340805548128900681,2535609513881102575485661976138,31584104815608889841227,18012899311112706976300097765578317,32174472685761461982800,79660136102766636232016851485487658427863879325268,9902565447515928530376790360522188811409233496,229723652998932800272766553,284121477454383237738665563,24340129601038615233457584094713437,696982703574088819461061451322750323267170,1393946128717512622939374807861645120640612,2139382856949714265776266057318,220049293773888312896591463,253902993706008952314042989545632241257,2169090997237001053907688560235,2515784337299044816800565630572,430393531643407235837728367,19797890041790804217986280237176434,156867889997223168094252725978422515316,155537363630091408585397917617527395958,2337464144601003531920529036919,2535534550739288608085522749049,1822466577016127052733388953210,144236167198785152926213627305126467197,253901135869125508853241472,680641838234351290371258073467804696745601,2535609505025620470633995998850,1842265156787323341012868404867,2505823989943959364494886540933,285340734711847580704872070,299849025319003227543574151,24421288964529243791253746905585295,1306833179064180500348644995539117239113362,11419370053892349831968428882826561727458121370,308308849382854663074551451,103776518815936970660737555431400543907329833080478,3763488851832612035582506210976,309522645611292308568741537,309522350535486500937537187,309522350535400735809115813,3763492480381246611295070230182,3763488851832612105955277444775,227304768017760847317997224,2387025266911683102404143879849,276871169560024181851690666,305885389230764286928852653,295005647258153567937762990,309522645737434879845340847,15254194488524990819308924599703221,2505877187107259009061049013945,16771543445724932110229322492923101266637952700,249913038346335406021436295220249171646,1230603282409392808715123536582394655741631,2505873560772521987742344353472,3773394791769709966293831423688,2535609513438380717723344639689,84416120086088964778120943507185505995,227305653569578170133157580,10385851605610567035968202602878670,766340952447862637679229393916854755099464546982434516,1911606725424771032469948110549,2535573237251068093547028453078,257529684737870812538509015,2535534550739288608089818240729,276871759909884336914470618,2416716485631804297076852037339,2030448969196167534465169659613,2030447760270347919835995936481,233350430349677100989060834,2535573237251068093545686472419,1911609144309427916661892880101,1023691663359497749737934586297354733590247,30830500685095895032000235791357672,227304768089831635495458537,309522645521213707139389162,3763488853161210035821708482283,309522350535468915193943788,2535534551181866324276317558509,1911609144309518004047871514350,170161873905246702903356607178482751218,2535534551182082523448321283827,1257898213499792219662293145333,459410260377623521054332663,309522350427345129734838009,276871169560024183193868026,126291426917164452625350996674257557243,1802636565173440598321848325884,2347411190672173416840563463933,20446986576275352554993131917612801,17850382531872038398223483368838916,14767386937803820587332659037542150,220051213172135061398165256,1377607923699807780424725137978157438801675,275668145617477685215926028,34683914569881133913869,295010370147117773816502036,19797969284462789789188843414656789,275661947511479904526178070,28883349732136901950712539292800797,84415795567535306647334745246839346976,2535609505025620477231066158881,1274163412491412243841101056517070502172452,8386071204580438029779190103712302338603161381,28042221911050895464231,10705642750403578650400452228308561683906500394,22717170368644487329777069427562291,284124281611710407660214069,309522350283265124152547128,990970050079479301606182272353051282118457,3852689434724879246971749144378,4011145759753407922158837045051,4040856328371111521696307943228,3922014084599715015305992017725,3971531686171130226301956986686,4050759841010540090955609020223,3931917597239143584565293094720,990972708859989429932058085208844562208577,990972709833663945243910389796644459845443,625363248862348363348201029810842678297855736376610495632668497733,144702667954716774019911625444061697179171377026886,20771693301651321867416844185048903,295009779797226828402890569,22717794255363224567140947824514890,1393964741398543099840680431093887117498188,3723877189607782855722345994061,295006385145924310243317596,183777976978065778931406685,2337464143567985852795798984542,19797543379889602768805351981324134,299840317266700586930935656,50825497298451912251333203796464592148529281928386773467305861,1897366487754882774002926646568902664822233409415264944002321909698747005746321407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1715916130276361265431319537302367343601275645750864845938287211432242239555107298601113532293454589332936278550555387002503348210131621440049400434982444185331227113724207370595528484860742087978315503015672759033125973157334498357179049674331840746552887394382539705440769133057114505717628431858551892458269653495681396933278224515004479949420778332194394697037990552096261675847540051553430902502539372255138578089886847834031111411317328927545482485418767739748181880510350123283663260320025966549209878153371574318649468834128561141821983426225645951284482602196341865643672042077937943092730910329624274060332886500140951587758313890545479049405463317630114163318857579510131074619455097690751263355479250070542090311403227426071205536303337232214998647502396447085949600188608811957518782192941090220124675818036871220598815287279718501691136069559966851764323040536085822795368948970570591564280998090154721512971847177767869496983475066257208602137232365837138881309326808940398804087089345100329869587627637486125339972677033158889101729686556997117536993679397443470712944040619644974847899559040071112590530871610970681410698441006558937359311233075714879520477738961566277244498777660360772729755644932979106462312379451589229314278473729204326005977502908548165983475784266934532526050031191441186541499544258596757993368524795018007176743239497841789616476206183305771977196647138748213871993109117930421885655795301295113618188543913193161893365051643354390273636560749759936556062207334003316432270271867802198148027736177519755758493398182974157833070447129282401554604069894090904257441985338689958575724544806444228555323164672642434831116335947751113096429230279821929738407765724099253362260653853751807314748777679790630693025384176913096241988683630217473484336622001196630325173740492075540187136957958362930348787984992667356140815580929355897858354000020927862134118348116877972214637828283597869942020838025550033045121690554678226125170815768698373512944615138816837759945749515621842025969307509613025954602639740411770800936947080444756218397936056965970126498800182386721005284119000261257501900248458791384988452657420286203174922198859828831478253647012844063597695209009776362172394106188065254421850779687762204275513694614985598258310651162704447725941446143079024728347962063781679339532867972000788019088042365222259148184320944364683539122757082905652406486536945727480168721885772528804107463390798467674349655332982720349540118322344201087159207598238519167496116658174200976922639876957134647919265518259589799424398847145623074087302110422394931216477653011026898648861372550177409286341506106020842531275747207672086574497241753828287951178406709103733356789404377175944972168500325607852716933368614324416558976932192937516666646041527759244114720437557217617826365980491906237561977357750332563119267170095483358268794059714539925329871632650664788044881996796444207263571045781520592153446260471324845078084634114583055332720899293314185750746175415825394766909519270389419162982330657430235218246487797966035941057002149398413451060471567365721682119629623769567428324976250085542171402211058638543351417952419567619510419655742422531194787918391330485089696786819023135933022565460851124955327924964416643248182130019933470470921779430320534089546126979547829226917674939499985758461197587667599670960770907961068189253521585941167515743152677206048714263207664448725034886225326701621533971027729224039570254808678145487199518255014131755680809623523003577298282415234319860195585556674624588626021373362009189321364709069738)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24015492194255641885658020816918533,295005647258153567938287638,3367337155829698736953710188578,2208736510122649265711853344804,227304768017763045266855977,1388477019642077752463976083285665977669674,3218864134610764546223397541932,1911606726310214734813867055160,31732093114755835893827,154873641998784673253445407607472461893,162184315222353895374032518914072778824,3549170796561995849,2535609509748563508813944887371,11419359169512394990961274782758392871406737493,2198841456863986158979483736150,1285058431381535303246676735660538881316951,155537525938885841288673939251384752216,309522645611279106643564633,37192671561571064387680,37193104116044648716386,93547479519631654614088041470334988557776313260135,11419310155558386279198849672664795923077011565,10527204125030692258811785823924259755285747830,257528946742000473761552505,295010370093037186571704465,3763492480381300654490329716889,233954513050324844248396358249540524187,1916611200999409928014089363216950677477534,1524613894542321079981247211881984634558626,11419370053230332051837135148267735119285655720,2416677798529620899475105618092,233350725497602075847039149,233350430349677102063458479,1393966070950968268045639824906243744143536,37767507208925609188441095231647710891267475058301415850711227,162181475368055625882215790728899729604,1197918893760694118541687762760823757019421,1023690334131888251684409828345129894582564,169492229305257371819571281010205923666,2525631029539363665576119408980,162180582872692704464125499089056635222,1001912262649067040732400818823764259838298,2456330566888990515666221799844,31436566948994058131879,26714002281350650698152,144901268014102835470890397018098178473,93547479519628995833122290756626742531345499232682,28558900509164714169720502517012908,2535609505025404297851882609069,29856974723800044570495393638947246,4463010184562937801749191199506973594485893926153240123837,2693927995832334109570003900862,579274657343784501690655370805927760746330578144090486994442525121,29856945013239101721368796059965890,2535534551182082530045391182287,3763488853161210035821440047568,742366110422038637253191648981510710993853306435836372,156867484309427893250410680781767383509,170161873875532513116779093466077174230,257527913670236370182445527,89162127103056940650385203034150339575330002115039,3931917597977373708051632232929,1034579368331855534931004816516127762618854,706468342811914708940537683585944373409458975695116781,2079934112619932703194905926275890266446320,231611567839718433709698577703202307856721387995770089791001653480963876526591]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 138128157264379654676518019653370981560765494450351824176206959411011794893466138705315467636537399166760033034683464532043816148455400238078300244397011017626608687576073731190101212411551092870988466083989245361999640876760685524129432681571258401358597915986212263379532910462528852794215771484781047126755138212570351641717852759848912865714427622553877563451946502387022170343876887501757741145191458081682799795612718082874355126890518056266825404004881583986807126100119335829512428205567207444589544323587104344826584187303895557603782625231743378068583866977572924204945455787761703977517206219530938426933494993317758472039621327666775439076813330173648333582713074397849920009433040172619579805117155785352336696204989958064643060591582712734064231377499722512068797443574609789750214201059452262055694375289787793316736602152897037538125569799477335956959926271843522939478497879206376525907669681671302085810401985219305390122753216230094457475621014914988287920328953085790122723404752642852600692894530059816552314928631926354439024364276696432240416869242056660007155735677643085603671480631410268194451958657786490306081858638737741328700058088384211542487359794863774617779077139490374156563633950469433695752926409637198387190426445150302615503569081655066102965843970984385896116222731978811009180518834742016837308927727540745754141953844442325977379424167654953845756069212425882356687976756464919883625669566630580225299851318228194014691998613093539169024384994320890906026996196480450570751008129418113067884879060670055667160650129116095550131912074591534363628810282408408577122827678014815551882750709960536344352435210498533016174252976469757999575078758224427083314563414406576527268371476237902721834838658396113404941483917302368659976792796319500432016353618327243721826820973909443527882029693702375433144092325811680870996143001592678479110926539412641002887791509447802460653928002807160005159879305570585338537941252689841377352628717760083993419635630957048148914538603284476966132887155890011466409478195113467916423620507039732644453933244345262933212926389371626252502357208809364099996564832875979315765384793885383582745366014783673070201646911536035513618783643058041511656220826993579800892717227090507519177506861210063112144008320179352320434282749788990138767976457051386420027098386959165553211478659299491730967119500139163948777506185483679868302457649537758814442432667273122311696167904210777572222372836987379565612832976226302520209198858892618281798750169078091827848099845157453551209089883184085503695664301315168372607185291521735115028367213118814720990479924394121537403971593691438175146922747758666843220911051683151190691680091856001787291122518400922459678404610919726034845891426599473390980142700592699210301082011702954041781618960194945675371551029133426641812112150154246914466526867871171572115826968049518770036315348165234142044823210442488224133915424780174515484081663370978038249911653768952700100223590217097901117937258003297449669308909771132072391379111960045956298692811146359213049496954749159579833430955720834489175065517424)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309513495017328662728186375,577745489576272340277573104048759171016128374550862399,17282643431280419404746526927559240,680645826161727560357973508662190842190561,233350430457776687796886242,6958660164372464163037967049844788556198714088,3644649027684030510063299107561,3525793483219698919139366247159,1350402617231190600583404881035552682679032,10437957562171061601983146912015370733758388986,67798417171256920748978227516539083516,259945322245334287285590781,1383075041854470606787066474462213326838526,544793008635380999930089800910441952594231960445000448,4107749086650342146,1802640193869360825875165813507,3783299521305122723869572930309,257528356446190115055901449,10304702164988673883398495185705739,2535609512109260266931011623694,307100217017585012958993167,140910500516138316243015288225541135120,1911609144309518004047603079975,459410260377588336681720616,1393961418328147541233269143588505218915113,147559967434228590875570129982128331564,20771574454571847300544948117412653,2535609509748077058486101318446,303468127941406178757712687,37635303532075701672754,17282435450100264290946792382208819,31436512846421143690036,1862055270683437321935680576309,275661948358191832534555446,11419359169509879972170421975625823412247272248,11419359169512800639153347816166871816432458553,11419359169511827083492372535986522348370729786,11419359169512313861322860176076697082401594171,37339525052583531092797,2317695794468767654302621309758,2505873560772521853590650624831,27747164064665387047744,28485033816619727231809,34831578539479455079234,247857392611126455057881923,2535609513880147698007128185668,2535609513881066546688106076997,309513495017302269079624518,295004613916182279050861383,2931588309728621241824291494729,20771713123199060376950009720838987,15416433952269241792575318232865612,10385792179652536075982462998846285,10142413177599551355144972179086158,10304702164991035048625535794322255,10142403264405468647333385704086353,30994017786378045936772819428776786,1208809258729971744430760542055930711972691,1285059097293785676124485574209504362044244,35049241881443711800614141754645333,84416120135587216452368126997285968726,85080896432375420562882314983457561431,9724137707857255399416119566099567678643182424,11419359169508906307569513131668471668784438105,37339687182169042688859,6277859094313879637536891090106598900875081007483879889757,14767386941431188432074290709076831,1257898212762012445133373872993,155537363788557408267164521002075626339,10142324030199653918879105344379749,4463010185294937658153057316024758804790119979715404176231,295005499630151183516179304,8207665255620913769145666284536660961782405999,1393966071032216787391267462269441605835652,309519988901836724865342342,2079974654236152579451087620781940227644305,1197918893760694111286804679339191447722901,9813378804264725030970786666796193331702274967,9220259514435010673077592460849969969118437659975756749725,1536052456326495815645240785419703757020263108883839367264588219872540537731137460813981064191]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 284813830979099527496377535639642122650269476717283953490943724782885127731417728188588060726616018328062876971622818580935391802651170447211441972410537769714212631637654748012999727032723551219686528997109375435970800662639689913475795715969396473748137133392362480188043499851519896393033872643516928087858696974543826721352991548748888509057719009840819651111378431490366801115215329109847053479606758051123239995627211877292869979737075742689211640589034540760057508066930459640646077599716837928672822488499050300039996521686013136256141090927249393578024315786761533510884269570746921863843017605226800570552039243102014545051702982254512792976138620078567688458108161314236857153583304887560222617340891148354634574584398836963363717142131624703442493344089159266544870874857862538536594011940275034621860787376257959088575804415090344264048903102296129862895401180543902089183067764984770379258388597728156179156789015215672323107181117774251154431851488654343229799115235566546963254744064948448311667769689282248663900301229522031593804261393381180731571098808011238245720614328806047539797214266593865745429650572919758737120253250595575764939239389014120703601712702767193409533073189709836980975023495460852023455240365215874877130227222673562364167339641498474439902886361402286032039540597719952660805103049118365016021685083706451565780909243676834874153782740183845838298321437430940319714094054364761703156956506159409627073298207533900132833172673133386141111040390183867064691714743116745549258935986332688339241211193512359773504851859373892347377519606258792332553312504632129875962313396011280084970071552421128078068910071985403572913803942896419431418481587892846980569343604442274724844416534445219980810605537450426150331058606864481656643108161495767728532515498374363695783769317877083524174176081921760020128521745955395732443690986735253592865387644368474427999237226027323281991712688321535871553432126436801347427740860519510570426566153529841125280119565310017658622942842011573336075975264480417222799113329665218634378968837258102312386773230831512249200326457316123800009071366664924279441295674599297555247641682585491660897666337145185711050745268284256007060390268861322478095659348585896241969335109201474989349388443101244151889576271521405696021741862895752266813281857062704727843630223122985300379390087720654052971243408834174121286440074437697484908298237412449587991112375118315916534870337780867406955318517250310313636297523964023066709625796005032909159941982401167370609446987279714396727272154547964796244912542175776639963635840081184389320382707717065852315236639496086316533598592319832607572098391524706001687456981286744390000419103246999591320167846332013587879380612283698366112334989137967525246304543663920382047710984487314772715019968594557997663911881131811986223181462299103097835713561194643155728181701283194482761326148105416991873234906997045689809773176033345598839518756508702612086891803990200839365166267566972205128475392879086223466083939738112620950624942103743445563782888007735934025519530668240818132831637268245704990913475878407350781768)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766340951867732882458393758877200785721192238599052320,5709671412662073875523514545125216457207618724,1383028513032412527303765356652092131581171,93547479476068864290937742146811303899530872429823,16414589965081369061173678115451900986759257347,155536227834960644720456280969156697350,10705577402894659144319129603292022846936259852,170161873865671311404612866411947826450,307094018965619447447624979,270825064271948609182178582,562781174445494704462077008937310549390004457127484699,1023690333726329193715156037872168751275296,10705648194920556731583320207294074860261285153,4468072241212071203,249914985616113687513409904506409000229,2047303561842684755108614097231221586861352,286550102550648480237821230,2476177510334555939558418128175,2179031999269656954806230359346,37488251812315718524212,299846662153944840078630197,1862080658273259230326254083386,299840464750552572864699734,299836627053095747364756936,11419331910364890312471495095858744242172796362,157532098346906628035911630941778025934,2179007819572727036320462282191,36602375751213432479184,5122969120923778057460101269397779352071571278543292407248755227827669,29856974740725743986942751649832407,155536227834967902260285081408400727513,696982703330828668123036808334367241248219,93547434918107357532855734646064881408775026318842,1290479021282285284525048823193736869355007]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 47385182971215188281495990027516359206514759214046322577491812411073837829325660882006434745086924491365580697256976968373708203822650575572018759707754016745484274045093973990502042912848952990163428425579808529915287997573210735790138496687016727535112975083562915698272256761244513984333485995161312948524521398952727201811803131542178466555094132756797623755395759651817930535099283029342488192274165743769418104660479882465933021811570451721057845098369635835278050375240105791384979932825612096437968588110190181421346416207856092670371541785925857348891490467726752216850426744900080548526903720297926123666987367869898256062747070225644893262258405451919540190805359904635234989335776923446565304012306546684438148855261889707604759445620468734435109681427915577987969721422782245676347795818585230829006639222023853544815093046052922803100303844595130779721294887648242965669489882958546380981603320330158124769654524527359462326752232566980553315756220120710941644090677062006507876211711356189838369933165693149608811380278007363911143127093918195756409032187307757682680436414861089462645376181074845543204257687464064926384823262858328850813381583286595998770550492396360590449665303586484962005339271617121048661205926623193505019508325820156723984411728744421887717573256872194314172406983827210950124811416412932390354999550974457516624199439381687821012263141824524090325606796312380517861898249809847089577090999376340942846499049752894603736044699559883843133267678137359198499097976856564047753174529643095779808799332557884636515156242283721571449189019499479324570218324051525566555010651791377079631188246734247760415797723697443968636046271659552532128911712388793162147083093990364913594237448833078981025628995011097320578184413730125494707454892194433136006344826164387019450642949207099047439440739998626946550181154083373342904679452296343904105679721344602618352219046902082625719253721785446954882817021768118170420510252626179258763241910552665034361166627382369162982459317028300504620742710935457299511756147354879649346992420864593333699910279638185365882568381663230179395306450358086926726221620948300562374152177894351663304497805269640089859645565620279858916063076822820739970560569789022686837654376382455646119189675582459677439104607878609297036685913239152089549430383278505762878489017659361956317238346837820770573713013395524104396335164545025454694107278984080789474347557093763355122159261602658559333717078419624237290064381579822572128168224066372183856879977199911411205908269696294742961540705025841637210070398117962586341547920651261854892307166854447664570062591273029012417129235762301216602136029230574945085849698171341129570907756869089761911017548225379508688649448915503882285992393788801007019268848669992717191902700501294388787001884928571658388674063744026635121421251593557906077376416367933063522319851071268822158783104957798317951637627054623127903176337315431318034150046836045612077952190079891147877541)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350535431527503634077,309522350427358332196888296,30586745294861335454268602926538473,233957758542908038501125959753068191469,15700944332681538027610012580234675823750160113,2003734126596846772955166462402733783949075,2535609505025620488226182307611,170161305522395526058547125691807899427,14006403423132898435764934128416279280176996136,3723878398533872721526152503082,46934328723971435656021221014051349812785976486012026514011213299290611507,1911609144309572031849968475956,10884010600364537782191946217299232210598698814,180784176036588914836150370941794525002,22068380863840977474162800867188557,147561995675193791893482961208871526224,83085918346412105287718057150018789209,577178715886418113692707796806582042566490,276871759909884330202275675,10385851615281973592885236000530268,120973865441315638252961799672289468254,168826722782241860987972361317300739935,46773628196190831613618548605131235832588294102888,408131134310217776003991659399160746459435860221765764669754482541,1372178030014690700431265479841058195185523,1001911596980225380468667250389038479318901,18337061322322750949003164958302076,2159197151871067814095174737791,167502200929480525285523491353893478335,51428099077037732026308680423926947690082685388141656400404475,304684285605361614123311100,11240866079686022160759220707562927277313138685,1383072378205488837687372434474842019536894,141577711207221365071436151804581847039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 149890414573353259143530835529555046128749380683180800458797699755964199331331692180186206640856450508543745266569260787649099248606280596974259041988926558441108905400272750070201261611041174329372062206695527289472199388943936678510723673231475816052220754996859766639034086067974548034078461267527632384375694271560368391156762222605820269429151210941992238141089730709504023591645797290111810141417496074932808769754402363566884924102164642237338232845390488019524837959604836435327831981439347392447312950787569843747443406718755195155354465032656219688063791026473869712114896192525208531368848906357083508460979713998026763696354383758847806634560433939833557664030565361589718397998968559248490499665786482035695043283978685499567219414062339085534605676177976950855460953880811007520125321879717425194813210444222991646511898860119674626213891229975308130957816071249584370075357729374966228315406600594160554754448837622804345938558725877489869104901362598915468355476087106311430874480821111372870602640008873108994073486756504196785404166624704629815835358435650970052966324837296293088562419032190998911141064784612687036487890961906967238918353445930849818587292522934481141381273355127242565796566283774421780110612660401904157508338879818444945017229768508104715041603291213387371095039200985231088037998275981276233595989803674002277061349504398951611279510294616725872782564801753338918499307723560361499344915495333205621447051342119717059018601186096425055146132611713373554960918297298518343880285383480706365044048034000199763213584758357689348939205278545549966863916543379442022489711103387387847313817664394602296956453999899414034146511141300918820644265811605338862297740947583652896039730780578126306720029705601864597010723697841370447447857604143481886354205057390165926641681878333982931933258299898588010010557854405249094515402252592829317413926773704106717620095279496522750312819907567798709481869653053230495402136480506386051220843817392502777330037743973050510848902923764802705289018596541028836641262410232832784339505794429218254276730776959848982360216535021287461635089670383735567608703299627404801305241830155274872039801712251834499024148493260900926854951738826898438479508514080745515263630060828118038847104284870026651654988797912417559357642708897413780912536280273287458527187474337827276695529027546953090884804253042809660089662002457870399596956917151944854871214592191408296805223411840179116196806120373316809303948467858897774537532684010405961975271058380237414486026909680032102308132522925625049814962859555151981574067020788850780032337625570786564096855501157515564122742213592193958156568876556985216387772970893112679471794324825285835000694033822382224800505437049315256382559603718038153942111147892947373369098322727719976474024077756439937133038033821189118017206007303627038594022821652947023718130682942620693669489633636655395919745520029180390868811627760360)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [75534425541414666474730559010630528828150398504162117535080454,1897361961975546687217371535276422500472146815039388476456069296066099270386720890,25385530366486105661564,168826722782243069913791975946475446434,168832077417662213992942571801898852516,307104351340303661748002981,3451292826878363665612095386087792278594618503814098030855319195427021,168832077417662207056750508556395389140,295005647204103772118819065,295005056854223827994550523,20771713123199060304879221811945724,252573441568038000027763231499122254080,1911601889721474546360600404227,51428099080014810370929886129167191605854998463664946811707756,2971186666981141018193452114285,11062411117433208151414344444596575514402464118,1383072381612913844063028620911969246716284,1383075041854470610413843933306100850958717,939895361449779688318121679784259522047400567336280451,162184396411408589521477348556355543428,295006385127916516320354693,295005499630151179220853132,1911605516498951404646633873809,766338394106063082187103123965451507232693420193161620,154206107413159216345323129476991820195,11419331939608798655675396694081112479450735020,226095842198148417166549421,2069085621009077348776968584234575009325487,295005499630151179220656562,147561671156641343425593460808686707125,167502768866715606147261295601824965046,2003734126596846801971747586622256053952951,718439137972330886842468841161416415498694737499201976,16994409312328728294485027244633861645435150785,718443523547847454392939032523297046378745142137528770,92815345738940645356956929810717656588003187564998,19797969284462789194645507846349257,2515764992124387347768394064330,418003156484168824069482984124599575316087506189563626200787263958,1633476334599445428892840872560892434620889,82217585556684957195050692623353396080319391277534,11330128922255632287944244894724354527387361762,1361291651836667374627295466815746541363684,92816416381604513993501500559352405404999799742958,49017520359173125217197740776163079447761178885761055483175412,122303661740750168514241605513676726773,168832077417662207056750508556395389430,49821062953063762742785987473883294944028402030375585703961087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 315197083662369635011500808939517905943008290981667833209339933583793830361127592820102317601237055394999274534592665440195730043539949847208214843941471575136895584086816441948758875588267958950953306292997103297917881818427697206991663688288607968173282413549859341177917487148437470952835981107108625281312384827508156991304498090950801304785259645342009640150143274209472599990073230821460433201968750608762022229970837425132800396649801846186492555373407690493276601173103362548530139666126960826199940426504357646084652001891415461263176065306146823570304147836675221859832666057224070373044752192086753319209390309407533060189996093572582394668073477909606564953246113075657222602237254226889483879899907483290029155120834555899529456353467169833944921352951127489953401995059306901045835630084934219091630509148631029390651583710571729954690941586230288249297068422227049473685457159181260705394162513949278080075215284206178957352293286512639950141761938738556328765336277764521904746368517610699676746258405546452499593478176378061463530024639264629222415063988965705919751607616984741067200577466022511721567271351888300627809311812018840853125742875715583129391262690770973692247664522790730753324437337012509120622918989068611702516446972167361253119269807296072474183835924638904967181316001047016130414123132848068426134162019998657428278433032909644043289266852924793340382649146669220631573420220527521362812896807221531718374730812880784474231488346199370410190768524771050745332990672931280131482488496885051328647560782772680151615357375579210081051329284020907663518610479347601761720748519027442058182526217292575190206432537037787767151476462092593608156755462819902671675710404658168067444763822572528230778766618864514454307654919740224972969460226802377294220586807191827628039093424998448108476825524951158987954318425639685006202195747186601580176349322709059003714602385433655827538552400241669782502090277004418837202039440657005540247488086581368105369892992751045298376448197430021971041768515739156051002566448260857310464518757315101181193563448408941137066262095464258584269044086263668506463463390574089002076595101588558191128769753420410827549446863662658515332514864898337899390263045290859670085266303272121524548851156518741294024258520189395442659729024618729529723815498801276256159684071626224696689529250590143874641656385133987461620392126675987988436280213756703814945923155571687666286553147188519270170059508263810378758134931938993416836290953187977875537130409023909394125910550938297903914958035885528949559817925157956212344994589677145205154406696203475770623746180163014225361798458429295628594758789710738216051089523122870887672557944129439026101195124775099860954990083174340469214923351547762413038250944805437320692256608052783040283701576852332020451674720965036792095568156519068307434602398037765124085539857601563849862524089330226145778144746542054328396320658887359507183703459644279983400580065156157045)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277865072219836676667742495672861039659232038418455929411,5443992927909949199881563867723959989701986210887585440376,18580598803670502543344328454644350,1383056425359871680457920214349379871253230,86238811394742439840529898498139429016244890313491,27451854001304628011800,760343313497685576920252925812413986349797570229510938,28272990837785143662742057412612391146719008547820775381050681226358891361,3451292822257975288970869647878172789249811265802204323097690704126821,15416493386689754300513593473180520,275658111003032741124416362,119371905611269785473278205282674907981860101045675341416191992464761159841074391505642353,307103759801262286407672747,11419331910364890312454569248940423895131562930,51428099065062187610068264567412599213678606506936254422787033,168827047380080501885423518936475280346,2198795515469357617215630549980,124297747262017459461664535752950359017,24340010752750362258767647353644012,24795018356953785476078,1633476333625770888197088149050193219822576,20771713103856247263135734134776820,15416473547005324375427447540622326,83085918475215905487503445102160290807,89160075184054177092653566779575716357328873923576,257528946796050267701945338,38874464055171739274693782269607128632969206979901169500240249212290114559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 543545432456220558663134144650366529553086824450978400085170996800270103933392671877484090152110477820810947198286848725312522682780080805388385399390377361276597510321162573312144207829920588335374527283456579720314853329019791105031735147131716698077633175527867302114925417329202485135747711513984807995804587507564238193601368040439680845057131571102635112974394811140379840464850160974759506808834103486867249235740510813526568306975453850749665216869663326717994037399810291606869746985868399584431323810534514865582443725642221255877887472198375895570962415325789271747756408553004166724200919280674239397930144382721871850393916454365636119288145861843724129946421786508336359591087244804662343986451767447164494530457442845384564364267787948773484231859430780680421575516094666331481155090653759517969582564329050284082779046821275774896160678914697879919623159105357564646424772630995540255429904310999217828460299790374340649098977974357270989705991181336500307177527217205899507226129565614193680058384860931833156329390125203816153404577882322058122049894805437651795032527575138415133147444881430533198717424224955800388235181410857188775733077461362465132334721723664755000494180211714781319243333093938334886786225419545975101490131470447820221941844768356770846519033944135229111294046544647986729701954917664562698655459003876264716640275247019005416930715568099497336215904514877545517693165990302639558373068987310447961111990451551743005519127269732440192973894554675324291011414582227461339167846033668936963206773975822320194772535286878741643216391455491334849551893181568064019928322910655677000769804277093855792729518611710766952868431728291610267801129450139263969961470512579535874914713990057990084142415675438172424595340087674610128223252644351560628800311020709743856581996621161091008425129990765312122919990456733559735149097556717322088648744816515278274071100551567157868009926570698836398118750438872933828194394308267361423936003561514597471275992408540329552268220804789993203908363672855024521377055245777694073891529546322123138053595418466702542865257619929749885105374648097158243043442476924786590618997155466708871821958830701039110751133277188245140608092357133275348291757562455310755125724838400777436817705460159651944858132857226099045081233569172497187637451165983218840710843236815584626675065318849754956137858952569914465638155128506098521055080367180533310922891430536461937521982516296866221204313066675565588485797508131141606975093470691542983796687240717537717344107875643918735209539406579120837998388387888979120591050761844021926336645922271357214483545142389872645356375683965553543918115064569246143836544601229657110206534388357624683513857207926635832724049771777473981274972045231304886379951868797852408837988289016865457308053680775952211253616012474908996392204543955907086358977991640295950974419422773333291206437)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1546391960507891069442593050284326388540418,2535534551182010465854283490308,24340010752750362510993420037792774,1911609144309572045044108010504,257528356446190116398081033,188614861694848129923720203,11330128952835665101802556698125895544821589087,705978506124238676721105706180179793627984940931535089073881261212,11062389302142043096689572502043929827505251537,1257898212318335824243342091476,2535609509748077049690008298709,93547479394373843729465844722909389320244793386214,1393964742534457034162543003647200189949204,2535607087174017294367827961109,20527710124412432250409813297276191,10170130828435659410234347357389619384802387309,2535607087174017294361921758617,691534197289249229637114900060025834218909,170161305522395526058294822942573012383,28041933645486076700065,20447154954256502023191889649477027,2535573241531181121590555878820,9902565447515928530376790360684318397994575270,20447115340175244891023092877501863,11419370061206917406922475193027103045927511464,1219712916303547485588830417738209014064554,51428099065062187610030151613008259357798028984105652746659316,766339856098572707108454807798380306412171716812252663,618746677590960266502594432524353459634377325327392053967695062527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4800136708714745007238450194557999564150982950372157313086173454754706822254791566883043150226137786830868004550230648632529968537733940962905200455626484148576310866504865754237283835862376730876715182245831726730033485608464581302743948491117578057058411130652283061950274905154705442580762302168273602832987032925942359184560041919704299535315492582269041156774011427311355560875436550968216258164186471776913077253610704772730570554670533827861490177847995936767079058373265163377443393785873574558421355837805001722280064972504755324361880439103998884943160746371696890609657691692248845915288486302100099513863522497651719590627267058113322808923323169836691356386428727720984116372586981032586874243087236197376868963227592241824210125348680226117776790665685053453999028030284041730136330625235701684028583334534173852596401801508949391512902030186744569339271289192235725721708861786264855619474080434050880192708161462888815521800652119112338363863150531377767591615454064148405432661653898177316169308547934670706392508875479207431920218231053182902421145975275594802784317265565258592274377846061200688570846956141299214487178683719096786574489374401077283527041668135236225532693040568051532151153931093425613409200408266590360272683213842020667893108708497870703337140137115843017136884012126441424383637694690360507124137135432433337785310502400073643361301311668131120766199852958414878283236802720166751830748379909021163714858506270343416543580417192492076738288183226661338604850956759339623540708569220294437299748437132752128575982022334536062455075452507191158010524108129490711656000982141400639317561624220334042056181909690701552385317505301550128679608948864299692518883380523987806515700738113939083482237019450823465991530617975883505776816714052529901763206860791815415680211182649137802819195037160889813844517407807834290094240416219322489380719885649182762348436916044793911197180158914620466859341368768955156936774959485731063345862318003460408763074826826580220616869123679864392763102844389477433005926128143706015811814787806897928151862829058867907387988524629436153995290204965560242859428913944656840528649238170478051061065640949158396842499209798174458061889570728851511965419649223083911988483637136306487927319739568519428085520956247916500953137298477849290515179371839015281779656023369361085197671801713979529057336035122297095327441166760811402047070758624973856026948634663708347114120322018967417275151610132899442298506893945308453165869788785492462576281403872771665979888183880724631523792748522468976405587426652595420476241285017003497648237907077125775196143404715429819881345965135912956870585730338891130178886529962477811227862254076635096886470613372070376722211941262934325043353824554732636792087997092598677799694744702225394719819528942689202721872283288671739745588379313953465116378189247261128318046410949956664930801998309695835133568887900393902113940311784)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309522350535479910310225467,229723357364614671102092862,199392961962955412395102782254962550335,11419331910364890312466659393084688882396997189,252573928345834637301749856926650246726,766340952403250254258174792659851725318130685427000904,2535609513880724202739897116234,2535609513881066520301169190476,302259497341767516307957325,299847254161309967449892431,309513494963285463441122897,37191987073785223620210,766338393704649673930545139038130891244714259748660872,11419359156881240426842184959757965506308155025,166173297392874088971662289904080103069,299846662424145421335570254,1350364064912724088318157078460424529422314,421298987639054196682551854794986025123645988406640292291461687295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 28209232955142008662002342401010534312132389258931662439388605241431376874979077192501195868904919343257177549417916373774314956985492420211249750723976918094122319840240572289900736849468773311690014400937569155535562345817093367432877269250316021862074098945931491291723674761212670418075348530370524918326771896706373599618828972458047210180410490511804677252778569029411631175093834125478629479467083462908447670648161220456998619686550703632587889468549110154516374580810334907050602402973155646206786024969058641714729062336269631971052441046630326289415972399789202825151829391134341190383225612746533490912252668282649152294426920087035726306772273465117363498413783156327699801222032051055742482471945125894834467275147735356021332655902813473696879797912631079078425910599843293672608383161127956159312563211295983635603658220037317313829424683662364000648943742612077976991538505967901146660696596677713158722003452533751980488638429332385483151756333484841445424325058624810796178547113415593132027678690883919866341878006470480482312135615756572029303205060833825660433289909024594168695858627764853949647048390265358377351934786041548545841449234953959215895276939413511319298850592729198954646669163405380916856407634937548370348413853087371188265930347395824578794860137512161747080917957415246009672968075365226114560682740861238245751548167094582684815648759431964763788827844564518389118400323882128109961768332642915516667398674815045845872437454121054298518072935184627454130926013963047223806412818163780862213533970556367823504509631581040508706812795546559289424476972886759227827709449389155657980629986552939865991643956492570808880641497337451234839294933763678405293151511797203661943318553314144917790524335388947488455602549194437600616910522625835773145681903873838516472723666987703693642341176632760347303297505859179586970853392261928047143487585533780200016592826612711547831817556592557487718278967242319047335034852328904051920169332448001807255723481765238060838707928537022796882661517496472527489231076293000534310122799958756195058365282199355671689460382240759031365437220770987263802034397732657253203797010652805970015867661849077670275765424487756427981625378893903016796154962465767670114829810692926011460466032370573206219634247033009536782951824169443435085472040812681142932034411097880204227784694437212759401130367987002093735230586481884743600418848659027441790551995621671204527897258233337952310843366958981157208301305272559283796342126866961121220377747278971365582298882952206703686088012005243687591923493240191385188984335259895153458036881705382746598931816890959599013028326516284376756484294807230405459711860299987996072051907682073994908279941665583561777782250494396049627917375201766585122074037115809736938286992575579037724265374959614360886919624477381155805228618985070096094349653197560)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10304702164991035066639934303807526,29856974723799011120373950611499123,167502525319324692124102191981284436086,2456354751309061566943063713915,20446986576275353113494461292947584,29856974723799454148540266781780115,85080734143412216007620714575462934676,252571494337873805696006026174830356630,211586961295182409473632410,3723878399419406447471489755297,37634745028551598254243,227305653569562776970373284,2535607095586705448666953328807,309518217960358054099691694,19960188946001376596152325422393519,20771693258129106917574680264779954,20771713137705284660536824838170803,170161873905299900361876238717496862901,295006385127916516319832246,1393966072005861578843254473679049990219961,10884043258167166261410153625189545310506035391,309522645737366702875650240,3723869934872201469844639754433,307104351286022945667328196,196746352562501594857970170831886395590,1393961414839464149471027757944908310849736,696981374102832873534429055931778861934795,2535609513880147704604198349004,2535607087174017287769415788749,2535609505025548417440689432782,93547479519619023134490320376664031622079400585423,170161305522395526058294910918535620817,170161305522395526058294822941767379154,459410260233473144847771859,309522350535433721157953749,275659882268902548737272024,34535439787401395218649,34535655960183509002458,167502525477800362327216208232658151645,489641816376148427997849824,479970409819231394600200417,33649113238778796222692,92085665628290557839690120514162066168489191057637,718433657341229007581620573879051590916425728172402919,2495990595001978371716375029993,20447115340175244891023090726119658,1383072381937947380777798065889466391537899,15416493386689754300491601089571052,15416493386690197022331776322152685,36602159508052907960559,493268594699797807683545333,479970410684036886761777398,14766644087935446876937377002760440,17663899896816012433776109750995610798295787769,252571493783262160838746321667049924869,89893234766345910418460086647940982112835218090249,24015492190628864552934718363150602,249914985160534822191777073579538721035,309522645737382096039225614,2416744296976998177245586827536,11419364614026777042584926479032379158444124433,309522350157142350796564756,245252951054120384636087392799660189975,696981374021623993657352540140665047918874,421298986486491826098412219088400301814868031755615562444252424479,170161305522395526058294910918535620896,6277865082087426082874992046716975022483140845483390085419,299840464047931672399391020,24340129601038763005572956227250477,295012731564574978445977902,5040556491922684325423984145753546039837108528,218839925862992428948924724,170161305522395526058294910918535620917,278084522940498864525486390,278084522940498860767390007,278084522940498868820453688,2495965203722267133054985906489,31879811257309774588219,1393961418652666094891695618156887967213884,37783489987423336540477,302267762221753456221333822,265992165457110434102782271,233349397223933578924960064,454573966659204268369422657,284125610047548080298371394,766340952224806149803838724049108469754754482824751427,170161711675680434190012404635031775556,11419370058547244034969544937175119414894995782,20608770432138733086240888505936199,30831778362528642248748757804820808,1017739323605102947509040776910337501674419487443659083,318459610712833186124246399329619640724101019206005840429578798633936558532940,153552027870888401300793677,120970133448221076308146509155991595370,6277844112459480304857596440771255691740797485710137043310,17688390651300236406489728790767984,2179031998089011244711923231089,1393966072005841773008747623931896204568948,309522350373323933029902709,11419359170842272489374579214503609229007825272,84415876746694950044855696171990296953,13381775706440951060023480743153557737997412730,20771713137706170194326560372894075,9817805478960702360943495173941631,309522645683327904588474752,84415795418963151149918903067333929345,814204759137750053956009690522065869567550672878184838,20771604168764290551527236701268362,1802659537715834612635955571100,1383075042016571415191071307286051145820581,92085308756485661762479466359753868824416380955053,17282475066599520942577404266359220,28272977364397846814356048294289705389416402848737170230580774631766698495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 92208584143083608661958145457637385385446636975253129938994105674644946474250186415357995239479215772780128785359057563078183225852074003252374517769693763656571285261188129887919649898668066940491808379405145615090159253258061390123281674340615529226045826273506247808760800998662288116542758784822796581308479758774713213345284083721558033864784865517838236206917271594652647378056502380250951524122771937428035229743608367324867644362311895723749812708163778386824313375901943005556621824008652799295839544378936233632732530368059224716602938354719293508792186898869708268615779584925594441975172791562818424986641840602199294004635140472104375568459703470878637107059676308154676579030455355142783605615895977874640343340806372253906504157483363151275272192643514515955803278468388393042549375958973405150116694570247431212186821328288954056784729902069072714209770899165865003052883973627687898744138591352306082462723902319476140921468073583574041528917954199564013623263569699871376750377635079419982014272428059138698248750858417163979965012736377245071819850033371029607199176057112625142892305029072065153093318272919940867406333862064299448525556547150250468682449611545440523444020066019107357302981832120480371491234071128601111060873712488888058416260418539678628283577730149866896308647586496744072654248072569038776666687956975671868288108156273575990157437926376072466958157590943363908955520782680929256700173776309297260266177877776369737505313959675215029310267086731992952012703934254561503747719112862983772185184768699142529417693053439282276490695316768718992391546411193920880660951348913651059865134003048177973593135175413345335796288737309788300362802628243313630725494607447639940493175611118238935940437378422104673355289652528919074535584184309947656076287049884185901953170065104272616147166999132993765969502505618426552768966231611473634269635737596723816824329771329130810452539802535145966726018932665054617543684976436550085921759140488086614680222669464487444491289904197049928388439416914511331582863242097190934471442379326439837755362499859668616245910710387723490602844570962808912983863843617664999410893201521820255273101787622634379587848405532796232551268610368829946471762269019358639807949548660626185761597279242067440135032281768815466496157334222606833348082972451312023062536451180949637568552749495289065208075692125174505246293230992327777750539521120296000199204393531809945494243489839151661175893030786134915030330806054076938740255536441732010876637105209712806983972790395601058124114118314883914366672910264756762416137519797430888727437757063265675320940341787818893762638357940560836441511522871582443195096828367516456583831248009673699029905959260087021432002861062436421873484253921440189419448571622204520046726970347076307685963115501842134032452994014825419359774344815705866297734975967331115313194037854164346206066121247196749008582836099811728529178514629396917776913842139552000085959607125426650563934584187255261490145722732796070345498308383219801048277276977873925195026625402966561420399395183237245355249003392437137073979934122931689234561106338512774926502394708121783432312223798058918454482532507205178263262871735348571198184018644111988617732756553995843433275681228292477004610539617584688912068988656162113630761243409546420936562868646629206554504697599731792340328033107124200704408418087486054096535484934463395813704397015293770591775065577396500)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2109677132153261833810714765880,1393961414839464149471913381817625603680825,85080734004733910303086432145050839621,36602375933722696133225,11419331910365295990385012652020659515270310557,6228783310372922391151426221066871194949366887354912680625,220051212973959086413130454,15659872392369073704329194313034463,93547167113162332224575586529658042147657182030605,11419331941602640698871584248199426763468254135,20609424144275959586076959845329853,1383075042016571415191661603087595504217022,33059375960545186327494,28272977364397846421944397997318647043011231666968625086615572136602643405,2047307551474239030014927915989943937870802,252573928385564775880719306025218255829,127330048876504453669156411833335292246617193679999883760324466423838385753406005676026879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1304041511014260040586222986794650347437404717398904270323159759825840462356321285891019631118046675457361928122008498426115181963518103699774665355886742595055651940759292018568032883390112362456396620229850424645932440492994116388633629623408579759944609981106425005290480274501986027537737031062579051559948226644248758387107058033839110554289282471986039533339002601695091669189991421802661895784378459608690444084216507595986667071228015435896017289559948592028597922502167404065694711117017090579441016242847678223196936236692707721296492282821615881757752480202733756679575617226211907983467145032921923550252425740035772692143936252293753986358633330547481458266450089540672831906558822216038800972100033988192089224000934498041220940416326482943669669649498701050814060008149411159562340075658163310599761638374409038795991367600280058395663961929860680347670770060069513930181145448493879921370995744578956524628512390547234877830519147836324829157571440776864653286337918381724432552010958020693244221878069244568485374786416844683148750638547636374600661968050427020412724069490235986121521479701835715804572859081505431760319292686060335800591775307993039902384600469008483104391898695666146698314034681454136597957919154199189349122788440136483580033303124950951031415896063564870381505975950804358119927321889401695425935010231532306071782166034569881348219593725013347616473228333263069555302734846116726550175280778618701489325392101691397851234951112607631166072084962458495250367998465207586694395728342448666056370802789712458006774329124000892329742546730108446767628244602934166646020253409548137936897686198804680720795668322302149540298223195687522831919757372104127526072164355618829296713578777460490280694711721272217989221761588879127022315456058766290958410828992118944170127678631894297192653097078877569054806230440565154211962255142772965765667679742288082797255436339732886246801624792420849192502987905458978941954676607639840231681892845125005777963578357189607799069227749272717713083029674996969882124970351000188082999943538798740825847794976633045564284678553960683289388662735821501212654313435512202598549235565411845496004307047878513063120702508989539536019278711461842654284032430910251929828652329564905942379717358723457281888669796606957510018552314223940318638587395524759351270879909842568170933300784979894935078916646003459996340454276666033387331371338351056855013868845317098044202392288141209189964684567480588044684066556926977754130218027170540188808928136184670616729088297001846873394896333824743718995424265429652178793997115302307366066796772018324937298240235803204515013564329036745193454437680541857745878441980946687306098878560591038434171510385470129367298318904851961859488923462722792511493115102034533369848573415680506881990964516152375760702577387929610043952335997720641376142769332827545109107334076943609686443404870814024)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1393961414839513668283296168445179858725987,17282643437326081178198831935138917,19311171596153290128352622249684072,33945864616760112262254,2535573241531181121590287445110,33208120983173028785273,34536232493508948864124,2109683177372655717315293949056,1274162082857708844519464728944180712909953,1897368297558578641965852427040709579975602852184872422424077544553384667416046740,2278081712621916259060318678165,32912270382318639197334,305892768648989500455464092,305893211515041629108645021,20690504242117780966519676367219872,19797493857452328075146862083648674,20771693319790522598564065533701285,6277865080624006325538752622544106012515444212445996592373,2268139501810888582140454972667,2179031998826881005461282041085,25557103902333738253865460967058693,11419331910364890312454565412017656564081700105,170161305522395526058294822941766724917,421299791304283653933906329509346996937825368157179583748231343419,7700023935702369162006688895349471055695704908261203062205,421298987590044263985752505487175937680185145606861353002022153681,51428099071035344311168818599723514309158612725828521792318941,516739859097929732580971492131636057061985430219980518027882606079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 603560377912427635777968146347925829206259049798892626896479799781875141410551063253589761199773149878771047665993826187555678676010240459641720663499079822017873402810088188753072421455615874736632110597779534018341410528275046317398396581079169093095881161961772600350667243410630309706722178003878290315813102003943415291042946686213736773817317437261071391740020911505133173065943373799021226579790867615514500987360036900105346928865257871873675862351477715152712783498756218255582124334339526901790443665879249282249042605640576810039610719226361354365806289480910707253103589663989932161335066481195423741628758790375028150987244529689557886448867839296833371792266901773225807515484853132446343838397086852721609312022474826077476718212318922673548108870347331889224980198803498715974588441693281135994141974950971970795679340385402871272122301737819565859790912180923624518047200082346064674199179858422683285300474638981176745758337287102102338573880137067218864784725651406991024970452750731021486174293598858272118131718137663588715781047394704580233711826710069531315703944359106936109323997937291900675566256432625674459259576984134527512358494249764455012866747903667514899952792548724939531148021262096500016200484796139712770397108318497025550439155293764436453344905191569343250327810125292366870835631037638792389904620476524282774610255260426618646977871672828915316085543083194867168220342690612270056033280507344263732765080062842994784277155909535972819127364369680694263344525770296353341297556790502987706671330449932782760451628523568535747431962572885475548287207541151679671164746458600010711703564647553668887607795823769473232444780980745288108264484401960789326732155910785048168330993549192558576278525459382435707118595880872794801662902877228722750344577168066129383031922230710621332856084521878728446630792765378248029121701793708297323339884871327352253874463662969113803419159047552628876193369605670758445691671340951595943577863137618097486648671297374459452025517394587759097395221678451647772537631023305679675920915637595115440861685783931951387685150339471882370871403093945580860359023167492423562601192916836552523150490910165284108715205044241821861208212412071313964670397615223379351396672961846069029510886552925847478203266618995777627589591907479846669887247422784576992635808073520770497549676154339556459075251234721476603429007607621150932492446686656767908487915933568831684627412191994022585288010317586607750159596631683035528373814019602628868311526550124450943347684962676050692175759019423500103004460630219560526369232307232062360860725576707897469608066662299894238208133578697570686921047984786043190031070465125670824409315826255186656315571788430636544856691794777304198624754176251191713193007848907874361342622529170513231600090308623503643535533310658609402782876957721806016521768267322510046690606863051354865711899050633099109)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428270752460194470950053120536761556497509214976585229872770,28558900489821458297999870747520687,11419331910364890312454565559591609153758113662,255111833098654743228493697,2416692306229968269162208505734,278086146560290304743387015,2505823989058515648954945449864,2109683177225081764725617536905,128285674658095702225694174377909071763,36602538098514862845845,2367224277700725007648688910230,11240925961405203723231662094366868323819761559,299848877636891670451105688,93547479541412384309492056444769805510081641131929,766340952403250244287504173865242923752859269531905946,766340952403250258910229388991813460436368029392777115,11419359170842272370527497968508797301361651613,170161874024088945493639035695279058861,51428270752460194292527755317627322438930730969896710021459925,11419370021989985457562473605049536506093252569,51428270752458732924673111554506608507192962203170139725836266,51428270752451790033632342055122836687133972305784467317534719]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14924261058614535615118284444991505868912515649762124778045348867763200467368965961423466541662698063437059034431619538237088765512436530051135045777396433436910401121297884429188388211225201308744223086738578354937711171575067963550162765313092556360163917753448942020021117390025091430303318249099567184326608549839793133474497365175715593342915315380356180867359649206539373004488560535403904185016254889198904959397996660246251352205632621815366904223925685366045341848318667415360235382040113363358105507475200320459617546300807633067088044758596888168172244283955250627253529549314834862620512518828537443335881417335161254822085213168463447052520951971477892239043968648764663270414785341661509123042118588198503957684345226302795247941906181549949680592536481230532686522656237869940304618161313312029537288570660240904627068769679662639244117007422457360725832175164140677408295825544304623825734819148988458692834519377284689555291020686721529545121845851452189472764356122732396510673568434133438585185503177970641466659742175786045274006144670117754828378141577543483915248365565031683744948157496305300178843547852765836913473743063634013300177361844996058307592520417534037497175216278982176686066570889862813894442084731538741808544618073000623659304379500249355242196498939845437197203515172019898866963821761308556535637837506524988170602968536131716771589328467399705743072404044763909716982860041806380193848301045748936669920749432967333299796861624170941249064814802509311569999132230053004189206955215809195050483831563723856377135685784723314050927275217547805446837041198878485846755637513317043240823710466357401723073063643782366213156862656853456429503052554777108735125860078173723893213980204187576500921046712651380685879245519638090084256010922096993122008580724715533267709941318025823725271563460521964520625506773293251405076060779269909909628380335709061754238536754902178934987593157167619222006179340850510847882950308462401566029603026945953811247675819357100877038646193914056476684491985034276835066216051374554250683568280916162267608549538973114772480515879815201915299294756032473440784954664112588140837411620986971039330568223671950881575742078508687942958562708634868346382793054240791833286197440727006731429152719630453646042652479586792755418402323594494974508322159281152602465362319875278368335596513009617634633031183908416863167553758910808382692170872852541783520320904385954191122068594953371891381340285598666948876181180152756870724695065778396646548599561168971346699776640935040627134675818462950901265379096597251476623507963733786602871201663524119642330571324677205661252723994090592808903408511658619270479473483859291147497806038014116079190897819715778876168494673852456506068246267784319853362964381528065705765979371359453004938530683656988305420199788828235924294400101861871802908850032260040202446833748)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873974571343922620145869132607800,170161305522395526058294822941767250356,170161305522395526058565140090317386179,27389203255603953976467784090147945828723530074116291995718933357559329232,11419331934291886672535733202501930642566754815]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 42946612542119004480566597310001418886490963970435011654229530051299444191265048016532735334397324436832608413267111670144201946393382047371186123637219370373224726659473396235035926783740888626576587381962590724286238312318426005905036740221565037250127549308355800852874689856167067276176411956804022878426720874465926570437590408401694697919749251062441601301696942826717978459496884670777540283487102407357974268616774396696847859513283655733772125286116537232354209562358839534478225375792459484148014599960131880585368035572155638338193257836436675069799808676586200833110970948105856484049876135333728663292489663523598664734670568455809836819159629424320585049169684844087231510671805997389326851935740760591440889722104444035296313385864408889970311626632081729463959927786597200483702226013296123900973197011051632438352357924743804708825226945921054763466838427963803340962257781976870724058056549793874391975475305617569830048496610774011153383566187717258379646173999700865069837590088337296944561960622700061235310674647209581736961571150907787723150905330849334095291468644251948020723231068519774696507091659820870146787718131804336861016388711681754273189081076274167413503469319529181794969353237955946637392322978143719737118865630573202250523465158264859639429268184067965791514630632484750316674455298071174627959687789386643443990650697258073059457334038231520751713473976860811122779792303189809827658401412502397267940365051669025635314423798361448162658497658942040635513880018234247494831011234406268308502859771509254616667900966382540646493840737187245549854835267501102325942338946541665675310584652148539771281138694134500829921127249341165131681822509562345037671278018575249349048125626683504817160395840412804891846275828016051021493799189745147920512740079315999774459153585769999114317001988789243302129794831472935046610568498197486490335237946967505948233203219586268975115116199929384168011381608476197577652298609117186385350221719685459294872810531602622783134617381616259800195725552754428691384259414363739835722976443109766530103775515811606694319167556897651025929518151992733463958833091317610513796430997297055199237206479855222583264830325410326257872937928050562456034040563645590491859211388401522677186038427836076557357602968739673567409481085594304315442806547352605455181871229020476555290711850242325092757538773850305895874166530831523264967835377850920683860833304507657780854557809247267237967034689015883513524125179866882226178648366365527713866246025120270515135327530885374725611203750589633604669987714601062066590083471408681079450653196562309958501958375439051901053270723418426924907744128006258745121095826045204768127474472952442465390376668760202738925445785823703893300237792204827185125604603135766759584020038192212520370560957938648836735940)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20771643740526797614537942253646353]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 18 s17 12800 (Replay.Compact.unpack 18 12800 50684582778575447538202570284777795076035980059252026398061031635143089614372112539418496381)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461824507707613627402672809011315514516666056555104324345135104 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12817
  rw [show get s18 12817 = 116244402085899461824507707613627402672809011315514516666056555104324345135104 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461824507707613627402672809011315514516666056555104324345135104 : Nat).testBit i → i=54 ∨ i=113 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461824507707613627402672809011315514516666056555104324345135104 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461824507707613627402672809011315514516666056555104324345135104 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461824507707613627402672809011315514516666056555104324345135104 : Nat).testBit i.val → i.val=54 ∨ i.val=113 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
