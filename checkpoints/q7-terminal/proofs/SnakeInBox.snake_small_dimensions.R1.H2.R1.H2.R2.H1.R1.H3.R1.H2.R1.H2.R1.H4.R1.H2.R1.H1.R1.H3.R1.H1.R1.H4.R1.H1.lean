import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 40133852274697) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 6198790635083801870468)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 42334217707533) (leaf 81000833945388945089052676)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (.fork (leaf 25840603766799) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 45631141994499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 98416693764227) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 119309428072601))) (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 120407194820755) (leaf 8043618172539877081226))) (.fork (.fork (leaf 1286173) (leaf 88521223397517)) (.fork (leaf 86322065875085) (leaf 121506572230797))))) (.fork (.fork (.fork (.fork (leaf 88521223348365) (leaf 121506840682637)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (.fork (leaf 1302559) (leaf 86441664369572614550765582)) (.fork (leaf 88521357582479) (leaf 122606352326807))) (.fork (.fork (leaf 122606218076311) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 88521357631641)))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (leaf 123705863938201))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 129204227498147)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926403964965) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577765)) (.fork (leaf 130304007577741) (leaf 130303739076749))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 131403519221903) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365777))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 62125695688721) (leaf 62125695672337))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 1466419) (leaf 63225878454323))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 33539064504365)) (.fork (leaf 68723570860085) (leaf 68723570860077))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1564735)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1613893)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933166964805) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 132506252353741) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 8855446076609906966672) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 1744981))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 51133398212635))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))))) (.fork (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 133606166798563))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 59930430971973) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 68726792429645))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107185) (leaf 132507192074449))))) (.fork (.fork (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187))))) (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3277077))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3326235))) (.fork (.fork (leaf 3522847) (leaf 3309863)) (.fork (leaf 3326251) (leaf 3375405)))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3490135)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3178845)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3359083)) (.fork (leaf 3457387) (leaf 3244399)))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (leaf 11678048302))))) (.fork (.fork (.fork (.fork (leaf 12080701492) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 16107044871)) (.fork (leaf 16644104312) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11678081070) (leaf 12080734260))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 17046790270) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 102264245534736) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 86871619387416))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))))) (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 102266124582956) (leaf 11543371820))) (.fork (.fork (leaf 123156845821996) (leaf 98967723868206)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 136351925076026)))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 15033172047) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,46182978195470,81367350284303,151736094461968,81369497767953,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,362878838411288,433247582588953,433251877556250,59379265671196,182524567982109,332092513292318,340888606314527,340889143185440,393665701318689,393666775060514,94567933251619,367281180872740,376077273894949,376077810765862,19596021799,23354118184,27649085481,57720213547,62015180844,62015639597,62013018158,195732667797552,230921334984753,459649822396466,477242008440883,442056560644149,477244156055606,512428528144439,459649820430392,512430675628089,477242006474810,512426378563643,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,204529834561605,239714206650438,239718501879879,459650896138312,486040249208905,521224621297738,459650894303307,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,25503961171,29798928469,208931102888022,490440443531351,477245765029976,490439906529369,490439904563290,204533591281755,490441517404252,486042933760093,486042931925086,490440980271199,490440978436192,244119770468449,244119231500386,525629111111779,543221297156196,512434432610405,543222907768934,525628572143719,239722258862184,244120305373289,525630184984682,521231599505515,552019000922220,525629646016621,31947657326,33021399151,31410196592,31409672305,31408623730,33021464691,31947067508,31946543221,31945494646,33020809335,33020285048,33019236473,26577834106,26576785531,22281818236,66311590014,67385331839,65774129280,65773604993,65772556418,67385397379,66311000196,66310475909,66309427334,67384742023,67384217736,67383169161,60941766794,60940718219,56645750924,302267762492004626020765837,274910391472270,266113224183951,266113223659664,266113222611089,274909317206162,274909316681875,274909315633300,257312835670165,257312834621590,257308539654295,556419732115608,547622564827289,547622564303002,547622563254427,556418657849500,556418657325213,556418656276638,538822176313503,538822175264928,538817880297633,279308438048930,266113761120419,266113760596132,279307900653733,279307900129446,560817778692263,547623101763752,547623101239465,547623100190890,560817241297067,560817240772780,560817239724205,543220758712494,543216463745199,279309511921840,274910928015537,274910927491250,274910926442675,279308974526644,279308972953781,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,560818315169979,560818314645692,3723878398533908715133967536318,290175846595386507745562816,295012731564574974149791938,309522645737434884140306627,295005647204103767823323334,3367337155829698736959615799495,30506011840789485172599468301488328,311907879299243541086212298,23909610725211147210955,10469216460,36780085454,38390698192,40538181842,44833149140,7248122072,37853958362,38390829276,41612054750,45907022048,129756600832225,116561923903714,116561923379427,129756063437028,129756062912741,402469848453350,398071264547047,398071264022760,402469311058153,402469310533866,33650680691584670011627,31289353326164871090412,33650536567599693697261,33650680691583862575342,394124871286943072905269487,33945864629959086248176,191337842970865,200133935993074,186939257491699,472847183614196,481643276636405,468448598135030,226526510551287,235322603573496,508035851194617,516831944216826,503637265715451,508035312226557,2337514919485463383937099796736,101210296578,696978715159895089184689961613275071385860,2476167837747515523381427867909,2525699946428766109927489310982,110874169607,37635807919851809476873,379619974628471217820340491,257527913381994995692802317,276870726549865660946780431,3109892780192054758674024435984,111947714833,110337102098,111947911443,102821105940,110876397845,658865096222756303902982649870322852565271,114094936344,473913975381508598435877145,494455678061052546466844955,113021456668,82956423453,301056917940763964056211747,3733767402735228284338795319588,5709682305685905030576451060872606052309700902,2416735832577565334771339530535,291385511383846930658562345,85080409585223917500413821525277937964,278084965896596592349352238,3268312835528038054057002471728,102823137586,85080896402689045516132031130746425655,102286266681,113023684922,102284235067,297423793991242605182685501,309521760167592166357209407,28042366043830084112705,229723062631056051436032322,2535609505025548435034754519364,83086161844304760700203810415336296775,478750269027835068952154440,484784271504135513069195594,102285480269,3819501137640591695,37783490022612003590483,2535609512110016986025940717911,267197401387339808018534744,308304126367774272855937369,113022505306,27747218134252147839324,2535609513438380717716632736093,37783417958417406103903,309521760131528172886528352,2991065041759606170366186557793,3783299521305122794240196153698,2535592580064073812629827588457,2535592580064073830226040197482,470287788290532664729211244,170156843303152246869630417914467455342,105505984879,20771653705709708188292620749050226,8600633083084023788327799076557172,470277161668759962972721526,67797605706495997883648211980384342394,309522645683378482124132731,309522645683378482929439100,301055294375075096216506751,84567036289,3119739471842978618173023195522,664302963572076130396118206641637491347843,309522645683343298557350276,2139382857244862184151906390405,680645826161727554313344698854611398824328,37783417852834490388874,28485214002356463538572,229719520423821929511358861,83086648552810605844948581005076337039,309521760131563359674536336,233350725533615477018628498,302266581756288517379789203,3723877189608053071708579172757,309521760077484981921517975,309521760077451992008266136,170161387157184808187556202357419348381,309522645521242299274334623,461828407236833154376339874,3763492480381354750471275680165,10304702164991478401066422056653222,111948763559,37192869928888724754857,301056475002715806500065707,4120019211105230444883934450093,309522645611327497235796399,20771653702081897369456455469699511,25475914766627096899847914416869816,3050424501049752422387882791353,37783526058004213338555,102286004669,3773395998924588214412358717886,2535534550886862543083012657599,111950074304,4129922732009881355041239863745,3793203041324257920268678074818,102284038595,3773381483992414502928971338180,309522645737421677652578758,2535534550296548722723844035015,25475964356764217491936660864537033,2535592580064181927612213367242,3525797111177821447951515521483,301050276302176920407773644,4169529558678970041954773569998,114095002063,295012731672674566863458768,3723878399419406515654096589265,10385831768338971542009828030419411,34536232493505190302168,297430878405763610013012441,3050428136091370625695795515866,2436495720376259463441191571931,2466273982050450724810612576732,308303240906033336071000541,37634654943360616010207,2535609513438380711117683921376,309522645683349892941976033,309521760131528172617109987,3763492480381408740881655828964,302266581756288516842918373,3050406367162458202950262493671,309522645611314291016176104,2535609513438380717717438042601,309522645593277903078920683,33650104160455031427565,3525793483219698919142050632174,36602664210315653419504,3793203039553154298817187156465,696982703330798953933988280747377105998325,691534861659828491453551531119000725000700,30830530399284500837764638853992957,28558900509164714133691707377095166,4159629665732441675994727584255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8397292461248633834398022450182161394792837776748511812288284346508211227418697300535253133615423926281227682691437801284908712722813554614575927526082497813590701362719548675580699178123593893518861106766844481302171163488759693851171042520223547310568988145621072850192032318421173806473728438384583219978096618670054212283572009097869644130541228175441342003459969907579400646189603164307013708804134964302101177452738590346048483623837813680947651978236111010258133602402786957965685945333644152746112359361161578217836565968327445319867262660136566745422960473087174026497748104127015747922087031470560722020501866635914890566830380275464815382565787493398431674785055908400009418563033119699033753585560934635180553041760511775092072015369984337627197885006528392778001193455302556010578441824195567140759098642663165544372961742114086022698499250318770306028459366312895688123706482474251906759290140109449633079813523992339292500715490443171130287862691012055995238169345129124319157682780723610042747211354879892784384663555286765658823570176213230421218516374902494667371395989416593000902095305195491290673345517811075900419723330835027123045793866691188896564335969572124254195026065879793239119733590837199188491007740570178322527264732344115682271588754684388846369709839197754953717454300691473288542298459745216220933273487393537689169810649841660220566667807370127392617216378025329373690923644361047340815296331954586675047201231038603127732742635592307192900704494854839314784598443436555777589209002068651364245308083109709625729065636603053366671798656858427789643474480036481834311513005785982036134590038067207743168965648390564049369845404300785563303640263526665657229515867018871953194315017060103454612737362095950616388660373656273253707643001124438975327866285097501961404264057634368729337646212520431431549467882174064885608707573993920990177342324936263535038472481021796283937405266607427013620837775988029661224534691389381279152746075249502152684849380606199881185874888690423708333419358276527522773561610593579933788700814884083580844068632329188010937050150794229973201985404713144826550895561591932179725537111838656633444188799066513468155034612720470874820375622846784731400759044698453607531577267027464995679101537418707593432846477901338536326080383554117046375926177624361374516467081108284757788073084860210391922754855184335935358917424467732240988270967624273013063590144835229465620524663135298466483105938142988581634698458675291266693995373232833149344532548711914774124933295348232748841891593078932016535801240076090404323117242065506499359421554878140209446926555246366993753290472665785438804128586040308207756646129821486118296199557636033737580274947647463394068791005106888293042231349224131306482267101529734251667719198316894638946152804640197068946108533994114396609939573346716953170429112104100527966934552634144469496693495899094187650484911614305204886054419742473328750152572036226317899531268714388850657308905601189594080864015451068926131221547068069118104361216462465987028468282723777321346331659291224182782711896035343811813576508949581579887700362810788428817540178014106761956382214760754807941691491200850889257679726423575858121422505659140476393944718776198695723288106606236156240286604806058011651479350739383241158359513368198046430025087553046929528155494290448035806261555773782247396118515294411297626388174750796528455499090534631011412533973724527055750558971341027880274797149918162589051170493856613833871431930168574592757249447392335074469944910335709549404996234447934297623645628486205958791143980833039922864565839192531481832236762343901352261290516710390101474504233017624703144617074616028085883333107053169133286914786175321323476497798209663971096607015264375045832416550392586074602203213208568674163018234683564659337022805573348625718677447192630338037285545019841989754328297397380827560687585542105668828519625465928352305937852089309470591198513553135771848944383992416506477641392848036965408931862217683083275208401269207131110609536532451723727820964894956445021986820688320851430205257741173654493225764293975225595885043585550462524196769732736110637343959097657641946908345516127894509863702640604017199866112862560731810718780085951619203086960139618141140648873020496157507066776862187135402192247464820473858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301058836456188620449812993,24989077542822864908519858592584194,70456386216624323759461067773664432646,309521760131547963826409991,372358007887384040822149641,115170382346,3367340786149004507199608328717,30992789678531565930422283925426702,30992789678531565876414272769593872,30992789678531565930457468298039825,30830530399284500837729454481379858,116242420243,1938453072505124126963317885601132298506773,2436528362258832773967503987225,479948568225676996370371099,479958604479581744309408285,70457359891139638563532955323616924193,115168023074,3060294170850303987673679401508,696982703006230821012279327862065770959397,116242682408,3773381483992360453135567295017,2179031998088632935745348997674,2179031998088632935745076433451,1911609144309554032844085170734,1938453072505124126963317885607733932200497,1911609144309572047243131654709,461828407164757958756635194,1257893376615039338133994246720,2535607095586705433272448356929,24502240263406274219370601326875202,3773395996563116707417011786308,3783299521304960605267365433926,2416735828444972180940004954695,19797899912666431536179420566295112,2535607095586705494845100036681,114097164875,3733780710070000138491606798924,2436488466673677722497690833492,2535607095586705468456820970069,3723877189608053071699988222550,2535573237251068093547833954903,2535573237251068093547833954904,3723878398533908688737902826074,116242879067,257528946796050270118875740,295006385145928715806052958,1911606725867618993227567108703,562771673480426666694788280735981083785791128880091752,1911609144309554043844301951594,3733780710070000138483015848555,2535534551182082505856134976110,28558900489821458297993274483053167,309522055369566930322854512,3763492480676610742045980365425,13470989573612521290281505942024016437256327797,28558900509164714133691705498047095,2436495720376259463445486867066,115169989253,4248750463800889492696113746566,3773381488715303467134850044551,84567298697,3119749143249625618192473395850,2535602251470702804849449210507,680641837828544599656069614922436250604172,696981374102783336583550534367036677165709,28558900509164714133691707108659856,85080734083956028483959120700346536595,3060318349957280364977865233044,77103986340849304360926141043612717718,2535607095586705459660727423639,2436488466673677724694029636248,3783299521305122734857977959065,2292419178002394448254877134422637060821664,3723985993964926174641589588641,3763492480381408776077034001058,301050571450086497807176355,36749337333016075899558,27747218134218052375208,305885979580639835958940329,114094019242,113020539563,295005647186089369313841836,28558900526089675536221329599468205,24339961177119318538449306784010927,461828554846790343225610928,1822468994867658184605565194929,372366714822651027402134194,309522645737434884140307123,116241765044,30506011840787714231125196656087733,5397335743342004957008384139956039195459457718,309522350535497500080345783,163514598081719703039442570109407990458,307104349844871064906371772,34831632655246777520830,3050424501049698372594478256833,696981373615926283982748220930853237166787,111949288132,2466271563903663596975080739525,2535573241236033231813224600262,680645824944624516937202231289189549871826,23204334447303388507430738125689555,489630011036498777707057878,10304464406751048211630740917883609,3723878399124258614864468775644,9317956058027188911068416241286539404453251273538647954148,32470161148251430589158,454574999821002989960434409,3783299521304906568672933286635,696981374102783361978372380764608531010285,116241961710,29938104371886057809117016161915637,114096771833,305890849232787718481908474,2436495720376259463439580762875,19959772940113096557003625862894333,23909826915584906826495,85080409535713575534448343484636205824,36601258895891119215362,23909718829193849737988,256314707179050564647129861,83086161844304760257265753474571834120,33059484033738884518666,696982703574088768684406122062849017615115,16772098722737419833344466591986353492928369425,4540129834176254739,32321614270791040504597,3783299521305050712447506158362,3763492480381300700669818606363,256314707179050564649095964,4090308651047825020622488965917,30506011840789780536692822929871646,102822351648,3793203037191682791817545257761,3773395996563116707419159270178,3763492480676610709047746138915,32026394321216353145637,165508845783011474051887919428822176550,470287197922664710911759144,459410703171527897864082218,295010370147117757173961515,295012731564574974148907821,680637185043761743939122031412482794525486,33060384698677232177968,3773396000105323967916474635057,276871759909884331276473140,1911609144309572045044376441653,2466254643221563339705142219574,2515763782460643896209788113720,2515764992124405331381382812473,2377097571032919162774279689018,2515783127635229215284381619003,2377133843235266624495679705916,308312538371269263399064381,278084522940468074709783358,2377115705658155273129506902847,2218658173032152630233998299968,2387030109256473972392024347457,2466258271770738309985568297794,2515764992124405432539136922435,2218641246004390487587191788356,2377115705658155202754320274245,2278072040624234737382498505542,170161387157173929478096797224603489095,170161387127454899856350316260863775560,3763492480381408751883483222858,32174472690159508329291,34535655966782998516556,33945143970446965805901,34535655962384952005454,29517817271173190390607,31583672463447323906896,24795162540335207420753,29517817253581004346194,30108185121534821667667,309522645737445879256585044,31436639013189729227605,340930363327552033328272214,442483380261475680100225879,355439244482730615270085464,372364058473490014717514585,379621450313938522672108378,257528946796054668970464091,301051014243997462827766620,1257898213499540007081870234461,1267801729533547841065361478494,3763491271455336935668464653151,3723878398533908715125376586592,3763492480381408787059264885601,3723878398533908730530352501602,3109856503562975099229216084835,30911660032861337989466484223644516,35049271596843900279592537636475749,696981374102595161235098419262847787504486,454574852247050402700890984,493256788495342665231176553,493257378863210619048629098,4090253029095270880087980479340,4090301394983969988251246465902,4209143638755366494641562391408,4248752881947676631531862561650,113023030131,475123491568991181428036469,489619974782594029768020855,109799379832,282920816586794549789332345,282920816586794547641848698,282920816586794543883752315,282920816586794551936815996,282920816586794546031235965,282920816586794546568106878,282920816586801150348759935,2317687329479020958471240487808,2317687329479129066854140875649,2515777080644479513137025127299,2317687329479020927684914451332,2317687329479345239639475884933,2317687329479237153246808380294,2317694585100622522853365126023,2377127796244516922344565117832,2456355958758781259940256551817,2317687329479020945277100757898,30255578934535570723723,34682797512225863111564,25680894517037350785935,24795270626727871910802,25680894486251025208213,2505892906980683546669371757462,295012731564541987458782103,19797969280834683930549271726265240,24795342688717003559838,278084522940468083568153506,2099749430075310915933848212388,454590496815459948310565798,3819512132756706218,2416735833167861145145346495403,2416739461273719756116578145201,4576066273292424115,3733781919733761615448401384372,20447046011897116604632826269275062,308312981777792936201655223,30831778316589461103425851427263418,37192960029468036305852,286545674791597047582167998,249913038346299138246847887147439756225,167502525477800362327216208234809529284,155537688445777277236064237862169875398,295011698492852656843920328,460619628919076135833965513,696981374102832883205835612903788915725260,2416739461273719753907621893071,229723062631075843718976464,156867889997223168094090578797234754514,2179039251643550627919248626643,308313128739137215874208725,169496610900009478621567531819612771286,37635879973039207879640,2436525944407211570107343934425,455783778066684812883104730,11151717557364347468128461730913900002324779996,2179001772729533281170834887645,411048357058066173695497183,19797929666752836502499743209001954,2327229241294411197182237193994952227186597023444031693950091898561463553594889205,16950613574683404086865992612748328347095569398,93181702571643497618645896905594525154160927839231]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 32721028942398840392395121613519048588254317052973300260390548412117349979691158004211513605846570356285452971392480787927569224116351450636754897181701970177294251821954855439512454496708538711046745098848388578696430903308900680708685443667398518779679224541847762014328907453601729838147553511368021021560915194004453843451641931575115374229972728879209997606173985375984641296266755388484235724235578274937252611712704667764347320495506835451853671112598678889866431861508802231394670292075628330465451242116350981972636638106912873227175962792569305729178140891986614731793089963406198057907010808750503584372528384220326457195820210853691026608239340603350605799278036907867521205672114086922970183771345941384090523583491318251937263723777934094635340521958032474181467356362301716597733826508602386363066744129325922047036738070849489284694739221467822217565308518507741956560894758808056527770154611276486871859226084378678005509965141183580932661153545844240747721700530295102642422073531186017232120585394774436387863813357467929831896341848252370836998067290811978836870702196197855563482052320708915518617356347785626140382593293904292770261815264944853915422154425101132748184695503399734281561840580380868820619296603622794592583631436591802022309188496436239205773752282287263907509654569373755744280512372196465494898827110654174058016476127613008291877129791360398958503707196360337640413247774512989409776313107719380583035254060158405361786264018281063366318274774381231055788496229328346883279344903998487511346876698495454695696939817448297876075139962267284523256234612922540121863479638209385284756598829979892349095179893786254295962429738475017376245245387607534291742565573422845619066548739883932298004099346443416240892260519444151550194933574502938721469837065973661677577797310978214657076366584637268502460933227308877506350040356249932775233985388016542215495368551264175486576541524462312273397383448784017799335995608303764293242895493102017878546437219724028671854820946049199142009493362771131394650742818798970143753885619186207154537013760639931079170666702799977734776781789684715786134228203159679892166087678978186814220766025323778512746492765700322744796919104869734764217509718409654187421514218831010063625715954674221105718025425033672363588894205602950512077819769458741922457227891020491468709165788058510760508187975332489087967297441713881655393908236821201195527238371270348375111793118228416669787445915717537620136986766728901482788150971945663905479737108004174010676053156190531098347993062104346333929031846464965013222951055499314834180428116799175180308775066471838190539126456047304289815305107638587738432715028350337585005737790308120096669184479369111658944059888116586334323211232507251103608519002921134362404314320021448203837748383548928563087609769220590297918085012705909146885457400261335155416483024962482093011995364529461516836984707193051267999540265674862652300527086277457457905184907545819056425934923271347655484577066680960336478243022541690217074163225722725383997577773921088793014153515134978563999411056199192878286442445204463910151172634601026769321472043278008609893651667542139882273728870921630406437016393663745230859700195866421722389272973796716120602076982055262948263059785110193109352209952409352942397428760094917014149101059582246500416119973839297104232683082567079781646070274139378214907942727926124282393661419975609798184512829632361835028138236838640391767904162772698185389654597080627399544170394108825934011589365784176795705208547143588357356378078487537732206175877500033115383026870763928076359578609515552549231326769820268662641087167766042913602517895792861414898856719304662274835369209775036335510141979050949426966015723079328491294714952727918084156556345309628150977219183596574029353298798893867851474555493494458610739094510179947894747190712450389757126736403388680229777509337309259458836498042970606782970594934)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535534551182082530044854178851,2535534551182082527845830923300,2535592580064181918812093322366,2535592580064181927611676497023,2535609505025620492623691945093,85080409565402373451361176314947867791,2535573237251068093547565323409,27451853933117726954643,77103986340849304360926145442464535700,1257869190129599562512445379733,167497819305010603394005205443912570007,2179022326682310212490449523864,3763624267462900293251893171354,279811905220486822755186768686405522588,3763624253738558737806075499677,2228539928253725423486414492830,227301668748550679466710176,3060338901991559888233251116193,3723878398533656513547049145506,277153449228916991009379161167478527140,2416720116099134432634810799272,628659079673852957294431859426499526870088549320951134181497443508,291384330143556117121471671,2535534551182082505855598105786,2535534551182082510253644616891,84416120135610193865603353880189965500,10304702164988674459872449950356669,766337662730959671435039281304093029578288854157497537,2416745504574418062178744145090,2377107243177417900350097331395,20771574454571847336582542303073476,304682365432396758633714885,2228558062140731386156382819526,10385851615280202687426567234557175,203121971115918910366684408,3763492480381300674281539540330,10385831797359241744817104956593516,2535534550296548722721964987757,2436545287220307378776486647151,2387020430027524740010880669040,279289906678997778231399794,680636517184281176642360187802761217316212,299846662153940440689710453,2218658173474874488003027539318,1812561850580091578490465555839,36601637270827585770881,3451287890364642635198263211881315540550604820962065123541622942078338,163513705180270131314024230653755331971,80427868072397680304756257846635304327,36306615475246240863625,275660472618516384740185483,286549955535124646797251981,37783490024808610928015,10304672454428764718536550725424528,2535573237251068082550569997713,10304672454427731070294098092791186,2535534551181992440460926031251,80426732138609165279380033112810231194,32026574447605503366555,309522350535433726526887324,309522645737421678457886109,95841588638,2535534551182082530049686672799,2535534550886862565077272663456,2337458098201018016701543388577,2228553227175809090344280790435,3109858921414632362678089487780,1285051119897362037172151371831228910278055,1285053114875170652350454271282865402811818,317309547632615659758158690172641915485339541842367919,22392978635996709780170508754621884,11419293828651806548417125472108349752186508741,4040787420632753455921579234759,1125473186273193690495435806302118689965776031868655051,2287986436843855914930518726092,9612937585880030404177053209725538007038655396531092526548,380168002392596665094567311982422365111180523290695133,309518217924197287228904927,4107742508908418528,295011108088942715088803299,2228552016921805903403476981221,85080896432399607344587011642351162855,85080734133499023252970383310096602601,2218658173031323945910450525674,45677323562231731524274072920384882694458347558379,2535609509748491449034037269996,2139420334093258523610740037101,158193547872934926567921933926792435182,345601694843304233347258524786789875762343050399894191335121240141779643340279,309522645467177120492656120,37045314008291889780218,32911838036754411623931,2337507670653596706381431477757,1388518894948869218708186389654179274823167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 173841485542794453863938885480781525031039110700250069143009196212718989834457729750312844502498866360606618715911943696064753104755045744845004688359796578234623289894405080434469076959982238403771393946929191757550307044067101208633615770608925717508456061354488930747603215315867065956783941494642154611036654338625730837441682144353644043855063644632553376657641130987244326036170568478755014014744490449160124931085708848860380746096695255084012091839085724298070729628042082544973490039001392698958693444377345877462027045268986617369357255593840836083551750533128454766226322934797816702378559484507148063234245236365727811267018392988788550907008281464880876631957358477787248025544555663579768938510729953911628519377430628801576499595599313894464096120477256916302338429607650661220372491402401534373280810414450327862803024746873380817510608847631503331427612520423292680114765272073194591315123732200828025390524596696398084154484969688736158229311624576009965561020958930161562872488744849342884704442875331079025811118612000345426465131303677947099829655573005258867656583664579584411481351474159621364050474753951393661450772495548768265316186446007036897766511432272458540468147553640177463289210956719640504449144258134996889687688696152474301855955409704094747478673845238324900975149664658569215028358876060187717561889377452003302654674555077902029696558427893107636884560366452638337174916080882810105783857596221866877847025730260923567530548764130363169649339088851928480593863149971078927589604663047288809241147578945370216826004531684709760795209020842421802109468372686424826383657555027506707904730782165317167689903793433141880974092694009835476316600843555280517550587054837640439319386662600295987791094291673770337477241613775107949103615934811238710472336213371768393232189154248330924667287330843220721783952583572268526270640303799868595660005566925252178659675186353085972144674579039976835708243900993509298656533031452282764079456143539923911764862738552122115928207859834393520418179171495425436255166866230100846158205052929581720260153808784770232810843016806141589849660757297783607421445995296656946708916262064374790892624468796437453359477285860648224526110460950678440818163261385624135482031093829833144165908260067025914048750430547934988673033554837421002578057097786268475396767460953079098101166687722481262730546703796301690875061912543756964493850562037785900765764853634677371633325264184182067359206745169402862266371138918753125006809516212475450912980848845927231770581917457659583775951934596016841591910067148261149171447934255262181778445315552257231570138342791912122962520822805987296662149104016330483817733668325055749311677057468067216662182351874864921639586408505686729196980050518534215074645783588155431088174286384537519728394564375739561550191390216832582542431417886349842403953506003715320849795938522191206201477443956198181424189522767983063951570852689119183042972530961402820782371361866567248044224821496940787702980492322726659660474455915121224512571556438988436059086439962209016643377695181706888404406266428062491050771420071254656024499961327526882285353948486378793655263955156411892404)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2297893588806168727225953850883,309522645467177112707241476,309522645467177110828193285,299849025210844260129281542,1350402617231220314772453588674158735267335,20365995605281247586097345128961546,276876482852898336196400653,164178806342230369147496859491783415311,164844069486232948137899918192171685393,144902403650779691568502618205111719443,36455018197933184128533,2317670399204721928679705548310,20771574470294229302108401752348185,298634195532335740548814363,34831632655242214118941,19311062657428357257328349210711585,35126023839124121130532,2535573241531181147978835334693,2535573240645683272696208528934,20690504250582622634824543488972327,24989077512599129068293971209983528,2535573241531235197771433547309,914746799889189085788320324952080806712878,276876482834883922386097736,696981374102832883206426034821534257518153,696981374102832883207163850541287111136843,3109856503562993133419739551308,10225193418219527299371861103900852836386578952683817997909,10225193418219527299371861103900852836386578946086748231264,20122596786517113276116318117041767,11419370057883928557015418172918131317833733739,680641837260320210849177688211651086849646,5397395638356549710617007072364220684852926063,1862070986719092325309359887985,10142403264407387126731452154549874,295009779833293012843763315,37192905966481298560629,696981374102783355926363648201103472465526,85080734133492979066594167933251491454,2535573237251032055952574289535,1393965406093581490570422784974870319208068,85080734113695610434880810926969329287,259947093583189105867265673,2476177510334664067738701993610,276876482852898333780481675,2535573237251068093547833890445,309518217906306064357267087,1393965405119936693077053500644861850949266,41525867073778979937688223484157211019275994777207018122242236154356438678,30992789678531565876414268742538903,3783299521304960611864435201688,24339961226686310250395827815454361,3050424501049752422387882268327,11419370051901022926416222815505384509336196802,2228552018249989541686609057685,93546855044310946622129321229479845196507011880861,2535573237251032055952574420894,28272950381403066887015054921095739087856453612359083486551242429632354228,2535573237251068093545686407093,2535534550886862549679277381558,7761574092507060471450779070942720781100259258,5493020806747784692366647747649153078072173603082598324166,3451269787805520682773297227710761955080662149825824473423544656566240,421297581175853815019120216489640188183975777503922382825149405160,9367738265731277411833979673708073549715410738048250157034,2270449032992933821782380903406934020233203,2507485690141553421185547857288809557747020934579679739861798926620668,2991065034675804242282220558333,3019797079218854017713474994715182675729098967431517467778240668178431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 439431770681948242153111696343850240117667975019921909861800352893978435647803248346519764201945008370214887371598723026771582002822795071958684168368454524923416527780830243171230754800618425966120813993436939471975971031119916090064967766211351072961898536139488365135930052563552747766737551675519315696558136366162832237872370174350865748202311613648275214790034072913371183905298477678918366720389578377780964041713232497570440448709227726789507945993144942256634608404327873194272267041687930155519929731432300478945323587600325347794156745621379460111597102989250137465896654345349749926446263202757666798640245078684655805897359289812481256054878558513279237798703383071206539183536729607793451640224165823639146864978058651736127018394325939696735646548553481567497434937267954573326126436359723300142363775012019550021445792820054017295385050212223842303647175527442254404268993597962873532890433790811207008500926807653899100972373149530710457989164287564130587686716641690707809677733929352374235432454255520120073728110655333475188074945318926398555848383766607404376531688094391874927060329316687350187838411832243394701696507422974627439458729688696125216807187932929884197675264964268026391967339820097536864020656617978096520581205488504268803648832454614486744323617882457798022123241635244549054805841030505417662292696307473842476343981913198953995484503251969030055346595376817339070844102273706742320869590902824234422383143442993577761443178376708106607941503104743666219215146205561469021496518412314391708603780836241137423624585007701163391113620392154162490112420274589817770060562899606479209168573419229990679393431041213253088350711973433134935657314392302389260758239329635423165997539304470697112694522371270375356716818253917838729368833897026205230606918555874088047936563487482453215372086415560969247042216297121886687035654752321875165072182188397237263399862682670568967509329154085378111220374497417910864064865921516568480119786110531918975217776668181108574817490891837022393597909915277224300527919543470548495572505872432434742710869201590351066959583354477243204385695794338237889997290782130931511578894607179712287825912383853517640879485584293723154490542947204591264030708014815075903790585538741379740874796683135692130053864971063095593230033948947009009799908380475449038945168970243787176224491253839074026534110512790545348557981980550066767542197773844934266500157708377852138946427395521746767144169006515951581729533753972393214684191722909836447911654060737819959353977321430114279409121170150036845190635007485922992076997769495505352717697919445736078846501342630645198092303348678920733007228195318320483206245870780132990046093150449867742043451775567340337471086143407644672757254405653760438004216600024925021838211369939844316708139320937927969279239713282490994019404543583180300605140233140857040667301500976223122691006139848800878034648551202380577472240582669378358967512410408882809229017293113734363488455200002201250268426484115078635502915330396437191371756400417129099540008120328618218589181755525173300503707924316668)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2129514395926921905593511450639,3451287888354866563356329946422819712873102247602427165393686854113511,20690514167402745472228194331531496,35421784130496021436650,4209143638755366494642367699179,34481304692310739782954165007096044,29856964820279730287453196325001454,36602375944750834129139,34093618750726335109365,309522645232919560387008763,2535573237251068093545686472956,170161387157184803759653009348942371071,461828407020607583086942465,3763492480676610735434146158850,3050424501049698372593137064196,2218658173032098587038469855493,4050661917871631396599383660807,3050424501049698372587767830792,18243686561005654557808087485114705637470837005,3423140386208717071,85080571794990405781694210867874371862,1393956101173092447338212323479291717490970,1383067065431652128276219987110176107010335,2466267943767591037377671600417,309521759789204022328334627,261155133526676654541412645,222466703393909317098969383,233349840089919731243096360,1393966071437894677935985379602509270882606,2535609505025620494827547695407,696982703330798934589699265315005591984432,32617663014660034664753,2535592586410672580881959852338,2227012519653604516969650643044061765900595,309520579431796873013664053,299849025120701881922099511,2357317124706043034587751717176,28485195987994196285753,1393961417436008766705761641601685162563898,309522645683402684265077051,631635859755516942799583184777927449516350,3050435381382074904257051629887,369472147036486,36749391391605303515463,20771713137714582828477245588117833,2515764992124333273786539579722,305895129976429699126925643,1663987281658921707677504772429,10304702164991035805212681543063892,44214974365898902536844484252674918008472383723862,2535609513438380704522493204823,2416735833167915194939288623448,44214974365894249751705042562472903095274088569179,2535609513438380717724418382172,3050387024349290319090063022429,36306507388855183972703,1938474340153056681988588876679491552418145,155537363828188413600471696454991485283,302264220284781517201021284,20203587744205802834995450542725478,299847696883178761663813991,2515783127635283258479910066536,209168962189961583211583850,2228552016921805903403476588908,170161387176995477069626962895728023920,36159653829664943249779,295005647204103770776639860,74445774203715786664649797383481399675,36749301299813494135165,33797732162838648166786,3723878398533872664338930375044,459410703171492704633395590,2505882025615091074130676816264,3060342537476944929570284116361,25475914764209097524529881393633674,33832128924828120125821589575047563,1355847134777367443422545482879348780571020,13630789516704225927292148277975438,1388518230496991906639430156033233550907792,10385851600772502340019491095222676,1274166737914488045995417130778059708045718,2535573237250959996159244409241,30506011840789780536712614140746138,253908023169185270478725872963636599196,3723878398533818590357076351391,3723878398533872664346716019105,37634835091749663349157,93547479476062880168669620593384549261651953850797,205375867702510262222590531748359707058,3644784427818549221708359276979,3644784435049943125576337594804,8386082106241005575766353622873513864410601919,20771713103856247263135740577356224,5575845161403293275908102450942037030537992657,33797822254624552360403,276871759909884328860096980,85080734083975374691255843334925359573,33507352825232333363208535753202134,247857539806734889492552152,227305210955813388692920794,5709682301696517132684382637595283649372756448,37192960029470452226530,35422018535405181606372,3050406367162404153155515980261,83084944741267384262372136243547478507,33945143977044304173548,37340624060618604419565,163513705180270131314024230651876186607,2307798318193863359834839325168,221259843753699925671811569,281713661888798176281106931,37783417958408547637748,37340443892473248225781,37635411574486292732406,31436639006588096059897,2188930684470669074485440944635,309522645467177113512548860,1663987280330666062377869646333,19960278086147424687330798748310014,459410703171512495842433535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10410238679061905142595676390415080630448409945246522574872873556657713834482705974134006043262483845851495851543730762739702299924944258020213031790990042275311500539807660891814804641773656934304173524467728350656247571847054286711053453658350823842528300829734641057700685596201123152766452620855379631439419245136045554487516659279972843877493311893952513863160811317101162520238282760309957346865342146381368723741797903752436227259699822560347809592164932510428929706969354393556120256650319090750623568523718037748649276545286400848096264845409136255641978909265272889173799512487186484129129489114422166393270475657825264948314123333142593269829685684719244715586195722205067299402099946926960768432988509587450050505700281030485124482649200086204714503194665071016100666929829888713766365624444022549342724882244629592723504240985851758527681877573582221990548725525043087763999167535111223077362726764285282245408062813472806858531349210472133185108727999384075758436074323126543660801609764019948347260238534530642845151640293889695733522329975752081905882872461480473279483737908487175400259589034073033277015764622101961004152399877479857905957430660966479648793280314613540405528867237581710960732270135975515653954760013023847180688571504594982062222849806819471025366880614813178929679979564810311928446053838239911990173815925968048425700145795171099825399876688718208997694268431869532300408134765498373845223360111700342505500663420225547159556042105235502456608912728062187160238432530590728976624090136302562632177486490152409020828256872415262528970336955765581937786104605211105261423979641480178902054034883836387592216115393638634866952570522787658568440574676362274205226126855126344317594716299079613649939029968073546900582942875354045143838954844365859128675064566480821840412428024910307563168192947128181571335417908512823866783821644218085413951455940689563824624758400924847200335397068367526176065391324895547927310053297360730902516220122460697119418731799900636779304852187887785711809384681135398500302772972526331007279748206503747929498288849855453566429435295189149153147319276830923871708196084091900129712150586134989123454579581955172050391598263924550007331218271277079150872283390533608744307774492834042257561613226525977792218506725656100256259503531348622357166882529111875929860642522892366161934046027277792390514248004788341412065682787683245959200241538965834896702237350870982670610764974130610036928620418576005802592482861906795120756350649007060796531385298279726801329628492509418102921820458623745614855168089871725905510152452065752566038072310750037395408827039304144886454464611746467971517573516107725486880867923151359425908547482513064802594108501086099149659925791175698336304474231912958530436407897534734015683848018820033269683950886470383680580629275403139030826619286377182441964628486538365084340224300942741908163371997348959097002769401645112673255317509678362433810633415309400344878416235855105382880671408619801475803272629230892512735280666502457683083018849109289630087858371144349569605232229401618338394025916079268333180842534184534488824793973197117956969645250131250672328089875447014260982100951363407899635229246449992504937748581927591257689637253277193190528514299223146572633665223264028)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [276876482798848542256011776,20041358196073042928672510986951169,459410555597586292834474498,2535607091896852204378498439683,272040041290279719398939140,276872497851709278186281478,459410703171527889005484553,454574999820965605759785482,20771713103856247263133541017229835,411053227052551430178740750,1267801730861713414372449491472,1238086335987229865071686883857,170161792736032894879019378615631747603,2525696320241621097392370752020,170161873895369779399574727617863227925,20203587744205210467511671060601366,3783298311641415384663353432599,2505894113692605527712733600285,155537931874327154052174940522367162910,3723878398533908750318340184608,4090256657200985375872209492515,10304702164991035805239073043880486,10304702164991478743359784409111079,1393966070788699087696407362395447527479849,10385831800987052239343518724790826,11419370053230332051832299592329028817499986475,25070296340730316931745904729922092,10142205168611741242949953351457325,19960169089388443691848181800868398,83086161774936595842370646887915395632,83086648750910034172654521025814075953,85080734143412215417198796830121138738,277154422972770233947747054236986677811,236630168396478300087043061359214991924,83085512351595613066579389929799948853,169496854308714830139764693340192053814,421296977813954463120635161037216049567692460696422131878136650295,658855789354739952179614824804237683333696,1023691663359497750948041213714282748484161,1248192555934793988723529972610682611881254232887859778,658865096222756300276205136945853451868740,1198451699891823006217954695751,9317956058758073430759218042018397655946250032988809206356,2505877188731220994898714171990,309522350283243140362934874,2535602256193645803446979041883,2535607095586705494857716996700,28485195987986680093277,1274163412085565954763347884287455269231200,631639182581701491216328069953291956656737,146890079366030557442249367263327885922,1677063050133865967326420423569042050390627,2169074072275526449099242216037,305895277099907959672281703,309521759915322405422930539,430393531643407235837729389,19797890041790804217986280237177458,2505892903733876423708277283443,156867889997223168094144632988953221749,155537363630074483623923312809081051767,309521760131528175302449785,1822466577016127052733388954234,308304569071606643158719100,3783299521305050719057461844612,2505855422014891020492617423493,37783489987422799665800,307102578669209612637182602,2535609513438380704520614156939,730416145005474574574114663943723623212258854901979794,285340734711847580704873107,308309291618191715114621590,299849025319003227543575191,36602663981590121454233,1306833179064121069555352740368888683043484,308308849382854663074552477,309522645611292308568742558,309518217708024505115253408,10304702164988674333771660383984289,2535609513880958484486842882722,309522350283243135798516389,305885979580635433348995750,165508034357877941549331317120837098151,263573280728146656814144169,142243623358559037671174720148808669868,309522645737434879845341869,2525631029834655677144770386607,11419337375486687477512401919047351423740779194,37488252056408373107391,307102579966246305322244801,20528116209851746948834793075514051,2337458098201018029895682923204,2387033729982662174168150743749,28558900518836120726630953609337542,5709682301696517132684382194459074923416296136,270825949499464973626776266,2505873560772269786163211147980,308312981777786339131890381,291385954105731089848113872,2535609513438380717723344640727,2535592584787088904016773520088,84416120086088964778120943507185507034,85080896283817784868445319669868370652,10385851605610567035968202602879710,304684285785520993186749151,1911606725720009005243801574114,2535602259293131206179828701923,276871759909884336914471652,301050276284162521898818277,2535607095586705494845100038886,1393966071762502398335646880875913449577197,85080734143383198392956350007671036654,2535573237251068093545686473455,19960099764746243782605984515332848,309522350535453511024810737,2535534551182082512453205138162,2535602251470702804853476203251,1023691663359497749737934586297354733591284,30830500685095895032000235791358709,2535609505025620492630135151351,309521760167611957567560441,309522350535444721643166458,459410260377623521054333696,309522350427345129734839042,139590177919436654624849254991234444822585609558788,1339506268869336162189759503726113184815877,165507790830266260795410344107178203912,309522350283199155333405449,1393964742047124598072756038222865925151506,170161711735163211439886776133401975573,291384329783294536016403224,461828554846766162560097050,17039707665120274088873382851348301961787218715,18601070166536049604659561728075665039814695709,309521759915375181712628511,2179039251643928925887216884512,2505855422015125207673240853281,2535607095586795531653274835746,309522350283243135798516515,301050571432061099081243428,17850679645947489401656219202362151,3723878398533872686337485445930,3109815400085126236027799542571,285341177433676756256201516,19148912316906225125729595191335727,295010370147117773816503089,4209143639198070324807473797938,9219996070721983798225603072662782355120187185826428492595,11419364609378211555558970102975445835019721524,93547167271083262081604090423702468771467068971844,1257893375287558382342231792454,305892768648958714129423176,2535609505025620477231066159947,1274163412491412232960030810222459547294627,233349692191672781339007912,1339503611224640976504080513083081382501290,3783299521305104727055732284332,2436499347153718307328715692973,1911606725719918937648764066734,1911606725719900918852208073647,6277859094314861104443218030289206538973667984923872730081,92449836405340717097625877422994579571263669246951,421299992171527198704191080110098813882576613679340989967565593589,170161711646003727007143330384287374328,93547479546858231732850387844452124625877547097087]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3780977849877606564665234296805668557766982495273065525844400685803820692449682579631181895641901587664691516076385232288253353059495282432388922731596619512250482342818035708540909081225309600545558555450351827687304951558020771131734067649191417026636354244758379936639561667110947794299111304342039071420220348341825514063264113544378161784183043985374383437155002343923440079299495319292302663810576386299883412757770253905547561269286503668390370020500845915897854131417340108051353800980563043596608396587795712509571182716824644458896601642137611388435149175551030836923918730491969316844785461703457007561258058018797714318074653261604790351593178266384519585510981195407081164370068102746425715919242752456061234740213209091862865065680362527892966389094824303576733017296784874056480881952531986456402712989428600723645290802545393356998242205764417624657714358722473813996205839498734187954378638764975229273717677051379786958473700890761066881763237660494564426021509287291033009893741204192977502864062170840071052322450881461601706754913199397959494522923149576745731670894647565768396703822864132751599043978767681117273353175304031276994814092260613493173662744614495122120889359094660897553293658644106760276643169131593417666329717746199876543475930205090659436014178787462203865729493529605277633850453948253709962624732310938840615615940171593494061098213663189829218360522734999479727715669046160460713898512612453332796210693319201753060895695912857029520452333469880276629980948906981745267647978334305753746007718640152913433849653209880674186693752099613828142935926949135911230494664135352476496261854397663887904134547114730221422044908234674751933730999793853568446638179590438856379522632450658126693527069209018967565009684891219478513985386647588794385894568043792486988852757634327877011113833416904444181203058711502411943798195259464704500390377149189391250676237317356510695992454364101463925315825559487974094109766627202923704245156917452199258151516561131317819579732557253335397228872433438070434727979290515525989861990373305729551872041073048901933556343427775732511334429676248320637119852253445528852186251849067028150697869506302565430958263955826441308254907978274431996565873468518655738762606343930028198783585329715938780587617500732383309954232212844884121838651002140291983781335348240130965351027279922212896235587467845213502117938620168873862755881130040431868110484514686852613775144328918165468375293955666646381935408783053236645532802822113837741225114082673392903965263816405206317114227506987875401913965866613936400631781686625667565925611875856493196394775765787096792362710588399479259361119736622180180734283571848422928059804473676845069234205999778615493053668240563943273611075692109568692429101126196895103799130770688422605428869567380785941664106305329010537425287377312854464613845710011639135433919459061482878293024085408259940045245272536343480466000795618871745174181813865700283264553181070918089968307492263434367069643080845239501635802468151818851766727870318367053199431737933370154475190089398155349246752149819870558004253879271513643330319002607397861882192219289256598535247602809675798276975220873891016763985610875235462534123171430981206078722895216982028801433143790661183365599585618916450999662045291273514419129932533953940743523522535582576314091243916739339417573408181554254893277371304372700725454838699364414870429853422539604530603478220254893745716519044624787751769937836138790002653954094133449350511057225081496642082721454)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535573237251032053753551035438,1393965406418209002295562605060030373043247,2535534550886844535281304902704,2535602251470702804849180711994,20203191565917416657040511674883142,20365847024664450276893813787335788,2436495720228649482054496197741,914746799889189085788320324952079732972654,4040839403409636916887861599345,3921997159638240410497545673842,3852672517438259115103194717299,3892286598695391283899966692468,4050742913983030149891693354101,3931900670211633643501377428598,4119665323395141866926994967670210981923143610673255357559,10225313145530185088350671089631660221757669095337778945144,502896506573474346670940203944431533044548187401165946,61388644613059327805219347211500925995791365119100,18243686595566799392792119281109381603924319357,914749458669699214114196137807873013062782,33183686025096262285889276093865087,18243686595566799798841288312948624033281416321,914749459643373729428114477731924622384261,7493731031867593488504720590343246193558232199,295009779797226828402891913,15659902110183866727165924483832971,295006385145924310243318924,2337464144601003520923533876365,86967956467186822784029574054430406364298178665616,218841106670827722264288407,305886717522460378378935448,11419359161533538392287185885033804085610159259,2505873560772269786176901356701,3050387024349344368883466542238,2109703727635435256167126375586,7493709241166497477164406695743588637710949539,2139382853850607218198875577508,37488107906035925949606,3723877189608089100496201882791,2535534550886862549679277120680,2466273990020326920764349258921,696982702357035293641861336877792607640747,4040782583748739252703300099245,270826392851934456319057070,309522645737393088470424751,2535592584787124941610959248560,513810151120622790387408049,27156904261108635737267,2921741598154763339183692061876,309522645611279106643565749,37192960000856573123779,7493731031867593726221853705652942959599099098,2179031998088632935745348803803,227305210955793597484276956,233350430349677102063459549,2456330566888990515666221800673,498096329399196022596082917,28558900509164714169720502517013735,30911660023188307902869586647227625,914734833104827846384630898353179348573419,2535609513438434760912161185004,2535534551182082530045391183086,1393966071681323180664251965608642059967731,11419266576150928319646690664445701530267688180,90624074787994814455689503248164587532471642135801,61388644613059327155904885710241736028193162468625,2337507670653596706383847398674,11419370059213399812906948604405713355138145559,2535609509748077047486421441871,11419370061207566473701665886948176192347053399,28272990837787555124174358210657026793375771929682080725911591459668893045,90623271874010179231394401588936138572236996779385,11419370053230332051832299592509175001618062716,28272990837787554928110711777870531492516310591841082237864452518195273114,3451292826878363638673697162126861417772410356635538304513194389708194,1197918892624690987251165208629252059307428,1881890116753464543982989548980,1043089252366004066516258949888126781941282556577315544991805056574590358725119375810843418063,13630829150130953333196330930281937,1043089252366004066516258949888126782063897167085077577797553239831091239441397353620538433020,5615734200518195016538153670509214645094077697082629332479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10100710169448597316289617743344653666519819610376419874340874618467361111153067261980681091724965632008432881970628497314100314748227231862117861227981357966198770029182066632915460791194201919157797981266586544077614279499807856580564447176994885076476374982402116066704094422959840011486401908570334424458741884262195065517197117938679150537377636754729650090464028270570651797901451785853392734629781322861728346672682967784302636762671885753015584144040679554005816250822853236428320027553396418924549372628434787519861701890413359653636460522931782250288633690975826867420491850390446761462074864397701518264579131393877380645135457989793488239686885684740874223820657841791132528647869932884658942259657257177386342245191269461125970935734301782918705821929296375708175125081189936623848705549396732531326691590514695970799372858524041662614388564741301526622191970572394110775138154855601608917193457329393484334091700068876126437941007615897119656806973783580507166568699165882420216211460089884469647867538235530936643923830313088795269482224512002148692076186088435161270446843317303211764130068162657886402323322913034657928040524846497298116905600201605955839510751567962702595891266538867662395446486688566358478590613129364741841848044381974974012394133144591963399010319206080776416506851906258425537067790090947396949644273975916431085980976761214426889904903302831656254924250821843758551925516710866043913160522203145815903163585213877103065083375539539323482246585738538251013472743135992366106493335234793123333863609118680499831125423383776921538520361545037580184649937474642820290228086379545098291457728970356439921541323676898623402531211047569759714113410257535378585185935676340070235685324334524194260443604976603082236178280628738936618260424167656044244228216205885419839647855239855617891516859396056622497518459846661349369028907752784427791358762936509109594026784627256656891952617749951448725106454893141017174913077896858581059694811038879518337224057735752125111430189104425248325084176562243517809633704459559955501764409815523354479211011636041268613775431897038850487593871319778648750838262759964768174979724559229401290210360201612324755765628382217581927863920487158305355347501628938140186398567327626747256929327784417325273348931765990594610832810336591305483992974141557031532814264823822308442562597298869398277878418531317188838051623962463247251539867911909273711887762334980064267334235665545889034217961466651594003801517647572127127166137082738892921019977914680038243597992769468487574836178830098529123165288777236592562116542565771786459852046302307158847551077977465682753363009598458638336106994249560039945274139637757494943959917685165899467420989072562284772538709511681822339195933727456129193210227883272698080196282650661242520234134151268880785009655944018590915191623028028908910667215480199500474077118191131159124313586287616383791802824228684615348424877534679253531739437449059363431862683821416799060846032952475111946914800030039458281938664490567751229278233581814319204882657991879905488859221019341155800764518604282082546436704911726676299810182763665858728411742684422555493857625936869212896)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2337464144601003534117673410321,170161873875532513116779093466077175588,3763492480381408787072150282021,3931900673015845035858402090791,299840169602647393511415593,1034570063735885040519894489866705799749422,3073802551848052553714278984020669069732446070388356737511588738899773,170161873984513550158314809981844856646,1393966071680818090246858010155910054551376,1393966070950968268045935008829224999198545,2228544761005146494850167873362,4119731184140978553899396773884080788617564937750646562649,227305063381841007807864666,296214868171627981108354907,10304702155319186526508251350572927,20203191565916973827344874234716085,2535534550886862565072977174455,36749301304219057397688,36749301304219057397689,93546810431907584713414946841521834216348663947235,301050276284162521898295268,297422908529473087269969893,279288873571240062810693606,4107678717906165736,309521760167611957566513129,170161387127454900003960326243988283372,20771653640420629622718623569420272,204718312676478827893492979559597645811,31436548886215157981173,2337507670653596726175056699382,1248207171085227671917806529496052273163764770525093879,3783299521305122723869572931577,1393966071437904593545115028827048378638335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1978240465530203985604258282628489520137125363868841349542871462900521286377347358254816868100082280178023682169539290072677208747628341105056011049462933191197030773353103471396686546956374992110136554602766831911263249574758534822550604646600808132560768000091757013198792162538328688463743285945658104811136311829714960307259213294908729220799130146135645632581225422859456562217166332725874777421389338933849365799348135697541996469281402254824531000819172557789484590968707022143304612435500313745281731055872230645163766001649044176427880636757210270860138377454165398269429251795280739567700522243225141240844657982749476865030610807802891423092810268025042151321712505254016695557098575366450275156057221026245284578409349701999560564826851864517491502788053735031181467452337189554062839786365663293868886753428309314322867808696235244894133444546564719865015349291351029114724657165232179989603641175896974633402297894449579922280097912728347080941850497295790115807257137877799774403952388731765834217023372301302914841959904164194341079439130615476401604927613795836792982523551245091787438445717358796528360403938259811945252804775961441283725800779706261236944396796917673943902759274022738621161624409068463037707127467464522675169594323362315005203983950226807729782607098396337167235458284348932087113093552966619010404031547321911350224912380144113919423569801185016035738616103103542184953691259258014741664126005549292923212632406906350208245990156736102553355944719848048752357163508931014074078156115296680193167519450185701647807799606564630819336030463651436348464387740169471031211059922808867863792332144289795533264002585650392659613889720743350943066197141076794308993889703788566263983946098457904914764814067115380597420093324424924685736279265303793620341687908049978125450961773763062173990259547210459122562931568154544343515741786719215807223206821199892806363873375355082650706287184520237509887531018420854697106284131703267786957775525063440686283565150842063154343745112274418712492689516558499465284548291136241022484476344862654219991150896524143868873159888282598617063824809857379051123534356790054833242370928532077227621812756120596109727613723377105182134376499760921649869111544496402347226162099558041099857124572150197226066134431612773161385658999149928604925377555671210090912585171192170308686427939080977561673860714267354398402122558591207770937016430835522423489463841837372194906068226405577719071157899309929690986857905895251108403871575211522553675219945263013155354129159161822072671815724030464401072089258057951315006668168584941300668494419476460546162426815850584962694553666080358203440316882383322452484175545366191756913651311260279449313701890098397454216119557262124401235434301474434643311210311864278656912299991330332524920890899593440519068537516508435533817629633355189205626356419910646654865247677740017482409526843269891790538017051809239291119372240575667852352176160894483572196740593619754860494477783282397781791830103819005)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [502895776268746819076542077066179230188908804988674053,257528356446190115055902729,297423793973223808626892810,37783526016212301488140,170161873984474864384387088469011472397,2535602251027890870691969638414,170161387127405333307216085940023074832,2535592584787088897419703754786,2337507665930563710560560652324,233350430385732287898361898,2535602251470738844647759028267,28485105777428551966768,1393966071032097902831402616069931463352378,152369039439114706044654116160754972966050112675899,921953237446683983492639817489986156980167635290497084,11419359140930504457620989855024794651264819261,11419359164856608381749475567293321736311021630,11419359156881240407039980329870479374628954175,11419359160868924394394727948581900555469987904,305885979580635435764916289,305890997725591199973974083,499298908349729660140625988,309522350535418326652198981,17363723554511601278219570327593030,309521760167592156693438535,2535609513881066546688106078280,461828407164722774384025673,454574852247034997724979274,170161873984536521077053061236541104203,1257898213499882300444222693453,1257883702847082958498436784206,155537525889351312689712738602470088783,1393966071032206845183851085921427375005776,10142205125085246017967721440157777,10142413177599551355144972179087442,2227012523872751763698230002549306710761555,10385831787685474004658636735684692,51427853737054988173905651330608234615257904333699588082114645,7493731031867593646961045618871921380646133846,1393962081968589779969775624883709890109527,17039816640556232254009918674562183241630752856,20771653702081896955120888212365401,2466261898843615275038140538971,1257898212762012445133373874269,9817854989305323991041999526207583,112543119783722686014720138396286607072905763430497,20771574454571847300544949191090319,1393956100524025627040793494126047630991513,2535592580064181927614629716286,77467972860644099158975226086722536908492767502655,10884026937243897532069148304969246812118622557,93547479476068864290937742145630604192422403776924,307100217990371337154732450,170161873865671311404612835625621791148,10705648194920556672152526915038904631705215406,4468072241212072368,13470880679266367778733855908855084480144548273,224372795253541970067352412960925354952212989632991992969089241333823310143927,1267801731894731082500184089020,301051014171944261736047038,19797979183146072394007623774642623,11419032458559254435522058028015713821002047936,36602375751213432480193,7493665687683042392767060768374501249753752002,696982703330828668123036808334367241249220,766338392143570284785672902904854663971011275856814582,309522350427358332196889080,93547434945363846906467279182719264008615918576124,1916581957983502659864885479461641421857279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1528312577531793611108605390743030356451072265208150654885907737505614262587692299676680504471229913166586429453979680802433000328847271322946726199068665848741951953387220467880238510604893719169942428486419352016650262242505291024628123311656671126664412947721249797067849864162534958887873722013784696007427465748880791585219346712221623195648924872510412316993757073206799101947969727930352517185503779016512501951004555768890519846576975622801847012426782003667626341949279298374843533819164302305220858121782198435891675935223260637103903257226204709698898093386718468571720432927825336544227768707108841739749177942993827560449950286406997068014960975845013374628806513747346568166826544868378074136820295153481424282123887289779920506981788654033870015767646581182543687019425209529452692231425176453858443362536649563505408056266641344724026374227994321180769661963397772108297255548699239958942052066148447842279340169122365030666503539884240599960816770470953398457795027641365675257331439070680383367372748408629609324706254762879864675926760028827399290246311080842681670389707158637213867324383951813838835255431795528545380480012557939536828727914483459152172622157183075466325639568884303760166530665887920287132802942552390387820978190121458903889492281394720196989772532345877406701959789111467008718218319018387286524182626487647893487367305730222041681595759382160198189566809114179297125622916593523304904798128927996880549535472536688386246714037233244828891901250285800763404657636692530104535561265851385257494833745888511093442780552503408867833553802949156771181006008296221222677794149220005998656425956679715084422377365631355797828226630919289320184641417461860653431758210578015867482166059962485611265919887291631407613315084994176141607711335507199362471717983082816501255523372703839377271521588889008871764310618287970882796638181784507958814125013183831475627868159303990431347367878268866773072043412797877474123058546972552965071501578577152700767022011848451157464130582341151196303076934922812373856971981896303866684764390184615236600174907948799039234283524594208968959720861075614129793025092209882577734101497453315947991642137642283020954207459786943398903976976595182275699190334745805951463391379262961116623308509571880794487565422178257053301937574657407009262349600485954376821643016729516507459630757190581448119330052818750439773288055936311095427577243631605250212161366678148273789092103068421902020250979492220348863876040498596578317176137418386431776265528481116516501674857773338048126633791551875479656762372458087682575531297551158518142027265547994063164960314499097874686934725609394052906456515986923320530128352356128676313386029905490065051715327748650458785194154134489827021457135882857995682412004852343595304172435666883295453317296904395002226444382088559941429678917542419569057978898175334890151242867124452623184966646499247681379689852503453063899865310882693766172255476232742407932003181515752333810573690864227838991497432425777429727685794304111593865399588771150144402230386033289622935114676996153778451831706254734602658536652240147247060609605995874223710536266)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20771653644047259471552534679921177,1393924860663971488711188724123011938263581,93547434945366505687036860064913628713131965686305,1393966070951057413026799727781567513502242,299846662856510779992318500,151545622566535788097112253236117774885,170161873905285388971945809926000222759,1285060426521840917223159052494453521687085,3723878398533872721526152503855,1306841820668686439800660249030560608166449,1393962083347793628182385701033436276597300,276871759909884330202276407,276875449258699078823486019,13630789478013877315126746532684386,309521760131525973862294116,309522645665350890280362602,680645824944624483083442143126264818573948,2129514395926921918788456292990,81756933848534357692519516704634184322,29856964820279730287453195519697539,1677063050133865967326420369519246767170182,83085918475215905487503445102160290439,27451998048305802551945,7493540445160713799436724301084631473301103243,2535534551182082530045391184524,2535609505025620494823252206221,1238062155109366094078000538255,1393966071680818090246857992141511545070236,20203617475326897377956381836190368,1911609144309572045044108010145,36602664190497867604647,83315585216073159013850702208935204875939045712553,2535592580064181918811824890538,1257898212318335824243342090924,204710523389291458094909532870942696110,229721881895328937477120687,1257883703437594990024479646389,3783299521305122776650426032823,309522645683363088960823996,696982703006230871793214283726070234620607,766318296273038642520271984243927254665015637889524440,2535534550886844497897369412313,84415389364680805607074517873792262875,270830672514492581113635549,2030458638093624928917679940318,3819448341754454753,4558181610442859236,25475964284228668315058909844972261,2139403409131369572242070610662,301058836564314606005330663,6277865082087069254618259835121542987847719320368486556392,309522350157098365767033577,309522349724715409822098155,20771713137710892668909009312326380,309522350373271147880817390,1393964741803785193176214350598428331090676,1377615235183951320220501092234226453193465,276877220794718876200477434,297423793991242609478181627,11419370021990472284939584711044106492895830828,85080734143383199721626390246577939246,1350402616338675437877422097699664854393650,85080734143412216007620714575462933299,299844891680778949317239604,7493540445160713680594480529688125082985177921,309522645737386494085800770,2139393737577238715814478750531,2535592584787088871020418605892,279289906697023172663288646,3723878399419406447471489753927,3109856503562993133414639051593,30992789678531565876401078630064970,2535573241531235180188105876300,309521760167556972321350478,309518217960358054099690322,1393966070950968268045787398847838303822675,37783417923224175551317,259947536305046874896704343,2535573237251032055954453537625,279290349400862145136534363,3773396000990821726650061562716,20771574454571847336571547723539293,1355848463355920025909220346250006740280159,696982703330798934589404045295049274860385,2535534550886862547480253866850,301058541002038669656859491,11419370061867717826489801632847717102651712366,257529684737875211390460783,2535592580064181927608186348400,696981373615926283982157780998709385896818,309521760077513567076328327,309522645737366701533471624,2337507670653596796545680417675,3763488853013203726672420578188,61388644613051351463411622556577586402675459826574,19960000754931576289883107172819858,11419370053894864920086342922225339546956211091,85080734143383199721572292067951682452,85080896155065975120181635654026568599,379621450331966111025308571,696982703574049205384822085774369082188706,2535534550886844497897372558244,6277865082451953807973240049325017115572540354008636990424,766340219020616948414320667414415873607623534997414880,231612119979406430900260852551422726796288290330766054824518140016145959494649,3060342538362442688308166009850,11285543799979575984986790085936458007433192444,766340221295559771945314610953871731057477145263875071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 45191036308375548640243514327359772391799650431695054298962787643936834396527478819344593601270773009457697708243131050561386306395094094351535990287618095722143654865910368321074181908295099425876241471031590466395455618802377089910475868698518912613836150683042573443659230556653219223037967369508878755197880211422093475473565833680562362150021882730582318412295997058769901551617061487751747003271156196978256466440098307487340372935007935938981277559421560501133927821028258691761727020144781799826384692720883320283316594147195496586171288522804942468994341098859302032421545893204930864415260369136263289230232953749614699651003630828557558148799341784773218499572361410402033965314843801206815967823243838503384268392505765606281875925776947212254499125030311181816027289299287033479903253145706979103399657153801061509261803871284751064993428536826750320447900655099089212901960952879754742583805249081502203915040581296209288913246121665777607747872138784152875119846481556173886939889733167967272763988220295239873933760203827593749411413229026441173201858748219615173173369600640890270618044437916927710867922743477678404094183889336861814089116319173617086037617510257390402662489569148858529843376941732682397951696900009917149401726478838124530113932747015253293383590608555138026016143945859778811674653584835907044153293606979401130834198267069961653915376665424500352023053566253424711714693769554989675580450197186661221306511702630573278302324423938388542469226480686415081251040354940458443193822891411399840405478021825215856198462475350370424411579627957017503076136992622930279022167979114312963926838742962767980089053674102409145223311810139059031907746051144054540459937828973924862285649410276126283862758545469615941862586021103776201223003500859708554010052603331001933408253870633062377560531104840376314940512316353419727653262622736112116585019060387604945085146471010698005702173690547406596011232750392897345204575577467778384426877342662838797322914998904391775736629433065389018423042927144305460221453986447782367866328678525996076802995344753030376552674486219643138549015751547171739663637938712913669646516522937846159600758430044128612837565357405502327045056910478069219229315086829788289158116394388423002167757727629976839688278113535273053056557017632860476068182025778518096678337172799627747586694567862854714212982695557447197734682737258804678355262267242711295425777455623935213553768090701862626972508684034970169306164626598730475809378045115155885504766783739337357104135142149336248692728125307709680318968215269459233142187167857927282111121657887199691523242015373111558741877867350503825200267422174293786660078348399577376930647863282972925533257862701499092276785910636655333212393540404804883532515947800257269063823979154108360525755201257071976018286325430302259980902298577063920655769023128870045362690292406971674610043111231913920313591117991228978055952526275310239182468190670368769023608219626008620639713573441619006611958730989858035462580142775747178884743563576987523559548264105212077477000111043221287045661444415954934360254970845928828590322652153227152202848623194980025650726493167651700864928134885321249245345368126967058048479879427650651212042788572187033456626622793990507932931455825889406054368573509470709717346851120986641141847646427811519943439560931654620365758599345736076)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766340219020616948414320726835537759305876730155377787,11419359156881240407039980329780383162492527740,696981374102832873534429055931778861933693,2535602251470738844640778953854,1393924860663971488710450692226048591144063,170156843362579413384372773627201070209,2515763781869519401528608433282,2535609513289851920640214312074,11419359161533538392287185884943707873473733774,93547390017165154835732496091307252762108339954832,85080409535713575534448354480558089361,3109852876785516261938224768147,286549217377131292467143828,290177175950145438522713237,218840368746951182229185686,19148456740462296943034234454680727,19148456740462296942981457896547480,304684728561435147316405401,290168320431994189867558042,33650104151658129171611,217631442927400348351374492,34535655960183509001373,30107680711777067639966,218840368747017152926852255,291386101679556090804839584,291379607488893422549607585,233348806801969623220888738,233348806928120990322140323,286540214645388008198775972,291386101247210526577271973,291386101787642481861731494,286550103253192394753189031,11419359140930504457620989854934698439128392872,247854588273604686532322473,203122709346136952289895594,284123396131972642269045931,11419359164856608381749475567203225524174595244,286541542865004510814938285,203122709418212138513867950,11419359160868924394394727948491804343333561519,276868808088519353312748720,284122805782108092918670513,170160737614936296251259770517857772724,37192960029468032148664,61388733712582317708855005364310489873602073666745,166172810664572085596493051637617927355,1393956765137736281139479966118867197240508,37192905966481294402750,275659880251032605258065088,2268127411224274621349735179458,146230333572347556178152107916022523075,35422018535405177447620,15254194488524252841408978631271621,170156843342767539266461829307968005318,160191121948815571131587991878788981959,1285061752423184762715970214397955536069832,19554471353113633391394306200446153,128285755777822132118858104301908403402,2327604149305485279923935651020,479968343874004520978752717,170160737614936296251548018486195528910,1393956765137736278721038031079250142176463,156867484368849013069857356745461212368,156867484051891632757474265091821282513,1677063049808832362910771954400180547757267,111661966931741680466873888959128282326,304684285785520993182590168,156864563384901453362015555300866925785,2535573237251068093547833894106,36602159508052907959516,249912064354854254770968840865172989159,2535592584786602442682270524649,2535592580064145890019101385962,13630888574881387629948059094623469,13630789516704225927292148277978350,111663752279013594183406598375925228783,493266528736527943417996529,478759418901152393321522418,470296938163849989098579187,475132641442308505797403892,61387797048615543051446435951649986379897501197558,2270475617633979093232008626146389154604280,9612937585881814501907884798376034389366322904086359188730,111665294049197341892448867941690385659,13630829135621776633729820454429948,111664969342447779731961811060960961790,13630829150130953333196330930283775,16949481114301676968006469398204439206362752260,111665294049197338349845262081811326214,111665294049197340711028503516633933066,111664239264854285348659116995899565323,111662454066129125075743457971095610636,111664320344970261942849468713617597709,111662454066114617965908082420999136527,914762088850905768025270879915144945378577,152215023827184312238058231641702212882,309522645737382094697047315,297424236713100378507420948,2535573237251032053754893411608,30586943388243852857990029369287961,309513494891214673652786458,170159439540719244102417565291371570459,245252951054120384636087392799660188957,5675490061373874526653030238074389360638889241471836233748361870353695,6277679483068732554071579229192523159845486552996530890136,252571818539477336479229078406765651354,301057655846588688633406876,170161387127416214229888441160540890525,2387025271191850134064002114975,20771099043283620068165825055335840,1312286338945485643501701921198131320726946,1393961414839325473588488335907675859854759,170161305522378597850157267566852318632,3050356800613450082207563687339,309522350427393520863946156,2535602258554342601146195551662,111663752140343758044618678271417132464,4576211425201857971,170161387127454904431178875342951818681,2074512854372488488235993495880485818738106,37783454024602115384767,170161387127416214230014561741316564426,2139382857244862179753859851723,19554560545250427179378010209134028,1393956762541459079506446559727652875544013,270824178864266266725852623,19797493857452180266993867310769616,105021344610109529284384611768929822161,2149287585451821041273694201299,278084522940468078199449044,278084522940468074441352661,278084522940468082494416342,36749391376205698672087,2466261898843615275029819041240,31879811257309774587353,34093060229597429736922,170161873984474864384369074070501991899,276876482852898336198141404,301058836402119036642305501,280504588657459513487664606,93544713900517412335875935991827930934149658191327,168167707185055041955837762034478622176,2971207224918288568648252925409,10304612958345951031786379854620132,93547479481507398039384809621962463945739520452070,84415876746694950045612314105944188391,164842852383184686497463024529152026088,165507384894864844945265943631678055913,137394892082911251868049577824541670222937360999914,156867727846904408840717657774124082668,1393962083753352669225348157814283902821873,680641837828663489052670360903226650928627,680641837260637130753822843051913214600692,1393962083591638152510245866927948540683772,3050430545678850488929169843710,3763492480380958365525487560191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 349650064266228678777016777816584006995065478336334365914533227799211024959230372027961513835379201289824684191734140092560405262421588084544137135523361542725632415433295926902033927748357175425486403345203344296093542279117915756340682016349761081047229829326134236263063108570491291462318674459080107538638716747845925545218847133190233149809259524395505845079701536889221839217700796910592843302191804116376424925456312377627444756039745655230110159780937628568101537269437808143594674404721936386676012646988806833400930179659044357589456930223216379283702469330615006930369942670017680786425264509197948656297518302936199144935974889451475902749512065710260589635883992540547982081053800411460401304452660738268983071215976492919916658735547817341126674640375942552590821955125680482097954428358558011443410901860471839054995862012729250447492250442798164471553112761015631907925586549427303620945337176370764485681852614433498145211468765014420370331569605744391585433596129410434643390777160974074227172599292171870580659030713751672553107440124518624383580680848917055258399221469007658099845790352960031354560373012556002926779750303743974882525929677033316033455511740352644889058105667538648283059163445369393071942972997472028046596968711993646295619963148806211080309316625423271453221585843440231815599044934126156277807867179585054118103864576116161338576786379655738067412894206157290866574910108565481060847536897250028343413233404486182888340871186739061288140860363808651180587407767175195728547509815878639847260150593963333290320071000878111034841238484560100937667503570731197749622914125865028104579466807401013223765156535013877502577628250585264853276776918969615878794737929286981446629284470387564125462588712722489329224670573750444170722187186780506367674138225730923796073470916299455744101794873372378620841891551325275782316281722835962591561905930462451287437164373452562678006557867084949112049999836723372357218702844008749590968492052084801179445160474208179732514065906019962991473590618243070515717783283418662207956275102986510598862450888188772681356105800560521021523633763821645337621225532115279392148127477719932378336353692801962412974668802708758119615091991566567590841892085520780431102614374989920845418428099927111311093061203011900767632858255475639835745845052865777886010945387399484317340853221755557389724895031286340759139930762037225789483379237598591282196883627944022965058390418002711809343133837951023837698979276837575655515970652104702269451770370967936637879286753620672480990495898031728741878729749193279963221260053061937643232174881777396291949600612742168751005596996110505372606725708526589898633413034964603917962397727174261560518338287596374690062669866630099775581206475535148840903108385760397731967299577600257000778415464621921656570437191989139778634289473445491910349922122609128090092507379111356021670295769728443609261459958914173278692137421338507953889384175312685901124746856410531911122695547169745283780082510491740375068723030373831238051279391632032842999740379283615538306298040172237658655641703429908340539388862266060180652530022008013109884771911769505701022253397727588943080562316863198621945567396670340702507571014713190781073123864098648456973720087108139555761924852362880944028710436478267994533509927731677589695139416485821815840051620841154453313293655855139776754889285564103470470626478645925469079294174587185143373189688314699946258835759455492283008335857306422867163364604516226576388949296460)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [153552027870888401300792832,111663752279013594183442653564981814794,3451190793542450181108222007354194643597496569405926848664029436356109,4248752881947676631532667872782,34387865828215995049494,309521759789248006552528409,1285042478617245881435813109195581471073824,718439137481687272544465286667720079453472285206521383,20771713137714434443760168842044976,11419364617354390717664319039874379930538354229,1393962083347793633015875172031500825929271,309521759915375184396985913,15254214270175963456093280316827196,10214966463680302749065745340443648791373030975,10304662544862787635142154567591489,170156843342766330045494309499440473666,1393956765706000319089577135077272340145739,19554560545250427179406597511456332,61388778450205602311549302610643403261761012344398,1393946128717572046479112307500070808594000,463037331867347935726839377,3783299521305122719464814519891,2535609505025620475031505643092,93547390273088070411992541528747732599874067539544,93547390273082088399223794743211567857553582073434,17850550900183403722107629693609564,17850540996659252462246103799473759,170161387176930189171688992230809020002,2535573237251032053753282602595,2109652950389792153916683855460,36602375933722696132198,218840368692960791444596328,19311171596153290128352622249682539,309521760077517965122774637,309521760077478384851756655,33945864616756353705588,309520579377813059704202870,36750364191111018456698,921953237045254229053586425873053388337469466416916092,36454369571818324633214,305893801954967172131595907,309521760077504773130823300,309521759915375186545485445,34536232493505190307466,588077058089850242918679794960739932808844,160191040819177156524906296089783838350,218840368746979769531508370,20771693319792293485995137892099734,766340221563206829940380081576651560413579825017792154,20771653705711035615192017739720351,93547390017165154835732511808967158085034360186535,291386101481397707200538281,20771693319792292819418409623365297,305892768648958714129426100,301058098604442265301821109,305893211515041625350088374,2317690958323325808568800913079,170161387157184810844229622547298395834,85080896392775852466333774888106895038,2535592584787124941598073857728,7493507765422902514799670151600979930830218945,1393964742047491036789078857377711033427650,20771653705709708188244237939386052,11419359149570486430222943028809444330950633158,11419359166850450375426849376558936114595112647,3109815400085126236027799709385,20771693301655011324289409445275339,301056475002731203686311629,85080896432399606901702925328810682063,276875449727126210991498961,696981374102783342633197795423546388784850,253228319048638126180440218127293556439,766318296273038641854440833779560001577433984505489113,36749301304219056875226,4209129131350365186308995196636,692808845382553042804324980233690107499869245800503230467566479071,766318296273038641854440823876036587863041056970123055,2268133457181772466008769177392,301056917940763953852589931,766318296273038641854440823876036735436993646646536124,301056475002632243613280189,20771653702081897495618814194493378,217631441774221533327304643,307100218566832089459206087,138850149277464321347359391182377375943765817305035,19554471391804572695708851207874513,270832296386511996796020691,2535592584787124941607737534420,291386101679666075253614550,20771653708128592628968841909905370,282921849910707452722292700,20771653687574787299893721257224159,20771653709336484908462598176122848,85080734143383199721572292067683248097,6277847118769909537250244956225392136881071889145352431597,93544713900517412335747172092231445476446666237934,11419359170173520364889139058818453765295974383,297423793991242603572078576,301056475146855187855190001,170161873994423121152534274659233048562,170161305839356538904511919130093037555,142243623358560248810873879190975031284,20041288866599567157721070138828789,278086146560290300984829942,257525994920620128942172152,10036337252264988634854039911206729518101440507,628658271104512064787127259304482729858441916962071784948386506751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 447600018187276539652463236241462877720479100017825505147492697235001573408002110852363517434612982244020634361000823906186230395426019224565899061564453209659875318499799305760104576044040181814959247546306541691648812521494697027674896074479490701328887909485895670278324783130724760128842144760056443602324582019449277206022397046110317938323208272544303885698855456774529312245543140242911924764659252371679567208530566813207249943584951893863907509319438337647484908116444372415154466984038334537345244816188764501827904754731722494081316937769532988655650477356767720013583894521355760063398075354681276611693043698099150226200466054203927297061256616141917911964342890672710222697764564124107849847930270929396308607107609678125154261461016879405672505456325902844963428542584168286634981485414299891919510800195873447838984604461451385371765058209977321818094898361751450448146526502711727161274036918465026991207062988481601302230970371148002700426105430377279670687711498477455808410078420762015297041784682427191236917865613103536113834538848024059621766181404494147598807184257692611985104329713753228082075559361802990649539187259884304402424079697203797683004952219030055448766830439115781616699476564652731583133214566599873328711088634089738293404818514413525332127969001342501401032956112899173511702271431636308434167370343033976516309034655589138209217165325376320759638842875937137792373699431257416917750411367162244760386279186905301696912090641453411069581053977099193658284751029152330184468291181909106527927133540550380754938823125482715630972166944233215353847017959718460356341382847919339185778079771783180902878526240987780176370923463857744595198621389131336926230136270952603191752306491816890115554119992107436169651282996634418615416190695702907204366398119752046742640602124029366918825270620124427745028573389501669218917591256747629933259740079980868241255498959506942472255835162734428048577288126262993439108935569171411232236378870768152733718522198781461105402593191044363092674313988082813539053679765155031443338684275319787139029836747295118969871036821740440844082647271576562199912519087394160654342934683562794742105606299977768119693110106290114978787013966021106377880876372625632012271964596236409306674241514582346128134670906895077946715749950760701710607782706497013595647983649072330740137293539971753633722155427806470183865649486196860800098047403970360403267604089163320280765085275490716770929572483176765799961274667650447626944794991620144386934967526276190446944015030599107639231908837899355733833619522778608409087756461671197256473409621217470046425700747955128313681017252313278583799125463692180873896890295870821431723932036271773267597241713390823095228214754809490532672904999887286666673996658793753081980236356112323717916273488868126164705688057213629469645149349345127996387585125860366097344520288502442066263692745843443350732505357955512979002959535685445904938077549213148054378975968256152261630608536984800489012003927109319971269173620091671642073636262565736874281280945515367333190023383745755741798771214695578703104118038763884421059159465952726477837227689633645026900198284096762127138102100938949146322610169492405394429893368531262213878616535366794608132510772877666449523009981488732720988144243221117307570)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [502896873064084296130216545992181108421783234670766087,1393964740505710988216128114180422360115209,81091670744159159619976816494625859597,2208751026087516304783259871246,27009258270715322574864,142243623358560248810873894585479997458,276876482798848541182437395,203123447504174285474506772,2693815559385141724338364524566,309522350517445710927603735,152877447324839575794104335670533433368,162184477570773288781391454091856848922,30830530399284500495442688662480937,11107110615134766841710622758775601635567872048,1393946128717572047687004911189232597608497,20203577809255040789880484108445751,93545605957549272385881173234288955437252565280825,68697714047903646891481162340115259156244784031804,2268133457181772466007695435840,83086567591561058623177678062009886786,93546854973508285196576060342666380652931825543251,2535602258554342601150491011172,1393964077190173592419281090404802507319416,1393966071437904593544082011158920643750084,210377887631161691622090951,11419337386787721639637101191089153359748540703,3763492480381408793662777600289,282921259470781905940785447,20771653702080126247838195236743464,20771653705711035777321604325058857,20771693325836921917491555496896810,204718312498084897657529979871951628621,51428246232524231012032028842392909800209097516329808566692174,92084595040057246970489085122080652785079790217594,1383012558077246512755287139953263919933821,3424327938876040218764349818908178214996061208105985100842981739735445,1383075040069301583723631942694558108363182,93547211872572991039881842452639767165422984767923,20203191571962488369109339651451319,93547211872572991039881842452639767165424863816153,1372130168881294640511029574571608393951708,1372167390591788898763773321962621244320221,4119728190254740628062283557252616779259943078371171215862,1897362868478518869947597260227870053383193014626092845586410918104748144120834554,51428246223549514832592274782271477400887824518069794697619967]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3284996225773824623905434189712443624022378696018155882928203337879044412259697650444422743519616920413588863155614146106250685388225382240792323603545185197208857781731858964290740463952073990611117617703049772879925648665632307638435166777400974919442340144455484520665777116667185092407341700892629037734788930620236153233171778968600497745209437722538649563220091237173902066073931461823360092183880832031458850473404177916618855049611527323252268750829491673491859631953218563470970691041011695413762641122212784476056383520595848422481086807773579940396705541128890977287225839247408463306681133979377122633348242606637765757744185505114604952981552479376138869199682384659500218075734851438078057708004578764594698294804061600657252460570035270365329199516991295559149526300898811770783024351634876460666001085457562701905817802128100180460456525978907598005645962857708921500471966972012915844666984555358062104987195928766255736898135097928410969425279866934169310100050049481945249905279718330970713586431259755316421088368816227065592911682111741663827908088700555485763243012374566455135827610922005232022458756410802956224255462241397786871451209536208465463458511532416316993504925518496603363059227535018419313017504316363622955286133293124707343142908599931220024528966496170413926424776315353214925874538910419238566473500615076841804602639585997560250480400670028185878514998595059808282061544754123275037992472705194971143630565581868177211425354273008324312354199460635484831114684371353352464425120735367440378739381169975512596689376105385736512896910662264586580481526194633032932662556507937799526351551680335093918951790669507046507474229853067860778493838446058003787175246723486438686446599938692627305690963960711132555141089342399848771568114257199667958254405922089526811351915124438167070696516233188414859109538035025422682172943705925084865946101222486370169218327226797552869539234186840183142426982249522587058815180610639414851966997030253024224891383269713221588335768845991743769849078352937187438070233669118209491766829135750462396108958857238711401001455180698852969986821584904353831803497442716775389393075590397680488654456246628709647528003670574062182469647078718545751386527401310058175792750242447966346449639711125580091263584911214446979584118327871765133113085641535275523924861387671998486149637774453581654570253084607225299926637194722132954562277602439498149412823215214986435519945582971477537572117912721604175005328723551104876433847099168347454941158655143993051460892738439291465576954873620668611795598401694697690300939557282509004039720577911947133120152070407337421439938186623688295942225060314663921089060253565500904848931218614222917274550500155017256748762138203994917594590453706699989656446113371560495037297356638290728724094004328664072424769063687401029731554735899745203897694772806804724900273641820807631205294437466988890328438761465840325562855841642707355838051510605932010640643372686746520997092494472553766044385612063164961787829)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20203191571962488369129130860751477,2109704938332592719011907382217,170161873905260001530004138482719796173,2535573241531253212178801404878,18661797760680613730648160872967120,696981373615975814883241521659121436208081,85080734083962077393206224299293125588,203123890316088651740883925,170161873905299901394713714473835965398,162184396312374597518346098795896646616,1393966071437746086441955287246466360552409,111665294049182833010897317607831808986,124962280120352264670501140842629311451,11419032458559254435516011775496022999329680349,1355837829613103192037472309521716237052895,132938216032259358608152706859912145890,162184396282660407584032445704707517414,165507466361258009233949879826811988970,1355837163701031084945828950485562014575597,1393962079453521469097545203649417361763310,257525994920628925035195375,1792740300332662745948470127600,61388778450205602554958028522312249198171047341041,2070082396070174457557534649330,304684285785468187633429491,214005550966275606895307764,2367224277700580879266473061365,281713662087026933195385846,20771544757311301860260134815804407,286549216710475402314001400,233348806801897055453457401,233348806928121008575753210,308311357329288577345137659,308311358410152487914056700,308311358338094893876128765,281713809678923537602325502,11419359132954730814908751964270902661713505279]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2201663392782672820298132903642884188567697383835430558923270440257372485834571156822149157094072469214194532642324759144201877633410717732197918416307750883769677466876310980304495875577933466799676397626809537757229128841256779412575169516243706127597838867522225299252164861843023251021299465973440812103037672674821793022938111404526421092022772449126175728995918708841114504575786315490361429709111947029438613119213372186798961514712385651680299845205580739722913361742326107794690743389217717031186633951764478875479924108903423774284577214586882959523280319360851759038373776909280368905703499199435842049156596249161750745814180747006435335893371675548680977489885118749909068065182085672556448691742974361904304171193754632217775379211097056351380231503493547786272308513341520656744636189737551442467781648451167615701103914230099420662435430535886243319978169276560953942480235732224255973061113266801432948601146281312694768217222375756288443322891308883948225704160846887731878623658373297986236656556408936041744842030756561247721019926114491694351982258925048251970905781142935160743480618938483767783487643521913461529911660957861347737595231611907901872579306958186486599047184795567609909756428143844032125143725122096025866133577268289563620376582777092426876325589139894956272909294167222212210436187745892813094818661682856745043944909978377964692964017611032600671837550535451892295137020197907771128128355131884623036045570176924653072109447239756948847201095264334914906235086979361193171125091604090569031217151812903882767542233923717598789491948867816639546941734067381243683572321464780602722766519478992602210632432886880948678256748880285686980412836070680661836185303555756311124157724959532156126547698118579389104743872338641924370824140131551358553082036961096063259882164209222305219240854727628804282589115592283405873562774151913729458125708670360082028609054140377738705887041719931476547160647783146897471455916469701630233734897824471480942390044674721252719663064677980362007425848831857238756511231672672476492948715239835559908235784694911872320813169967726578437919564544190948817680212070510484878022128975787998385334277104949185055067106195490329256070756807401331401220694291564836971154293771730496347670341280180610214172542956999980899404685349718327563945091061924265097164100745054372481756923687108937659351366278195227305746348264778242410118915276369890152885980597762793668054613872923863485145098951837305870384550332478660125838924212652421257424098587721508888514634997567195191327328841683505567474563118327266082099445782851704979103687377361772930252359125961966924754848362107184919953800746894648089000171274973748821767542753165878436215716436399253792257095308508197187925455985726207956509195635029923857048066773446045981810294416087339003688425102189693505215632392679237195422790863231943486620704482363262649740765778115608153653299998995533469074215295146889819295253169968485826668656278882871290626877)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [272039155990646373058096130,272039155396120644710312963,233348806801969641474501636,19960248367123704854113895973137413,170156843362579413384426744254962084870,18256080225828098485423860411018247,37192905946661630946312,1393946128717591859563336755732147682421769,299847253152285948957174794,1219707598580693860304878230722588162927627,170159439808130006262387355836394777615,170156843362579413384426816840983129104,170156843342767538085744090227057896465,170159439540713198145153936448849980434,20771693272636364074648447434894355,670537324968920588207044124775625786886882960390499350,93547390240416974854241071900045949920959471725591,305893211316773275550624792,170156843303152247902792306801111215129,93547390191412326252667404787784380831543875349530,18986494609136768790096069317110811,766340221563206821964687578399090461022318379293486108,6277847114385270646558449678568775874339032060923181542429,164844069446611613178221938290722384927,170159439827960020171019030526900317216,286549217611318491344022561,20771693319784471039618985248435234,93546141175434037120836570091084560921198077422627,281713514260802380607269979,1393966067137508823845163915075008328903923,20771693252083592123531623729999092,297422760919493896913399030,2159214074619077254012575427831,10884048715314893733949463017086788677452180730,170161387176995477659796679057640828164,3109858921414632362676747087112,766329989802773087485534463578642323409138093474983180,149555999908319190966443651832145521933,1393962079453521469097545437860799320436006,20771653705709264727760941622766889,18580935525779334989997342729710890,163511271291118902777154615176695393579,236630168396478300087043081150424296748,1393964075891713071575099828878495731428657,20771693282307770631565480832544050,71786750255107462419930750298952281395,10036386242955966214781985984271140564464053559,1001912926208221162966688514966840410254649,165507466272098520963887338980832980282,18662085013551253298652487737421116,24989077542822864854470062235626813,2327236480066498492854753933271854680166904440940303670199117187583744733434391874,89890558366548670679558674615342541302249541905736,3763492480380958378719895530825,20203548139802003062268759551257930,165507466044309090516716259851260669260,1393924860663971488710450656115889859210574,85080896392756507735118851717140032847,1350389312374425277768528814050812241849689,20771693301656044341957537180167524,51426750325299057082954375713396090738210169412862218146688426,1225141483195498820732819087919397446364592,156867970829722121430780281730354130353,6277760309590220330661175617808984872480042415659200818612,144237221963322378800130459210530172342,33649887875509037313463,20041358196077470417474969109015993,10304662541234239306888192411348410,1393924860663971488710450692226066844757473,1393924860663971488710450692226050738630143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 487737640863978499009070162617365584945429828009509336198571271239073174178105894448883728540875709752535654458872453992728635871116154582419286375803774609343250752128545353545750890114980547187083820618279055811377592435439824808723056694641913937018460176614902381747653480443430713159905450438362298310013564062002934373114541733169823185790914394853408500806518829598489559809676882334086341241614474861618663722408729643887013816063668834493220393977994324418794736864478076771606321009922985482137465204418978204217373378853678845941472163579993420015840648656166528821671649699492044957998856667515495030888978264534747774608458164799211815715017521888596044736516573459626941112446492618522864335808696183270649071687797027247022151838283427471058305462124350394624152461672631444834453227599437570054329232973003017392785466932437709472463233047950372616069573982209989656598877742917310686604776463166488458871853007586718375884006883694615364280335189320036713877031083910572067736492053171599427746595432377276298125242028351995355071909488201666616540838824618452508387713710869603406690082894024789765110119310303818317694204483919432784465862609395915303247419951444096899308908885189347769494479193739032781394216482292266513647819723408682977557996730131712157374117973359417369532962523251438072971234243904096857907617078606377288982286150394817316851950405162723833510459481473859294289458758251507188804824569289561936142584323751155810329814584971708685035807790149160824314166928816329162209575874887355273081884614937408445381706462460602400388466163537151766026273869103134343341289673155771405869206878071743454544160141021553669327590723500880457152462172930888845334237013046082499529665758673771988822073524345599101566845037053230901448348924452463705955958081488887850743697962538661617994600080965510321294429192025885830414124459235409810559083818333278588566465015962693004925421432687135065894823645698009710887209275347115178097935901667014638462859325607372005648198167313081382544690310934333164528883237731163156371122560555488544650354844984115124563663940283697123460167492588514998507605587949505375958123193944792662371902708973398961985874776851013452938673850435905274263562969170650593799092126574939968234060957885857262186896371067872052157164410371608142681880099175752914557833098458404489783908868786746954970057940648906047914597705801508029023379464696398959190358224927147909112643991236814531211427204184803187555848496453150751816047794398303393010081145088635776490170148212115245530376228485696668912763332767777801845930656478643856649456594583863415000915231298544662408998197235152576862993607328942712472499696621961119092220153940533662296258908828553187908638235233243428901458631853273531121915268803886022092216269574131201214971634190134731735076293742104150309891000529025063699676863231020510098789648339563386214533603769357480857885670048563676067301735292583013595176050339674447603565815840529255966987642132717148234889884253396626837677022046226955200151548845851373467106431947937741633142095619123352065697658821898173380183955757429940224660079711484792212562573192820140249371539612492288897610549795430179372641945406)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [162184964378319170262893458006757092876,170156843342767537052528230730369871376,1225144805048306002971274129537517642591761,1393924860663971488711336298071199810072084,1393924860663971488710450656168690844970517,6277814176886595236072467203443386804303450122193485442582,11419201241936479499461704958453087320302431770,766329623133746299368163631264957725181947338074369563,6277847114385270646558449922106256012131518927569838943776,11419359166853046573376136656419739583334592033,170156843342769957117974933586421165604,170161386652041194515330463004919868967,18580598803670650117329930322980393,2535607092486643523608340868651,513809708398765021358108205,170156843342767537052528230712116260400,16227809574250409986346762213010994,2270475617633998976435406603859989590453813,421298987369334985510489283855842976022900666563566951750526316087,10304662541236600490123030164844088,30911660040112826115123107255889465,7493741923562440254588405690174241542358969916,7700023915606498663034189905207183638797234637249910681152,9367379064068585740928071470746722457724500176843532676674,36454063294047040319044,37045007622752087322181,37340731988683743571526,36750364120730999991879,233350872963457267803631178,288967954928450472133275211,233350873107572455879487052,272041222278184211418721872,288959099356295622716304977,288967953793451003301080658,20771663611646397740450655239417428,20771663611648758923692090062024278,10142353746805225920159437116419678,204718312498083688731710354247660645987,11419032458559254435516011773874564406560697957,11419032458559254435516011774378967562946719334,11419032458559254435516011775027494710481792616,11419032458559254435516011773460176060331634281,11419032458559254435516011773586292240913247850,11419032458559254435516011774487012170682379883,11419032458559254435516011774487012170682642028,11419032458559254435516011773802465025711517294,11419032458559254435516011774306868183440273007,9367379064068585740928071470746723667388135539812058017392,51426750325299057082954375713882957774131163741103682640195185,1143478889656809782828133724456387018603015398927642226,51426750325299057082954375713882987484694468476022263674842739,1236266705607674147299049267115872195876019608062897780,51426750325299057082954375713882987484692107004581242515762805,9367379064068585740928071470746723667387991396037485145718,6277679483068732554071579066636102032477918815790667411063,1143478889656809782828133724456387018747130590224723576,7700023915606498663034189905207183639240136665390970941049,939944325635558918827415759912986579198804923496640122,3451190793542450181108221917993322166447362048982906245614818871750268,51426750325299057082954375713882947864566220305951739114991229,9367379064068585740928071470746723667388207546829366374014,421287938664849875623562245848794047482393720160844388891171270271,421287938664849875623562245848794047422972597832478321122512744065,7700023915606498663034189905207142535762269768001715973762,421287938664849875623562245835500063594117982859202847120024678019,85859871493618485003988709701475910528619773495282526582844272647531432643828237013734795550898302596,70711551626878640856400403642077800523782245666179935124860549,421287938664849875623562245848794209731767028174390948540359650951,421287938664849875623562245848129190085707885975124225964133625480,149555999908319190966335565441088630411,60668188850259951634263140564945355916065262112994815461863061,20771673518789209837744637963677339,20771623972177255674516876769373852,516739857749183996293743337595731707523014672203642550795464093348,14050863421204226818425133919972995872260501163,11419353709704913700258144807062637666542825133,86178330302871422258491788780861480658656474638188743918137007,233349987663856897956785840,20771663601969235529166646819434162,163514841440921965260445684059564420787,376352562176258334878489339832187901818312993354711632418099711686871300189882,20771693246038077581674770077068995,3451278006288373531532945988238586090857781207979817631423885619015365,132938459421174602428197763438991388358,3763491271455481086051918687944,60668188850259951634263140564944880528955994030797043112914637,2292253689116879602467771789091114345869006,128285755777829386706991633981458624210,93546096671948285127378119811282394337427504508637,20771653668227251639399803098771170,170156843342767539266479843728489197283,766338758946254535465577778487229962815292485565427431,1339503611062609491522427982137353684922104,93544713900517412335875927529199583641560767803133,51428221694623856765157043458235584975609032684421550630514433,1393946128717572046479997751215630878781186,6277808203731053757933210381269928971215785731441881788187,766333278315250659520244883731866436006704042864815902,20771653687570064753233869894070048,421287938664849875623562245846798825660884691935459904513469722401,170156843342766328126708633697139306274,170161711735163218966464602981560233768,766338759883060060369731743689896020617035012587663147,766340221072486958493058944305729847887093936468274995,766339489697073199587646595539205223954577526722146104,766340220447891866368495982172062679098252745589927739,90623316453755742893382798848809329597757475008325,51428221700621859618583875108810855931737530860657271236734815,90623361104251453251488744693740345080944100912993,51427633150494054134256288041379567253890820049183912051879796,20771693282307770631565484590641013,6277847112922341745201287431816473902382108508514000580480,766331450010792962996811455208939594486312811533447051,11419359132954730814908753882930543667157675916,11419206686454350204764141577958507533579857805,766329623133746299368163760024020585317182395286564756,20771693252083592123531623729999765,11062389318759989499484154671602414841192787876,2009112175197563940494472963299579006169000,51426750325299057082954375713882868613428507550631602624409513,127330048883901576117194226998398717074045920483974955299243040138872591734891509919788985,6277859085909130158400353873069095915708866874438885584836,766329623133746299368244909469475820420847394601840589,6277787245796147157867409652100501186471410132793609695188,766340220447891865039105697381621139284199392807235553,28272963839984841217159268224931578258061463481664653016501992040593928172,3451190793542450181108221917993320836975957526071714542304213380673520,11106805689567514076494052444606811215878172664,421298183679609549232879028962570776026899934816502494781932580857,61390071779072965967878296458295517710322170933242,6277859094679522655811999106015467924245470116680377315323,421287938542217302162856102950474104182808833142960696238082895871]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 183514104549575704628816902874982413917410338019968166875641185004255071271184952512374851429453247134293824165931707562364205745591587748325539612596944010876092102894517159266685344750580152492020703017224037965055058983697359474909547940078846057342340089602332201984582906876524275767169364715859130569861524925619931969962359244711492698000732247404577073567478077270781416738375081253382481440297490316948647998521589952695148772770835838246830013833197955353284786723919708092885072966873642386399530169871336372056668677215138445022881390498152747806169346053699156843777865086376187889336623862367405500930808302348902829257590277001316734066925830761635060345832332456763171111389145176131378351993419083885710072098451625949513048514311305842836782070339888386960499820519602279723071741630507639742850523139074026165626087291264625708368571091595366524482346048207530445112920795607157243106061927759152826681257801306167484394017100880254378643075690096999078907392087810874589741726477436118312947301887827102316962814977874519835418515524531081654928384817956136990367611283346849744896770157471012385805029424984353781235971317030879272472152433002568224254936249115412403468662951385629971037509096564296349298386050795989872104726720546250489108312107702587649729874824813358892465471814494442106841398088611795133198603189009158671803999567105194808694423472427981464438539992292583196943150446987284263803917755942386856196603004548271320758737084964367482702634682435648929810540309280829819715342982954067993964438647588798293450868402871993486459758487813101695588287647513615644125172976153920809185074075846422329874161316248880352041175981882963138909879022216660271917428118871261115398976083814851672482252661332722490530545970699892671219190637612889931912931022613806902036849329776067250929790032297029729739819585043841971694584463274527965466099600413091379701976630170224967348332392490587024594621460590615237378857827689268555080139207568086954652020754046213379344849333824050522428103304336052114085112810531530427034074861286906087924461447158884015631091750670888763180308257975076777580754983064851357641042755335237703684323627188859245657028468448382128417133933365979277921360757556264599809289676222430559713537008293098786777858162293757102760110160616453147480612939480169880333440021035447846500460982338845994992480479854200307408571795565248149626764764283905530079079314601235164117392657597628564969082379611058949465265491698032081921897975938253411774288476952534452233996778740312510601919228650414219336369560550108512285965308691953026613367610118861563163982330245211435078923478934234670747045115530739811854150321832353805768180902691050877974406601769580940957343174973999073134086709281029903826876669544785295615439166878386113761061734420533266926494423894880293064542217949832667102208779965012140824416093517695096189043012758584888946009789644950252182357687766145891332067329395943442777738558428104622587486090563407547143062574900215856257331590165830034352877158954113608149440253997964645494218869080925331108652582411020846619564597763835682314266735045236323422971828620062803906828249682504709966286214932816788979144550013885524556602759920960605909500348343465501811827204759115404336582627331027466726007603265089771000488429026813164010466151975874547573004633913010399197556294290760575087607853947776232835819413487095641320449333450350447971485553174378816007310677446479023965214060474832166155634832295315149370884995522582915114741682282588185610808366180110830)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393924860663971488710450656115887980163245,3451190793542450181108221917993320835271670566716460907574170011349183,1393924860663971488710450656100494817374645,276876482834883923460010422,231611567758827081404162184462734916131004303761608862787882959146927107879354,231611567920586755179445429029880775051324053707137736114421260122373345260031]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 667975872493730430679616643527148042001089774340575605269264167488669105394123900939934640521333108956649236798491053608221755877971869716329840113534584152383332872935254607013118615760963269378100456721708443781062513613982885317556997890808502240378185918764515640935378109860777640856993346472299305639544406534477743967457560612160991024629827745038515993110936065441117492242139871533621729490513632583634926621635057408064820871925806386690576762312781931190104671073689940998447816069823746464391843241373313882317687693956301465775894966460654991885398792103206779304032932755717294649686483931041928120316127193863796941405097282282350936424061140791336709870376788239404539670442590258392161029678480911528748755065331567115032683145071899497834072672175155346595901111697512243000500877433757680353755546532732382843110484984489598832323900091181004362550383547492068355847703989939736664150976518087212308597028184997063286478119119237476765328088730398485228617858617931681914617879172148815450204168654404491372539049333610389796081741544375403013209706218247516371201360775699473074374600527354526264851355768540569577154922316651803711024029338139585298100331060156567563405866794419261294502663602927519087674002426006691057481032266302499243586837476417183856155455455337992437023327883062234250476543257379538777783412017287657512263673625523307755693388641995725712965170204643719555380354866352568778874224680726349809881710092608287060483700059570899371933167923816905839626093428928876554236424923527784908405838266362940479200156736737232540153242678835590321575436305255472635831938748653058276112625345925295235067552507194796850459780000148676470591964326267791659758112393540630696903812392649789821447645121503010444398429909164483806507009461500487617294984388131470738994151729998685558324075978976035109807452325794260403669795530729777620013241206311413013796134055747522384643161681327108226354150587962349228256782849071176991413285204442510367984988833867987946320337868186766708374253998329803466595087993242771056631435091113693956917860783909184755072413213871825559108998551230306358496402110090171111792478261489781782353919914461852622327708967006170442474220887274379073324117255766650681037006223752442729595400453589753639884550561045743270367049014840375772291691579464763045130276359253825559774267537449091598839449218577542698007754053718265709603800651400416846105535342588962255857133338283925464570545771620859754834103773604495758067837054097274904074317908725713626425776400543121279019898363786292580165272418403128344162771086290793799546957424442983013217392309664038734618261848888119854406010786225925782891828520678250803792538504325608300988268212703215118361657219073011676175603833757977282214629858196962077343261665515863346383736)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170156843342769957117974933587763671817,2109677128611036550102690673418,1897312203586702273992843542334939219364277266294878425745927609400759300802818834,231605493601892367430767033976067545542187855412788835347377881848560862409539,6277859094314191847969670437710829787502944658489137705802,5122811161125161193528994303884633464710938651996677397076821585179469,1393945464103574157649133906061164125893622,170156843342766328126708633697139307511,231612009389706847752893736033369574673877793797784297501769111364390435959807]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 509629759336309189310173648522494279955465602101794549119124140369828383177035438001482623504014790725134125104967513310944998854815517449284219747729593503858294916482162796805927080414858560538156935628298797351826877420086231021149775976525494651079392314105098461390741037103336845770180665323162624471816284584058341699561442607934043183204377230457758472571689848208798928096957796338295209804206220413864297316899150300865007427471730396033311064207614544281810898455677670485864399266566201303917056300096734389445702002326353168418970093695015850818944387318121802310654333131110760248610619501677997896012315546490046622820340714369362582461660962139552375374478408386175568093968772307063682307162849875690519985553178242939327530946829752541247013072593650596240081374424344000869432314321489811211501977576492266917822323254893004102319844990134677094780419069878130671737514947785279723082621614949805288315930684352394954309215543810855692576895874268358310212916954518496814131658601140550983334333372551312663457150493057022724083051213526513476583160463613084880614295287118422747710343723807448473313199219129848591016043189817180927041082735666594465754120454453545933194030512316713411866648969332068100130115703563753063923648024349809378214525082292024969131442152761419936551307878859553800035072245659740187088956756285930164337314948088541130562138975746730780392081184180819719879032857774171484764126206735317482017310826952253799925203443460100354538330568543748046227014481243833984614830444889037236474133296875614511427418707594899983198266741940849077646198886071114862009887005263011606859317531572569931271359454282215567027432409238059631351370930501796580266394818252287510040512104139384507399548355020997800311908331537664443299815955362945265944031859271841405089907905072585497246926649191546395374823899633305484284813908929198011137101930880012080174751870352640093711821673129905130111330164343472473700741264388538554104129074096376692576188721957709756736243648852260682511047789816968283865340979890755317072351069344921695886109992441014434774190976814431111648105732442127827356316493100153393089528403550166802465358432801255041974722272368701957873083155760557762311695343903303447315847655429887787192275357615626895668355803923757913515879695474994084520510721631471259611518034860640051928861561276622082102142664043740099565088596739029784566529068347776552223382834546918568353409839954142327166015562078027428550240591355941924099974560514512825204760932700258798918245734106738290016272680802871448537126483478459921565468178797141778778739454987468531747713016937079323657686133062657438064735615565373343018747852493575122932982160815076313676484230452198063899283472212226785635983931550360238865964)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20771099040865473281002799510074648]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 281 s18 13312 (Replay.Compact.unpack 281 13312 6152669320319127980150279234065610519038662297917919783046414298669658945159665660571781562187643130899216303562573382227805332581438604024911244681522525831418254560343491046343726003416237032074473415951458251170966891581418467945483063468206861542741846329424049526384871836998743869010980219044006760002292485249656823066461707801106398856046611341825366198577030576758804404020855201650278716732804216002221445843196063475834930198367405700443422405241656024803969882029598300999031587320245752932645404853778361026604892064828305594927609966224272431074789708671930950227594316618620912249143210342872461118630952963550446983624339820041719482884290971426648947036164186840716620542919614547211885870302244687765241203087580193115812939889047746389827430290941743265248208383562358977377446070594359540373626605711123608002824085783194509462715475749830753047168062432043979715152455307160747180507476086542799027886371267223116249131030682586897438525458568828938123244562054354162274976020576678440967680835117786068679245752103561066883011115813740296390921891574050551259126283232770547573132392072098701428913055765541606060035793970116696071910901774649073468889012296733820704133509188243340493135793042297378818215763200955048741349142014325744127050710446876449188196995510508908227464950627314315191592929627993084026735522643902229407126800484821414772402739844321115244609310933246068814426822624051725292468026552455078825942378988097814416949718982468159003999241)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391192387787860611261879976063347229739392654376960 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13592
  rw [show get s19 13592 = 115792089237316195436627847391192387787860611261879976063347229739392654376960 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have choices : ∀ i : Nat, (115792089237316195436627847391192387787860611261879976063347229739392654376960 : Nat).testBit i → i=40 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391192387787860611261879976063347229739392654376960 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391192387787860611261879976063347229739392654376960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391192387787860611261879976063347229739392654376960 : Nat).testBit i.val → i.val=40 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
