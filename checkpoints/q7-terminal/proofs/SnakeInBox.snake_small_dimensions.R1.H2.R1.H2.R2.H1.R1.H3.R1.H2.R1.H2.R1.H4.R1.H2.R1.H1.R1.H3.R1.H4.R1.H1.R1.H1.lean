import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20342374440963) (leaf 77524764762243))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 81000834017453136196747268)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48930482233365) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 101715094462613))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119307280507017) (leaf 119309428007063)))) (.fork (.fork (.fork (leaf 119309428007061) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 32437673615379) (leaf 50031738740763)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043492070650799079562) (leaf 1302559)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572064459407374)))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 88521357582479) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (.fork (leaf 122608365592727) (leaf 7010483411371519295630)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 7084274890716363292816)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 55528894275619)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528894275589)))))) (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 56628003282983)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727649128485)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 101716705222823) (leaf 128105521160359)))))) (.fork (.fork (.fork (.fork (leaf 101716705222793) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 103915728511147) (leaf 103915460059301)) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (.fork (leaf 103915728511141) (leaf 130304812916909)) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (.fork (leaf 130304812884109) (leaf 8707655931444491223180)) (.fork (leaf 1433647) (.fork (leaf 34637904994347) (leaf 34637904994343)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 131403519221927))) (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62126769446959)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 91882494582086001678942224) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 63225878454323))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133602810945699))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 134702859493557) (.fork (leaf 101716973625493) (leaf 1499191)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 103916399583387) (leaf 138001394393243)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026805)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723839311925)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244511)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 35737953509409) (leaf 96716463925156082222497824)))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042086981) (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 44535388921869)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076869))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 48934106488855)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))) (.fork (.fork (leaf 1826911) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051153))))) (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709622460577)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228697403427)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 125909316706469))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738633)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)))) (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 131407546245323))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (.fork (leaf 62129856716849) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 132507192107217)) (.fork (leaf 132507192107185) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))))) (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 134706483732661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136905641238713) (leaf 136905641107641)))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696187))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3162371))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178765) (leaf 3162383)) (.fork (leaf 3211535) (.fork (leaf 3457297) (leaf 3178773)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326229) (leaf 3211543)) (.fork (leaf 3326231) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3162395) (leaf 3277083)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3522847)) (.fork (leaf 3359011) (leaf 3457315))) (.fork (.fork (leaf 3211559) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3326251)))))) (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3178801)) (.fork (leaf 3309873) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3244369) (leaf 3391829)))))) (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3539287))) (.fork (.fork (leaf 3178841) (leaf 3227993)) (.fork (leaf 3178845) (leaf 3211615)))) (.fork (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3178857)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3228009) (leaf 3309929)) (.fork (leaf 3178861) (leaf 3244397))) (.fork (.fork (leaf 3309933) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3539327) (leaf 67)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 10604306462)) (.fork (leaf 11275395112) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 12886007872)) (.fork (leaf 14227767303) (leaf 15033171975))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16644104312) (leaf 16912539772)))))) (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 10604339230) (leaf 11275427880)) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12886040640)) (.fork (leaf 14227767307) (leaf 15033171979))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 105562780467216) (leaf 131951059927056)) (.fork (leaf 85772107743256) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))))) (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 94568469331996))) (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 105563585773596) (leaf 10469629980)))) (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476))) (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 92369580261406)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (leaf 13892911144)))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (.fork (leaf 105564659515436) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 105565196386356) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 30] (by decide)),(m.upC 22 0 [23, 18, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 57] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 16 3 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 23 0 (by decide))⟩,⟨(m.bitC 23 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 5 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),(m.bitC 53 2 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 31 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81369497767946,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,50583172648983,59379265671192,332092513292313,340888606314522,340889143185435,464034445496348,393666775060509,464035519238174,85771840229407,94567933251616,367281180872737,376077273894946,376077810765859,499223113076772,499224186818597,27651706918,57720213544,62015180841,62015639594,57718050859,62013018156,230919187501102,230921334984751,230917037920304,459649822396465,477242008440882,512426380529715,477244156055604,512428528144437,459649820430390,512430675628087,477242006474808,512426378563641,24430153786,28725121083,28725579836,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,204530908565574,239715280654407,178141553659976,239714206650441,239718501879882,459650896138315,521224621297740,459650894303309,486039175204942,521223547293775,450852653797456,486039173369937,521223545458770,21745864788,25503961174,29798928472,21206896730,32174977212080062009435,208931102888028,195736424386653,490440443531358,477245765029983,490439906529376,472846644777057,490439904563298,543216462696547,208932176760932,204533591281765,490441517404262,486042933760103,486042931925096,490440980271209,490440978436202,481642737930347,34536448719079703908460,244119770468461,230925091967086,525629111111791,543221297156208,512434432610417,525628574109810,543222907768947,525628572143732,244120844341365,239722258862198,525630184984695,521231599505528,525629647851641,552019000922234,525629646016635,516831405510780,31947657341,33021399166,31408623743,33021464704,31947067521,31946543234,31945494659,33020809348,33020285061,33019236486,26576785543,22281818248,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66311000207,66310475920,66309427345,67384742034,67384217747,67383169172,60941766805,60940718230,302267762492004626020765847,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312834621599,257308539654304,556419732115617,547622564827298,547622564303011,547622563254436,556418657849509,556418657325222,538822176313511,538822175264936,279308438048937,266113761120426,266113760596139,279307900653740,279307900129453,560817778692270,547623101763759,547623101239472,547623100190897,560817241297074,560817240772787,560817239724212,543220758712501,543216463745206,279309511921847,274910928015544,274910927491257,274910926442682,279308972953787,560818852565180,556420267086013,560818315169982,560818314645695,560818313597120,552017925607617,552013630640322,30507002302834934255472677865918661,18986355933254229854498149997875400,3723878398533908715133967536330,35421856273850892062927,290175846307156131593326801,35421892403824187412692,2416744296976998188237481873622,295012731564574974149791960,33588581533914097254983533853282525,311907879299243541086212319,23909610725211147210976,4026765538,6174249187,10469216484,36780085478,38390698216,40538181866,44833149164,3490025710,4026896624,7248122098,37853958388,38390829302,41612054776,45907022074,129756600832251,116561923903740,116561923379453,402469848453374,398071264547071,411266478346496,402469311058177,402469310533890,411265404080387,391704363136410020340699396,31289353326164871090437,33650536567599693697286,33650680691583862575367,394124871286943072905269512,33945864629959086248201,472847183614218,481643276636427,468448598135052,472846644646157,481642737668366,222127925072143,508035851194640,516831944216849,503637265715474,516831405248788,25962752060549764190503219527389462,101210296600,2525699946428766109927489311002,110874169627,111947714844,111947911455,110876397856,3050432971794649084212494340385,139587144321126226558567657786004550357399794487586,3733767402735228284338795843875,461828554846805744978694437,461828554846755158853521703,473913975381508598435877160,2476177510334555939557612818729,494455678061052546466844971,2535607095586705494856107430188,295012731600610359648588078,2060145022143449308805405741359,2139382855178826834701491671344,2476177510334592010144664064305,113021456690,116243075379,301056917940763964056211765,291385511383846930658562361,20771653705709708026163038458679612,228513546299462681098326334,461828554846805749273661760,295010370147117758516138306,85080409585223917500413821525277937987,278084965896596592349352261,291386101679666085457367367,3060342529211794655077981491528,2416750342639168027681126224202,102286266699,113023684940,2436495720376259463441191375181,297423793991242605182685518,308311653576219430940381520,28042366043830084112722,229723062631056051436032339,301057360662582140735721815,102284431704,3773395991840173693419877044569,696981374102783336584288512231770890441050,110337495387,478750269027835068952154460,102285480286,696981374102783342633197795423551758405984,301050571450086497807700323,308304126367774272855937380,2525627403204806843238224007525,113022505318,2535609513438380717716632736103,37783417958417406103913,3783299521305122794240196153706,170161387127468202615645079795671437682,470287788290532664729211252,105505984885,470277161668759962972721526,67797605706495997883648211980384342394,309522645683378482124132731,301055294375075096216506750,309522645683402684265075075,20771653687573164220604610439745925,1881890119114936044387171766662,27009186215327559356807,302266581756288517379789192,2535602258555153365631918969225,3723877189608053071708579172747,309521760077484981921517965,70456386216624327301416111297609929102,461828407236833154376339857,3763492480381354750471275680148,309522645521242297663721881,10304702164991478401066422056653210,111948763547,94768894364,28883300220580992939598538756723102,301056475002715806500065696,309522645683343297752043937,309522645665370692764242340,10304702166201142054406405964435880,20771653702081897369456455469699503,3050424501049752422387882791344,37783526058004213338546,102286004660,111950074293,4129922732009881355041239863734,3793203041324257920268678074807,102284038584,309522645737421677652578745,2535602259293131203978389131706,3525797111177821447951515521467,37634727005355653271996,290166991942058345046610366,295012731672674566863458751,3723878399419406515654096589248,1881880445346907620353327534529,2079960525695456527984223687107,302259054529800367040696774,2535609513438380752900200042952,34536232493505190302154,297430878405763610013012427,3050428136091370625695795515852,309522645665335495506235856,2535609513438380695724521132498,2436495720376259463441191571923,2466273982050450724810612576724,36749283289814641971671,203122560402922952540951000,309522645611292299977789914,308303240906033336071000539,37634654943360616010205,114094805470,101209903583,2535609513438380711117683921376,309521760131528172617109986,696981374102783336584288512231770889916900,3763492480381408740881655828967,302266581756288516842918376,37192960000856571285995,37488324078818037895664,309522645611314291016176113,37193104116044647141878,3525793483219698919142050632183,36602664210315653419513,29856974740725743986936139547644410,308312391481982579375968763,4120019211105230444888229417468,301058836456188620449812990,5709671416650001093298491492202667134189605375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 72517361657727849765436325739435660683237772617561710649087821922408257291062942539759373831524535054524590418520794168424969932975588969871739434945216557517613349867963810985051756345083549122922304115946404017043832830776157280293627247089812770762880712767444547788698391660467286004108733052345000642236069871579522578436989869571302698317455773274679969856719200678153774425253107242257831960318316055920338420185463637068432642253294286211152707670568137280934452704016455225249556041310599235444235057927511563928858099135737615418358407555261880795770564247439436245581072032434387635722244795054761289357457217458716108595551243205646459574576558494116717974240474697232284760662248452608726161902039329408838202798246551989217017916516535844617602689578975487029401000263444493844563495271201481852037929728815096243298057425881669157627502692811591865423571323810188293286283654354084723960136379716877497369196411192694747461815902168341077210332870445898809873184827495794732840149189994644326474068626319659557397630972916582195488310870224099832592868924785523426888510825251660241431879857614792794215631537989763362790675050107114229300832437331460238249855870267390191977934545090858585325315586772146914763483358100484584167410027954649558074660848404796581601445698399475398853605158141712730667086062046983658448576924844492847442938627038384605282477213109495418625823281769085517052077334649949819462594318907700740961590457421186854296420860975788264724321933244471626519162181908321743708827522786989335024578317263209033530962938808651438308706383897053345131189614331816748338561897812273342872791031887741497601695544587148001467249982098314927849824910656410793470428915736963597414597842810630804701756597654286136113565223296037502622930008805705784271171579524841873102738453013516687725353329623306361719853391540753658482677868945037101140995425677344169664282332779802057556219360995780700564898132141647579046981591941638075582008769234764412240174474401403339452712211091832100447905540708331889653478372113114023694309182734566209717625377999319889912241997162576584173382275411067058111568165204045367178210385569483960636585095092016005156224241094206104613878929628452891168667256488638480083057406868169955152723862421796692595251903770692113007654961663658160957093444068071642201271523852697826308543785021395461264943360776421158223106937151601775565829691973641267465615101748180459237239969328433556932198651437770530103812803670898312437758679319807937277419751169598822492245251391880093010637842469014956198281670593864685149399067964728931251700320107027957535317702044271717319870999397987746309734658650356303428090862234439852327890216847788571564297977483810855184102218848983160349945175602354993209784454441443677682131691236348971009425794532775858942711467044732411539273826726055624444929119671061384884369922046614601476748809728718507557867735169643190186960735304990246019792232209818077096150709290422944286785825681346009293164114647671109045262822936116422932750065956067643824006274081606238428210769025890353661016338531971077544961082147231323949343788546550408878049108392741523311259101717897231147676814995392364434646100519513920782730694003685797808151974331618873684076453920131050236886699568455462384895532103641781796881433399631876274558083281388118842904323704594137458548839001148641571183223568709789040965125704649653919442794938376010748099421858074999668100434064799507366751957159405377052006247027339497396157445250376461659699597525418478322741093925635906089401414171052939493006275232552753152272001330087829306044250898751757362382942184281406940060651523295113725408860900479209575563933521322869138165996338013378376612013219902091322187642354484102761820161950888345238053840025510212816121399332256828958178796215691519478220706583986071259548152663798157594697995881437974691589576679906389816597992361350089314813257069481433993240391273075606499646490177026569654203351364148866215528235416140042274910051576274594900296718588419299057188454153685303361895362398375187166091842653947587811342678148781698267546432821307216457280992882903788668043362252619926112882389982399519424166721584136117685884634705145200809174902749883939691596393595547003285977448704505468160065028802649652887893548347206462030655436883970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [84416119848346442007584596206913098243,24989077542822864908519858592584196,70456386216624323759461067773664432648,309521760131547963826409993,372358007887384040822149643,115170382349,461828554846790351815905808,30992789678531565876414272769593873,30992789678531565930457468298039826,479948568225676996370371094,30506011848043778176238361639555610,297423793991242607867564572,479958604479581744309408287,70457359891139638563532955323616924194,110873776675,696975387951878086046353748768250269405732,115168023077,116242682409,3773381483992360453135567295018,1938453072505124126963317885607733932200491,696982703574227489305465605738508566008366,3733752895034952956850417570351,10304662541229516724192954207572533,3783299521304960605267365433913,114097164858,4209150892753042071183292895803,2436488466673677722497690833477,303466651661380148934578759,3723878398533908723922275439177,3723878398533908688737902826059,3763492480676610742045980365388,28558900509164714133691705498047054,2436495720376259463445486867023,3773381488715303467134850044498,25962752021863695313052498836361814,301050571432061101766021719,25962752060549764298616000473764441,102821302874,696982703330828645146361929322973008728670,113021063784,3763492480381408776077034001002,36749337333016075899501,257527470516024240295744110,3050424501787622185336264856175,114094019184,309522350517430315079471729,113020539506,110873252467,28558900526089675536221329599468148,461828554846790343225610870,4169536812676645655884194386552,696967412583903376551116235834102146798202,3723878399419406482655862362748,372366714822651027402134142,372367305118461386107785855,2466273982050450731412783043200,116241764993,5397335743342004957008384139956039195459457666,36749283289818937463429,163514598081719703039442565708676731529,34831632655246777520779,3050424501049698372594478256781,111949288078,285340734711801393967174288,696981374102783355927101626065837685215890,83086648750900355681845256572353122964,696981372074324490308988527741520248083101,489630011036498777707057824,3723878399124258614864468775587,9317956058027188911068416241286539404453251273538647954091,32470161148251430589101,30992789678531565876407676504609454,454574999821002989960434353,3783299521304906568672933286580,26043881735241000870702729293337275,85080896283817780883480220993607144124,696981374102783361978372380764608531010239,116241961664,2436495720376259463439580762822,23909826915584906826440,28337117550869238256330,302267467254038449236808396,188614860271684261275112141,33649779844097590301391,35420667275173707649745,36601258895891119215315,20284846164662158320711406885868246,23909718829193849737947,288967363785980987213877981,23909772878986988360414,32321614270791040504544,3783299521305050712447506158305,85080896432399606458278514808098427619,83086648750900355681845256565642007269,270822406301289403860783846,297431911243254763545629415,2436488466673677744489534001896,37191554706249824998122,34240472037204135482092,3773395996563116707419159270125,32026394321216353145583,37486702611429177889521,470287197922664710911759091,459410703171527897864082165,30506011840789780536690616122512118,3773396000105323967916474634999,5709671416650001142840272022768066078206071544,2466254643221347166923028042489,2515763782460643874219018294011,2515764992124405309390612992764,2515784337298990773598057009917,2515783127635229215281160000254,2377133843235266624492458087167,278084522940441686430323456,2218658173032152608243228480257,2387030109256473946003744887554,2466258271770738283597288837891,170161387157173928150219427905388024580,2278072040624018564600384328453,170161387008599358048061608591216218886,1393962083348219515827363953210204632257287,170161387127454899856350289872584315656,2387030107042054009225672004363,2466254643222373994235138282253,3763492480381408751883483222799,30108185147923100734225,32173968282603196322578,33945143970446965805843,34535439789602838221588,29517817271173190390549,31583672463447323906838,29517529023204852634391,29517817253581004346136,30107896891158669955865,36750039967126250623770,406215605132538870822867739,340930363831955191593767708,442483380261475680100225821,336094070185619924984599326,336094070185633119124132639,324003336069812544786797344,355439244482743809409618721,423142632894712303955415842,423138205676134613663028003,2317670402008572980256427610916,406215605402765844656952101,297422908529495076428682022,308303240906033340366492455,279289906697023172663087912,1257898213499540007081870234409,1257898213499503969488221246250,3763491271455336935668464653099,3723878398533908715125376586540,3783298311641415378067088446253,8600633083084024328786146398638894,30911660032861337989466484223644463,35049271596843900279592537636475696,696981374102595161235098419262847787504433,493256788495342665231176498,493257378863210619048629043,4278463442890525758129441542964,4090272371908672979719595070262,4209114615680069486109910995768,113023030073,104430670650,104430277435,475112864947218479671546685,475123491568991181428036415,106580185920,106580710209,489619974782594029768020803,489630601404366731524510533,109799248710,109799183175,282920816586768161509872456,282920816586768159362388809,282920816586768155604292426,282920816586783554941096779,282920816586768157751776076,282920816586768158288646989,282920816586801147127141198,2317687329479129040465861415759,2317687329479237126858528920400,2377127796244516895956285657937,2456355958758781233551977091922,2317687329479453299643863929683,2317687329479093011668305580884,2317687329478804772491765748565,34536232493501968683862,30255578934535570723671,34682797512225863111512,4863988760683451227,4863988756925354846,25680714368654209061729,25680678313468911031140,309522645737428285192541030,37783417951811477476200,36602663928806581244778,20284796639806441709928708836299630,454574852247070182097589104,1198451700629332496592531133300,4169536812676645655879899419509,19797969280834683930549271726265207,1723408403692193909041206793083,24795342688717003559809,166173459780896683451945461498086232962,291385954105665107338072963,295012731618624756815860612,285340734711818994744169349,3819512132756706183,2525695107773648276458404778892,18662045397050225903738977455575950,2317670402008627025684533744527,26043881732822558899625518589285264,308312981777792936201655185,34240327906621554660243,85080734133505068915752721102109676438,155537688445777277235920120474265064344,696981374102832883205835612903788915725212,302267467019816075650634654,27156778182317086839712,210376116185319447156626337,188613679680063543058404258,308312391481982578569745315,2476167837747515523384649094052,2436525944407211570107343934373,11151717557364347468128461730841824816100414375,2436488466673677744489534297000,2466254644403037672546587513770,160190797717480926928280161294508757935,696981374102783355927101626065837685740464,5709671416650001142840272022768066078205318066,2228558066273847025726294823859,3763492480381300689674970960820,277154422952952319775224271699651990455,2535592586705838537851002164152,10170294133399294109311005329875657360950989782,91546620888,696978715322273223973710376501422668944346,30845766654107052020699,102285611996,309522645467100146088776669,24015403004543045831202720606360542,3050424506805154587783772378079,277153449228916991009379161167478526945,16770857370669050256152377948602193532389823460,2387020430027524740010880537573,508966625503837137563948006,593522904539841064509327857251793105982439,3842681951956134581177951196136,5709682307679990462751960078178052320597382122,18499736594158879659962358762181611,18986563948293458295217011230118892,4159633292952730481638818845677,244588337076039802588686110220977738734,279289906678997778231399408,2218658173474874466012257719281,14604939473534092629258219501261812,1812561850579875405708351378423,163513705180270131314024230653755331576,32173968282603196486649,34535493832798366831610,36306615475246240863228,82955768829,493254131984038871016018942,95841588223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2629463868790870472535388574813276165686589307507926541793888038346529490245227779954913887339543713671502038553292629879528157484009936868184478299723498264029561961151197573570176205311918537781540973970880819675372950093292407994089406661675318754653661656869586070284485986095884978147546070467210836061717652731079771302735007838278421875089089069164608240221465040656907102305831721716034388717912814527495979011908243564442889279004936180256001546334312391240448536865616723963323789236884210259926545392144521772004071601100777591479041341323937122681433753227034416106537700588404196139800107243788852636380084796592762790140098449689872823487200874008001720334071059017653453502274509834866587584586981037403378684369290408155211212758737235069687747001579759164931599263180503578640415553343806155303740872611948667322037438864286213980421841774161147064987440000442898026018261668764156304746547969642590579382541574078556681800556375812912965365324457342333142052215566492850811338372735415892990277341785355424851644893464972321590696264732735086500234211729059983589953718080166639828045223026635353252122092702868354490786171155631854268010988258382347031995490958563370648881439775470937388161042933627692222147932085378148062309406416350444739621830178350313317690221255524438170804774796055123800787819204661645967450370996367705715411172113809503140131448436448280088324662150978155991070616062025839438018128647013968674265969127413777269732538204181827716788039961494973965654209376283197259216377884328044601608190281159966797465548745412474852350211342020565480959939001596800699364443145514405073847722357629150333098190142757084749171384407478152662870162414449683365139986250635081380390705277056616014415070111936233492404978646527139600260338336311994885862171944190139261737999006559281969676873050626340701526696043326829752666752244234034991029169460447281783268798551446941490385361727263991465880395887355984232999594132667469347675925477898143460499645593920454167089421504042771520791805933762057070459125459558282816004396667242289929858528446424844056775974079095757947484374351378041411516096856261940876404485172238449497171937874721072550039639510396187269221529767500226628663278582216757172304823825285406545611178275111478191861775437708238480725397013938952755046618173034466032387204182542152024213803399241040265246594203129885229854096287936306240822163864345911009665977356079269441965154407170920382029767394287761759179691209461676504731880990204323030614500540064251297891171945623700784309118992963943698183124193275318682407983418300942766915603490751639709581053733326690437664980407304850281121631606675854966782223488332789533497373049016316942182527736859558960468859676822949040794385960258919419084718993228680848936296841632276368677135290394284873320397533186876419465019222942926623050479587526553190361175966915962223926052103166164584591580811633640266030484679160619985772148908386171871795299338208991654215312199448965354400380341581101085891398162720193237652295344222220594946695501682502462072635729455782783911798189380455685547476851900095548885456329888359366326305464884379972500984179346259855318893108762580248632828554285649856379725374228732816701054524526860147117503273063339382279790933390747264153579605965739306705177144683473189574541082001886481631132995322406759228523311695631090330151550701183045901495446642725327298203109654859482654073779001032949993575169747162494888577616198586324778819111382937370527368109285812514955496827093848486432053765939029084025902314703159343690115315905003002458325003997584917559481537658823857836604933946889662291552985824672313370095297825849427554422298671771425684857688636898951921616210614274775442888426726095457770364709470356268763655639568942356817853686177072865958958169597346764819881986244973955518183860614049101255852624033401373502015336041524018054815368805470330508004035411515387378181741800108230853422887918897480)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3060328028448395935792596390912,304672329250560599309292546,37783526057994817868803,26043881727984345999176293940335625,317309547632615659758158690172641915485339541842367502,2832520458062155433599218324496,26043881727981984815934859117728790,4040787420632753455921579234329,1125473186273193690495435806302118689965776031868654621,117291216067217618419757989511375169434893341103153,83086567542033778560863185592665510965,309522645611320897482626103,3733781917667456045622029194296,4090308651047897095822404162617,287759176754973586400646202,2307797108824511213115429229628,4107742508908418109,85080896432399607344587011642351162433,2218658173031143797527308801090,27585275530803593029029814809531461,37045314008291889779783,2357267558304572857436169507913,2436495720228595432264582239306,28337495925805704811596,295012731672674566862410832,2047343430893508838378135556919698744546387,32911838036754411623509,5709671416650406999043754112453067663365280854,2387020430027524740010343666775,2337507670653596706381431477337,295010370201160965587342426,1328615238961551985236105982890215088198747,19229992473987920370285994320991334,309522645467177110828192872,1388516896887678726222996641882120607732844,299849025210844260129281133,20365995605281247586097345128961137,1350403942564537833399225782042702287705214,164178806342230369147424784305559049359,20122596786517113258000764537803930,15172846946064592977805315045987488,1350403944430539332438731522341208832808099,194660524026999681231361193,36455018197933184128171,1361285005047542407635135691335782567384236,696978714185903634628921937929201616295085,298634195532309352269354159,34831632655242214118577,25962752096817538851017280992875702,2436495720228595419067758449847,277154422952952319775224271699652515004,27009258248725089686718,1339506269842891821955375832548627236918467,85080409565393908461938744081897002189,297428959638095568348845264,696982703574217583366856150860193460917457,691536856150918650112532729344155108447464,2347399097134422739435815671019,11240887867063642683024572968393409881541842166,85080409585228759254296400410623382779,20284578703115077943512258856326397,10527198652596599713235415390472201395166385414,10750249664048347502065511514610672249722508551,10225193418219527299371861103900852836386578946086748230941,3549179592655148319,1361287663909043520254777381361671472125217,2357263929903800535059519706403,35420775183421598569765,1361289658887129437629985866436475190383913,2347411190672011249859039204650,1285060426603059688532028570113119282402603,337305357765055501694080300,85080734133492979066594167933251491125,19230042004891512724025267222091062,34535439789602837730615,2416720116099134423836301366584,285340734711810198651147577,85080734113695610434880810926969328956,259947093583189105867265342,2436561009897618968197820126528,461828554846816746537981250,1393965405119936693077053356525275191317829,30992789678531565876414268742538566,256315296249730074923406664,309522645467199112336872777,10348711021246370510237513185334371796296537420,301058541308287839143499086,309522350427382521721099599,1361292982525234388692270779564035243087186,691536856231969060364920366684918390986069,301050571432054504695731543,36602375944750834128220,1782829525577892162237975369053,188614860848215382859584862,4143813095423579487,461828407020607583086941536,273244834714925284021343585,2218658173032098565047700034914,4050661917871631396599383659876,3050424501049698372587767829861,18243686561005654557808087485114705637470836074,388084079850297963568534891,3773395991840137655824617051500,696981372966780223431342817348940668376431,24989077562165678022353925388408176,3423140386208716149,10142403264407387126731452154418550,309521759915285021760066936,20528116209853075546751456777213306,3763488853161210035830299432316,2278081712620871291992487630205,2466267943767591010989392139647,309521759573011450078991744,31288920883831541241218,304676020545159103629890948,1246918889252986142212183549543236580021637,152211778473264909495234784030880568710,2515784337298990635059591910791,34241282748907394602377,2535609513438380730910772794762,32617663014660034663819,35273309543754053522828,303470489178635823590806926,3723877189608053051911195858320,3525804365175551058874964514195,34535439789602838320532,309522645611215316981880214,36602664199304428950937,28336937211149866538395,290175846811662643952752030,28337333651061303711136,295009779797257610433041826,270822407868612443466765731,374183153098463745821511475211967241250153042697917863,301058836456188616423282088,696981374102832885625458337764288428250537,37634781048553328580010,3050435381382074904257051628971,36749337333015270102444,3783433712218764044866279118253,2466267935355065087440246281647,3423138174298002864,1604558906218305766707298178482,23909790886787887797683,44214974365898902536844484252674918008472383722933,2535609513438380704522493203894,2387032521352242679496432883128,2416735833167915194939288622522,4288379048182855850182652728763,2535609513438380717724418381244,308303093242002159461766589,3451278015931178885373532334022766764035301851194674176746276103525828,309521760131583148199024071,17039446328262478808116511819330506884757198280,4120019202840080170391631828425,305886127208576210755786186,1355848464654430051045276923774328571303372,3050387024349290319090063021517,2535609513438380717715827430862,2535609512847994848568916415951,20771713134087214659384079620969939,203121970107112593835693524,11151712112846314364934975364545932863846323671,37635789863667294770651,36306507388855183971805,1393962083753946968700809828718142380971488,297428369414349415783273954,309521760131563365848552931,166173459731331928607828339608989144550,2436557382677474330519436203495,3819512132757788136,165508440085283669839720888717013816809,155537363828188413600327572470822213099,297423794045288006176937452,2476149696628070683185024570862,2535609513438380704521687897583,244588336937372382973137612716209870320,238184952586128548187149809,2228552017806835285576793921011,31584627239762734585332,2476144861367676229619079419381,1742394604828461926028754881976698865063414,2466202654393805274084086126072,2466258269556318346819215955450,35049241881443712377145271124760059,26714002272539253151229,217632180797026935816590847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22365433224988416643200308235923037523565508343210263442952678551095430938271862425821202969594865765448674738958398168169347470499732029027168077407059169632239545262059631093223741811427261367339812698159504218936701757215561964425267385621084190424009224437028010189978300877441833729108233445537735229893347236626511576219347956411095551913923001862626410355023456379903094247738536570834270344739672006928295739269148175817108778049680397354104433303921798815937520697066603902626460875461543018570222983747049116125489679133250576250927810425499208534511669925564396136217665203182932701086158883410834902181570859795829830808214807717353888418494652131090950342551204493965206097559104933957419930908778390159018379756646192849296384999028099208262403927344640918981596495974476272537243842684343221183655089075462976355015515738587240856653415321718562582669106133600907956878605343994616227119170376324975222312439415211730459248123514207924229269226220443275331183134284322387844979977947388108065693460158071690367276610243082014125922743718215089982222737372001926906072299872082385569766654281399861869188359142452882772943956435109157363287026698476384724074859624697254419555968007933198440241047992784811460432649203299247724772297708289661217126240913048478328960533559319163342554393015409082641485018601326133870921207139226219251726609981961270279007253909429008884972963186033385866480231634306690246473004435242746938465944745427564345392052511578039261183316493899296526978765790807084741370977005044871831948055228393656143355447747299322974541176613235689738223850358035705140554420976698717271896758503685772644516068463784591140573280837179108812434571807417204268320892325638422495091250536232137284923490111783887045433445842782991265517434023451370261874996416625256982526690642080992835277383325256363101510189524592213900111286758388642678340468316533762521957479661443683732768241967081926264448914760761742687158719828061498974985765283289838631050018693267530728163224840219241083979996151922874094173257835027823587548750858286663463915854655812410365616646480798412802468276660715928885657339883307419081833594568329387389480669296456483736429424298389971541895985240301616097755275902300341958871482029379630840957138396523871984433217544074944864215996384830820768041216411647011702926657023509655812081082474920900442089720678685144551887555312600353954407633995208364152635826189649052012734066535362411957293446230222734479003214027512935799900331583523481307878885573858259708456274920342546324231951615074322560450002836415030430931749918082758076052977710057669826624687088232633172026148962765870468144172307060893698097910813336388983245748628343256051612615337890977693948089451058124838284452397340395168822301119693846946916987870429039932025747341173422827918487945777279898672098780676047506643238871381710883529888409612807804827635785456006801148332587857166855492100386457438309201470612303708829139982736291493003578540139024140344870302860693057189869203089709577201502526270032023481163503801520589201905485978230291083716000426747122462236857375699924974752405923160248551268320466278926223390849149423749033207736839738756780820482359071542441118171978927705561118227338193524333837214273692950350197719269755026364316819969859844093329446187169483584069367273146878851709133092858240666998246145187845782906019692658755644086653681367225999756712316368727446124400450940738703508796440919174503163034177883251462525151604203155386598819251463062419391375473238473493884083817548404543981724354384257786542499603431333713549538493885122243378544965)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25533266393684369479168,2228552016921805903403476588034,1252388661319736990660199938213512211207684,17687865733289146659803410784458246,74445774203715786664649797383481398792,24014927624686742370886763183379978,33797732162838648165903,85080896432399606901774991719746803219,3723878398533872664338930374165,232140323704228161607472663,24015373314535170207209913720804889,2436545286334863663240038782490,27585225986602111447124855753578012,696978715159736605054662801764389818603041,3723878398533602450560311924258,149555675508627120747522684244203804199,25962752079892577376412470936081960,307104349142302925967627817,2525695103493445145635467236906,217629079942488143663765035,270822407382285270320551468,270830672082147016885278253,81853547887129930875219642709465898562784730420793,1355847134777367443422545410804162556204602,275662981718087338233828924,228514579497248373164873277,90989450219101622767189100175044505970136272737856,19797899940475415060339222150616645,2337443590648406740183667611206,2060175245436675758910058468937,36601078573765005841995,308312391481989175639512652,89892877894509108081998732162947393482430710945357,308303683627873510766515790,3723878398533872664346716018256,37192869922289237235282,20284826335851861729320266833139283,27585225980556892053241351174395478,3882326258719940343936451810904,32616690140372225660506,32174977212080062174811,30698553024673011177053,290177469963009358474122846,11062509097488693951017125307846814380531062377,33945143977044304172661,304682365846738904432776832,11419370059213156067468600395474112680316245679,3060255481682175350000681490096,11419370059209180715186284520010618266475960107,11419370053227654734154163091943486495214409521,20771713121989249041579839826302782,270827720891334403118470995,6277865060162269746391987030374586920364520890445532633019,37193104116061560674255,127330231016538106308790851528747133796426290757011447775701012706056827908541891912538075,6277865060162269746391987030374584501774741682261158926333,11419331942270743716905718109504797204552128511]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 251019569513860666086296587361840580955526783284304898999313836177136909328600160347479328455433629650943771363667774666544874886629510858627878393192616897143288273996262813062508728407849463702793455626124319188803296322570903509628884288778330904485846956944126522760425894029526329928308647095314445384210940976505417260481012342573627628154174227940751861644124787289657884107452590115546528327800380138803656009273403546090180958838673995417019159877721274533640685379471445155310041594031415506083211380993052106409004051279058785691895983754508490992918206499662372755956806523042401546834528889252104875520340821056722132061336221085911768255925144834675648241562899752847402671154296357147003544193839437847789648668474841381139854560454120148845287301059548263764106480549519286030012956382303348877237899346565900528986358051091753423538077188443142390205886224216253639046409938701123659080515499568087713804684719505242392966618131310908028702606871446906644925899012370823838682162102696952364699455289042494046591540881812522069414617332737024980896227934645444802320769010711658261877092411817609347188308235510076939400364790483768248167926129684907314042306389576587386501437171097785057548461999540673554979395805901570111181585787826158489126336738238713582412301960033702280503109926942609324543244968501173347361410759533988372186063061362460012384401543125150312829544361909873845311749233136654519616196610095554177885682625276717828120551498274292136426785762547660263963732957597998270479178719105599090438978645780688949980969854992800328678811030570765953500045722019185359596799317893300790077454170672793995432937154334496528569528980780182126381140214985148418328178017217905158051279618385015452274250284606397404355055068639490519597159606034186879304607085481306133341044355224327717778072502728873464417117237541537280058907917760258082208297148592700972740887264792922773588885832152468297857188627236108847365218753404524292317497261727622519698195717752594435241419749112412869513544870798029338907223737080988674406173024038662307842979573059855522041225033723147799006391223448480427581942210818814483266850496647122565283274600659273083438545358639409893867124706839369730789046124316361505226337318617070872196323601054245196618304715684491082336911468211169931595564013270528885025502009798690889062159341283499990556327928192125297715799404859465612749672481860050468443799172983458987926244888258231758503003289287126451127696084072118779840412539662807917318829455165408611912511857350528157148921566193537148719575649864221869807338216127099278516125913535299124767013295890971838109883500762350251520589193703391641596225481547416632454619349159739102846149498542883197375604606610348764721155535923802607985069844558376770738107029078645326957769934193609497751804862740742139739236980347016128147862320747676707661451795771904391821420642166822210760409721941914110085644971374408693907054757731789753935787386848301873938541396157454152215952165820713079691252)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4017553956854798397,1393966067056389090159797119797264546404449,37488324131611509561449,28337225582264580741228,221259843537527143557634157,4594082886394812526,3927605124642084975,281713661888771788001646705,37783417916627104864370,37783417958408547637363,2525689065948707416133776316533,2387032527107626828289685723256,228514579046659712009246841,1604558904890050121407663052922,19960278086147424687326398017050747,20041358196073042856597324762585212,2169099463407519565007570311293,291385954105702490733385856,309522645611327484350404738,309522645521233511772428419,308312390563164690628417668,279289021235282238562310277,291384329711228145885452424,264782796915679820830972041,454574999820965605759785098,2446459694656197445091262077067,3367343204443599790203704842380,170161387157184804202645089697783486605,2535609513437822187798076266638,132938216022349793812399602693749741713,3783298311641415384663353432210,2268167311384726566704895465619,10304702129925102784113584255572117,10304553583165017636569135665092758,10304702164990592434862950156376215,10142403270453049909069244167624856,29856964834787577992600490628913305,1312287004208619690570958978635682527713434,10304702164991478743359784409110683,10385792185696870026159227760056476,33832327020622881016240913838643357,10142403264408420234480365308221598,1263270388335738587675477683756637178697887,10385831800987052239343518724790432,20284846158609854566378692655388833,10304702164991035931339861804751010,10385792185695836269885367168309412,19960169089388443691848181800868005,84415876746671973370733302711711668390,84416120135610186781315010644698667175,166172810535768285987940306368754325672,85080734143412215417198796830121138346,169496691514600756586147933799960254635,84416120006802767036113277992681085100,83085512698250258351621328679371315373,85080409288071160260177547784528468142,1241490983080968519200789682732888321464495,14317775398827192630992840816747663542198671536,1248192555934793988723529972610682611881254232887859377,11107099728096437515142092564748812680227068091,5709671416650406791040807536877792238129649853,2337478649939951478593531975874,2387032521352242677289356564675,1383067065512405376094352912951174004349125,2535607094701207700931704887495,1881890119114936044385561155814,308312981777799533271423236,1881890118967272017599482239237,1393962082455684564216410497210067815635206,1743228743095197694121862142218,37488324114002409986319,461847149182795861154797841,1355827192138164516632391992363336887834899,2268180609716298261414101784852,11419206683795813083548640342367904546887047445,307104350925728376260303127,2228535090779487476296339364121,10259567954076958505603397218032326321330067741,10304702164991035156725125017770270,309521759915322405422930207,1263261083739698764995389952987931854805281,25962752021863695295038106232690978,35421207768704862427435,274453169950472785764129070,1822460533715320677875035838769,307102431437614166920010038,1328615239042711351136616988286623524198713,2525695107773648283055474547002,308311653576219420471171388,36601583168240442186047,2535609513438380704520614156608,14037101340155854333073827189102914,285340734711847580704872771,299849025319003227543574852,36602663981590121453894,309522645611292308568742215,304682367089928139088238920,2436525943521749829174854392137,165508034357877941549259241934612732234,631635859755516942799583328910709858900299,383169560621908991149091840032848311675872798493055309,37634727007558166059342,25962752096817538851017276697385295,2386996251363792715008245799248,299841940706251253621758290,36601799402618561010003,36601582976923270945109,299841940706286438262282584,3819448340680710490,28337333772033084397923,275666375793045653396035944,35420883496316345817450,163512407106055497606972960848680130923,2003751407858846420722367051300829188856174,26566049797667009370479,20203696714369596246749858442811762,308312981777786339131890035,291385954105731089848113526,309522645665377289028508023,309521760077484977357625720,2535609513438380717723344640377,2535592584787088904016773519738,170161387157173929478655217190117972348,696982702843971547809843369277776825293185,165507790493521178977739732640456382850,2466199027616472814692344633731,165508845664166816708965192033545099653,1355845140529606680952472286009100484778376,279289021235262444668557706,2535609513438434796092506741132,1393966071681293465267163134213148516424082,3050356800613450073411470662036,3050424501049698372592063322518,74445774203719413442108641271005518231,85080734143383198392956350007671036312,279811905220486822755186775288039217562,3842681952546502449131768650139,1388518230497150359338124037827282993125788,1339504275108472122020302664357401525590429,1339504275514120314093336072836346551310750,309521760077504764539869600,2535602258554919064100206844321,309521760167611957567560099,4278471909355921905637561997734,13783254489453086831756966835369917469020559800,170161873984470029271548588483637287353,233954512971094263882655052930997033402,2347411190672011249870581930427,3367314186239072009213235206588,10304583293725960377582953639680447,85080896392761338715544414417597962690,2693850619857224027070871640516,1393962083753917244847881826444122587535813,309521759915375181712628167,14686178061553964918808936002230729,291385953727318742602652107,36601366995458328402384,3050406367162404153156858845649,1851340786573254927083765854024025227696594,301050571432061099081243091,24795018356958080571861,301049538324314381729176022,29856974723800339592247008747100632,2456305178265898502244567521753,3723878398533872686337485445595,1328619227943643237373080599403359978265054,165508034338052766885824985508929739232,3783299521305122741461758974434,17039772999334722879350224727990971728993458659,2436534410725430145571917634020,295010370147117773816502758,9219960152857744753955485298904333518863144319699136944615,11419337386788614432134642272214211835917638126,19797969284462789789188843414657519,191033303629931729860303345,2218579583702166693220635777522,3723878398533530359980925164019,766338759660112519351085587502955462595044817503132150,28042221911050895464952,849412585440368900802466848523251121003001,3892272080959114297225393609210,3852657999701982128428621634043,4011114324730510803615709534716,4040824896299801541337764731389,4011114335356952414740185750014,3852658010328423739553097849343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10073741649701314828819754508730894755594281141753252679306795402585257774420537997316256832781440089998246142300527720217494185923840889749817165453850287750593016378428449494513761377766094005745393214948391893704514706715697038489695493171261406522304029670233333674605598635867323836346821848504130350797792868792621430654383138400315401629467903283020658699907146908663019093371339391809647710031143436295137632102067472453569600111662140943935915827625779875614338748076610976772351704113183288517329333068034668277286370895570450664082241274986409554203097116167244985226190106141356667850400944160857845790348122849090933236180961856276620598772973307318665663765573979392911145498492424574175995344768505023246048539978550709381040174069274351166859126827888690762206746965754578219504372848918415097827567978766322971594449236689139042967593708612642113320505633766960697389600312830397224912734673705294169549589199083222793149400823496237325212162016663629117373098556153350485190946857473555299229811757295395085633504413656040936262917042965821327723996462247033102544664445766852934194981719936644937074132317187503973077402982600925549465627365990998368133022651048242171090827089194109423618903433504637709434672326971613757904740088695382019121232235873201359137305859435986071460702542702502495394561810223350201118318708384721105138280104467416067964293947363859406730403599590228560067993566685001529358102975836245147977326071020826675265432497705455067268578405462125602037762332360161509847250219401779255906002330380968266491308080743153690384015275212727316916533504105485234180391575520933207512392766441411932534902309841050611704345052691670864479291999669287292347696779987043340884084916837754277433097922260416550797685760873776280208569363436068060893139214946663158906925460204915359264070544586941378053331153569892761105538523171132658660157695402268615076501158716779692174376704053432846907870245420167466199940314818078961951547449152570493768700797383036941738164955501592213416058090838401731653247417805919349259256755602332664969094278996607305776333138975669318378817209905990459084521225022506079262579997926687351235198194019964025794920073807320897984880884950194227122410435287498432223735327190554191229474211146348885898702083452228214601187294518802462697206654423818779090103555373709281980698475301088305327165971690755355185786821035379539084113844618974529744473855827263563775131753325450300392386098258027361574500797146091878372887610967786857959689648503932533045988054061542194296090754733861054357101447265602338630986582274934268044333324052755015938218851378520155249129240763110459465678505894430883891967878157259464502017045074756777651183033122407404632382902572659488081786247816617095679440228279722681903897113542539072853723981418409810961057523821012501712898634969566568792736800730512649437886714655854065498185213933146958819500547786107471053440786543909903225411246772314594717492917258797112787715771914345725507792668982458796978442748416137939547744781200679837639709042730908489296865026885875820853012881307265672265223401729744869651382685410349038455750943787692204256519286249676808068209624509990623025635544282438671330787728880007362117379522211331019197043421438811155998184809170214816537427374171414671545126739934529417654491976472728750928130694075222772934699400803095746609085182645234213283239060217470222803094023787159471698094401817770419207770886206592910506425936151172313007529162484842969246591643892899600551606063951958452589918596029026385479485259724062359709224973513523229325550919074263584502975528)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3892272091585555908349869824512,4050728405987642972412481509889,117292464925288271272839993879268486031638643546626,10225277227665946044080553315873211386386178031136381540867,33102437573460959558703639044168196,849415244220879029128342661379044401093125,33183567182852490835319899040193030,18243686587591431824131793075525755283320281608,466977911762006476343781212309861290228713744289110539,849415245194553544443146553105021904558604,3825492039561880499453583271607204570624048721773595925005,232140471368281353145555471,6958524029490594052434101684971610074817698321,56377825827973983312402,299840317266700586930936340,218841106670827722264287766,3525799527258447132141183703575,996465749962644021962737251069021739817500,19959772942531243344146863953222173,2525695102903041231291102730787,32911838045551578389028,28558900526089675608296524681812518,6958491356401762521767549457091928376370993703,25962752096824622490822376517245481,297423351251339651318585899,270822407724497255390911021,1257883702847407272653900192302,191033302783254999914650159,2466273990020326920764349258288,1822460534305670535827316447793,2416724952245188803124070226485,308303683627871313890941496,4040782583748739252703300098618,960859872355620429687499570189545714437863343667747394,213351479115639299944514897552012352072,309522645683327902709422665,154206026224082752677552954075454642763,14605048427976389699159347281402445,2535609513881012426525422099022,162184315222353895374032518914072779343,1312271049091154754894178213048485594143313,84415876746691316183847136778507491924,2129479336930903436314551294550,27156904261108635736671,365111831775401148487539297,11106990802509693683590545104107171038345697893,1355810576707077668085205784440556907010679,309522645611279106643565176,156867484299476012066131989736880740986,10142403264407387216812237573331595,696981374102753636903678039636835883293326,10142324030199653918863712181590681,93547211899800236180552425447188943238418886695580,6958409683981727960515708263115870955171355293,20771713132869580967692149927582373,33102437573462435370328911288081062,696981374102753636903678039636835883817639,229723505226832825865706153,297428959638095574791592619,11107110601842649133228726528562133847828732591,57004139619388215867265233885538153246183450090160,308312833789489389597858481,2525687849347781131374498159284,37635645818847963880117,29856974738307892383735692444310213,20284281595087207337036288879303366,156867484309427891331859207531239709385,2228560480287986919146734951116,2466261898547962999687217289934,90986684594545522048185434326491015584745064897231,3763492480381408787072150280914,85080734143412216745436372754590997205,90989449925066418131080693117398019130566799923928,217629671319180007539874539,81853548055924608972146806476300406804181565610748,1393966071681214229849913090298308312570721,90989450219102950048063675336963972839164739459940,85080734133499023252970383310096309212,85080734054256347578266549795394034660,6277865077702385691636732061698170215821551559177139002360,1034566075889628501795970673167860230921213,299841940706286437993847807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 42202973505448283616678450339664699481917698210134008094300664241293148153911051127544113394225570129463258713058214161853998498662187461536715225836398077447886048233261674031393718278085924049844358876414375516354506812478963142437661628402100783324970142772021874519035636614298740626858733794855194752639706870898796427789298907643613646845494850116663824251732678448530412412962246062400261626393801428952669086429348719926293555358098140689853508138843840700774974016206822616571927785477671577560864399295891688522952260149244122537967401785299642281838990024992045500690264679459440575983749489002098179040257826428721869068477797169457754600674706232483860900554682805638787198818079582600343863561015425992974885248112942202680991805337714313895428445525491484540808239946123267226012662555049970030824204185838839256454882305301570760823777658158732650161205444828525792274424546190776468160522426304885528976188113832477674978503699852213177635663800593223361563253361520777414066604152798461287292574185189812718162861928860744435981370186175474671496847124298507414042348477794202313593780823955641376343751860403728802021364043009873627537577952984331844866823372299651656601985958079511940052560254202866678434155401417384205642266301205496785392305579385835511744573032549251167286662579866312138946062828288967411588035485810937141292807246728925985615904109416934190986675300977085395656246311044087916219056765194589102075749340832832174148439928468798163658084592381572013641146092592994081082158184909193665712103190367504909725504736206825419761024070707259020078238914448448047785252376540653417569363416986687048658051497599053799962186578345841946949107516798589001312777665275333813598782313750369388421803684264563721659597445677972032189776194042452110269208793384871845316592773827873966607846703321785626229696839264806082399982218565125214347619159324233355691660802675042337639770383510135071460785872426336830910879372635848626265144955000585955113381520609906198242715066727512889141297386648844055825195370339947752056979955294254150793140118980251226277401778044982469646522246362827529427875647430643572307316450939123997868404571043731033353521911376826876252347428560880097968216249665563561534559103548000057434665787185997612964089819831062113872147965539697809670665214884852757561270812019761735577110642498906353510082584793026040635330120119085800173687155794000092389756706898972784175863362863731242583967066872916224942685791350897275936997205979516334541175720598320213540774905172614664852373581143205337786519728652094753964252107291120017448097511643078194788119104873783451457763733964313791813043207128468752155773228671643934126219475720290453033716157517372821265731339148458744591132207650747178000348022862232998495926427550632794589540274092335694851946946551512811187985663997217895670572809545739212868662147731386650928021204577014866117242428970608757212670600684690302939277853910502078753367531656892278271231367227092639372461405222008430617178469285764561032226009238293870360520549610619751428385596256124706944696106152870789757452828805997007119682129950376371815669838887309321742457884002995764872839169116953596257338473148148763902)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304685908125993219816987665,304675872592813963555413013,304675872881044339707124759,26566338219360332323865,304674101705382887438457883,766340951867967003373624519250264918923529239841873046,1393962082942531727809469247803142840392858,3644649027684030510063299107995,849415244707825236393961784258111598369951,1339504276001264583296413718627334721576097,51428123614922394595369916360926249105397298488252659976248484,91352283033112957189401727479324755497932800531621,91354067103620534648090266934718902558161541930150,10385831793732464303987615941827751,127621222949191842190862944540588776623,90986952208937075152320577257858628452220400442544,11107023490220844523708526930742678531662027955,745365112629422440009730565187676352694560011708013756,156867727846897155285223456461086923969,307092691448610669678828740,307092691448566669349493958,15416453767772203485967539201744074,209168962190062738281340107,421298987639090107239104290116111315594663188033699375129920675174,421297380602834433701653246131630335663925481526115500845461020033,51024549875715815503196960611938961775794436364896171572731293,421297380602834433701653246132295274180371597889294187531621768622,170161387157171505427847123056230014423,3451268141898419680883943392310312386283210127746057707084957629685242,127329684566794369238444895642276643550729807300118004084241748044767998578084671432564223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 33162177391545240463451089297588969900253806177285439936322693789679141150142738906047590122087649713748608527956593557430098584806261459277572266128380656776013504514118856575145256012286095003381577672498506943402152298033077043097179605225875946628473476928679255217283877004177220137714513801226745809408353439215848519171805783746968295806790439467916369148688726507715911229658964191365116876256547464754762775770987137192738121465363219158347390673835967955810274433863379586991155406305527619950092412994669812332919305212489658410812233366961250435007621264635966423788819345077624405542903324448126072335958717449958886772651870870354979176122633653736110706266487887366110384282302849241413082173270683212985727395711307094739434712664632306471180424018674474309692159465887632907983115827915013962603810596109703762340266682108146818709707971387221103115391125749489750945537651731561733065089363597877229069429221889438325379803683643501258980069530223055706448605900928308749317310806480819390685493453000445813257032048336651282167551955762417968515732256576563614378784708839410916757441703011068999666200370165643233966854179919585579858726909030838477732541386871841459603246072124386842986461960201894814448080504480904377537543317479916857040757988970657699230439959700595191982836657667039766961519574500660007011940995663881991380566914287924654162985542384605015806179285893516067060878675099433972756955711972572876168245726775082788884847968641250912865851117666473023736800623100135728806545660299642400384138929919126407491948285209110692320212881233359556067639972126656757242304372180869001408546435045568755219598831240725497792300636224043476300454578378774186047110894129185618084081971195153543390508012645008459471870071617481950623254236292927524329210739380264909333135142439185648807882390849072053919221630637452993048569252709663070690389845437160930092061754723481549260435209932834470995237689314849294196141310991165546034826248343220486243909200164975166496553698454624981063758034182668071373702880922404439711532962530592443440947556861844237064263955803465635137062945058970204977259954727148787903643292743549307555362267560128546959771485062203613495606512412650344364977317139721097037906953764320293582373153329006375284182066092742491437007850206422616636476314171702142224252807018520364190447639038473402225943762405904470452079151311167558595375131519658852326250400310541822049246149648989908759323184283535165872196908474924574241655692453199294796392947838956431209131962226545850153999544709229528743950584291125194687834486302389521103108711014730173259836738419394887691938281741501781056297715617759471814035238751900193610809360617547034262204279441701949180957026082397099937986619080060394266640051398901711108958491728679724216467478829532849097374700867134239085231701137683253002790062133620338042739737087384674612474518654299637179258316224882245355669048838)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6277820178908622767055828066641538291666093078209608162872,299840169602456078488575545,170161386562903465876805132613726379587,217629671319180007539875396,10304672454430092307594128318242383,6277820178908622767055828066641532246593498402814472101741,8430699931524801711043142591657612768604594042,28272977364396238699250451289261326168229612087727897755107363882103873476,996463091831240341315937006445845027889104,8564482619327184838877623463883895519826550753,28272977364396238699250451289261320718394342562002756046888364300888317928,28272950384702713391734054621248832527029292283754568838906976607031664639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 21629927777938944841581515466475010442427209977672947959254246615052328666032851466165804934666864313588317045176380140301465642311596841218108438688499952202752362079634313431608040632683024063453614887749781814718376914437759624872397483143843713993979160595146190413808286989951340209760674573798686527776023847850438003748699484689503562085751327849607926908575565941496370049437283214882202636368046278960539869816771630460371512072968699506003431305278586202288219991395938034594395487938488081239239526036157108067039591288908003047069295456670011006300358007420996229705162620663088487745734204576899281235029593100156567439755249022263942647053876597937411913343219469699614650411757621677866909077073491838297274685220198451984653468120367369769771139390865964236168570050213792084280097431298990752138148229118910376813190252522852085648017103401377188250601030718298955876334800731109377517321576009273618420845005736042044936221415095706083977077220724563176393902220773316685434577833946071465420536784132392465019728782117060229184411458683536980161892029390150734992686775428291144672931418527007489812243434462379087211095234312481687745893585405382981600039462086927471468963060162503704158780709761985075997133968462608336019888486037682721576958345099525793011245619528282309086714663954199695094410018010046080242384687727968939701605022063488013097530376022449380747033536932837537733116333614346488363051549494626861030676050417864745534578062308741037642337852956751235559096172140490210989138147669497507464302318624014831536276666352398516273462556969960625145120829583461255199351424037389919564744900107281710559374429220933509196761640546923600680236921565808584057713672108838931620237385120637567918032902166742466186995614977779394720910538024554736083387579039862255988763928960378025892222867385069373748510608978461679725915177890673128803657436760654140566486536076007292822101742374813050118396064454001465271950747415326274499649808947048893783121495017557915025836889952292945794906756374422425474327677545800385971516723317786373289541860619601367914726977291165594840084950326420090502640555718161204891398737501764200128627469740149138494088011968563064102184994437964350130812973405231888972299027975247299175753210131457547626117378980122250781591161470843560636303901937724355402327173896718185704211521714957214080328763194463543280372110045232113202176165465253497521912796037774585170024247373334381609975316690031896099018884000515375112032554709198067294089594880971658921037502297411809029886857317127854380936297511043323806633119665424577233535219163316586330514980686763021973565903599289399469732965283866912826343403352036821577295266473611652587649474396807137061073428720742388665443500996766061737313946412966180493411087683711450114467706820535210712669158191719570603738108586836886536)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93546810431906920180556596318506184914592733208594,11419326497752872506491102102963180011353153559,19554471362787401563937948181897241,6277847120231767806832576093022630632327882835728601587738,1393962083348160108000120369754988595781688,119643664167198542144688481600547987519,1252388663348007665213530046465288491114561,766334007594062246862341778464277652266355018573946959,1634276720863646549063301472339,217629671319180007539875930,4107678717906165879,760343313274623674438515747765334108562040943325880470,421298585806367627944359908054364170266241919803654041220628226229,170161387127454900003960326240766664889,20771713134087214208962536716083393,51428123584977322395716947789324774749018683284422668667724010,1393962083348110575891291365071867763106031,51428123584977322395716947123899430943932331862621969244365041,81853548055940559951792224794329237891191629816054,1257898209219372878658545164563,33650104151658132119829,275659882106533243115151645,696982703574168036743981425088602657792287,11419337386788614382557800826826622598156001571,28272977359458921558264703667658647639511633380393672875890118135594754421,721430100448675042345949380613269639265005689100968318,28272977359458922342911400787982777814215295423077624561823481637779677650,93547211899798242338529032669502534424203648442837,15543233679286337041883448995770158687862580885307989913199757404749452797962250756592,231611678281139962120978463810896565035371848398496716497442760438799888425471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 31037913118345603089622536924598321365204688131399608951238686997568239371024908127606636117683869958522273092392254947891617917129969045760929235145362930742330190749853308545919897703524531008327190989153520010122611953362741044911400577145560169086675154304686282761603327571421732838562299368859431122459833738212968694226768946516796835568271683649494241308397603287666376299624729503890292911634045776008453226225282411100950361816252718193439610782558757375966625817788890974932813085699860559774788127186271827957701815056425619667849844305178209302901642700680058360511425392833205463073098044308438622441778332781261055129323144277874016490899402584518732897744619240260821974544663722779698330482617020794041651277382470590825266110395927231363079554846591581070279596922700387601326932018364611776214312963168359631379133709794537107482035158764393233806111691615851747123838079912494215542669845312824989495229751935580092467850100166852038731508372162958423300088883402291815462527212231514932170182607893859777885201349221064912002660812550940433416215111015511406908880423629878595299346408497886145745222304579572694141532797863468353876136706804057702509834813387032248512374176193360938303844384608266859615213135558391165914067848596869998884388689484157266299540024922374273256731043397680123705278589052961615835305309677461291236435181792566397194390943329359447597455104255544246396193683285025639033663800807379797677113784288532776976996468555874628369197659648279495315281858440176932964033492886503381874830861568020727791691804525304145265304988833971940396361930509175968013299216528732081451058975350469469364794686627073550197484473623216715799745127888624871557466418947626334603390625508991081214571633872368951760267364974897146207802301914846049390998757229931647650048614009845839490895491392601733371979329659101295015279816313264575555655996139176200458299247234514570757436273048245638657773335530768666907602528579119329057725776729222304559248283821662339885384301603704505018913732100852081732378799512757439378114611385103441534218499453558138756024449639412911550004361088083820213355553824220720409051004025038489934689239300871550071216879570736248232307765507621289143474906848193680362892234493795161717411704138205641502130075514333260949707726301493175191495401185356283878565041598704636317247247697170522499639083417509264608553253248387041393805665682379361839666521435225778848944535823208222931635360108709950080522601073618424610379911153371381935039485618834799746113191815030675001657047316416386099194507955519994108019643868842667657114177497212242313185023134702645959787629545248211536404306005939674861000506551004584945961227729165711759389982916268487012650773229599566094657190222817007598859983820204286442829982150131472174938331228708486199654214868198262595457343954525209735826514739464418985752530351949491174789975920256462739746693677632324136)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1248202786580315679209051918441554124314705799506240169,766338759436865484650685595332076278457184080010027721,28272842546561550131220611021148022928703329071833079297769433759091925713,160191122354913103394209757267808363218,1393958760278249887178221021078019966640852,1140480255590481630351336798481887972073586934232654562,210377887847369659181310709,86238588185802082461980683103909281828670297482012,2292293569202285327882115509063844910474017,421296576054926463239940684171077792647921257952674377799851451232,6958491358395361057160304187082307336793105249,9991893655545851729298167449168416982453592966,528238301330901232846519126872125118395405420268477528930356437898,3451291178963006824465653886014494057998881210354070478545312616948639,3050432967219856553932525183904,14136475200579683564557762962677941619094102513156805390927357859388924837,11151401737440546531914226707441326478343414695,257528799204034895367742378,7552605001837806743388847007772068647563304911937403560875,3825483055347323281070230066113280890452743019013804860351,7552605003298996148501587611277978923784805389357117809602,3763492480381156550302202995651,3228109129444226537888349219268299347670779475663197161077344402882986575321314403482123048956742356191461085978105684989,1236029854322782781339259205073687815267327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 24162113448223472350550702224313326088294923634336893659871169496718036434283597127820818903134818172130669661106871586434690527913513315573444806095036466332258411551402369811107179837068486521725466086779130941589536079279316694620324825912479412027598941766552735544717291642782068762460839446048714181159757680453017099888492302535715415263281398221183425426329340794022789942384173980859406923449270127131612998156953873972296686842464406100782246724729981768424064647840398614726639710097202252138615624568610589463617774663573111990645918169404399082357226867513419840521619045509579548577336780543034631799094559725481536952961428098761646841577754991283205794793059534732688239457473318871806508897161111817411325823586817080746882304793437235162353161038982783294816657759538943041245685547246088700739232311609900429904056858733660301885335862912119117999224293157475668904290746736885614546178436379828763095348960719995216882395225897058746459388608384665356614386054369024985857760438479210537677311361346870036595548928390701302023314716453343423894021287806584736011442768968250522023999590097619925550466398691496146007883473149552129780967286286508259339301967166548478872800725148525193879794036015163470864608866157019319464591084130622027026566736729139112382887053415436658784497056757935321833885658616763084910395467209412419323821591919206906724844726817248251323838368440617743524403886669205558927364816411866814823654299799261405957833914168507861877609195917894098339306752642520024971324032831966734086401367287439144244286082203861450337231368936332566616968441366513956313214920321179214515569355166264410909545935053317701115419741137576423221328044388970558658530410984808450857382033018908017722578083138540582244548933421223202810352197486720296272228600417052494364815148311406257714894500543973511593694593710885756884316306723570881285639654812079283163461865128246521775196708479005714996391846231385523798083449618163567704214653977899578805369625057330408431586143590773968345419711373757084225144624396844618373245332456517475546621337429427456993956840115140266821931231861673667151709507865190306258099121869706264941221271523290336312627022294235617316111883330877666918203601837200924641636758919649613391033153037947266718508448906110552862482602800869998292837875158899430245633361991882290630649847520115332538568286500740196732660194231768823678785521731592790318803182232478033791666253972816316740693349193309430564151009338631819895950851672692618791013146422002702598702165026534016787164732398971925449320210027314390927038524266635262483090828100668428097058385749426207357875768899184540098508232580350234678524525993429657273163932253196054212502757544903585220866925612099188470114579798701944359389156748697446865133152818792840533657476971642810286269903459582903771573500701362027470305722086446246826410315361365500447840757594270302366509696888)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20122586818915908034979266218959959,75533640685176938608159176955201970414494069156806808572208334,302259054529800367040472283,51427804694204890532219321798227180475027768554047201298228468,228514579353133187236504821,228514579353133187236504822,1350403942564537838235371818403174439134539,3451291180971973618933237981102750810304704744561151238598022906258816,28272977354522408670947782661517870266542513711638065713169529103042094509,4697654127978183692901089350892591544677932757302213328467105606559478897187451594491144923730194284044658175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17525544730058992400307333925742941400808665149310817153978073810803930835854369639656525134799313243502927077847341292331139513680383246074587978978064599810463922642216999545869113358773308150510821658892202099673666534656949231291258967227285557954536731465930811642076947971840590727661316539931666858718494107337869896101942484251161125195651567058710853371652886136633603566304606119260028125480920758903820490577066499883558973369069735635265933629762015137475253452455089046072837720075085032171886378961451522256949406780080272741493878885617358802096294393606571848919725126023089320685167893684937955086971748190978946076483951304133500686286632093512540541991634839033528894281830237960134166914664383720485923681523698707461637720273404595290056685179419608368905108531484791018570914389574976460157590374614054886614601454444546853223294917065826870298588575354194757225239364231983566370410124578681644337436361568513207156756294794185519448201452435352726732168181931091215707582624456672801685934131808961431038516985547714046537454194486713359154683864557367190227095531157497875182779312304620096963903258095844158374407139710328888914594513383381570296913303173299766754625177322621713928147918105260056787348490122009183038927103264288672596093968605106446197312380991753813219133565235305339378760637397720647643329460886129156512741453641839700753087294913259420110254618991360643608847702826597486838800720113092310142041319665089588357004690451194184941218565744433695566349494805056202652881513729106662294924513691133125811838196764292336295133658575805564827410022878329242510559604221621886941432166493489566481262867945132473764532729191462574413680764401823033678204336208095548157259676313391912689969331926321613341919040030564420208778066523746368625533306840173449103802798536393512908818858819138385942141930696186420088856173137645297558031676493009425645551545756609676140637486864562845969486157334230797154592751265531752240934343422545637396397587067401418123099786570548577630540774992267892350262228195618228877942606135157980043147520953570235936855230152941955820572609660358828722406870009789719235747517214209481617679604463234443924069138588525467240657813186742308416336741115744400156452316875738019933562476352085303992237766094869951590526915952151171848799994513986082392673865690241018068157457165856703069919320827793693303261015807410187151598127765265611195962429587045945571038347333507659544203995914274966647967878882182166117072649902047984767548659414509100358747827325896333439899696826257734156272479568512408963437898348736659561296875712419927224676777241141741059115371277366412101108739362260004695359078306874543709626968184816221336669288213593628901883887274878571527735381827172693577006670104253698238669292564435701548576148293)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [162183666145628870042725544627421128307,37783526016212301489856,2535592584787088897419703756481,11419266575486395461296167648796404181241833154,2387027685648892163385697052356,2109697680940103650995024864965,152368504221229941309698719303516429405370747922118,921948852941771990783885206435488008131082279213803207,11419174018682592966034105610903182740288317128,28337441858426289039049,309522645737428272843040458,36601799402622855980747,309522645052762382226630348,1393966071681293465267163116167963681367757,372358007833314454061360846,20771653705709708188312404438689487,301049538270257989645084368,308303093242002159461672657,259946060457416992473523922,1257880076069948437562737534675,160191284693422927431077164956466947796,154207811066227980487726107126255199959,3169280050826692272139925956312,10304672454427731124352693495113433,10304702149267915897954249730959066,2227012522899196102722949822173450369967835,1355837828396099185023013541350424353580764,85080409446521439331226377345578444509,71786750255154611560057517348058441438,165508440006055502898292060618570376927,84415389889574636852173257515528234720,83086648671663730686843616574586234594,466979008735581115655954979302716304633681298799666915,1125538955407991090538489326598135263804447625459214052,20771653702081896955120884990748389,2466261898843615266239899641575,165506167970094456809701021045717083881,10385831803403871311273408169551595,112542584565837921279764741539048063485841340835565,256315298033210503748822775,57003604401506774526936707316375065249389517940472,203122561267631672108394233,309522645413041554175534844,2476177510334555939558418130685,33060384707480843724542,419653683949027423437306860064208443121949304442497573747719808782,217632328136715380398171920,270825949931773150164199186,2387034943335700335698604074774,11419364609377805867747980109156339573301585821,766340584351430235925473764387592481357161240040712175,20203181667233543630589877248894961,5709671415985387303434368606771769558005458933,6277850110829404193661033566308304179595032040456980408312,421300393955108069487830679409478840382697971939729269039320410111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 86114040106549548300481657706370477286260779297483483185198208221033191276387543413724837714295078762149279968390622337626649014935011675009341393566167799959487515222331014226162380265730071571053731159134679619614986378579737314424292572213143384875194194686794741378941775712055433413944082769868393623425561998159384720867268027305987358425515801303544855394556539212536268806976835052653149184557110519059828208077118346437126383274096705171388926236724793901775874913663385275518145340388457692012130531001997342521447713155507763675825720315736225552170184843356471589235491932320132709323267092008685163546902433410106859959281912329774594453405729486901206236091654976645524963852413879710974457228691414439112897813944064331630181527735934157183790899885030240734081871753208737714772835481770227687699640777030404073129006830748811657343071186431966687855386081163655967367500245911202529271282196443825582569491481044410278934870440589569825233867292745116664303434864381304503276975979938716686244839286840583996064625209581492477539188441727392163656415638909102347652611449516070680712899562972543394636920612009098091021408105307611192851437236862263459018978661608517508292328664531849743375852806687571490672439943559564820273419772592220938756924422807742845830181339576492900499400071318278772254139588122279736707970952862941972560984850777950793169644288702536360644216560072837177144856115947416804930074271087561245000839547895622965035042336615680861556287037177214476618466512135155973651908300665594942532473479372892093692352599235760280850188958191213472779553609481683092162101989566115657514111313086228985895201766109150737490758888908413215023843466759759364155491556042488189403198444533698067408045224660219600081076086323645428784535846705754190595032677847464289806084973035270405951783586995734155178925137882234127561480294464838047387800527648238436216532868941858049270644187724335301369050739172452275158538350818365976262048828647458970158636185791725509754013954738209451079537682338134021942591389951230789888368067351837644359623705947961789626702184003855079890777159690196236817548529883038184725871640298565000270675433786983455479941774196834260091468403183333952091923694412692451156930873818425780730579436746037460948541957024902340081814643944511852913741859134619736195619773714821117127932866265031562919025862748722993580611844280735620420729425691978033572340774535817846108266651184644834991738385204992736717488903389488065182687198065930605021631832505077969370067967841512650038442059490656459378231520243575982996488927872114675385363739145035491890004303944438790562059645484708747016823318091122329006230438173897033404920982288643350595620862519400238667505242310076280877478758295963732764077850988622329494402583415751431770616987081613335861844443838577505303105900749205291354506351783297136163656883721111445953121633527091015208126505292346482549562436867063078724548092288634132568457446626226729409852286810458140211277693964898430748780385200545810143390285983970084075217171074658550270550046533178887008)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1241453764697086531878890764729037181823067,6958447802918307437370203529830940570388998288,1393924196131113138188173074821256007526547,232139438260303713386571926,154206675261193696308501428277889607831,309521760131525973862295706,270827721035500162018748573,20203617475326897377929993556732065,2416730996874286876269943761058,304677643984744970798803107,3783299521305122776650426034341,309522645683363088960825511,3819448341754456238,265995560126475720693295280,3723878398533872699523302992050,84416119897888222538150001747999336629,167502525319324692124102191981284436152,280497946928776286155483321,297423793991242609478183098,37783526051396674103486,191033303774046917936163007,85080734143383199721626390246577940678,85080409535653122159773757138315389136,93547479481510056414256667532400682546773420288418,93547479481510058280268064047739578061699400215007,31140950614475461437920,20690147664607154918396022307564002,421300394004132956997636279257365497385867349964313627748287261176,28272990826267817921420773439732575056095800309288840847906221616565987839]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 61617612951667560352134237606461938922141988156460517252319577344810267734526419336350976193942998887761715032571361290418577378603419166658420771622439417593360117596080356869424651860700442895717905358230319270819740335287612359296302918688619130595167844291073507618356285841609320549104629813984372773706943940686426009042599068861009497953806459132387176993675578571979308729556096596500190438406764476931998556597344060954911919458958111779797231785014477607756882328685542367399537882317563656610295359384410799717031552467763552458873578543698377759192984807754455756266630540775935048198824888263670876161438102704543685094384716588203451168871835471975289434444479925535604474242356225890394550621245180704108376797251788667982127102196051820913361398884944726611932087050113553474435621954144161466275559336268814436207762199334287554071478467682443904839653821542336117656127385430654718550279686900250307227015934305551384878501306121551205596933430427564765809253971898123364052966030859942833071773314317677775211640554553905268006819289074302266291596159907012150880438319558265986451574685205939934803827716352330819719690299400679814541794125259361370342468523077496624864152629516282684894442008951393038547034304115332115114514021800643425671934156349038400688204809513185838723501833747714448877253694051596058744459744326861962658012908905890541331583406246833311386606483562296996985576164839950503915833433473475254642787325141743819696677030942079409523587623342783449890984054562396609835204821283194958334177730660881981613506704746094070422321389094282211872255647386814312301048509877054165524035991256439950565298362426514309819807101618349114012983155930905950756651147383798917993847424932818832391309894812447200181505516387470466568284247124922190827380278986938757277143534789408160427294845385555898481916926557319775622767572905596604735638475149956212687098408000890074860675138647684417714956860960133979771790215203199085378162766904566237472923224061865786644541277175611776630471666548170614051585690091819424387050497365497333710069375679737059985296627918302841780216299733479689295331786511719794990210801273111224021899272758241338096824342242007286026234969192022193108654538137212882785667833136339205248035463577088860907987321925386324796566939372981187291585854289296190464141720263365853072858560566622384193511747741902038499143183163501323234650860606069422994153754027851316227576709564318414032405548053636812820701105044423743738756550955595613052698908176800286608329820888960557781885945315991892139779223495635241127278694718421371499418341789626659641477198358631381487759387588839271008801917781661246637637015858921321835869347086617274311688510970278419712709368321688261913513556676285761799215599643192602715469239033901605693010725530936692481177765119231533889422941188051773440836179291363970368556440711497568798548125567608897060945347214300080370145526543385530516186879140)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [34535710009978527066713,11419370053895270558380940860888748566562875995,309522645521136743473457756,2069065681615862216261681366424210197326441,170161873905282970235151148285258771059,1393966071032078092166210362582073963588214,77468150961675462498406110771326012846890300516983,19797890041791246993900453969013368,170161873400159912434469964320013691516,279289906697023172663290494,37783526022810445785728,696982703574227463913890872693261050292865,30992789678531565876365894257453700,18824057038719933631408865756588677,10304702164988673973479291074095806,34156647478486546852604745595628230,305886127208576210755791559,122303256102468868907311967960690469576,170156762223036271751233762841248803530,305886127208576210755791563,228514579497248373164878540,19148337890964084968898972359731917,291377245927299041492609742,214004812880342056900111055,204332816153739643618994896,276868955662456549825981137,291386101679529702525381330,291377246161510411371686611,214005698558268964837665492,291377246269596802428578517,284125167019377330106542806,305886127208576210755791577,228513103577578491305929434,286543313806511767808781019,228512217863613990256388828,228512218025776562190559965,226094956790444053603691230,226094366350518506822183647,305886127208576210755791584,305886127208576210755791586,276868365330617394101365476,489637979093079932081941228,4050728415875548197670886124271,116985045916353089963943431456661842673,305886127208576210755791602,305886127208576210755791603,2347411190671705002867101149940,286543313698425376751889141,2387034943335394071105084730102,103688871230718832227111657741396880124,12657273474646496777626333840222974,493264757777030476095957759,479966573761269555174189824,470295167204352521776540417,489637980318186588571839234,493264757849096867300649731,470295167276418912981232389,4040824899104121039880813685513,6958513137132025882767822031461803688720476942,13738108470168292385099605145562979647303232275,103690088234701664036984491982849977109,103689601397445212166333037499316841239,16771837404489384450591941573863827669372414745,103688871290144790111236274634217106202,103688952370260766705426626351935138587,57004228925830801811006876685627080265684428040989,57004273538212893799881506151097591940427826473759,18599670925443108297854861726000468074332728097,103689925836745323293311094209580509988,2416734624242149630103517408038,103688059845187285230020964823627213607,12657273481902561029092044146879272,1257883702847407281449993218858,17201355335328168052992706698160939,103688871270337749187594351446072372013,170161387038323221750205428349486902066,301049538270257990450391859,307104350925734969838971701,170161387127454904431178848954672360251,2535609513290716693142194072381,270827720639192173990783816,170161387127408960675096847577988868947,154205377107742435687897043001334967125,2317687322395056865618732919638,278084522940441690993732442,2495965203722267075880380410715,2466261898843615248641539582812,37634672962161467304797,276876482852898336198142814,301058836402119036642306911,308303683645916501410687840,3486192698523052831414101715809,849427874402194526605071229466951790930788,25962752021863399948954746429090661,301058836456188620181384038,39881383658228796870613430416479365991,466978643360101000874349046456326874928400650610715533,57004273538212893556938248112494554202790798699407,20690266502014485256766134229216145,64482214517931548247917880312437013380626352456069449046174655,309521759861331986184186816,1137456038509929204938719513348626759124002508783102917,3783299521305122719464814521292,146232605647931146004486498132981328846,309521760131561158234909647,59460533084716468499094977858665441810353019211620754162592724,170161792696418813031447279873494494165,33945864616753132088280,309520579377813059704204250,36750364191107796839388,1143442349216447476315107234098454586197524804849773534,36454369571815103015904,309521760077504773130824675,34536232493501968690148,2466254643222392008638748044261,2119595159429536043406776478694,291386101481371318921079784,1393956765138023519500501265801823294073835,2278081712621916259053338504172,301058098604442262080203758,309522645683363088961088495,170161387157184810844229622544076778481,25962128094038380723412692691299314,137388112438585530051886150960845076576627042462707,2505873561068372577624974568437,2466254644403037800095841922038,170161387157173930216705258269919030263,301056475002731200464694265,57451860508437720357186350949045478450300972969579536705989629,6958529483311032249561914793942660736839724030,2387030109404047927186629209087]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10202398250824385400631691159366988049090842495272200481065512282336268919180030351273710380263358662642293661644697510170268191979989178918819758973194727982317965633130638278658320748330869751607463990140089712696521089438039804844811932314519883744960644323831151088990190468956098540639087618063172299733918333187439507229144250168853327448491548716717040171836494945786234754633382899865381886607451421810290673180981098690701703921311354500719765054772484219646594544485038522713980822604699849938263075716965512662722475710300703365600873765732375320522491565708457714537128487277120532327371601067540580802145154376262496063068131577424966960291657909724390128998142023517291200664363372911158445341420271648802582060287880888171806780705514223815590071865649887526018072983472239668700743991907478393530454109008432576834933671855145963694137622063787432396494608465631615323952658341112266541580943858103413963477153254975136401747969553246540388522516734886994978408585761571710877929963187446947105074318585439157729683589169669557678235442209392789418079781149666129756613739738290141973329150490594546180547950520404314783083297158329427560269542195109915816667456835719528979093972588952998160321628270337392397858539659928598256170634770565352145922649049970869924511169886379727472989933680928399353832492644604300688011925789924307932584829027996988250038661732273125051874137011476802315082895027457125871011099290951233272673487548473885684459216003344944267882866842895707757684449811567237529464267833559994325552425756379260161473647207697442533819401564351990358826179960458581168580822109409169078205060007002720347673593950686751365533546695149654300567807418817948258017571802793790893887361863375995635633880588260616849603242030453040782708812843157726792216562553988932396293611289896523633005037269998100138288611703355567292871814514499093941842128468520615368907054525894225077151529663275434077747942370597843985223630139286545467256978651973950481784883715639830458685300164025460742973347565129789879411546900577469260219152551290252718077410296525539941750009720139007561351985091746455331782233932172413250670816099206331414087434883298048133285190256059462403027309060483047029228640055679865323526225924645534002294332334856864740408264700344165956256132557334753410330987341652408804308075268348447444952749470435616941666780745108020022066249285103871149102854352669121750584825194654056207340428128930506920963315497175290921986035869480286613796510368143229264881850639846482641889032577068148800838327515547908745252951447315608774946966587979896820661025396622610836015745854922076731122033821577010609916826223725883816084574537407886031219160044208573254097597417436198978559790050711384381522369232959886504926771515549161780537148799859224757530945586038697424129003222898119708752321569918470858697351552224353824269744044602825319467186906581316034663919368769295444743028678768059721248778561663279195820103721991185553458882222134376736490461293138588529210265056020491915441358488030788427382895632998575767404109795770687391527516753601827499585852440960592640401128789630897200206576982915088476810522023410729133274978363676207239906991988835761586128108683438117898685522230288009598319894956897498177589536996008476529182230309507204152823752953637973686509768549230896399855972192569596651305326998910099755430912638123155954481297708304756996520662085368284466244637183954727823429978681669231710263013751628383075716104)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [301056917940763950630972424,301056475002605855333821449,1219712916547550461406162579097860680068108,1393965406418169383378602194432713680628756,270825064307845452188920854,270832296386490006026202138,291385511113531983544593435,170160737931882800068207103442928151590,32470161148235592412200,309522645683349901532933161,20771653709336484908436209896664112,2535602254422109768261535935539,297423793991242603572079668,170161873994417072833907209797783923767,278086146560290297763212345,257525109368818199826410555,3050424504739119251528302046272,31338430794094410364947687614224326265729147000068661813455969,11106996252345368966438022740968705328600198248,152368504221229944149582718458411855088665158888578,2416734624242149627904492612741,170161386592614026819600209407701298310,30830530399284500495442688662482055,25962742190879372964783418978610342,57004228925817505717906499602666406821731595234561,11419337386787721629734789950199651960794000856,217629670598522693636238809,160186253972428196825429833474640063964,3763492480381408793662777601502,15335353807274295103953332846996959,1355845139393455016202705021303807718338016,691536856232048327217488581724272520572386,2416744297419774144188091248099,26566248156187234840036,2387028893689268060276178300390,85080734083962077393206224299293126121,93547345584457470466691808188267506022278480408042,264782796915679820830584300,170161387176978552846058154223209426413,19797969284462788654158547717598702,153836785437549695249020813357709034418338196762096,153841647000002974924865668144292471761146500492785,1089029865979667502616451444934773654302198,1355837163701031084945828950459173735116281,20284826335856732030056890752544250,90986818399016713718731814917091409957883558637055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2397003904231543412039464125414481543727890990390132685439550260363504066725310278355972395909404022692250601261876815195787616584899365033038831122053386731387831092582933036603659397923380749290317372412763681067523182879129435537627394801974394782735888799225267987025531067101032944077334476631695004070810107416604173104594011692581127522290766954126818851784376156968862609599977804414547528325232633898808285040671754980929072053051028826463564151348501850043159694442360548708450875473052793566561493959377403855957034633805529353191989578775251314989400715694826022018902234411892419223746370864951045890401146692387914210139433335838783941688592889950077275486000651717472664264202194338131836457818835014180010979514040071977310378131472300426694336737812841669257043433995795114145629421509235400035205027439845431732254850169988418983497733288133456481236421909349705389103318885611428591977525645057721563038240503001714649776841715008938432842399510696280461619730399321100184580928607483254498406615467424937299723057203707865681122689752891772084839809787864882054684058054177113748281504081883652272281864724891391005417719149745942123271101858872572614598309210200315467790608199758737802032125633021780316353275660460222250193765155281755540401998056224249776980803360104970039202328066610905657338461492370992998373836050926032534514526925786991735924893951574137400975353763197789580592996252873479662044559138007606754626489313671795812421806092263216038030042877997894728548243365105791827331004140969255958541790515646604673205540021005777900888761389021863967883664122037749805713446955854056650800480423838654537187080464889952264712563819119087014655910618189040918689794613300207571422766258423327523856898857851400325146490760696634531480728798448234431382798207823316689386166058332093619708912785575498383949084473385167036611655734982678228467740476207134425963010943671625584777022481478626750220340860287022323540951571169424283175669513711142954359293772895416008000750640635534016518165956829719652708301443046676683272450368419304297201745122560670710207817484267551200387010634014892482717157352629778245034071166819613539904817859347806110976433132295043028158564185225808022556594857936131882433311451795293197875405352934112427576677461082342896997077659142778272015279364729064623210661295545846772987968271650473144647813713489392760850986300215578059678751893815286035673018985681854604124181534774004854410947981598596236100349635632711363138426255083253300829418803276355366742059245985827566516838446106279439136024383883083781527357789886714642309939050451626269406382769571102455869335359468076108053376168987522796423375393404510023647417996828656339938622587388960743280965076933427617131364520599488315062295807195708764317435179476995205194636211986878787047606576842349013407888257017109646206805019011332112410407535919313195650116611741136823705271205856772902619163804196605756028416613417685894941494843949450355189039606290298004716099342726921954819979765267951480907316291834284187469966029864527741181560165039732557614154)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1355809247560290752164305411846320767774211,2367224277700580852878193602060,275657520292919820109491725,19311191453972049745166629358939662,286549216494302620199824912,214004812880269489132678673,301056917940636395470990866,301056916859772484902071827,308311358410126099634597396,308311358338068505596669461,11419337376151220355674801561202582709968186902,28337333719248204770841,20771713057915737862072940857536026,25680894418060366622235,1393966071680778479792378210703810344398364,11419370045916900757337125790972510280277175837,20771713057915590144005162836831774,11419370041928811062346211301434563142406254111,20771713057915737862072940857536032,301056917670420417828761125,281711299840839214254927398,1393965405687982804005423059013111510871591,1355829185899048371095146691660087431147049,154205377038402077009178565509005585962,308308849310788272138169900,1219675692970717939689282397096378335276589,149552997923518875142054992592608570926,6958524038797705299195175376663428960340192817,2367219441554580536592465538614,36750094003724708785719,61389848875084102035766881090906121824637765529148,190101509330620783361684669043871067709,20771653705709264727734553343307330,3486193909219849949115162046020,670544267279940499490932000788619453141770002171309651,103688384413259752677684524388415254100,90623360946338500466315861691114514625012232498774,5787403628995622279631955850674300066687514369162419777115,14317927847324904284664642995335456950452104797,1339484334416875763322532939646960183160414,1241461742336720842058989451107085862186597,93181702598866749639148123367564626951531888783056,1742361375101885261485782379910840301104921,1393966071680808192771763247071585857580887,11419370059878176070083487242887083822500687705,17850659869129711178021373298782129,1393966068597881933016709342631603662106580,11419370034618462793165341019350588374349918179,6081576925251246063880217950528256682876057339097858846707,6277865060162269746390657072063449056175675139967335313407]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 142723284772667768674510182265268817671971953022057795301648271956061280312193425545814301877397790781743483039434584730978090506957911571912030474426800556381561495008810539434942225799227066255703744841931325822895178371533305293937039182344755727031748701812698816042881553776361083516307873099725050279013449717535517634898088367345005596165628827543249635120114372744918102315903737961172188658750082685138799132581997421741704555542507566135295009184846394574699932768802339210520354558914962424120759272384323065143147092640221447507535532120478469471681440508291212953487189755171409693408751259456857451677317338087273935784462351850413313537494592926019449158852775696372017109604276156515265856556411687980391438292669628536869316913217180943561698661398038628340548222541739094479917204523150829796276846641084901928316840742233944819110771452483932995117770842614660262748842545990121380972484944736527015879543251510904313381693397745209728738451112895183206655150807426973354366198446689603062859338964744769818595128102283503291394954988820946050733975163719489108667425443052623453215825339435784126011876581412210292431757358961628984309914267722303944449278940633462840743572044193158374584339778088804941383306754505653798328620356483472739801513081709429944945216578785265904689016392141362433082125939482188550011083482379883556590118162515921497819974672870118175597888756400948779753017694809236531833884523428545627235433788621117957322421050644314066694647208406642414936743315825143573596733626461655855263938401243200942425950116736701059569234980644370236620293458256986860986555715778967797621532408320048436235346375024305095772214327883266729999352066316195358038949953434719364733327455521806646007457088010561064236651281309737383266295533751684873757879869939675226587691629810244317244742693085555593853381950762984058593449781621539764379940610624567414536418158168073447155586466114686300397805552638588807893072711931779442231070413198927446481387094430827455945978624461489600105626143206640495823409825877240806578393272662394165342804994354292591528763795473367472168842002958212269377529679431222131406319911077628297416039524876579702596558413246849231533213660063099406435832037626045609874854335640998576079828712867135706351065625652004768352160537514747229527669517484502433494738353473614339333035689163182075309765278178036203817639361526305530925138898321705238631263961316400012391219012342408603682360795010796822046634161676551720550723720555692516853740670308558663954274923536955178399182942192465249184568104434275655964163853663247926197676222479176964647101150297500834723318871245269529949607754329571343052014770510305358553153527248340006873547823571789628198079854516305284238445104384432936318890255089920710323107522027718418791175166871196710612137240282527246484839048547573017943644935656544143470684396615011757046571296020904959511673163860536548192029517417208538378360397249255555117250034070506636938939164884954092962184107099175063538322792566656590224906300192)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873419969371357397109327434494404,3723878399419406489255348449733,11419027014706078828016948216375398027443974599,5709682301696273456530777796160423772669620692,93547167004269316353893581675288528813684394176981,42076497011332373493643605835582029514556896500882660340827940384624488959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 28953560683061038943417809616408418548033428577797422202313446304463696997208743047568995096339525860489026860518668795580638013550864777730959950479120562825428827051623973062628026756988064421389649497874314392999532044729243592412156171225579228030918722966343642676042074669096551682929656851462611462483554018500016928120312462673452363717135415025945138456560995959792656574707278825641005534524878398027703531575882782326326682258331051574283410535623508762370592010593257406567903699593495957058538883534496076130029595668609109464077121950166057298678506531883368237766931544813923818643788344491607431187275286690223774703172634674915488168801107621756587498633534128036476401598486595354694186332911367958536325394328002260134819251151366139652527677179875324326168327372114838084038217386169629533242297877438672509068425963638789154201851973544610365035120961446288048160295553707722033757649093633253489345496333626050427704541715025042196645118162656928309003208045019221891210190539282413203251046822461875136661129737824081881851450664262827667069700893554567523319908469540139863617296148939756347741030149881579174158772078701870681047148131944282848852199480166446615871148114541667078736018663010969612529830076660514827148825644863347474101587656912954758928191856695667581864127687876573765885797973991482120179582176592519689371206692211183948764164296638674349608701108943191812274078747966452032320406317613390428805890237683689294378753621857675970319397209091429849409739920919344389515683385133681999206367464225302616326349562606483647255521111876572575924015322273412250461597347465616840770288546714337437362319340419970802940650462090601609901232216967162188232519262982611773087235099365532057370648024955459640547402743597013287203196065568901017955176355598876687735334025951962425203647325826044863844110334873687411085283061569975874185946553008955906172434373119500800040310663059240625463629947805659575502975518913737948900361690743869302466089046648255599960513835745344303088208035687266639390877403912069942219661116565079416811518917657616207549352887796114386765635257841690873503196478000866085413949109835170430544266177304140788097074047884886595239800620042085199582150383750309357362453369888909122553471996036583484835412356867243580242997531013302159787945068193632839625518946538612923791980014014690768219377892096382976641909765216105320704692750971965899244619915629708841203091892427525163176274184021674275232801115185851485665648177761235424758192297228432675965324954430713962450416393295638593469206071940017273626604086522975860406599039242301539562951907506744593334423627612281293860413333728269388373128920474857067220217361739123170482689660721571952959137253537238987367873660607825394118136135538012719516380056645055644482056073035834196321024978983352714898008624434038966493)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11419331909700844281481150106270257096952787698,93544669304472197759243695572114027148310993581014,3451291181574403746029782354878839161140580585043988376604262315996144,51428246223544765844322549319823877833339236346543684956599291,6179767406347458768293568978096330082552442133070845195263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 377199769542868285377072209136127672026253912207948601455915867288556852198899737374297022200921119981989001638641596588403975010424866742883094648175710412039559775566667516343438234351872581863088791586068775381357692363696570792110336286672917978576021445956414431357986827961565710087809008018826934795162004306807225560304454130697210520381000206118118416155079914712221725689741328989160529494835314538563709929703350714214882543512025658325141437667600004604208137375122043630839558917534724186712025517858263547699202248754930274463790150425716917250945381336120556204010433403526802777062057055086559122582722382810584293519541265626393105973105367018400930660072350154601189625669809849345529976822708009957937464124459796946074306754435521838777763993454124464230723179084955359285405410153864977555769762801447363572939128786003645841441617899320491162379064089286923370256058002601442985208129454704657954023152354794034479001070439800075984298163099760080656246400349541274986058710937113478511261556445545238851776582656638040026455739445962716451550056942001711286485586534045511781903307984392378198945270776105289026041152175904634527399683094920997242945783046649901515000381348100500309570299952084174880936752922138322587787809496646819061116255641927914947030036562980861020082725731717962226562204701260839780307714407742740763468968231320253306995326414634988073668419537643413738885088391729586834801440208146766008128958658836391289121108514751400957602268620576885497913487149589772450523746902303163481072937815613947327652031962165123107859160678801932458019015598159004212499355564224687236002275189055591731323570998076743277783168799654977393923211943555148033516997386031746294444580395306723918602951350416466420929649798587443741843835822767828055513149711663487200476142816541143494537040541385250494067449380580821824502975680947076388922665138880064328296892469192900257221613462514533968624344528643125484558564734775936529596537679198638430789609274152506706716585566989065812607642316763218197497478199599926651460355956576787429641017891161678477188684423913152138678020761572740219474046711366552777680678296155060856003992689297986025491436769436241723560334210020463638442055598456675774022706133232062001682644552033173935498340852715112361740387353666419728341255766582877389615961247246234470189566637803577483578637340979946208895132980871011590411413948536490849154067032779686529949954945184146973766307441987124049192444976192475239023502525054572027699118965651487917925190821734975600288603189039381689098101023497912306744022418270190838145021980683003839840961056249853370503590019158298904901131720614596555081422404139644181923451391065841360408227081187831540485448)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419027014706078828016955152387218333953307747,11419027014706078828016957661144412358452327526,11419206685789817376126595584414722206250972415,3763492480380958378719895532828,3763492480381246622294750410014,11419027014706078828032677681296122458986657084,766317930942236244044130002334547179462441583992780222,51426725808363924046680319757831504599084933717353819894855167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 49516042569466581127884872037292334175817500657971015139371479383880815972980772531352868737516727130055666157807578112598444345745045633749929490687834987409993981058547941498224051262471492343183485629046172321240816074706801112788219786434598813542497049014677080291848004673766855348417158147770991550189216405493894884226224302891728200246225616339003909382922127933129918458641022356661923961348183827860870640637618591431216130057858007381163728976923234422007282586033428681768826710588617744404641642179525769714140144263910530878220106596716134510425737820485716885187550513217149129245032737156615416757009508538962351181677552661274450434870229020581011980937374338719655103853724851629168034977246728922681238564618051527214775219935436807929178693002838964513182224013364792426867121086006637623340595745052670911940217865639550051388277195427956078219815971131224218597928786027598602853663496904616768986162892543317503884020238511321584795309977047655083056885507838676818386396133800591239372027236934773892230055164614961401800740508100886270980574192592721318844677677876183806703644742218248217584187958381614189503521635224087845440264919199807800953493502545178608336692868864533622407131126638254483056871331426990278628035413528904057524254996305804272884560492646163352162453443668583170386288767664557466258668404142330376317122264279931413355989415811517016494245176842323434294639005739798676814983693399643809781206260623062827754078865254880648943996351480650151732475734051494818284383399061006068151238932637505787387785833451862900645219922737661324180566238145297422787917344383956756575762100095451481404081108010368472287057579005428708208560794334630931391503238687456436222673095249974215947010070941292024885315814198800287855042376057064640851849833285320639527171570816427592969988043496144982246079515674488213239918606641055999132761952448687682433037690330748434005308232731052597846133260769600867407632992760212835409752648854896396388871052603958401893512833433905350574233578871358356485946811264295600177503846408017513154804688151627997571452742212811830445138395671907896118274049691845367851388669840159729570691054214897116276941601681124378383247126572440952937648696980916879233920295176701341572967378528303583793354339413551511046446840369874794428276831555183947860301475192823388368259709757785422692273887557537703213209048218240577344816272403842999792647852877377994813373728206451684657788019956385904029937120295646957468713030962934098624192839191282561949223982983909056664429696386259652297936262073249779037983036910116018092073441703816299678235859533352574152274779132626133234123714083388781191222368847061885960221301677407220495995020856224752934473274492174554710222018850435942117730380111040501269128)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771089138554232391501400555533894]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 71 s19 13824 (Replay.Compact.unpack 71 13824 1039678452681188534652079687325153164655394962943063669508180831257228502290669499578623037223813379238492719083787714523733292904583456333886543004401076196943077636716158463200633032818996291719449840303465911797861774954413087417443269653862124324188560827986125300789480426231818756681784536260080453690314411502203932476085864430491510602244940494938706750181189338453232)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449655164394829361108589650109873088626688 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13894
  rw [show get s20 13894 = 115792089237316195430841143854647028449655164394829361108589650109873088626688 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449655164394829361108589650109873088626688 : Nat).testBit i → i=28 ∨ i=44 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449655164394829361108589650109873088626688 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449655164394829361108589650109873088626688 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449655164394829361108589650109873088626688 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
