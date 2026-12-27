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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164741)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 7527046280383705464964))))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 117108525670547) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 7822230218758660702340) (leaf 1237015))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 101715631349911)) (.fork (leaf 101715094462601) (leaf 119309428007063))) (.fork (.fork (leaf 101715631349909) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120409073885339)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 103914654638235))) (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 121508719730843) (.fork (leaf 88521223348365) (leaf 103914654638229)))))) (.fork (.fork (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837))) (.fork (.fork (leaf 121508719730829) (leaf 8117288054694580748428)) (.fork (leaf 1302559) (.fork (leaf 34636831121435) (leaf 34636831121431))))) (.fork (.fork (.fork (leaf 52231030448159) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282391)) (.fork (leaf 122606352326807) (.fork (leaf 122606218076311) (leaf 122608365592727)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 1335331)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 55528894308389)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 25841275035683))) (.fork (.fork (leaf 56627600613411) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 57727649128485) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 101716705222823))) (.fork (.fork (leaf 128104984289447) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 101716705222793) (leaf 128105521225897)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 103915728511147)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 8707655931444491223180))) (.fork (.fork (leaf 1433647) (leaf 61026184060943)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (.fork (leaf 26941189333009) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416572945)))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 91882494582086001678942224) (leaf 97318524526761))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 1466419))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 9002839869819446395028) (leaf 1499191))) (.fork (.fork (leaf 105015777091763) (leaf 105015777091735)) (.fork (leaf 101717107859607) (.fork (leaf 135802102669479) (leaf 135802102669463))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 105016045559963)) (.fork (leaf 103916399648939) (leaf 103916399583387))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 68723839311925) (.fork (leaf 103916399665325) (leaf 103916399665309))))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216607263)))))) (.fork (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 97926681079912863791333380)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 6912925767)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933703852103) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 59928551710733)))))) (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076869))) (.fork (.fork (leaf 51133264076821) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206597)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626341195851) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))))) (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 122610245099679)))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123709890961617)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228697403427) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612)))))) (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 128108474425541)) (.fork (leaf 130307497681093) (leaf 125909316706469))) (.fork (.fork (leaf 134706081079493) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 61030211084363)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930564976683) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 139104396091627)))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (leaf 132507191877809))) (.fork (.fork (leaf 132507057856721) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147)))))) (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 140204713140467) (leaf 139105067229419)))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204310388959) (leaf 140203773386943))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3178761))))) (.fork (.fork (.fork (leaf 3178765) (leaf 3326221)) (.fork (leaf 3211535) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3490067) (.fork (leaf 3178773) (leaf 3195157)))))) (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3359007))) (.fork (.fork (leaf 3473695) (leaf 3522847)) (.fork (leaf 3457315) (.fork (leaf 3178789) (leaf 3326247))))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3211569)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3211609) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3178845))) (.fork (.fork (leaf 3195229) (leaf 3293533)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3178857) (leaf 3178861)) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3408241)))))) (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 9664782352) (leaf 10201653272))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543085063) (leaf 11543830572)))))) (.fork (.fork (.fork (.fork (leaf 11678048302) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12886040640))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 105562780467216)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 105563317338136)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 10603847710) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 138549069316126) (leaf 139648580960286))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 105564391079976) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 105564659515436) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 105564793733166)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 105565196386356))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 138550545711156) (.fork (leaf 116561118134336) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 17046683727)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (.fork (leaf 138555109113976) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 29, 45] (by decide)),⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 24, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 1 (by decide)),(m.bitC 45 4 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,39464570886,43759538183,43759800328,28589718409226,46181904453643,81369497767948,151742536912909,362875617185806,433244361363471,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,50583172648982,59379265671191,332092513292312,464033908625433,340889143185434,464034445496347,367281180872732,376077273894941,376077810765854,499223113076767,499224186818592,19596021793,27651706914,57720213540,62015180837,62015639590,62013018151,195734815412265,230921334984746,195732665831467,459649822396460,477242008440877,512426380529710,442056560644143,477244156055600,512428528144433,459649820430386,512430675628083,512426378563636,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,204530908565566,204529834561599,239718501879872,239714204815425,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,521223545458762,21745864780,25503961166,29798928464,21206896722,32174977212080062009427,208931102888020,477245766996053,490440443531350,543217001664599,477245765029976,490439906529369,472846644777050,490439904563291,543216462696540,208932176760925,204533591281758,270505364787295,490441517404256,486042931925089,490440980271202,490440978436195,34536448719079703908452,244119770468453,525629111111782,543221297156199,512434432610408,525628574109801,543222907768938,525628572143723,244120844341356,239722258862189,525630184984686,521231601340527,552018464051312,521231599505521,525629647851634,525629646016627,31947657332,33021399157,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33020285052,33019236477,26576785534,22281818239,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,66309427336,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113223659666,266113222611091,274909317206164,274909316681877,274909315633302,257312834621591,257308539654296,556419732115609,547622564827290,547622564303003,547622563254428,556418657849501,556418657325214,538822176313503,538822175264928,538817880297633,279308438048930,266113761120419,266113760596132,279307900653733,279307900129446,560817778692263,547623101763752,547623101239465,547623100190890,560817241297067,560817240772780,560817239724205,543220758712494,543216463745199,279309511921840,274910928015537,274910927491250,560818852565171,556420268658868,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,30507002302834934255472677865918653,3723878398533908715133967536319,35421856273850892062916,35421892403824187412679,295012731564574974149791945,3367337155829698736959615799498,33588581533914097254983533853282510,25962752021863695240977312612389071,311907879299243541086212305,23909610725211147210962,2416152788,4026765526,10469216471,36780085465,38390698203,40538181853,44833149151,3490025697,4026896611,37853958373,38390829287,41612054761,45907022059,116561923903724,116561923379437,402469848453358,398071264547055,411266478346480,402469311058161,402469310533874,411265404080371,411265403556084,391706724319651455163306229,33650680691584670011638,31289353326164871090423,33650536567599693697272,33650680691583862575353,394124871286943072905269498,33945864629959086248187,200133935993084,186939257491709,472847183614206,481643276636415,468448598135040,481643813507329,472846644646146,481642737668355,222127925072132,508035851194629,516831944216838,503637265715463,508035312226569,516831405248778,25962752060549764190503219527389452,25962752060549764298616001279267085,25962752079897299832976133247766799,2357267556681259372349974155536,101210296594,37635807919851809476886,93181881081063554290827707446968378520659747344665,257527913381994995692802331,2079954478262363281442927644956,2079965361398734984301899256093,3179184782133857213496648732960,111947714849,86177911075,110876397860,295010370093067964573847845,3733767402735228284338795843878,658865096222756303902982649870322852565288,473913975381508598435877161,2476177510334555939557612818730,494455678061052546466844972,2535607095586705494856107430189,2297839181240535331792960917806,3644784427818549221701916823855,2535592586705838546639310328112,295012731600610359648588082,2060145022143449308805405741363,2139382855178826834701491671348,2476177510334592010144664064309,113021456694,116243075383,301056917940763964056211769,2416744296976998214624686018875,291385511383846930658562367,36750364204313750999361,20771653705709708026163038458679618,228513546299462681098326340,461828554846805749273661766,85080409585223917500413821525277937991,278084965896596592349352265,291386101679666085457367371,20203726420095426365493659035701583,3060342529211794655077981491536,102823137618,270824767484555028476170580,30830500685095895032031022117589334,2416750342639168027681126224215,102286266712,113023684953,297423793991242605182685531,2476152119350389037211321176412,308311653576219430940381534,28042366043830084112736,229723062631056051436032353,102284431716,3773395991840173693419877044581,696981374102783336584288512231770890441062,110337495399,66464969889521584183671066191439466859,478750269027835068952154476,484784271504135513069195630,267197991683150166724317552,102285480306,3819501137640591732,232141652212086051597980021,101211738487,696981373615926277934134157719443315626361,2535609512110016986025940717949,19960198799949534277078951780454782,301050571450086497807700351,308304126367774272855937408,2525627403204806843238224007553,2198811231504886504404969623938,162185370026511246986551563982979010947,2535609513438380717716632736132,37783417958417406103942,3783299521305122794240196153735,309522645683402679970107786,170161387127468202615645079795671437710,470287788290532664729211280,105505984913,20771653705709708188292620749050260,470277161668759962972721557,67797605706495997883648211980384342425,309522645683378482124132762,301055294375075096216506781,1881890116753464537387530391967,309522645683402684265075104,24015571433298488652639064568369569,27009186215327559356834,302266581756288517379789219,3723877189608053071708579172773,170161387157184808187556202357419348397,102823268782,461828407236833154376339888,3763492480381354750471275680179,309522645521242297663721912,10304702164991478401066422056653241,111948763578,37192869928888724754876,28883300220580992939598538756723134,301056475002715806500065728,309522645683343297752043969,309522645665370692764242372,10304702166201142054406405964435912,37783526058004213338570,3773395998924588214412358717901,111950074318,4129922732009881355041239863759,3793203041324257920268678074832,102284038609,309522645737421677652578770,2139382855178826834700954407379,3525797111177821447951515521492,37634727005355653272021,114095002070,295012731672674566863458775,3723878399419406515654096589272,2357267556681259363553881133529,1881880445346907620353327534554,15416443854578416448524870759256539,2535609513438380739706865816028,2139382855178826834700954800605,2079960525695456527984223687134,302259054529800367040696801,1733320387077744279796490441187,2535609513438380752900200042981,34536232493505190302183,297430878405763610013012456,3050428136091370625695795515881,2466237713242430244858865783274,2535592586705838537843216519659,2357267557714277038278685790702,309522645665335495506235890,2535609513438380695726400180723,2535609513438380695724521132532,2436495720376259463441191571957,36749283289814641971705,5709671416650001301305059532034043669516685818,309522645611292299977789948,308303240906033336071000573,114094805502,2535609513438380711117683921407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19854515550288726688894370277938666240778384148866530712936601529326485409733285246925383632404851872093497737160288668031609397363507653090852312108757764255341978181338400393892815863816019016809939505484175120228779713293662175129048491200808527350065835999283929431865639795058638343313811807975794271875399535716103891211917096347827387551985370329710732805907553947673051645687968869680670852837150189754842337004062347230079476706369730423115641877989886003502662602864911094116094221970424465753211542486255906605932359612107861719235693793138141925997648626968797300091920304808770499140332113438434428898179853072240858163848463732823079254390729475092632185639108484630220016719135362519621369425995008930051814792917221943873679871611097120362723889817851939804968367561876436820398886460607486451538244350420005811013581288619907430407486299555417929209878460485220355083740432219679154746161648955147480054213244632937510356780606116381009316389065880323308077113519303931444548113020729093339244453236421312881002374632886250524729331500959250960309204959926849893417202309991374653279521037788096588381603250118882488869924334478946118913924267260041899129668546858428475067391131890177410565526989454555564738725840779948481570570010396688932419864075363879809134433931432118289709349359182616950433843703845789645293082048087803778885302274857955736917382651126174503597087288254124844598601569236437989835351822091065242188099226159646089062477717720230384768482724446986706034837101599395745767008486842581523245050586840487176939728240704635577024080630882635029263942956908180119096772893853135775480873245857104860565524131312135750740062076599004302381091993454369150523265127916045397146734658242563211038829496127704397938454826682796786922350432488493041357454977953345843703548381015866129967198112337171228332808405970561163527254954464583070322441400086856222308211618812881270293941222517135329682087163579386702697703134632971973323438395150128046922209642782033542365103332589697521973923250259571368075781502190163664635940846374207987640144398794708100298618903910158513129232751093423044788857743544610410583318612235856122094665904126809469934017638348123797407019123065877590811749341882784121688734213734599848943348659898661247875555460462122174827387042828086260387795125098935551752141452287807880992703433297736587578493713420684286469500532331359629477737639844846152274650317543143040586764787225655289190275877609672577050658286054219567988377071229772355583440219985852811595148751865516598327800432068516583911389335876939234234071453138804014171387589071064076186793843588486781874489842278653028606074741772007460977772989132375457890810889851170256781481310745042419080613998405918801927107531495082868043658386092498379529370429711481460290292544668428902426211038400275170887676555890081335379529901570310788232559506895497111601668733576489580082821904512420797128043434454743884032110609019335920005721697031064079919751897374146637800222547316439147370188133719692190328984825045576002166807290860582663996637898654158125886336667599447237507081094045910210993816244084304922427184716978407092055665525052472021892595631495800696663381700926741611617689890027865299584538679026058993578471649565289086673409896763745377568500209828197925010536749926541233568057515681847540615873024948270179824713941103431203229051380823790195450506651354687844121541444245096705793711877610043945735628800115605247808173687528473627836670338572872608654198786820570451950434825334714499421601967996381864938147342955570711556076763210718752796423242939666360743569099883352189855456513398184805690344338286427734059529470226355967172542126593199743273913973457576613578694746091345925168982626224646728663083789660770174838058288303816033306974418478509791634518340516183935908929141626669245269709545886735369034415189500208771689490168785803220132229175650032908820152367455940402974543880756530813075177139919362299682107899460110926695519096086979350569208716505698581869770070036229341339130517594543882797752811324759203807113705067838994438152505012618105995021854818715725696456009421624921186865423114792183480199448287375967525245942768728100446732827593126340259486510816721802939789444667450784518061231918161330738805309320568536636183878842944183655589836104240838496797851650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521760131528172617110017,696981374102783336584288512231770889916931,207959003208440487017452037,2495908376090808459675139052040,3763492480381408740881655829003,302266581756288516842918412,37192960000856571286031,307100217846256132972483089,309522645611314291016176146,37193104116044647141911,3733781915305984538622387294744,33650104160455031427610,36602664210315653419549,2357267558304590876233798455838,308312391481982579375968799,2535592586705766442864978727456,4120019211105230444888229417505,301058836456188620449813027,84416119848346442007584596206913098280,2357267557714295065874019062313,696981374102753626023345663105172505924139,24989077542822864908519858592584236,3773395991840173693417729036845,70456386216624323759461067773664432689,309521760131547963826410034,372358007887384040822149684,43204940494870398008804077117526118966,115170382391,94768239160,2436495720376259463445487063609,297423351269384840449135163,461828554846790351815905853,3783298311641415349487571767870,479948568225676996370371138,3733781910583041524623105069639,30551213318640804172360,297423793991242607867564618,101210690123,479958604479581744309408333,70457359891139638563532955323616924240,110873776721,696975387951878086046353748768250269405778,115168023123,3733781910583005487027845075540,116242682455,3773381483992360453135567295064,1938453072505124126963317885607733932200537,696982703574227489305465605738508566008412,3783299521304960605267365433952,114097164897,4209150892753042071183292895842,696981374102783355927101626065835537732202,2535602259293131190784249074283,1257898213499594034883698889329,3733781919733707576651456385650,3723878398533908723922275439220,3723878398533908688737902826102,3763492480676610742045980365431,2436495720376259463445486867064,115169989241,3773381488715303467134850044539,25962752021863695313052498836361856,3169340499331282292443806962305,1203382022932770409148087100949122848658051,301050571432061101766021764,25962752060549764298616000473764486,3783299521305122734857977959047,102821302920,696982703330828645146361929322973008728716,301049685988345562901713550,2416735833167861145130045182607,162184964378319173067663356096038965912,162184964378319173067609205144074097305,3763492480381408776077034001052,36749337333016075899551,114094019233,4209092854719988327434923938466,309522350517430315079471779,113020539556,110873252517,25962752021863695240977312612127398,461828554846790343225610919,2416716485041508486718147039912,1822468994867658184605565194921,696967412583903376551116235834102146798251,3179184781248341435964895007404,372366714822651027402134189,5397335743342004957008384139956039195459457710,36749283289818937463473,356648170878889568489378485,10973278924680788437394341172714309501419131576,34831632655246777520826,3050424501049698372594478256828,696981373615926283982748220930853237166782,111949288127,285340734711801393967174337,696981374102783355927101626065837685215939,83086648750900355681845256572353123013,252695751842387430690394823,696981372074324490308988527741520248083152,84415795448678549124482310457865507539,3723878399124258614864468775638,2377056458551455663814051926746,32470161148251430589148,9220223581589710578770566136371729792775702976441353769698,30992789678531565876407676504609507,84415795448678549124518348053125010148,454574999821002989960434407,304682956502802060767793899,3783299521304906568672933286636,26043881735241000870702729293337331,85080896283817780883480220993607144180,10304662526724178028491843487175414,116241961719,3763492480381354750475570647800,114096771833,302267467254038449236808445,748378000574280846849212320562566123615745654681637637,33649779844097590301447,35420667275173707649801,20284846164662158320711406885868300,2337496789878408335131463258893,696982703574168056086794538922665426522898,32321614270791040504596,85080896432399606458278514808098427670,83086648750900355681845256565642007320,2436488466673677744489534001945,37191554706249824998171,3773395996563116707419159270172,32026394321216353145630,37486702611429177889568,470287197922664710911759138,459410703171527897864082212,295012731564574974148907816,30506011840789780536690616122512169,304684728561435151883965226,33060384698677232177964,3773396000105323967916474635053,255111390304730589168866096,5709671416650001142840272022768066078206071601,165507547441349808491799063936992940850,168830049533276939682748467129146020660,159524317609178514717440878861450875701,159526751795472830120971494769521201974,51227280873334923593808060960689091182864374019829096447873847,20203726376567750422677750629667640,20690504207055390512852484660532025,18661936430519852130065186163135290,148891629596503201589191361224940852027,160190878965997856032804141113300882236,165507790949137519524419369354422260541,168830130712437795253508739741418656574,11419337388782131768578852028355971772377862975,148890493642899187734210422379208119104,11107116061650049720188337774270767422370091841,152878826756479636555218682810490819394,93547211872572328129804430735097190486904009003843,11419337388782131857697236377685642269311767364,160190878817414827877595978043514819399,165507547441378823007158160967916196681,3763492480381408751883483222859,33945143970446965805901,34535439789602838221646,29517817271173190390607,31583672463447323906896,29517529023204852634449,29517817253581004346194,30108185121534821667667,232141652212086035491197780,36750039967126250623829,442485446296811935570006870,442483380261475680100225879,319167042135229309839872856,324003336069812544786797401,355439244482743809409618778,423138205676134613663028059,285340291935918021595534172,253902021312832249476518749,253902021276796855387788126,308303240906033340366492511,279289906697023172663087968,1312283015875466474279773075063807352902508,297423793973223807016080238,1257898213499540007081870234479,1257898213499503969488221246320,3763491271455336935668464653169,3723878398533908715125376586610,3783298311641415378067088446323,30911660032861337989466484223644532,35049271596843900279592537636475765,696981374102595161235098419262847787504502,493256788495342665231176567,493257378863210619048629112,4090253029095270880087980479354,4090301392622498481251604566908,4209114615680069486109910995838,4248709354123799555275068380032,113023030145,105504215938,105506575235,105507099524,475112864947218479671546758,475123491568991181428036488,484794307758040261008233354,484794898125908214825685900,108727800717,489630601404366731524510607,109798921104,109798986641,18986494603095239267475661291656082,18986494603095239267475655386076051,18986494603095239267488855968060308,18986494603095239267475657533559701,18986494603095239267475658070430614,18986494603095239267506448154104727,155537363788556200079178636097762562968,155537363788556200079466866474451604377,155538175223607764728922726965297157018,168830941959287411098050972309110789020,155537363788556200079160593111950300061,159526345988792999987724322883390280606,167501713963502495225147165248293573535,155537363788559827152307802726783652768,18986494603095239267508647177360289,155537363788556200079160610704136606626,30255578934535570723747,34682797512225863111588,4863988760683451303,4863953572553266090,4863988756925354925,1871991434208477282156378723248,1871991431847275997735744312243,1871991434208459239170566919094,309522645737428285192541112,32470161148247404024762,1361289658968427483038337634848357427319742,454574852247070182097589184,1198451700629332496592531133380,2416677798529620899475105158086,276876482852898319552910279,19797969280834683930549271726265289,1252372048403985877048834781981858107626442,89162127075855620486214770137730277974489097966539,1822460533715320677875036230604,1029138174504685447402739677531916318675919,24795342688717003559893,166173459780896683451945461498086233046,1733320387077744306186111587288,285340734711818984811041753,291385954105665107338073050,285340734711818994744169438,140913502907015611116091462742281950176,30506962616218127946426125511300066,3819512132756706277,2416735833167861145145346495462,6130712579608560908017271768797331512272203258080984962026,93181747276592363107088829215044114318907313361899,2416739461273719756116578145260,3733781919733761615448401384429,160191203484556350162809395986333832175,18986355935676656358357097350829040,26043881732822558899625518589285361,20447046011897116604632826269275123,308312981777792936201655284,34240327906621554660342,270825064199759061132022776,3773396000105323926129932506105,1252391324238343998989205257966190937379834,2525699944067294602927847085051,37192960029468036305917,286545674791597047582168063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2281908450676367284367599457440440354085121136729057253395430114019187358533984405346362887413381511466254282516959832385677974962143029309641918212912343310432709208814033336693276488066694752305589695275432264911641880574463788818372899397424407684199390297023268419658566483487547905447800294245838501069256193037345963734355291868750064159877336199078135323740060109247511848059075904328010211581449712781632561672831607733212024813981510143448125144823796555312131292277918366024096444159635312219699980744614827919805300294567106181547095087670428073336326720525036827671089586776156905285333468089600757897300827306195186043356871374972257118856146886000005978837793957526156878827571738749257659696603249014832940872682905268201210072507252830376924051742659533120409292349327740262937831802560981894338193550698061459784470423332731251908148984394972675421177196587696767598260512285205278947242944607277512735735017677132580684173252310806421975042379454575967485232020814112758116137342297216452674785697900665547382078278094371002380832726306457704621536759024158028082695357831553847936731163817053286016198793858651913564310275625031557089776044928197394462831555987847123195889308225212373818993838352592298330186990798524233460727250101394899655341964579296801289638469670117693595994034330323126058694215835576751119050417452512370093744348639184654744827639488008464515707208972859817867785028622259189725043484843042457808091931225394365406365873660633622120793752255147655253152533557214980339268418555384860330441639565783422311778290174066965435185710295866106111118639071509769158988666546044207783120508506437472833356182004817833737076167819950581880088856460602576480099654843307830468729968513625047768815315220403429558879451061107571650826959655757065944770696301975900399832780308157792013354171501736227703596249372613930546083531387176014660349773990905486111666165122242851746828452703142353771090974126521849460142001171413320911571914118290876528333752295650734192268646124097798404657562960715519646942517123961382663512608215377601241681660299697029748996020950358905221859701039752916597320601459671670626951230453876712050136232209869923158127737455666791669802790070199379054022274386226181693374780572832679545453345885892474725000931071257742136564537359206774760756859599592892776956839636751323953624237479534622218342796128408657869489477145772803755288707271701487690211214875983665036148185561820078061577027126990805822033632932131491253151457298359424823347030199553575289861650940285304746629613265884609689660868227567382659014643792386943179945331037532224112567396664571966223496822938444624654181835233421292309357124700037980205353993420472532478860782012328789081903961740266365402901115001521197371183353788115065519148090032505829408019175318599760553677725118890542748833113703635274787934505570719758818408041764795185205673855993732782117884710643768860685409176555991017409522025665113310849236338197048877428538780540514903630139657785526942609407123839946807321345629614890019885599827051260801200588124634093741855169299788477935367894318097979878645945410683002474209426827797154325488166541852826251884609473365849587500354032144210409521353968774123347439980456394068444585535634989200632662999387405893013075963358877422206320542180520447959648297029307813027861074626981563120914576019049872759120946150603261479639230720497619146031918382932078784866229044037104209129604097106275525430054881135505455222622323059694232746936425445857924993264245837453981612038788548427916788721098920301907875476421164271461288808415819024930582438005618516693927327826068070440375410525895750002429039321864497967866996107220661465066703627440213148664613665312426187622384016838892319327083488044279543822042475077762056463277945233598723634374921841034741227152564352786906938972071513175976981856060297555455265439936863431163480032848087589820542678876274920638066995398166938788657192675300776091254)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [249913038346299138246847887147439756290,167502525477800362327216208234809529349,10437957580782038672350722260682911831630943239,460619628919076135833965576,696981374102832883205835612903788915725323,302267467019816075650634767,27156778182317086839825,35569592490168375710739,2129510768264001333967905723415,15335353826618584552012775509333016,20690543825972350923479797862896666,11374725009349653699551073796651571712319951899,93181747276587709510662934703645600924329584235550,308312391481982578569745439,89162127081310109676536361630329820767715975369760,2773168248785530329362929947681,2476167837747515523384649094178,2436525944407211570107343934499,34978161647371867460644,2060145019929785945975989376037,748379096923576192687864139809411933473412500235359271,2436488466673677744489534297128,1980915648342037964773268788265,165507547520611821224700957078158971947,290175256731989884867220527,169497016617535866885980766130150708273,166173297343346817027320409715485774898,696981374102783355927101626065837685740595,308312391481967185406956596,19797929666752836502499743209002039,3763492480381300689674970960952,277154422952952319775224271699651990587,10170294133399294109311005329875657360950989913,309522645611320888086336602,91546621024,85080409565402373451361176314947867753,696978715322273223973710376501422668944492,443691420259010822885676141,469073843767443327503438958,102285612143,16957966420084643750415437185553520,1743228743095269751715900167281,295009337021220287104062581,277153449228916991009379161167478527096,20771544701697615231096797038843003,16770857370669050256152377948602193532389823612,31583672470044662273149,2387020430027524740010880537726,10304702164988674459872449950356607,2416730997464582686614689027200,2228558059927122110506181629058,5709682307679990462751960078178052320597382276,10705599157034764189000075640552232148236768392,307092543226093552830649481,4159633292952730481638818845834,2535592584787124932813792482443,2387020430027524740010880668812,279289906678997778231399566,1165259762472225630404572245877939502453903,148891629626213762532040487822519833744,37191933081186291553426,34535493832798366831763,36306615475246240863381,339717010757789053105083543,275660470546840765208892568,275660472618516385813927065,299847992139194520522986650,170161305997832209107589792235242362014,3060328028448395935792596391072,160190229730789909452529042354320315553,33650626648388334130338,304674690433802034132423843,6277856097505575291561537587055642321943540126783464838316,37783526057994817868973,2535605884888971500864774476974,2047343430893508856518516177117276456228015,26043881727984345999176293940335796,2535588952401153232199535170742,2535591377779136125314677609655,19148892559436573398894741836928203,11419293828651806578145827977034045148048266448,317309547632615659758158690172641915485339541842367701,2268127411667122595333709862102,593522905270037535316515603550956085777623,31560479239759029987970100188419289,127329198869922208673553377327767996637937217917386479628780672757831391008445963663545604,74445611944436540189942995701383632134,1128482418412115973947200931399842392763927409101608218,957903259762409489183205083450839801716730023319573788,2535588958451757370159563674909,470287197976725500236961055,2832520458062155433599218324770,2535588952401153170626883097891,6277823172796689310433774124995545166477876517046395999528,127164380229566380742490207426396278311063753987370,4282227697371994104678583400641466611057956207,5397335738024849575049956514012681388129654128,19148892559436573344743789872059761,22392978635996709780170508754621811,766335836523033389012034496580391358248084794458379644,4040787420632753455921579234686,1125473186273193690495435806302118689965776031868654978,2416730997464618722024078579075,9612937585880030404177053209725538007038655396531092526474,228514579263063391565256075,64283799584552575963591746887086458660606536706552106109408656,421296978892927105957829685661144880814392484355273942859577791916,11419293828651887262070203978388414733187454382,83086567542033778560863185592665511349,83086567542033778560899223189804324281,10304662541231287863867394925827517,304677201388963802079696318,309522645611320897482626496,1372178694628599467251887944152477089535426,380168002392596665094567311982422365111180523290695113,3733781917667456045622029194698,766328160516739552402115010499052407899913646372787675,3451287888355528613403701728074680543759250339190620764990355230561768,10142403264406059051243331753645553,28272802101705034825955148107273587801329016277295172820713157343247832569,7847143505069873988155832509971700827090284969134537020926,20771544700488689411444784468727295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 33024861549814392454253545535011344674965213545157192304005028746694469980148590878015963614739498533897569974785467902366159042288685536447314365857422057397292125698387826125671286567156097937306255289248757542583496125750383432951881620764702571177994444611081638025026805356808529258313965193924897001706849737739894294685804457958271344038724051026827909844008988374963354757816843886165217453794366846700692407666761368569297709115724346704592143265897499194480867190605718655005482628351793648834235107471699850553358729289574637909737059378889676661434647719287581647456691318202118120883993577945981876681410400115484674338951633931231904919780273693401585528482264917997263486427310823262084122569163162718434178761907248496337282000887219686083985425277692564066180374091332376692942075541528433371716485002668373943233201115223061867049888060919866179602476873194159122234744905106212760761362205123051833180483780599940011588849481026001099166498090024776775442719194245364742619426810952641643182760975384531980443958661844691990053288891458954352562457769724153145722944879318898083440746013560384408968425437659560793630232817562060900995530974410953818879919681206771949765105803041668586216508422605580193445788217980106524936423302303327481072456936398426335159937053771600866743429952720655570676685323209509621647734967935411550458266539823624567545460991544561865947867017703000393151009332255519155555315325404582727491931760341280344843379216175661381092154063247807895894277858062599505637575096131754500936660965107928874823712743176107626946389626203991772667224709300821299512007509620023781894341193462103660712748683778363318243089405375584046789786902144763230559245753192757515116277024146232327135353494232888482212300838343702151933640543442495911428334582790872207595044369737764512335174744244683575095326776738089761047235738753870117813903063827926953460176965979638074913302488152427967318514403065767827231621742838453673280673527394498188099279717478994205697849869767395806899739395766185620609903542842017408522092212067928249158864923718166875367370973021007464496295515672442251674265960298001321107340883348474534354704092647788103729006358320986437852858772407469997084850788903822229833102586752530982898752467166190579024459827731765438171381385504227372525487035842879397890682276682759812269797698821503699064610591567978786413803214027221972046991860818662577849117155011466905298796779311094747361755618336049829156846360543738129027752844594824292111576909615982754529415055177772585272685394334664514230984487852648376876282245549932479128012174545344817939017110676054058067065824782314562107857297726200564565796994858572653640105493222829921845687171075795558002292149810744788813539421914533044428454887329481419109067812642653685132445014600665732137451951500038425673065833815381097160909444791566181184778477158927122324153853502342226748761214293292025303661402605963982689715005887110175756701901208116256033324576217142331184919884357834759603613248903971606281244967711372436973912827902869430744848727758162600637005984033298628704766593909864912579013893851473330381803669998894284351704463387985123161863131419981707784651235359177316793232379190379318574122010078)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19148783572349589472217744056161792,291384773153545293903959559,5068680622315439938235106248939357037134379435150433123075338419705396,6277814192964585101340016706545862301533006441066970191432,20771544700488689411444784468727369,1393954768375016191250886985584238578865738,414714156802286335729280075775290775716663915733410994380558702178,187009080108930439580475541168674355598295521807867658626491873325852135371038991679002227,170161630486613643551373873888166385268,766335836523033363090060317992620259471719325303707253,766334739638313242133162140923956300185861918515238547,421299791058940679494775002538912476569627507627457715622852302493,152878502218132235979629922107736331934,20771544700488689411444784468727455,1812557014286535394409430161058,31878856388623303710373,154873642315721505959253966646372865703,4107742508908418728,2436553755900015493231129433769,1252388666025691817128005834965477299197612,1822468997229237788991648175789,116930122716780278592142328245045078202223567017655,1252388666025820576190571218620918460192440,5787397658398110298040660100026729159472259202437856237243,295011108088942715088803521,231610463506376479099237696572546670306975775518283290370729389992086265534154,4549820300882864026704266680005937071204210384,93546855044315599244732152461491474983026974660311,421297581519261536835400726070038164566176268694294582146503153368,28272761658493222546293664131365105794379829813866482857974430399274030810,2297837972314715717163786213083,159526183382859106899611762777817355997,11419277493768641373424431439905209921667864286,7847143503973658290392822614669109103690948312717610424031,10705354159050819778093612393343774894745720550,5910000279840469391910245871364651184603849356038079125234,1747774652626075496879013650460163879868187,85080896432399607344587011642351163165,691536856150918708141710012686691271153452,5836437501089018101666942765219468753831068721021076248385,7847143503971472795581311260192698405868931978357143213912,148891629596472978148030670558811527001,2436525944407193544710496556890,93546855044315598027440950611916390346076015957851,2379064291754930277152355801092444203736900401522798991849727611522404152367257468,213516072045353894363371706646461078055151093083066692354900647820411592513414,156867971156554007985475790462220408711,766340951778666029233196771116140274378947972002355083,64484666840084582499340775370086029506998229332128105930037146,2371653598043741987988699591140609463554647112330655784816504880991151662826493863,45677323562231731524274072920384882694458347558824,231612009524524681437934735662603019517427302496705386743403958725797974251433,421296978770327472553783853752220955955789406855352065438682322867,309520135791156390482876340,116925840668779913446737727902890488277306396612560,3451264851090858852006540785001454347919350495226054086511042287867864,10750227907911398142142446490148792384408131545,1393956766192807800893858451092503752316891,148891061342356682400283032399657834462,35340392560415563182110580113424740111629104164316346819432441015495006196,2535609509748491449034037270517,2139420334093258523610740037622,231612340916197350817333910936029069331510871706199208994445212419699935549439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4651489007189461616748212198047162273750934940516325222145699624585519994312323441929996385734246242954485061022138035308427039522948668990932138177180443871081560778717910828003753157948855160898877649032628307159084339568838813751508774267013410246265142302431733504217575365737252380152395643112930445580455255306615730072279983272628350556279917516168669363068671050428846503451954831841124199422756240493365349855908326940030948968672097442364295460270722994597125198250811144141942250154167169356309726253627165173357322751207391423355010109961916400445936217618178357122962742704469175014778915517944764196944818313178976564801066166102944093330028247480721166643701241265740037891218373013993281848720797970397658185100817693811536076016096958132361638505084594289308909340321054669743456513438666279217113780241204616939700809471623511479859211197632006804445358491653629758316806137256924721586692660558887298074998564396223827368098781586521093815558471440516576003775015363769998069193008463368717227731107200295101894572147879039174667256756886427619075831537272993216192706157090285407948235531722084663766198134104412420806930102677378170328935178138630749882941595872285715834665845017691631302874926727861066531697100217034546816950937931898272744394681235960822268096619088242990724882039689950685902553321281700596135727667631606234842738024487720750059315833539963460366333247327070770725712394398233789328056722663808121011655076345863452735436424904790776284246042017893820326636990761304576601603589325871059059361235015310410829871841489037933097833644477450665174647356761254886288849739568241467318712872507621604106155098639355996805562837812570916024796611626605049570035627528458382516122587134748067846226937371698441819494492809664293097175544873159742712798870209645559882217515301890620205095330000364332169629400043326783998602305653498873370507993965451782043123436706477836697429235214545072135585534389016430321579835031116531303462900703482820204189336773237476849414005947955300531827553330582350294998097848106994527752103500116623027579197724067839702843954354383237852582079413555563084710406497099841550667264720727722373090161719086595536495967462177347515247135143369160155541993394321315823528713024305322860990636331060105887038563984355179971108385799659018495142727382962817931891164008938905562311594999452067248008467937814881443324910292762137301810472535517997813359256532497273374438423584892912805711468804083269952448903164283901677722792972015810924252050869268171094810591242071887524331411284795114234444671337316509999334786779855291877916572366728478699192870750998357748334070136514199461824214898282270318066149639351852179423093711152526000750657111035228934174570096845191650704451635502268556213256584895530138098843191555119607285212472426529370558032294826891514529455043891669583905864722028889517414157990740677860164249555818420310440255374756934401380041389768306070422259119940578165261864178)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1531978384434483369689528161594028523846576690491031665611554366156288437397772285920204560395,51026192773803215245418690424861243851024555160865908694980625,8921327217587484178144154590705374169040033811,28272802101704232068028930065719482518717447998374370538613562082358466588,19428586287839315628884678017852911482026511640242154143000527810246744935763580786731,28272950381402866044282444355805088018819452868453998743595638974007089341,117296925749523303594671346296208813093126055565506,1143519814512750412885471949269743342473934523786565837,957901795807325358547257487773990633826614812850755803,51427927431550480570700384501546408346005931335939720264161500,421296978770342439793256010661422267006542182298098578465756682463,421297581519249562752263044752372532743527389703967247788114581728,309522645467177120492656865,528232677023208435140113165495954116337145169277088221917939439867,14273849105749359146394141597371310345211058431,19428586287839315615380021714085140808695558923361848059322002202130952433265577793809,1742413221485042697621715387905551719438623,2371653599589800650176221065219212711127052186251364550901070319207257216887265570,28272950381408490401003124556387761231751267686594968406577116854333872564,340176811032077944430883375491839762677478758947910503449105076888143126075843,957901797992874614579439541932901784406714729095993802,4327492739868736762428696624104533940024965447780719544382557332576723,17039685887048791119097532441885587752400951766,15543218847948142478454825156157897022555949653831178952626797701405849731966839003639,1372168059019434495408285150560222572419583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 748201544496203138031037156133263752335183383337467256693099533376061296761560624335902228239230277265100823267329024131137967794215241739124119032845003705133628914560292692231074015575020744812932460486169510665047018631433653127792429632710999830733722732467446123457598655640029291366280950605559138726005145054535398916082481495018225465922736403789008107451677317170557132247332657959784472038866139859141724920424359598810777065680221185040323290657531258373135584776535456501770679481153775431116722647252351273250566596411091321622217072635775191054252755995612573797601215239181533414737679568669320297348695606940440904490123567377152033264733696101520692500690729876036053276037379920081313043269607098325964994895981858835564244149278128449512502247542332857772877550390746101201547312650673632500985369267343353379546405873542577676933688733940624600721368847493794538825070398967750009927062424835129872301305965958064260440416588038228261730260834445330855375657680145425595048585601497385551193819354904246561614379261177223370304587724232282283956678379145051154633418850696790869944880858704183967600335416241950969289548623605185621179104704826389738592395464284754287347373773132942553086773792884749297510262216713894573576174273645960921047884477770401581893523618459128138140050719044196453720550560389004589286714755029938576744185611045292089749107871075445340037498558133972478126467028975862773907613358185755155434742264797342294922375758142261100749427460604215554034954859273769324592152443064807860428143727745509664049424341178504049457319291747190320243878634830196931410893199906210779502265119495766386853874101523389352168445770773074794854479321677057978734730769610710257743070370876915765207041872858271487208116429674969158491004201407029266242774401998710771032321002847471830927196697469475342824425074729307468971574381634647703106245507858602216873695934646653752601562684090842483226781834628438685279893607397583402531631429384179380736185609997519559032065237239676857715010062470396175762985829997387213168047829941253557841074333622561446891067690055847322165412886090344953396917216835802382912355363792130334315808578143581093275772250652524758151065027492639150563064047514817034899672099180997345569528168162167108513911489260571009730650617831922262870775724801876141664967179035216865611622705303658429042714584629040929211998745132381346582212455613646445088838346763831062506964285032911257914496563499677187386157463509601972243253784969399428398518355059614690494667679834376371293934943196422099734476440516780748113959113731991621550921769332675705598574458822992828802498725048381290021068885986965038448685514881576562993525361236496330363863887234455198284348337432382346067881122242199072078465132984823904292471359053512585707274932)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [231612009524526332767642467307485146333674429241079486700995335105713290582563,37045314008291889781376,2357267558304572857436169509507,2436495720228595432264582240900,156867727846910454503139608633998449285,5713828891141826558576811275825146016659084342524791626381,2238421686427551918456736684686,766335836523033386351550244238319737083237085507623571,5397357526731373475494443725714463767805500054,1252381352999956354534688414032911907822231,295012731672674566862412440,421299791058940679494775002536253452581457090806330851186518661785,263883642161099218228120454721857395365,3451287888354842046421196820798771008058546998810933184646843913345886,2069121502376488532262019579972065099389792,1812557014286535394409429769118,32911838036754411625375,114321883712410851132480703173998287811,28272950381411704277091642536938845155935949942475370612583387045653519303,2139381646253007220071779703752,10680978260400721183804847325922302797383198316557945759653529453779831384519911548118994953149406,63286783035085212623142558116702204057753645882494105927056353624978290518214387006363125923802827785361808301055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 624958441463317086325724898688559612315545530787439611771623346357651435533915656472886357894937960037669509713394951262993057498003781972309534130567056901001981354379464317543461857912663279419764907506691201286793074714076230350744170140899439024639601596468386022169599378921398387944084708922582150318262211344421857995364302917526805579558636525447562865734827351146263209760694232157850087478812712888159703614781709063838433237588953778227956424383445967000158891664257942391155642222151614356750623153854272287695877464194977533158297673791457566380923978257103078164991813082594311187011093119121154873493302708978083418555865286528459681646237684854796598319876185963156582630517609405176678752823211072784339300940495405705895614150170189570921088097435969859827098523981721509553378804806863909761483697289191277133873280570046042664182235892364772738178290465133842282947932794559441603254154632389971382236432471785726168491046436182274198791692338568318602022232616569251669553827857148801846287894593930947578257928088324720667563814584059723295033318403364754362250569410216109963504002508081573962042948519597780609468379056731893750627903938871917273263572355405595487011984626299365408377368745575560076358758804035641008350772788940691307208522007428774601511097272818911591228168628335526376501564015590672471783289520285525619950258950219349359689955559811466163699639674877585915332029028211732572005104741235551632427844407634355328917128836275332065969092447177234510423097485059566962921510772641203276191200594892551718539276649607443895891480923842408342150808279954242827449463582291947559488082471421643165188538670793744741872952951652419006204757768730330565826243460655301988362016150522923825531843619719296845654744122541059071000604555992619873168087965634236183035241897588089334578914269240418768357038716083601220435131740271331389050405324681960274644757012837465933640645684309588806322765788080230810629754651980956086307433864309047513566816095553028188993803858648496147215618807125748394118806208618220732081918255501406156818703461600482629568975004136044921218454340942450290974743035186411221213626875031947163929286601059412714387306279574100674563528081411600351011589266035085429635836574791734080154306244949342221710517968460121087699180595660504293993922615411922347896091242410135959277199277331630168432130076393156766016877234606394322514668078593664774080708417420301164507518667872911970398074897274738776219717445952096048065381851333351832011679666038927387762636081292336287694210410793415934427711555409357317433314967682191052978163059799823288384679537040219800029098914046490248755733732282924897011061770320463460779276652132279579652824154343426677313439690710085758595861583052413763915840382511776416148494291700650416567694204697117704428631752002580764932505678560928357176679138977598129153385922016452327085560855336487168435663872721422)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416724951802412882353000193245,2337507670653596706381431479648,295010370201160965587344737,51428197150749594664889526676788751535820774241592304198360419,2228552016921805888008971623781,5787388677103389223777346913393138599045277984975559728494,85080409585200949090504828480282991991,297428516934256610371116408,2297893588806168727225953852793,309522645467177110828195195,1388516896887678726222996641882120607735171,20365995605281247586097345128963464,48414746929126165865519942963099664913141610966472819790454155,2535592586705838493869463313804,5709682307679990442941291343284903423822798234,1350403942564537833399225782042702287707547,1747775317402372344328459111946112991108514,5709682307680071592390374684877676746204814756,126334552397069160815113853369513700995103992260216472895700456472248944672007482692804056,421300192793583431748617557291998922900660439600331645178052812267,518445326623418060988497942481363875492197652996499099475324977421634340100569018220175853555674334018600660058381823]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 353713870698594787474434324575874391500973673813885237607854234688984158015242378015283073145637183684099459490342700512949576595220233362642628019056293084444512369279316707624185443847280223455189933119644323395828600229612611271847054521976297345397092260026095092952358305430826181893157979092340267339861340105236805149552084283692746365264131268632876491561463116787913562261781533115134717011521983713047082738076684850810599707784842512211940123878881870380517418526858742871041750119974090153747704112015133951007313693840098727573369434068719366121846305245463320665107223903234082113049986486815766541431898980703128786581749901014899487944355085112278088263375880442080973474766374805933882689481528887977959039201758242012275722553756942328350007117510868500689718649757608936614918301589042429056379840478687141613857042268269881102265666010602869472028890606244527837052674316054119822905652813944777606726426001339698072967482462527525941742922165262815500375906714716630887291325942642995467032327696598962640245369055446153816905778277454772964650717097410604206738662269289893793914811594140889774532592862899945511146021464491951341514311848265944052617286913801147267563841716403154492975061262242974874268721015972740048501593641575831561613396948719542715256976819401957698619420518193045910712432065400543425416572757677616632266973878307876502952829207824556121558176874757958581986097272319981112625817385725101605437953458935680743917677646608162341986353061751749534630977401885356866282729142058464618485145192672637232882387658063869967086686296168258169246808169165503197672935408047319310883510818869176582205512871571879510327784072854988421283039474451466094609325246297027711640330062182546053166342291051131225471542370998062930387979090500934877364691012834154641346474775550737624946234770433143938362274210174119039984196310400580688408866104912047102493776210124950715418782328846087092659564511290778179973108594858174884013533330211745083389726362771815563963052241895469637867121724594162727312130421052890418725647811531671237170964576198618740349851831912652285572207058832007958749998078562857594999321776087264952688644030777070086555089203701768653687018858725946796142467128991911599313240370884351297958372640794329613621318501182375578929224224844312459815937169621443508833186707616585502203726292994832963535744198634325299678465083852636231561343961830881931811470006722054308475172291228025138767099498293525016130363454987958268445729326968420755105498957789042890931234936506597790013015220665369649442321710245124461248438277515614958077688044412150128145375475859392754422812881225440053739713491460644191787369363863450898907838892982199838208926855600566364111673234929748530811898458885810036965113715092407933188507741232168244579033071793571018690734638718684057212649692877533)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [70000501361351697246815001108386080429011178039154720397898231614699915976093878299862800605059096068,1306842482524385574556685025019616601579016,6130703600873073467082844680724505827547535137914934009361,8544983076336877416573232684638316102342967254439222055083509214682404856041962947280721484389943,6228780282137381445522970502033270752124913022263361019468,2169124849521133493968584678989,593522905270057345984512122461195089157731,9006469471060053321555280466484838,4697654125790766077816704354639349312020133359508890099582482816357186812535598861511919337406830490902535799,75529227005228871135702047815395484618445000926974101063671420,1043088754435653945330259306318971132159346921549219598578665260057436330829822108021742837513,11017853186503562166769469106569001453433003787,18554916986551500107475235410414062452868259596,85080734133499023252970383310096473873,20122596786517113258000764537806614,228514579371149783159152407,1361255759516408360197053730528824851635993,91352327645495049259425799982178857669600422010655,9724235713832200081472514204605603984977567520,125627218448620614729961525101215489827,1043087759789181125756974995554474838517666720636918003883230379129540573392891442924406841175,1043087759789181125756974995554474838517666721002694913744474291077364899354311158195905503073,307095053028193060965982050,90257227028511554847461526332459505406725194030960,24096770406033785638477357816881013,394968504045024526758067403172385099075334988736594934856884297594,143572851136438699122156981934696308603,36455018197933184130941,739392685608454290871440583722113044481442204787974017,628631688477113781559159660848576379437496824908619650,682516157808500936166114393884909238064004824680505220,51427853865775282844888041748148560583773311458389348891008909,2476106174708214709577570918286,170161305997832209107625935383618133904,20771683409009863266485343301345195,1043088755285586446870300137437867345670982855258016764410039931277475748257687014051077365731,127330170293304789470469240363305633978347550796910005936376277160794669228983707140825087]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5019961804062593021612052430648966882649091124815734440794559716520192534361073676858011688671872260114495911813576386207236389908425360372910705681474762056386192881497848794618918009035079260895271255080150898718551587415305748997508144348852875647373696410065292598879671659823184757547519842724967381575846501793656387164404225371556771581996140805116487693586434034915182763361526073739748337056068200311005732861917827020106100714696939625687406792893844928236234488821386085519180462319006279863117391223110634491686347234736259189262564675848879550947674788625121632298736718443668635403869300359756002651089206512271413260213215997663739760617178673243134626814623730195953181825839214930772785213504254168901487631324174675746399953945425881539936736440814724328949817461227486940495754487112664237000661549011593973481947770406496160133450241743984503871964834214703791150575108675788715708654332278943437008493706987865933012740422539053796620792653042924184938303554498978799689650545616551806229138138516194551541744162947958944405647491947377053881460898771371754647521073425570683355222407427770583960623554724771909643686774622864176539084194739896004125251865339147388697034518695474440691989240989908171425168037414997116067804287056066922129385826421575814116465682459424174479844883888715211010992805278366646717009498634851372769486355800700562887151925785520884965839779892673677353253427304016633617896156242318049235594129435392489731305116884625972537458981492247417699789474018992171457041559401775855507227181061244747678308007559819435701769049449769431734796508414250031397151677293124940453235952780938708828700004984335156051676079464095267304059711324932641644009080270379209449939950156332511652614191826862896719053966188045757794567325560066921768859327519012568170306309014190382187464447469098913362274236533244457723153242589831245578379735486156681980480020416580767075817217737455202595362826129572142413128195373230282648054372756272659224766197406019039813256227712988685737872524225948144596260804390225376426326779722285759726500723154164825626391912363407793756647713116448265608477141696872320512659930691147732238857484613775499432300733012214801534464959963158103599337624381118446751069906099084297556865800960479716956906452319020377277764750437491004727828237446611525745682859681810881256556765274547663339263459435173094673806764830419091002964815406136144471675389664890908053959388335570670435161163306349688491137025570595899068103561673942695897798183662154182144659688319421825441860057191706700173208171124648078632100065792277987221915945637334823095132650538717298213673238236986910855130010470542849949180143361493821019652273900200156088072804149546043675203586946536164833168115452864678482256708028202433411101651772864480533883269957597728532337607603160020873027126829)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [285340734711792596531978336,86238945400686714621340608274767850846875899273313,696978714185903634628921937929201616298090,256320168604378624354033797,1312281686322942229767307522186734172774603,20041001620985286520579116236153037,34831632655242214121858,46773717464512487866581382519306392751995056824707,46773717464514481870864056954678517897794464260484,5709682307679990442941285587846704831793701254,25962752096817538851017280992878984,28272950381411704277091642536938932275533934070698987562905443994524590481,1393954772188525127665787012375683636601236,2436495720228595419067758453141,231610463506376479300203046788235641179763659512806292153927050834816225649046,89162127075863596990004417437461244557896852054423,766340951778764047170219948705065104347634670249583008,168831266131175541692867213699493437863,15421335122338355160281480010777118315235902767360872398724560824476139434306679742920,19960198830173565211160217058779595,51427927431550478831073477632612592635959482101886530090312142,277154422952952319775224271699652518353,15543115096421633300954993536024440080034504148037081734123411908343563112241555710432,19310735832795505179639968688546273,1295946800642897005066711972699076347568611,20771544700488689411444784468730341,463012055990233608699888071226451875136198540758411193417023145037927925760461445905658565784727453016707374391435767,9244725541810480509832464966474791197024091319213310812671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2232010388513232645647453292016919366916153697355475493955543564412496499886753783052135309601244290482005364993819136604518948322593468272594490682995945072301029526710094086989885671988535603779879126522305363795896285281739210770777571568977130664182388747342248511753247303668259225402574449192737785316803958403934387029376639622007452391220756760895058692874164954997985494528895399340529489880698135256619229265389416560050606653123052683852176749213034565352992387052534083877107228191556420975158206619121055131646076937007921781263067388075791400420840658502416344895084316049533117944228754342271496252120115553247161264370687249927983802768069782240639903836118876211049482024379683958623710154731374629325701111514769873188430042095416147179218806320615675887155310428935744157850481929585929728398057748063995887827601416644339494187328120631334100446877322003884213682986189613124916026696266000986924576058927194118480453893081136316219459172053305048236842566589576952878281674071841240972993063312957554583740983500026106005166895788229078258101490625374183340197769382254243661910045185570531673707263497115385761582545990236366580980556466599057419095973950089866734564123838217570754338277486293312923595793190380624269253518318415163422247291434855977297494029825611745437195259425004501338786011390825176076315102986473380017723004222459554414212907475669905181389328017917394720994095135994953641135616583439681798568981686239590638145532890341571156911950108010714196780158025727793464032914359496059815342377824540463505719757991541733129859382506354445338327607656468868700048487778893299098883366344712933555414441160029463029751495808981339201363957093519792997001060840220550319905340094070036608874770314956573862548770353865678749088256708769313240402516376383642091417923718207488129782062601439839785046154430215474582221950153089225695166275505570586944253852044179816679136099996706923327542321841494476740895409165267468250534745981753008971423984693679650879713155262682378006307430076926261920753786124432672801737842419677587318437894522440067732137616348745638635652161440089104342438376202456188078403258327230726471082948412237333373215575043004514744855920609444248120479805977874160560929511652114898234354247573123144586401533043320145785197690188108784249083584598355437044248239023111775006981113135068053269207643282552236273194350921860089241425345776919240169469644571249221052548756980271217854049424466521976875312835485373651338618725330412617927361700872100191763403704456529383462179917392944139548819315390681074965332004437348780058419832333454265435524419816962005915324260361342577596518007779730752149649377686794679489555132096155118865725539643843169029969747281326141032037680053940603083431570314567990403373321466701069348564362288350160500836964287325277801661543467850435592237665311213386361256634555082515053962)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [127329198869922205250219779576337330754629319244917516381269911208371618350166928591364619,4697636207832828643160804037094200912940345611584998436093519773616684695187413485794353344913595970419565112,69999967356441091790578361612859207978726632986392653169703226698885055661167362645606560727676887630,90258253303837181270175490921751255820856840299112,10705512034115008403044516337956453098408551018,5709682307679990442941285587846704831793734255,2357267558304716977023365718653,210376854883947036308677246,86969696039657153885121584999677923820174651302527,89892744090033929133182509913626850362534378480256,634615806128251206841987725763265886415280387403489921,35126023839124121133700,5709682307679990442941285587846704831793767047,4697636207832828655402912946003961959312527031607549657705002032798636476156641623054563270451114936865530527,19148862793258991468654534812246691,27831049879125549850744866204260004205864541843812937907129736191437382325,3451264850890187749915625001707094502869584692873777637772302966792898,158193547981883322464627896496181093098,1753127426524871890800422724339,159526670230027536989824402081044636407,421297581519261538295341142455660393939283340707524735504309691137,47811997908247223259213321121438996723144646232332534769722120,15543115096425940017641920537715671080893411101170442588277331437203949867213855335211,1393954772188554862409527898255711838544690,32764840562511371805492,8544974928192972048986112766358754031690504013633791795517410317453054965063040467524029562954626,38482889026173704316593339947855555124920336661049924047232347196047255108551420641241243312114749740016670745536,11176465336591960035162696620786318446401917285490075159442182658148252733991056502340673029107739801170522578303585956808823105140433871,4697618289327844899653522380929543012677417468838529435943831364281779737853362947858370691226085146127377407]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37776763717113712813311638106359018605784992778544926564686990293141772404543873009735354507931622012362885448221027242613879145703419030395343258174304379493390964897964447699691481425637004491742130379413413626443337167199190322000763932593303943917989957357788116532847892364619557821901091268970149123703743831448270090052951598114460928623567823913890766880404841304439967476454772489595909982539072433053240922849072308292168832192815569679591953557731942530189121340359446721144891491233682206446863422286556578603945507932091193095017768599431800943395743858226655204574244979325569994716777741359469664018360889438097114183981694769045667405929465158850470141167423936462787070007669326941092851932235821374133522415703102470972595619742164683778411108012772306412418498844524418645284700574833556084756125665746411958102904144813669216986623670154443828328395250360520842865062595587117637432826990304738397288255796798472512008866845938617454419217175162458643601902456934260417064802670718078401715257961428441230798166889047586390873246121394333776310161245528526156997726788316442293315679248255702604156194987142537231213942316239897404161498025978884294539742054363032069741293315249811459719986960677929088422354904318641175855220365359680626220566687943425736120023563690922651360310610496096404508908831662463001255052314323584042185052141696523155289628898108391074603212679557166414855200454287680645634164070651711116797445499111667621361437489184418228725865297346004777410220162060462575017141120109015916100852835481929293803159439417305977482902261694380259858837558480677455264731601499782395218086985224273929282485711108809268610793486856095304885783723463919764920245388445131173698718359616368663587376373243127393701929536490905824919541677791489081296848913872881965315482415345039580703044584219180175420270285324573554977505569979759928230758878716629188073191547619805683936933923585191383422916756162976718534471008164864439436850978319680530688888624860529821811059519137597763302659581745771542040762277477389314124519675364348952402329663573363195672641662099810082181297120810308675309889495153718959663036781323650687607781532503249662412274793925265662242746347173207047650566263259184159480046971166615407164670294028527795407885106067190785159233627201253976939822493676336498265958833577010702010072312934918800871930330174827622686077421461286491318238079947215346810078149318134823435289768283406973889753398959360647892487917854265720524492547230136294738638423745135410634443402246969405290615591247063467200829080482843885849180575079406606292069592435919124901034845427446804570221984664956252113487438744399033414285434484970729638367293922451993627530525812284483371962121701033627077618245941383457314646709071295454535740942049760154090256629457226718154083305387513649890980891416317603198954941788318342006388330512611422561740995299502251987250041096157)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [297428959638095568348849296,696982703574217583366856150860193460921490,3397344955947943097014754175324707544661198955543571521866421800740043,10304662541236600580203819610645744,2357267556533577324573147833585,1388516235843771168554598906369201021527284,309522645611320887280116981,691536856150918650112532729344155108451575,29518339723916216673528,3451287888355920932262163395622428255966175547179677915074639522833796,2347399097134422739435815675272,92815925797889217164220583352247842921361865844105,11330069063800861625766383838419962479731156363,3451264851090098728230498426895289905955081824767263813992309723178397,24989077512599129068293971209987486,302259054529800367040800159,421297581519249560558672364366375141319532727774552708754287240618,286550102496620673577690540,51427853868768438778042774519100981458120689682562590889616813,1290506273620551881498269421477826475206063,754362118939178254031829210570888437874717866465830325,137391323985484143579199302352297649518571127449017,28272950381411905070781401176105011541631410005200885382273478149347943925,32322064712127302575607,167502200929499868541395211988348347896,2535573241088459173661305120250,249913362429105156400038501297909868028,20771366469767128337161572348012029,309518217906306051203835390,6179743458181317231900191249726100714401556647688837408255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9414376010664564609152415583588621574014641497894636200857833601619496151294448106072353246950404824000546145237530218661716529631195412655703142338390046613160955117626756496469832165107615971619401934251254877037457705500550331968807646497483855528381941012885408935262546321474438550424673030124553267521942469773779287110407788761470087035136569283072845248861649078471288385369932848198312492931161880360273862649780542787163288925356956705349559899560834124650970936021553606091083428121151320031292945269060344022491170581608178956531656669576086044116818138560948319449364755909775286483670952642200998883650593245550568570930082286034342588534246919748104728992805579054729283499700243707876509879806389943757876758795552819081384988837816338256534502770386196970643232546962013813632994563334000304522382572482320951003919723355976268272832039188191047761059125527859270441855893334707170392430476861033615474319881536850972704846115330174169312696861761094492542665289466702097349157196800679861341809495210772711442889308875723604211576111830820418598785006642483489385847844090953838065303773756685653162814900290460636102110986623346129200554364324496776264475764402642079055402475008960809603628151864648163153237375160585721337203563043917521715208463413036858483302631131059306942518904529490633372323529704341873062177427450458729324878991981305931795741613056637418390785434066829357474346238191781302043476347158699290768952289220889272292016380335066838491900272842828018456168665786324222675455145674136178374287223265776194274385876041814560387394870449290128946576038911641695597300918319562575542042473994789385253997981442355543784293219099398695211864346936749190757414371731513845214864235285013195411177435233121183789052859316366025085344266001977563433715486575020492239551398961651736784481412070515633324040280257460129642269081533555220637790858922488908286697976029209017426569140251720699532355368275993589489832670062548772121253137738104456167800460310831715310337474048587507512138023184071727460903561233857345303228844925283253451274415850357955581770815913952149918123296145891679298085464249144697628180187574040968253933076379151879529609275292634662311671970478118963312924512567517112112009325431356169849658578582953984442076676336769662952545023995176498837395730020358520375364976679020126048256364796796673476129983102044270531905039028330976679140915609947441161513402308309688721207818814689875944470248655479190231619041997596934220996573176304607421246768005778420713134718697088571701555186528329092118037793984445046571747886100234916968760884459317564181205949973787881966745259540777018651259073104599516092063728551831929526197302739328188082448138807656076404988499020635021848886112928794748087640953457467389070802639518857640149213041340386830799122373132065185450593141745074524767225548838598463791727337089599379796190548011990106707275653689768575208881336125753)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [295010370201167567220516625,34978918342278345533203,2476109802076023400422259468072,696981374102832883207163850541287111141163,51428197150749594664889526678086895085980999228270799810864941,114321721037147482059984202967483033390,13955308070362652726132898336483119,89162350083315582296305159857351922712778787661616,290167877673881098922633010,11151684885603364353067263397742516735590147894,207956493658659112690788151,25962752079892577412441265270204217,86238945400686714621578295183556610149844807722810,2476146074573644942872926824251,2535573240645593264475337500477,85080734113695610434880810926968809280,85080734133492979066594167933251495750,688507949146148306070039577052909718733106499068241739,93547434858238931523607810490806560584441848538958,19959772940112653781115855713052495,285340734711810198651152208,85080734113695610434880810926969333587,259947093583189105867269973,276876482852898333780485974,461828554846816746537985880,2357324384901914691888170346330,18661936417221372425916536694646619,304684728399169195787822940,309522350427382521721104221,691536856231969060364920366684918390990687,229723062631075845329594208,36602375944750834132837,207960034568794951560603494,11419337388782861667913818228783900616182605673,461828407020607583086946154,273244834714925284021348203,11419337388781563593699184522092949570307106672,4050661917871631396599383664498,3050424501049698372587767834483,18243686561005654557808087485114705637470840696,388084079850297963568539513,3773395991840137655824617056122,696981372966780223431342817348940668381053,24989077562165678022353925388412798,6253330181809951538822993963584476621528837664448598910847,1238086335987229873867779778433,309521759915285021760071555,1377618558903225506853541311153684256008069,3763488853161210035830299436935,152879475833201034665804417919303952264,165508440025858917635005104463235393418,74445774203715787254945616538280208267,2416716488878863553430177359757,35273309543754053527438,3723877189608053051911195862928,2227012519653604516969650643044061765904273,93547479525074178561679906245506938969323988199318,34535439789602838325143,295009779797257610433046425,374183153098463745821511475211967241250153042697922461,89162350121429202207177877942772809103530077333406,37634781048553328584607,3050435381382074904257051633568,36749337333015270107041,125627218448618196583012261076927915939,308303093296051953671120804,44214974365898902536844484252674918008472383727526,2387032521352242679496432887721,44214974365894249751705042562472903095274088572844,2535609513438380717724418385837,297423351251352848142477230,6253282286939526757396635771361542836623118470313812567991,6277865080991121443447444818469245645852322453005224257467,309521760131583148199028670,93547211899800235612486482080714100513407533197247,2476167837747515529981718931392,90989450219102953293308654807471058816385668229057,3050387024349290319090063026114,2535609513438380717715827435459,2535609512847994848568916420548,20771713134087214659384079620974536,51428270746474249318306976389174932819893277968888591877023696,11151712112846314364934975364545932863846328275,37635789863667294775255,11419337390112333567599452559280459591332538332,309521760131563365848557533,2436557382677474330521583986655,297423794045288006176942048,2476149696628070683185024575458,2466271568626570575564973418467,302264220284781517201024996,2535609513438380704521687902181,1252391324238423227151719522303784481335270,20203657036208629072258328350304234,1355837164837113452858542511011162651764715,93547211899800235287700500732066407973764031981551,11419337388781563593699184374518996980630693873,2228552017807249618943145879538,2476144861367676229619079423987,272040631477986096472172535,25680714304861597837305,165507790800554491369211206284636203003,1355826529714795628894029118767575474776063]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 106728756593323277643864497174364816272430105437961340578555785262446572294903242957461112208842829216143023581207061650322078425537973517131440500717726815980269464882116889336893881422469328583598438270619908893202116872277594019528827671874268028220854856940547518910149014903578352164144758947513423060039384144101559266104068949994484132894953087027671076255602688630080530428082336572625404385092591856438399464044872764126835207126530691551228703851991238462959861552315731950842410479934604340343600109909601979276190597753820956085570456195863473858933114111080490133328744945131734108600754163092436391528610543457688682154415683248987030292696583355811758427052138176856309648265563274742112923122777947549750181167017479540277842839018050757466001971643593690837686174977778187875875521088589238859296934284698641593850250270041969805347688952260185163463181804974692544803890430140630278027871421648839939538288854733117742345305562413342303947244832859521155455089403051057974230247982130418335494277840408370954199525211533468695505113150124556685311352881534847970421168757486207937756940893912205020061932002547549876054034916972685585452496685978909329753458460504889907067411489563763301167883241293230051244340454835149933037927612893977776483246137356965242939669385832739757424960869365971403309269264713036271549253992405195903071734999136778651519243245707829027047028012055464757716316630176205421318038280839510727303638158081964735106267371403540259770577514281438318462862049509700324905146354033473472529019302632738411197894479047716720843471123733493923498456462726371591950446098155527777892975719865210958833524904160403098464448863291907201509988493692334266965980001617760445556058027285923325629629475647414825066147463304466426957485005180967950728738437719213307526563315746422668150143410892109168705453739959655248501603328000042125818261736381365054690963292118182196976145084565475581410888576636570778750330718915236338003416581356993149841248229406678611027074567253864358402344238736504882975041216354862127401919290438959903011918451369432715430094851548619362377125099373112452599721445557793749316748282932139157811603481048370252101536470204965120681733422648979609979423089019332649729287422424165601725154031217344424410397919506988967613072961218723483622415445603094109448471147942598641199328915266856912773396076365943655177783158859242716014973066583219101196372070597721346608234255091556744735040693423408414789947420203883454449631914395802028139190395455118071064020138624982613994752116106099240934418044395955572918303585811991436252406240059301386699359315509114430174117293504878733174346119565019055596654423945470260518867196829804650276885617776088039117641911735134652131911724365515431092138772873481553721950692673197059058751316378781624929641959701992151029925502427393210208056605633718662653981869723103755064946531714211087086362702569916504470085436406275889520808107443676880312274076767294376866636918116976246035628509928043786182682743509650091772653291516433434919270732974937402468111663074250216211211330680079686155603688990224313824104221117903255774775866383220655942663994771370311761386841731508128152864640042571994715280695530054487780)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1941294314267947965133415950337,35049241881443712377145271124764674,2228552016921805903403476592644,84046380511004429864816917701364271839219943876615,35449094872832387841079405232507452230114727052009320654403212813633988622,295010370201167567222089743,1187030523038681978755505387337784814348305,74445774203715786664649797383481403411,11419337388782131738854992606289135878995847190,257528356446190115056560151,291385954159734693022902296,272040779520321841877624858,3723878398533872664338930378780,37783490022612004644895,2436545286334863663240038787104,1312287666956358565864850371703492715096097,6277823172065448006042383889914094243711892118980624001062,34387757689040325978151,89161814849089287120767188733005752957547119519784,3723878398533602450560311928873,2525695103493445145635467241514,33832128924828120125821589575051307,2535602259293131190783443773484,2535609513438380711118757668909,90989360972564022038671324735201499229519735040046,228514579479236175826659375,223678285760603619496568881,27894846130026611877939,3644650234838800546445638772789,1388518230496991906639430156033233550911543,10437973916995486072819848562060511090153236537,1197934844334176260177177220407364644120634,159526751795423263866931144024690927676,763345969905297398939054891640104165063320148855105599,308312391481989175639517248,4090301392622498481252409878593,3783299521305122776650427082819,3723878398533818590357076355142,3723878398533872664346716022856,273244834714931881091115115,11240925980015937226395240966512641217658235045,37634654943364911507622,36602663981589582620840,27585225980556892053241351174400169,3882326258719940343936451815595,37192960029470452230317,32174977212080062179502,2297888753102746234897924630716,46606843534654409220895662486729634726618628547768983131400386,20690375447992825597617590411831494,6277865074047828755147444580166122486719640970556312266954,1901704414921408945698886789326,19473480389375296571203576019691727,11374686894400433483538255464233479427314821334,11062509097488693951017125307846814380531067096,20771415987368700310882710159468762,33945143977044304177379,11419370059209180715186284520028689862407629130,11419370059213156067468600395474114879340030312,93547479525041608418806042788075009301066676578743,11419370059213156097181579632684328497586776550,3451284599556591455655078091455506900024393331633513528412940883339754,523346227414867751128459183388957972538114153205606374384596015381452674858781147631974349564931252987902859644447231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20592903084948971486100362947904225378027708835233869667052004310186052469224748473887300345589041265595817900562195434635036649624699745579837878267071345689896763207782790530485779679524867474008589077366517728923505770797915587634194587956540096783780809623178248749534303612877655200913718735080741859286414308469339115594721651345643209153524644000947381339499783879695376658556456893795677916684962534389702949809944536383531786323192310136076213638474380635045341420066452691868519867894797054380931171570422337210159394750074106655117895557677832236598832577528173878002882943289979660177189606479929607442871457220949127140280222746330134083716387570713413367630599178203959360184897500209887909638926716336243448987580885890297878779817047080453317147822230734604524532358071594297135158174313963987297709228981945883141320908141460885659610408516773869587311794499102996554024743170574959862175266906157508491574650758765666280503546970031260150831680867093864644245888062119610814442007859049668402276481490432376584070347152642943753550041727618831391990128724323677832306852222063185256788018503234565358207696397931789125811135506717680531161297687788512802117305453905573384856469943785583482089998199243520359362455111036222625870558736658850207884676516843552077918482265962861580924053226134284797604322797025384480333009494333981807524109735600376337710646138040150781711646540989273567457107272809913920450505007286602417457792197938270442105443441856607222430363791636037381783734638801818006737159696700859643731211983471964708006415952713037164136609957069621810630843067122224883278336017322545509063886292696963212066116860804974753397382060219404683150082469875837721935235521154901848261226265402008190803076692782156972241985471643881566477382122234630893525140162237673223740428363923452416501980455014922028292682537319629823744039183969914768596087474951391599145751722644912809956445025397498534518384978217017084266165543045429110013861926847031351276983795177722464375350043388296130407482448394047426705269947177821003633117581172615400255213798110186091117981989136904484595351150627780965383339265480883916948823497083883928723383495270633705302409480547534147345250051601353335731970852975381422307303094486852252770549463884614529234358593401278064169841171735590682904411686260553559464621797429566128807724364567352475739548965162645811711685556035965573988594653766212795303078604536068285798204456392489935039546690931058465540946199198803332438773151374317416370241219589976464585181907181687434397805216460172949171827472867256033210623011732491649125944014721572866531881780313024428605835346586331375234021425768173053988122436277455400946078097520251508060344957392016844661679999539590709225076993624251074226649125477500665321797269421170654547632431674638396106306534434361030823723679738673687010371731170161757741675613242175387260670628767913190574774295828478236601999665788821912614329481264686288375090485424290491343513189308296582421537379621130490936827522)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [170161873895338346443001208691169307220,2535592586410618522293267376725,270827720891334403118475878,170161873419969371357397111549275286412,154873723475100704949747319114848152461,307104349916928658944437134,3549205980934089615,4594082886394817424,3927605124642089873,18905483822640439637276440799882131,37635645810052944604052,290175846667452898950392725,37783417958408547642262,169496124033038839769576858073559346072,19554570462065974341468882931690395,27894846077230726392732,125627218448618195254756615777292790685,1339511587485447807295424527795131396795294,308308554216915279507205023,276876482798848542256016288,295004614078322860752022433,1344952781555610616060725957080995337743266,276871021877967608932838307,291385954105702490733390758,309522645611327484350409639,309522645611279105838263208,309522645521233511772433321,308312390563164690628422570,1393962082617824958902430908724796674419627,279289021235282238562315180,291384329711228145885457327,264782796915679820830976944,454574999820965605759790001,11374724999378577353337435716901951772854463410,11419364606718619441987799359625854233861303219,1393962083591657918446510996241448730766260,2535609513437822187798076271541,8921332663434907566160728659267528071457418168,1274166737914488045998516670171202668866489,11107056167300686723359255795607739552994044858,11419293825992863719565463858800986571943586747,10304553583165017636569135665097660,10304702164990592434862950156381117,10304702164991478743359784409115582,33832327020622881016240913838648255,13955288212542417243650415401249728,10142403264408420234480365308226497,10385792185693475230774514389134274,10385831800987052239343518724271043,10385831800987052239343518724795332,9087618921352024811390322480589765,93181881059284153255264340679162413167399574842310,84415876746671973370733302711711673287,84416120135610186781315010644698672072,83086648750910034172654521025814080457,84416120135610193864954839932163861450,169496691514600756586147933799960259531,84416120006802767036113277992681089996,83085512698250258351621328679371320269,169496854308714830139764693340192058318,1241490983080968519200789682732888321469391,680641838234351290371258127511000225197010,60664682252001687756168255950697324383790985523155014730853340,4327282088968797343881763334046319852065508005403967720978030291725277,2476152119350389041610709871582,658865096222756300276205136945853451873248,2476109802076023411418449390561,276871612173775768615234531,696981374102595161235098419262841076460521,696982703573979861394791368157268372237290,90989360939886279692042474916370178446797412117483,5709671416650406791040807536877792238129654765,1677068371670753600593998911891938563763188,2060175245436513613930310347765,2228535088418015971499210845175,2387032521352242677289356569592,2535607094701207700931704892410,696978714916070380360382073191302124809212,228514579064894012844157949,126291832654506342522265114827446332415]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 471465481631933016734947308406429757564288046490702270472854861473031035898898433099725081301999981857634295274779230866062913058660239281706991040224010846190448512899031163835174762300703616822333264944223378611747984125830491171671460241588262062665694009381018561723625372159537612608446953809535263340726947765462288797990948163028686043526387352795213124414716066844184092176238294038124209069156356148915307192978095481411179538597060330416881109056350433278934362692658746679135117078725433129556896380119569687886274990979064717153091810989110419050586158598443873900090161541975536071049014808607905428645501062229099558853542039112556908128619646430476103314357764407522531217593962841013031530827405870951074061300164134424002463886755715163534678892996158105696050200423674602296050233086912958195792462715758357866044958065923086837799714934415644841213401145643422972001393291737298043356656681945473067249217549646905203265566306250552054959827764123587266114910147497321396216198146936126726592726909742523648824973846449365640425932400683119325125934452479048894445501228984401663775830672937122833369257596685753241737643610656802177680173910422445036299010366175126744774877737421923333355437751852660932271985459486025791277669260839210969894137583309741581743989122312863793470433853285598519446073936151806779230487515366710265237797713287213160372474019935886133876317767892789378472603560638603046408051319744154616396982387637767196795849384256876421232772192437774807302937988656779807024765223881472969275686549974481735205081325534048010550435812370902467368362697791853114071519438810133505432096782527604399312009462139897987773527655576585065369959688790778001341529198651890736642488807730457855070923780845938988282218625890438180771811105733420326262054553505440334136141050516114267412137568494042863145985680194040145471598338199967626991186509766772273485328257596526867663008344620824094447102141683253940210026851511620084794082966743044685544110675454547512982936303390077462573844640723855457485210487827302358667279941518658714496998385265166944510756671880168290094190878848843124910483505600234440675506022307682042058670417819970793261167398698172016256608533751294435102513922144313836821444706761023895817418576073513305325226466591766983149273271406709243426990687634197235888197452411661405386987326153547177419595766555842766298937738689857379065483899205204725220759162648157154992475553705927178775810991780800933928924148605182932794614447059819898684215661431409135245911954290066694880800003558316742730878748092280219587322604114257390249258240031756976490381363680774892360043799322797499793743013227066481633997785835810569152295495893671133843886541684343043913370949143521272974130664191113515180085376890385655665351582538304431707776513605763978061469213237105164020129854335190208836415149236831741139613236356422139829461704497889279399501369217801778402216931716079696632533514899883170997464130056215573660136040798185736931071803100246486339555922947103417845030954841442465376816867350031248073756571105957515497344)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [37488324114002409991174,10437973895725241962085094036858936349058018315,1225142148134035082352586789957858629528590,1677063050133865967326420423569042050526223,290167582453918325531880465,766338759660052624336621805089720440217830015800585236,10304702164991035156725125017775125,1225142148134035082352586789957858629528598,2476177510334213606610425719833,730417972194748020493679616397584566065496317438077987,2198807604727427660518250982441,141578116904931040857013618441069145132,168166327991116394436824760032792292398,308311653576219420471176240,309522645611314299606608945,680641838234351290371258073467804696751154,299849025319003227543579700,309522645611292308568747062,232140323776226381211774008,276871169560024181851696186,11107056168630158108059415488556633980289821755,25962752096817538851017276697390141,28337333772033084402758,163512407106055497606972960848680135751,2832519253416520878227651767370,309521760077484977357630539,2535609513438380717723344645196,2535592584787088904016773524557,5709682301697571530745411503067556399972756561,696982702843971547809843369277776825298004,109672425284300692101137159970668293207,225993748123297664182642430146966760539,2535609513438434796092506745949,3050424501049698372592063327338,74445774203719413442108641271005523051,273244834859060263306505324,93547479530524013749580758928159780712581281754227,85080734143383198392956350007671041140,90989450137423220801117506285091429940805686930549,11419337378811948214807148279330233458831535227,309521760077504764539874429,309521760167611957567564927,4278471909355921905637562002561,25962752060549764262578406019804290,302264220266753909519625347,27894846077228577827972,11419337386787721600021810270015381210857352327,168166896057047666341223378888789732493,2387020430027470696815352229006,461828554846766162560101520,309521759915375181712632981,2991036020456133491182028401814,10437935793404823936950906244565267796888136861,345607657871368408223907187687352768501093135618503756346680517248612726680743,29856974723799454220641849069546665,3723878398533872686337485450411,1812555803146926324958976584876,2198811232685460106325825203375,473917517606792294112373936,11419359170177414597437769419444341310372588722,261208636525544436306913422575692557495,258550180533974604561105808455131868344,271177846493931314504285974364450860218,263202478519221819266863132002768792763,258550180533974613711699807291787586749,261208636525544445457507421412348275902,271842460491823763290143879057935314111,263867092517114268052721036696253246656,311037927360438604067725396723173611009332436409250250641052478657,2221488918478285351392096034058247477800130,1224313083537533266945702914364025579118184995175476419,69064293697449175429793087249710845876186562833604,2226933436349020337784434748818207535213765,1224313083537533266945703320413194610885378626587667655,37968496992246521434338157563157010666947413726595936726166728,311037927360495477673191244809237775150169775689818683081970822347,8430699914239888283420431971646761054238026956,69064293697449176403467602563038889989880540245197,5068781011351680785861481469202420898313017809628287465397409982655697,29856974723800339718409384119151827,565774693969617993954018016552259708732336838245821653,2436487257009934314915255266518,1198462580961709028253224447192,565774693969481864390925722201861013245163486400687322,308303093241988962637884635,565774693969585320865186485885707481032812314738502884,696978715322273227601225777172449145662693,12489756788864857859476385639704178480468602089,297423351251339651318590698,88066090088949863164236787881850673641983535623403,253900693147267739824008428,8430699914238914064143796937092166515129724145,64483023852184983649064317361354737059933570177162004522020091,309522645683327902709427452,51427927425560150065499208826176260051743146422152297199316226,37635321559668350364932,31436620943808122170631,152879475833230049181163514950227209483,2139382855178826834700145503501,69064293844497687329584214588843353401096905567503,11374686891077931659038814494303886919461121299,309521760167576760308509974,69064293697434550189440273177982037394290213268763,85080734004727866412452671871337377052,2221488918478285351393571845683519721712930,696981374102753636903678039636835883822371,2337507670653596706383847402789,745385574812016494069978782271203344237714015731985705,37635645818847963884842,85080734133499023252970383310095789358,10527198670543530475294731923875820734279724335,1881890116605854540605524749617,3763492480381408787072150285618,85080734133499023252970383310096313655,69429758473135455467645986814185016140070588394820,745384845087244460563399256750242871198102102245518662,93547211845347081537250719890724235259681235676488,30992789678531565876407684022775113,10385831793732464303987615941832014,706468344373102987114083372364956671072361885885410639,10304702155319186526508251350576467,10527215014066434016053169870080614853418298711,568768581411925651190955923985431020244359294393658712,5909868580274041601000667889415480788523489110737865289050,259945322245334287285595483,3179184777706098137872320179548,125627218478334802450107381393432915293,4107678717906169183,89162350121429201395871601156724085635103405256040,31436548886215157984618,2297893588806168727228369775981,10304702164983951516895837552586094,10750244244123223187530188708781974101643636079,3316461825741875484153962037433367773284035148456025093864013507734908,565774693969585322858785021282090021427632502242159997,696982703574217560394166525173456816287114,506853372151923707505789354378359159856774704685920978316275428751,311037927360495479866157471671211338665256872490369120723469020563,8430699914239888263613391047932775882598788504,4152142824668559023858586480878130876607891085921875516927071685389721,257528356446190115055906202,302259054529800367040474526,297423793973223808626896287,297422760919513692418059681,1350403942564537838235371818403174439136679,2548022700937252575752700634279212322513073904504231615517722353282472,37968496992249080177436778460132952305391661805167894823120308,2548022700937252557791210619048670928215897570113398716054741786504642,340160135536582402029791282754494835521453875507151102481764668226599035022795,618771585302303735975032040607620693711800245951962277432380304844,37783526016212301491662,170161386622331843088740905200932761039,11419337390111359903028768336877359800631307729,301053965632928879660019156,2535592584787088897419703758293,766340952314036377779168707888912246786826228538420694,37635303532075701677529,11419370053894946020020241805163537671111716320,34124781961233484617653185683687226224629285765846838955869124857424719337,18256347675284002096995674394078698,61871749530264124629758149351940889063015602994718053331316203,33208012896797813878252,309522645052762382226632173,287751354254497071139171822,272037974534283957713120751,308310325320560923475389936,1393966071681293465267163116167963950329329,372358007833314454061362674,259946208121448173377924595,301054999191141112865402356,221258367852090647583960565,454574852247034997724982774,308303093242002159461674487,259946060457416992473525752,1355841817297328237317852955613408531983865,1257880076069948437562737536506,1257898213499882300444222696955,3169280050826692272139925958140,3169263123504034425896656481789,3179184781248035068031240809982,2228549596708515042955090210303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1002697899449358846656227907753191571510509341177956317412234092513090752818481621201557321265424598976482174490126608519146699188861794088645010856255338967076693311088233095846099173785185774344747402947959807883500887219462151942019573663441519780855651698730324548112841800045992987710737466163187544798643929382926325178418354747256183576880452514064731219322886392079844205461319038186314435190903160564477149396665228385150756503390044872845821589892757876639378460514106307277849269811784054046207665671730273942201892204757414459671237846179453508007081643154183909573454239867412906596828737719404951363836734194447746896428543851308932351520327420464781077695189254572036319540487000450247746960476737370118543038588036873555323820868858440205130312465568523547289243372468911553443693194996721045350747889939677110832908492464548556955989190561392169165093487070266452783529634751666499896647083910528676730776649250115592330843262638203502196781213629554687920552511559666812187942351461244864873599790318112032572700391908276364462374575751782627541154910074916803664507894972773066792080455858656822127360967955177257745160550996148254872976103275375593859735450675507339506244673029793761537084509549465210357586062134200172569925246175842177127204728799338063491215476730707591981363636444423890926161238129823885947496013860356603351665441547135271001692660573163467521758229692982650581947447905543794448562751621353400182781372784661341259475625076130202798037029606421207349100986799792992297887106935494608825678949561039494977832743070944547441752653777729481012010786538392186999704403137833880185195033721867870862698812494083522702363189910996802349967531265176196929579397335664716168358338817089664646136627939567631535067440808139531123988222701396228131144290693853220463824379954540864049557945197449359476558014726059804377990456301159822121325799674073795492436074754154606601196614532013176207879316683634964101362613312129289105940064976951596354356493136643322297053771442795908643393276997507942357609555331775660313145948872192664057351678159853887614790740494954045570770907865484120070302230800947915092289895208974490064098373522569741135977422349219510540896462366398539539849433414412716972323231098170556163642573527634026223429589768643948294925354774300054824676160335560831786735856369456183181214243470123160624418296087927295052515572887877783610099712975025967921378966570005907241183448749768681520618430719940427989687862942329814484849917120451264479577747075511971397052637453398595161981341808582080717358887305807255083046529760131766596239946304933312196395288589723971419241604448730889069802782013544063054191191736604849698382799239602452926471166497607363926574249822234559705272519209636648544174458302182248340739656745878427265168091907017700399358049248821721790941357134164683595760118722918821711618602003728983513384676624759543686165891020995017910295088830348720812332835280089550150685828844102687940108178308321368416233889600150365966673439287804206363108538891609845421737538666168510252266452763745621003251282216330108721090865104716957930190317301290657199656666356033406631333595503329476541384495170727439769608445545922916047074216978146711619256395937951993408954168759466413479976307037879440056071305719607554212393783789158728973668444492995387289106434292940722468987937462948143310557685793104633766251424883740002721086588763641053487920685182633803397675701678873601308263059040256909419757300202156535249290988208740361765636578462926937743612148829606717424326855826470172945568702017650745442872575003213953805173837623677039256756486570242875978262564050996194381704703304168310570661730131998655222485012085553187189006087106866763531327336611654806843381)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10304672454427731124352693495115264,10142413177600879592782470374501889,10304702149267915897954249730960898,6277856097503612629991397299412689396462496855663122984451,149452280705265291375059322483863095567959468486148,90989004122519248241523542949808112294560005500422,10142403264407387126731452154260999,69064293697446516649282925073469361968403745910280,85080409446521439331226377345578446345,85080409535653122159773757137777602058,84415389889574636852173257515528236555,83086648671663730686843616574586760716,680645826567266807663659079811692598668813,1225142148134035082352586789975477928209934,75533640783972624020389653394484947962866240906869903355751951,290405722192423099308627494528009249168431104229986704258310883433875029241361,165508034357877937860324775956781084179,11240925980014314603913967824510706400172486165,1312281020978767683221893373520387094490647,11106930917466711836175197936269898730056330777,10385831803403871311273408169553435,10142324030199653918879105344384541,9817854989305323991041999526211103,10304702135972683325216325318258209,7552703800081069879312794151841851234791178128398831791651,37968496992249079909789695205111112951203701273393831784689189,5149955419769412401674794922655375849281570929402225199824388413926951,766338759883119975989420050155129981516948285093719593,721419869892612241610798065192889932237208720825003563,2535573241088459290209806167597,2416735833167861145132461108785,93547211872565015347378672150850876015512567295543,286550102550648480237825592,2476177510334555939558418132537,309522645665335493895433786,565774693969503652432592523073372889736302892796816955,565774693969541767381731401488361553591667333817118269,11419359170176116523223135712753390264497090110,311037927360483503590633464535833500229616227792402339861484482112,696982703249649508479343382827343434722883,93547479530511382513916711984672749570829655092804,80427868191265308566957683848541908551,1285060426521840917223159052494453521690189,3723878398533872721526152506963,295011107998866309462502996,19229883518339059312593815169543765,207960036136065215682195031,232139143112398534033682009,308310325320560923475488346,232139142824168157881970268,2178967920445292723934438010461,2416720116099134412852191735391,166173459780896683451999504693614685793,222469359995307095705202275,168830130712437791564123830230181097063,33797804220431612358248,10884010593718641241706255102631351706778480233,91354959351227137471127302605511944360904984243820,290167877674017455007477358,290175256371651340632731248,6179692565038410181733802512323536005785016326376727654008,273244834823031467629719161,268409131580566560356216462,2139382855178826843498389614224,166168672528053819742415013560416153233,36158483019121455378067,2535609513438434789498658205332,11106990806498513515605747565323964273443352217,11107056167300686723359255795481588185624358569,11107023500192407588353292167525060682037210796,257528356446190116398083757,1881894954818214500703236730543,48414845032788581691694785474333449993005450230536274277969584,170156762223036271751233765043762245306,3783299521305122776650426035900,309522645683363088960827070,10348792708955285490162444406266665233554779840,309522350517465499452092097,37634672962157171814083,721435948328655769939633076193640906067415300641795782,2525627403647438611418224438983,309522645340992756230631113,309522645377118313494064843,37783526007417282211533,2297888753102746234881818406606,20690494345853826389068939088998096,308303683483742931675688659,10385831803403281015463050269535962,1388515571635441323567652775870323735539419,2505862679259589916954194652893,2495919259523102728636450877151,69064293697462469413750673122840629300508040244960,301058836564314606005333729,2535609513290716609567498677986,296214868225642584234438372,2228552017364383643786481020647,388386084154908162076521209896956352611666506414205794367609122536,11419370053892917779059876638121142945983114988,3723878398533872699523302993645,1881880445346907620351983726318,766340952314009157186009786003232579943120158651199216,11374741344233143026665970424520516869722550003,17688360975802274486960473976155894,84416119897888222538150001747999338233,6130712579608694728828663921684539645554283911778173071107,69429758473135455467645986814627810088419541266180,1393963408600397520328051366287941425311556,1350403942564537838235371818387785034739525,6277676490278799311209513222830544783540885021845471145840,1274166737833328724828260990513874405306225,280497946928776286155485042,30506011848043778176238358417944435,61871749530269606688211169817235732494884731047207566215753602,115114349872374289319796120946466768839169827689197697730026746980109327474529040872419632580374835199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1436807961158975267501671248563323067827648957548741897961410570755578412107411788971693593966612763942330938677513287908064269998733881563375305890373928402996468921330755311976326795731739418224577547847882031276916605045919416469063399116339710045167411847843077133878976166210372047213940450671104137888582276490419924224545267516174709126210953439104015535562098966647218105005517114033608674336199593487906079176217651472937323762866364916997697994828025568988108077757627343431870459011025407420511182033109698526030315127472529342214185629246618895463324841410975519104813617824373624422185746325650635235177328743274678334624544382185661328482207856025478714343453471426557062708409525253127499255649797695013797477020171902818805485549025749851295543274380687891540379401360480977539286870709036464643867933021737174374050061552830515832503830135991749787595317661442215029287310360562696075923457166932081221184347308863425059226023612376901640476079000937991442017167671741093048965375879108952397117122267654075035309192136094134749532295550805480972230075822155762915217765900654316941341027018141079807360796176687354925387652328000976138046035901589134715060582500272713414157951813409614562657732689451428215817834462238867428704526087645695027156939204729203756991925002729001098433171817840672065502912125891761584188391298585705909714512787867544865753233258861470345088938336895792636577839106737441482606712966652267288929559292302273967056685151993538539421377679228382165363824063415970865751376973564093601641390839452855105238965638957529018896219690868631206621373749840714550584620655427861339901745726779507079166439103776110546288296970222462531021469020930864925354370216754215949896220282557124604626181895273012927312192207774061419506931668162738358832844726557891833880196774282441792105075561277780414688147843093237973698668917109242176655748449148191812906596436404726388729961381099924485799101324702840807554551913152595655976158653304980721727765945501771826293115250297768294178585702561854193958461837599236797245850849346993048216944537337210230293217566303682083363447471607118821516898711730997792324171539176774706955870592940172278330044518830671147736925363290156313944354320720161153498884867678404946533323980015611415677505646401360421162547463713308537484339595045600554861278035749264379142708477933733762720977213975003716716345780013753162340993949952387071650337677044725051962282545796437729531405552023417243246170141218101886716994863801928674784272446359410405623981240852384358871110914971439535457988070425032996772171720055753941549494492082168955411806255312360258953084632075899680701414746919458619129459163799689790359659994644191668547050456933095245773240262005076775695919372670024291324225441591402387990796081149000052591538142793969331075214067896115062228230533804585582943628043296372561721575569460980945673094289976072129285692106705089380689989487659873594363657198158876344703403962471139094068882703563228201703061554415602043643398005554208663553056315786579821311405830666553610269578424771982796030492055624202886443563293310100895568044339576017430937963646463208002578746212326989634927457663900183845446813009492874469828267710482145219612417151912281837807018261655326)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5675490061173031794042465839562029260239705710020791837798181999882248,93181167380986639879713549853248491921006988242958,11240621047135090372540398599066387639071027218,51428270728506547118372606648496086092870796154026264899235863,276877220794718876200480792,207956492793932798521290851,1393966067056389090159797570258412686946404,9817686620994548962959421720014954,85080734143383199721626390246577942636,1350402616338675437877422097699664854397040,276871612317904150830624882,169491904816416690563803189279901233269,19554303001731214255016497054396534,160191203484556350162809413578519883897,51227182784640842117094718964620425326828547954364661752017041,11419370053895270558380940860888755193966375238,33945342142024709747065,11419370053895270786165535162077585212878238165,754365772113332402804498402593829351784274633914986972,32026880723170248700381,18824344279500135006185101923496415,20284846164659796975281009971016160,3437798042597628085408872211519062252864534271025914957333648735875557,93547479481510058523656979291559623193077214491127,20771574467875787439084590582608376,20771574463039640934338757504905723,3451292826476653665510056241309965757933008914609607769023635290206719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1579698357040484252021221052086070848697199655106543342175344264836650129239601598961069559534746626947075882169296474993869306206314410098329879954098929185986554902417909252035682225831783101488564818776742967595070796573140562364667236757634268298369989115653502093672498264230856992924489458407167764874588935266035318902975863854873672803494630788867877880291846441137777152911038033006744642912294510312223735830937209279494095318230039555624114029897631963571621093959753345262974151932640989649875936481066075802682573924214521822676570080243379004186823249780286844503902650265098421647782230141008073427758418988038433519831025307615653401748284120265417161093647540677853270386032052609949214801441806519942250953517405826136055904585758214926307459954143494462226362499052808762156463185629769495967173794207600765698199468312130955305883839540607589685472719658244116794579749736691931811589119539250939090533081070152251692579882038413885412354376833967885691083171923272755375500996581263391932072543453314739444193900214515465410065043841474832216988354119025140440646450943888211279709080527808061922495411873445794614877003695009215715206046610864728710339057830984071835123977207351882020539817639298788509495344460676902689871804343100608812396095960887219346745427065033059768231116869465667449663220846781723025107584442126081298127892268438330473182944389645811861998986328599468547081522754580330663441680714027328731782456354555621374815397221570906781998665073314058565387247600726744816778985440234756361242582567156221975220241762747432378490959884978761976919368752050144647801228908361051311134582701578400971350257586733805692819963803404367028639212608941543451954909885065035757051173521290839249516346590132277637310167924546045243306666056381710457833105599707449890314664296245518572002055333335082613143393331321723608177220442062928252935719140568859735907416693328347495951186516938169750709205509547961197269816839588243520707964224967654284532133127987634940945836945771806291824577936334064800227596261885603906568368721405029660764952715984073572730861004320708371611556570314697532395920629868136629336939969465708028656712775778257724708628457059898441294690909830668581101052626009545377222082181559821818994852128030255250413608842616039932357839656364500886647168831916750492175056519886142820029333222926788263910252866767435419695890464110447292147177302557895773801739768212041671317555318971596791954117307852144459259088737493495278993777813698699103949697533934601636100505946757266359865143495620107235342929625159395214741140740881245669621190098950499304055863525836670922489553347003493744365353166487642509335455131990504638336087590468140250634249933996467477822855250420943878333608741481958349702279408458155005205710388114538780905540950209978698129947474756570919856772693762689755080187522338467573404719003559633868632427266236922846758137079431955133)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [287133694214766172141049007438925542036,232139142680035375204053653,1393966071032137519333610944932708833702551,2139352630262322930508833763993,309522645521136743473459866,686213368899935168658710333909461493484081144449813699996525212326,270824769051853881242333864,1241465731319178584895064779117101573354157,231611678267646817518914193506756640898257349705489863753227810552809446683360,28272909946418776339470936586982709529638486206891305259766020124410098430,309521759861241826231235329,1339511586917520482995221185312060805100290,10750206122527782021410701285973753731346739972,3723877190198438969443599299334,1393966066894129813330731816832828209246986,279289906697023172663292684,295009337021345648611603213,763345238886864347249294039413463855080343600515920697,211586961295182409473635130,3723878399419406447471489758011,14273522388816071506706277170278898594181264189,27894846130035470250814,18986524324536514493166907328705344,37783526022810445787970,27894846130035470250819,166173459780907564964967657078699668296,93547211899800235287700500731623686115995002745673,167498306231466438382076441330676282186,83086648750900355681845256570205647848,11419370053894946039827282434162000625248121833,170160007765105631962023156198013285357,10973268019690984247164062995526097971694023662,6253282289131868601509326815744936993222384256313900545007,93547479530511384542256708762204094310513506661361,1246920219616866198038116267495471889921010,170161873984513551338708028193200452600,11419337390111116375465449042689296274088670201,2535607091896852204368834638842,5640257123789841054633487184624530004596265813869682111483,6179752438378127833418555687516169212443682280735029441535]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 113706452518740471350116004184083428205644286023447952551895976292900069636695722428393524975616630638856920795821072722910192587643444200973178188278296492211456919356677588802865006612767299529115140692725544452920114173660034288371726132333976039139176164747653076068241377885576354910504386474318063287621977796890405156028946076699238429734905670145737300266416105804842351885155348909972228877512176439161590356853947108814804847696066885441430315009721389847768545190329090334888168171933641618115222842420158554229211266732094443252283198040949325822409322215573402560078010405365934971616627949492021982165207640293506997618458475588897880209676128140267134145477111379186330139626784877933249310069908242843788852044566027305993256170219613974129949118156368469608713418558069483195670325953740670503927436840263959280653712067640113266203600578101208435221758702519856462130019999566099379416966621988001113538553672154317663640959165461945559145551527138055109358724450175914765274657818946979464192476993570878827219035674257315068002669461083550870112981710215950690448506334184148370493484469643097762003742071416219407179544012452991578571026104963181311408446599110225946864332375105970764213950751991865945701940891545710627222717058244592607106926817512083600224194833144562604353352049577067819201785506367597563334463737927154343061985845914817845005477182109110138268035301702382707730352478326379441258088302572490760665460640828502614765433043899644991794871610916100469166306885838132543372768839451904879962073909696409520313193911281417973104001345526111049435059478858781702216777135317426997903562974589637529224254219703114522403367233745502717716044826493200465972071350084860060560623039705613440437907142353409640102356645817110008010270674206355364478025331848830605801592665753446263888545636594287473480176560311101828898779106609418214800535439234106630041404140688259934740644215944751935373031719393071528251620110189778441800311743217464088379669948898534670489941043876338410986671956449473762499746015015411883340282346567852866340287615861012979595856529842523403002235409013525504884378775909843630587565431686085816931917110085219531394775656425743857334082764113205509569490873840501521482559777635554266619106291514412721737262062292113293303734385331170648058592346361075818840384407900945685875997676915725905227998852126026894967001821794803391918214779226587933382570055574758628575286175106501300641286478105950966241667038691885104185741170189254154384038934928657813058593276443321603253286226614665269671660996882842280565941712098863874189090902671250046436414784397687038819095949865169640717085141967662949403427358456288786208711935952466654536935768032464667356430550329282899079776803306151536605088605485528337559264106342949805843723415530354534605260965838966818553285018616652091151817258802242380992839555095765152813180209764890208492036396032929292592521808752926)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93547479394373179521165672820352823399094198089128,15335353826618584552028173235533226,1246940824760339844621993780867370428282286,17282484973745136602637630770132400,127619843557101781352696300445575296436,93547479394373179521165672820795815552005706757612,766340951555696680897617710099195161565345097555260920,11419337390110791589484099952274898861558216185,766340952046313075265291419212980963780001735126169084,6308598644996606336510840585649528705050927941835771919324761601676870392496732194482139902981631]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 696676766948192085431175469947925273559491493901745356937705044855774851287405119808593775044214692671658406767339204248862797788347146593425196782226105786557193896425141583489141022384838955194531458739222501470745068259324422763655125005720539287039565987234635220492544394775274402611897073086362089513035373890657346509595495691765500952583582048968424393934479325922621710342662067824184210014740898546208205365800739305117557243677551151945709001549415909912855050324240834909762211189641056866501813577589372965083695474942102611966146675799193709404161476766691481461066510445609919905327144205244795173952868924151631069869250640140642982025594659019648022047550204232587678965950895953859867598498227584425470772328587566073308883906230210414989154396107979389458887907101656630849517277025897107806758534543102129790081828387220128587313905613829323068069853547055040540328656514891116543194971624004915111143088617905749349526084188824082327897214612271369008844445165295161276938249399825929938903691969251814059205530082860487311612634116034140125597646494775485644623533659274366119995137103544607117075034164928535199873797647293155126538414688338081571634145510707613036978608165594980229817858545934058082694966462007344904868755647217926147618329693170760037102770777718990879636204500540904307460212139679019192841782592707407537079187779903992618123976537956490287886633081926247101632559341094493585481640622428512156870578477781845656348105273756232511208316301887117134986070551300140487838371686473411206457351910121129904278862196010797823989003930678677552009955602026901394067203414236720990130612939299025782911520204590790489144846518404186863233521525427320983038867164209824431612512106344270210853553065560022242541811946518488532759659285981209071731682830588650129557004471314730467492450186258035233220634885031510617409612257905486887971347490138150599186661628574713270892367060094261238182768835233556946798260711814949284762863473586404891579847605742492451387144438906777355785236147915340231803686433416124596804334251639809291316923337716451087757948226070141095854009406277503224507154925966596310627772176057127442855749333020913903454660233954249385415567447669791958199658637810541350742956190713749721579175514948261875753642583517924990503815284232844784498315374099249105710570731183248205003175238198843592374699372685712003347207166568633135201219476260890533249720456111958284142578029308283050961477705658538013259763458718809721343805394058331061748797498992071282965479298637890759915743652929322405324368518665014424213861370014404290890247270792684520783379395111636628690893270637245620194459315514200051111691424354036926577171733051847036187315080072746005083981114366806640607510956363274946698826541)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419370043258444765767294045453225491914700382,5621530683162056264410068678137326921593862044720835492829838573352554,10705305155728200489733847809599589240525960826,2297877871589706013920465172091,766338758946379760705913819168635869033349940868167495,766338758946249090283011886217082878841109911949948819,766338758946249090283011886217082878822853620882356164,766338758946249090283011886217082878822847021933541337,8544962706971092640942549120557983557731364220951180445813420873815540992870288589731366611597311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6047038322015214557904161556914800928484279630660285326645359356228804015535299881341632481816938159255885276802731772833916604190549958387726619066442470650470596635059470711255994282440997061453728717941340711443014326645381891495767005084185748455354491814315705208015678828028530760008125551462048190100977349385497548067636206822254092406302165486970112743701191735125964534415852254760572510504057295994859798762813543344104695747659693451300051639630898563640419643386588522075714212447922527047545082166517437300985019175659597393082594610956327173998625388944616993014783378750068866247791258438474860523123158752617403045505519533073290398863595300991674931203561797934389818912803147893517922513040083267808206848574513006155809943215912181032923372193783077803188023118182641251687037089415092830467269557997994777198982760182898902313649881587710365018793867246399626990535994202730431896798716421071480635628724420174069596851457179701567574989083831781224810182035747183339091458928736718672893316610800844113933652561633804115468853079639741106820747441642149186491639874757223756867006619843358903581013858060382822857669782755301223454326600287813292257794205000498895388819400336817164363775862775836538443618111328731918735787036249894729542774536039546023045578775911445219714199465950413519987742471011221156949139648274417198216079966014728835319472782789575628283755063677396584988606790303714284745485965944803294747788831984140340191507014253148864675660742425333658845348073128828423662449757583739591492184704773648331722883095561859646274581369214982645334105115434589307232088888147906657963064829969769590276535985919277476573075073131739839145452690102061475250600201845785247055953298452905509542719041621710633032708459891125297091792900852436061045512001474131634020357684716356173140018983585880371566462778015836915226749684350091854104160628005541159322058899826215639806237235550323661331839059348487791946227311100903964291824368019445711604599985973239211316113231329230665142813196242853781917633750057909934374080715460288542019982595270125031833188182171017284209613324459843982599456335835883655002747978965253876846543491878087365291188178387655331882491947493352429168758353846337423172661049664918147219746742114650877181160603008176395909649234545562714484177118164484488008925487194495436297965532773062220203268872639073335737596179117097776630849231401017022862901294194840354588812940043946946150418441503765876646934539438961915962478262830464551298626977181992012282928578182417153055174376845542637316488950689756467712462342285203727730709268827795387863860478665369732464433465928700570988950170785766068256886725378049332915346653899738737651981040934747568721762416168302361836229093773628411128)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [127621222949178541644871088721794316343,11419337376151220355674801561490912042166401199,51428197111838575072591567383182883610958209135264268230211768,10304662507381364878620179015973091,84415795567535306352132763886609217765,93546141169990183945229092803982660222749399464307,1812555804917993897792707180916,45941474927688484396219330149740545919204739081561952842120714452107934080,380176407186775292020398473578838698656486155987663299,766334009065927764848527734158195639714067892593900004,51427534974989698135785701228466087466148559446102035745257983]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20648526287603381507620083817803055053049729335851937367819951127822235265565782619338946067416455864027483020888525104547460197717466512092357039432912909768419925415784866117524627184253119482367659360972006220090183388385538644922291932040904338685357720373317139748867909485648542233591074879807013947116835366489744375146799515717009711651419964199850765359957429848885104952327624683436978193744715058394825371926757386866410843512398853718264916650977014226234649954187981533396424395913171405263655267796317347191731270260769502298610927458680070534321897931345064779508420887019716416924246404292996252818707076992053039563931506970615363581170963780923539053844858798907590613383328918125706440137668688754334262693877605165272380343296788375050156468643191971242991680144757998821316037795395870110959472678395752425740631507940976606618166369883179331501250072066705936568440284856023300193920318876628036111455967605805186449650501103447235879744316361215812261230988731229257620091691153385183424143970876757126683892039784995952937088689175777139928576050365305858992100789263123141625275935986151578128270317476594779061076241843627706228202974568678742509627647948339348245566664420008323942969173415631418189880657727581330277463495295126275477822522259086648079665393862291648993113551237596412177362203416281803655776911900824716647920357181946151775606727130482639567572995832217906446830425544536946022635101989283038337798288580592989460997491053036806533554416887899156693232442921801299747635264847576405468604284879070915631994435204560557384205129177216921034255682617580571568783091022032633056553258303413140693965570476963909740290812043913453632260594116381298896816450415816036235681477452396418778355076193433366952278490349334226473894212060152907058092166028884410466461352094257300863309883384472799605019864566531026579643569141035365215670261250059386915251417843275428559793772756815047638301808053679356517874738438022413066891482660317374742114905772513251696267362398020510955214647902691765859443507334194996853476155594754365804141776293554969587515288309491172621457332913580476536100767807122800824058629703760615317374432879979024607877522331407720073969968039592803719583472517475568839128152797073436089129531887932966149428291451235576479764129490999204981937758121661366902284120010034300575794156232771335071085457536433395069998096096486708454095595289414266358573423800217678423873453932854759402819692241567806193582069097830721249541311458539816178372263872947603194457918599032917168411462201307184502853830185463558229787971595894494433701905933790939256968012264424363572499869929103481441381031045367016082619152440234279782272070455846942670511730992071140284754050739786126585658617861254860950107905892)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93546141169990183945239007204629319796611164814042,11419027014706078828039932270925060549339658974,506853372151968617990004347224649821944424336973805046161415650024,9244779432491506153204428584479104552363344529506947709855,287759176754980183470488480,20771693316163154681712055216028577,421299790838360096832959831445147035705475365375509160748290816959,2786591830315683037428452020930569389971672674150929778579006104110402821079383005,1274782263321017671954412513287916885327392978236360234680268302373618772638645224,421295170793304362397627936862019675739480115688578120643504913407]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 26501206539734270485841473225429841573282861618265037003267791284048624710312563127341996198589613967772835863017989536657573047292491081841828042231394648620514812911476946018250734857639790548145477264492267254847887387489123283996000982672868232559894837132573887496778689660774245762757592309138365140673459788470467283314829622520210452079200472142730631483720687301711204054485514711030116899632506499717623077899794526800191362896592360658648601116741540372871824128512276863671404524973150063316145133619672781464668352279715607516347871764894727835815474026873801748489321889274094788577880779850415274441947535465816543837518990813042940090538231394935074908239935733320869793754720444760890259327835718219544359319553538096062458297791254718089330850609210096683715497177986299539600099025083714234998497963621427037379970449950069567550062861977838603970666655676955618425094412621005874412295715374332893058083250157091019978057340502965501214762910520008984115062006544545655225999310970683551254118512077595876056055935248389300977507083920198730795327688948155490860607095196118614111284546860737170932526624278888260529947572009434101235870427185003185922188654780939510525470349103856959453968495097012235937141223679653755663575978798459035968468214495890013693571234605680682644342569342441672428722749368668944515670154821006762566466512743008110343941409446330517368008192225289027932472416983252263219313393558920125018352138231364369742380999672332120575230229832969386362078129493396839442572357476434433699214367831049307670838036469850295346376781255271387321761684611862094400401436970010375162808396126258975132202677324957098408385370984668153289698991706424014645458740719250479851110947520112513552425848896318326291747639730950684312004078406129972492151028619241263934297971992844806084952569773438002018464859039118126284928369301815375735414434518937992226498627313917757757266672664315779020693110922591783656909923861161944338061111548499180605843071778069150046252536659472860250923145325272175374394375539858974572938542110356072669184116598331852864766632514977955366125142004998177992787204180405473636069570358807004510488345320829947907692755645969360986123771889135275812237433689559049969354399414675689906193409465163266378658588252998152866544435026859852397735026986235902369235873678307687947293452147295170065291917650486226804496129384476096227266459361102783143643569799798524517881980722169672359479825726050565126052402278738422555636964178126325264413618911773436563807908745230981773450004045358937874692134310483985881379897055396994799888867889572619942649217591367866103404212233952145234197134144942705011701792965296727626841707432215570209682893687927847928060960300639489795686134407128613126176)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1393946128636452316421703850983309144112567,766317930942236244043967871842178303547017168851713468,64283799446849889820989691877478762564880271962879165062856132,6277865082452489134751021141819465378482809163952813915606,93181880999380496862279133488683609202356815019495,6277865080991210657349842715469612824825872881453649772010,15879372057055549807954844005105361317281545712,83766280383292867267908966337772636087143799092271830446325233,1867668524226693578017905016492777871708855540689430213198299418145203110738607606,70000334495508683309247178039199458838206214774577642673209644404550277691081344185223615936426556927]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 77900746759000294850562813028508637605831719153070395865271041370832397268206074072975624724390050438909028573973193616186383448237119423737720347958288991875784083514881498345553737690528776461845405795231349725564534947009261321703769226028301611678884622615946317901997025336007112300742793814889119712762899121233188070662765724126568590773699040426241406579068816150005441446872664461674202233112012886001522536689414509276942219498831666777935199469583869675330010740681756354798522951886733124366599331843424341411721772231766973841833891971625693006906651454972746890133940921103224663523863565287671564469512335901791217211395385850953096381933973144489207890431557093641409242092190086695455372000689883838550770874715245841315518550671886832865293555892916029635526501930270172676790355116000274350439014957667909020045388096083726526732830028712286285634108512445473661358042284367807149690365237325538753825329217447413501778861411257550532245175073953208553619168519865943426437411391572987628304630774229103204553809220708888489170929408779636385424315872341012908705387726835643587973424783385501800492422695530473211311190951565292711365041668719560637959463131265664515286888789202297150229666252554862031764717785065170005195259650542668497327961195769354385633394916183467850471772375402579031870484831365051330462090195283007645464034681709276405698998756300567066834704394337269345129559039560061145157936468283958822524358223571444395950128386407117345459707487053786292380652087981312986366621863372435919999444833031528157434540623007968016310212607774140264315207886122526077770493121854654936039730194595052933012796270093183376168531637712846674662053052243924677958656596939385681987930496357158417278972187038996123773637876500919999279476808488386401190374597490410538202328427288236991626006308084100523206520870093632748733825398964506410201623438702917239987577477507574563442140949829665590414421969265681732325606298512604728696933425008507670448858476429069373045880284289661923489005312926004158426697751471930731784309605004019942404302788672384858854572738625684371975190705011877631189419317930921544820204614268284542692400580899846748750972859514074196679895267151010503563459011327567984024707479420829331257814005475826974590946832393966938550086409081986843848811388572610248651108883297621538657176891936828409810563786238225333632430300229995811442831518250983649303995854739816783667289114364597508248062576381939859884351933784699166490282949148878148543231487398924033154082157466617565604569029346965439927496166839677947140829558650374730087190736751262951266677725262578435523204426986209042252400337551094041689395045719797902558001583799508192679399552745138635650671291953934456782677430431484)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [64483023852184983961405421229678684856877363166878316422708785,11419223019343429581172844189236576970215407523,3451248393433839687504880047063732028852269061510862748596231681622015]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2344553008837975145913171713586375462941389424615758302213482985632111078109394658547326459421578455512643519487079282505786381842656056017223560050643902227317244113776338447768766334619576413267306742145730744778237036956348114133987425065272162095456253735434998594099077293524125750843182750252666247559073896401812832677488534080702446306417166554664965472192712245065301303291256805339245434002252914410356801690163509322992546269373391233069598101190749752666591861388988732624883104570801894722508881642525463900277640990662331986356891313005529037804306817852950707438150383747351137035759654142492901514112561478319126219455219312485157066045645546103491512253748557662854551683875744067758684724133687059074100402110354923299248336731946893987367443759062891096718443284242265059704023729510230731131410325034210445532838383987018686626211671847521533430942281386848083818726359449948191647260521688152325601207802948648941107601833901214423156884862042299311861201364827560621413509775245641626831125254074777130576420004814565248357375980903009404889707578563374410313045645184146001909884480497396569766933434816896248707452535714176771903734193934713003680532267886734171327348502077135980307329639571137941624638565089501231273466446459917731049349826799739947201544547070052733793367912545163384736623442674507223227248619478254218021058496155355690582020511489349574281834519207214608844882752717269165681137953480889385906880011404396506876917425215513798088023306176116191622041440031992066203584438484820280065299320072558714822157297388266953740141973767728276085485080255399423564393203239407689493120543931130396217401291748608654188980852731452692690090700080698331648792445264953944009493108887999410013401800716193164162947532163486365487703182215800135891269599474638045480604495295461239752581327601019038769948575184423677577315890005737392934846321978978226509212554007197229344569809272633602589155516827997603067919449002533522830507096788191594563139658607256667847696519719057640660444958146481234525966609871390031936929006326074386900982080828789386005212172338562208322851499425095645429472953413613061029529742685813532641932874451818258864606156908651216125823241747403943971371734267014207904258626955780398671703440240312047521689477174740448033485129750010351980883382304664019004837723811621767439143571159033121151029900230726694803716253331077431456877029022636859642534339962118593823684898587231866357439036206264715317485904709031878877293123405087891513808721165246155344567734018252611453393800280455355018288104336068605907410320284670630827492835354318100603643138148735662671497825633036929690348430198131836378479779091513802175273686021055273382950818252323030019387180195269364310840328796)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421287737822117265058583865112204373193690103624285878865450385577,1393948122478445993795513206693899564630516,51227035659081877311479830073747723386067084366700574959616504,10304702164988673973479291074101753,1307871102252056450722364685286595292536365104126005998458702708316036190541760127572702872063]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 181087575437514546343605600851553180078077026637976844530974156654286367509509969466163579313343044811152711247467130429420536923684132619509448422393809135953794374662418819754793649308690635554526460632447338385898247440960530564528824593109442833473332513889486768306861859736757463644451527545669250516664406959268139529918807574646182828549054476857479028693392866891309822239623739781434114306777522540699654811746034367322892924797492560311877109537527001639006995600584555665236311829356167004503688942163514756876848533372855710612076715430176337857823292913386905694979248287073378348828330400287999192752614065906321876073286105133147257527186760378091477870485158652187974043606467907583942415260510501495657053648387970420348864753011326918997995280669191939017304920825223965749192114718122489751529420823746391092902670632557716581878735135995350737920654135737784090707795108101435526867087927009238221215872396103313125118605976030266476872709168953581867959807025071061581526077426339604992677241487733531134949005890415480834354138026136970196871585925293959009533742694527353833853275962502277722322925460752434413876443819352635579726936484561158374272097342258960885071579608770166378225608192778678403101213217858478865639255555270059533083368075243774650124839875532621279164125172509430504535400167973059938688164721589909757101539210190455224947671728246305803785244924140868892631116841796760435857562945730205253830916796064838104068925789480970554653082662822295797116439720291197488293007411073801267270687183906703746234053804243231488365238715059509718589869146063203238254878080408463725499111720348969467614790018763443766720939790377507418798908668619560699654757295215660755337090763236514836288749575781401762728797020828653316546658281658411935472916465564148839691479727783079464847607976821297323999164015239458228295479217511714406054042354348809963989226214505712703833088760873385961968421071791014120161625641869639769598938794523396228572258337430410571694224835311300931652589123644257267493379112566077170400152091366538150142747594404065564052989869533898321603367954617628943452067113575515736953960686956620185553515637206783091840510045422354840908787812442738330468594667195223281064898503350707805432450372119384159960502625630097078773674503009633023171921449662806632971795598143261954222399441423483462995183385933669723314015054053914767859117426028073228762547884247743029412635199741009853159601409811956747035525378145404917851339548387241198335392295550260825162654796201115484176564364112971622260598245582281585967109211451207576168538344670033890439977139165140533192649229349785530602481760747301394312847100376891111071076710701074154657623427533420099598167504738486219167120098094922220569277)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [308310915688428879440495182,1393924196131113138188025482856466844893955,93545918276875067928725580336139101350159497184005,228514579335121007078163206,11419337354218715016496567883104762005264679841,35340365577431229259402382134665281814776210730543561599371245130389341097,51428197168724968811646997280428234358046565688440608953091071]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 632670587878101693687590629432694197080400420904777536027869650386096409091189847216937774355152529521805494335355962111113915242526371281476016230508572558428871063240715773695757974136465435022208164923715816979717729490924363188429964752558432779171477423374321911626901380925526323084323985913872714588512042076363725921266706465479090199679247609631110604178958613618845500804058965376416735534510680598021014611589848363318694617796980275423213413237656137557339284317029639845215132603312643093224171103552032852256525409376136892690245437484336090813312440646906862836611110664862701924933600519852480349379518417037313720081852824534448411216703293263265738176388974779825359103328913448653099363530748828754388807223472959513195352918307974751268918007582377410542229468803477130923728488806923977332956795532079366601632092142713058169240792209021713783403422781137587228867217354293176977498777934667898871450530104610097695005680520575242846969818031755068078209541897227014005422200530675832359614333924315952264600912405982465348187336410034317300706656321286225648414477417541402094999654252501998129581940690217994407652324242019566509117786071616606417248722688351138633167305747258693277194745711844352922607534430019828405682084746226955305406302864983351588614982160792548110331207710849874073248684732320413599743945834789679675213515119102939362472404211216131959724270518528745105917284971260700975597651440205576072967371991735975729100069517569444674638007862401253417295070773735819749242673311718059932455870918419078959978414085376020476705323779410762105562345318248424266154126245836743273551411949625511355513661928851823373662337566235231234507556765386992805833419039530023089065624806271198476322508405043515576650637003177084937912902107720126575977510431212798795628828420900596026795400910356370223458250691230431961971671105782265730394003885918789460872236450548158460965138115117168372822036424092751868118311790235835379594623285975405250306291429916968491245542717849553424417455931820761928200918005825033151622437497696321977008770873369511209139312608584973443725952423464550083636063364901375046868474561902168277613538360511854731722979964623872598028583149081925956093941494754173640797028799777298560660661738068491816695541142659289088097222342260254280040753201907072661392094512969923012708270190535982998915159183192323657765727483075122160263834238220320310317118139100860015078173606187873829343390170682945168761758370014602506731731713871024844146700170089437817984027433419336933127141431661112842765431959757666021121869837590030079317856753525986832363401091174739190520435691890853346345904101421176089241358164347902445344029635297972487411395655687725031977445177982846189978256)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11419310161537234655307219728945159862391555075,11419310131629361341419490813136110289203119427,11419370053895595443364850915655749751679632709,11419310145586498705888229254099475139027420571,766340952269424002336402728537839487037557141157594534,670529650479355126082643342343235149357714134248342977,2582563900405036632830451255873656324820547158923294039198469231222644771540000319057873245396198235284633175447726605823]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 660331060145042206597536252516126506625606880758482773701814572032241077293727762063740658380221986263093599335323596478089529702091786329256685065458516212513482887136614806204817544786637802031169858216060492397857045141603535591358378704799648281691102878583656078726417195416195839050164291059122086545604910814597525122321932970362512783032142085320416674450591701840466933933883548673710907287674844333549371650458203416780491568332787934846075435229952160626603628154779651338990690016814304042513973475646505766410464057429052607735761551222697912225915989054046074982731820375574865488256863132140399095846822857840560499711463740251276376876364852994325811556541004105158134515463459900655153414635909028037353225615066301430285020011115093783584207226440464252815815904508922674560476611510816681578255281894792346273869907933748457457127178193476084323602633037412699237255812343147191708468503729443379524185755624089944831556216645930155008499550115338648068614288460710451381720670776308210917842172155163580378106301730538428726674240438055473832443561627567970778817307093025540700556587853554041390771512344663612734842501196555060996093120580823105446022072900751782926748186772914904842284369476075284119194819988986447345105993187135283736838354071642222707303957820096127931750078977617948766867232828642390469072537858356487335431788827719728916423229647331292117057991578949554711548831204141069894910716510591653484522709520744363375444207514485487047331696833901279096617635182146277884384716694212738982090488491829469307846429524053683817530765010586392808135932748359368632059674362851975540010986577042679957905618301705888878962762362321594563365248617942435621778400652760809086182026971403403039663193224598228904846448367918966979559032305735364252627860680109265189226966300156075060286307868798414916324944632357628461077731980068828337589605190765338414353653448809797015025802809284298808962528153748100881052106246311557128441722326643695493653198131574859633553787713480296150148541317098646380215570793274239631592929968181713783667198628625597911096768806455974168552066907401952743092959464719421277113467732004008964091479156188607237825318636410489559472951906993150147796708889595932861415365459756665219476930432583027382727397465532214794348292967065139621893087379238666578413652784539885210828941730600523294356273522029560530259733535040833998313230695486150890163345828181233827926313832061027348275414436319953322482525810514070756008636621429838701911827978111993884753795933169065861162028000866338699992492457486479635769175284653789765611846300571422501073898413133020369909477252141749209300184668080214826544328559100037074416994839469027508451240290075908256372222115343386021070580)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [20771089138554232391503599578793875]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 404 s27 17920 (Replay.Compact.unpack 404 17920 87665998849472717410280152865065386397573610505448976517871878895962290854809754725223099667115286172161446573647276779254225362001555576996381815735787348543301142511187887799303960568624986390652641094596266137030957921513462478601366592886551063616160019415030371744895196304652674535462215435214925703561245184558249735265198570917739822270128668979384336037192176564566548158323975847910757350379000273571835258145566755495607620503658192054873744939639615975044555548746554181513907393520499160309219306651555509598483592832710531754806360354763109359190122462818347841334919494428901783267716317087417276957575364511905648557328271661163737144783005470778639869109491229244206398150262824543815817698327208288131643684270256421202825082944685259104003320598235058738534352770199065676344700237885475005559960492282289445759250367503646733173022588542225979442648046881396811038069577018462319304527981074317728998644337200726819356584503089790764016909643854979989962283195830970331672817183513387666092149875924487790528943531097434519081331168866409349875957322116556662294886654659958036316081162041398923367750955952266827371454272490232937492356429981623167235088924976555857019581421340005598686313325486345135143925966092861091894920399905318165814429872484117484822891684521710709711630069595031547735877211978830136031913657022681268608161058900589695046550489180943269961214121630646219693509662840288940335879683955005872621029261125769896612640136612850885942878975056956787262595911390893908492278153532031166460370722859167051152144344502948844750803191056829866699295392496955508363792940224497620545106516124905983361452540679819569945451004714872548324087089662508572903304348314706085371900838711938561914516932003683962062594769743365566151312386949861085050936777209344653910975421384909710853789045230603276431736068565353688534348799950596027338441668561843815496698337678050782276548590322791177825480133349095666328434046914026225213874901964202756513711303290627383028475139232285141352602109658878797374359628661693676945860460892361684808243385886477288543617292256832002571109060579607522753309)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854738372301988345827217091410634417798601584410624 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18323
  rw [show get s28 18323 = 115792089237316195430841143854738372301988345827217091410634417798601584410624 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430841143854738372301988345827217091410634417798601584410624 : Nat).testBit i → i=28 ∨ i=44 ∨ i=157 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854738372301988345827217091410634417798601584410624 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854738372301988345827217091410634417798601584410624 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854738372301988345827217091410634417798601584410624 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=157 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
