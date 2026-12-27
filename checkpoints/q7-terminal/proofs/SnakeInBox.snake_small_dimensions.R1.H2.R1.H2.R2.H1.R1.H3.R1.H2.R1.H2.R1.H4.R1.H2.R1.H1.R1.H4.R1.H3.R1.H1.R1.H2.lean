import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666230281)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454317793297612932)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 42334217674757) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 79724190736521) (leaf 88520417976457))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230220957683957892) (leaf 1237015)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435)))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715631349909)) (.fork (leaf 119307280490633) (leaf 119309428007061))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 102815008776339) (leaf 120407194820755)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 8043618171440365453450) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915351)) (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 88521357582479)) (.fork (leaf 122608365609119) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (.fork (leaf 23641983311875) (leaf 91820295217283)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (leaf 88859811120682653817520134)))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727649128485) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 97318121808009) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))))) (.fork (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 59926672416811))) (.fork (.fork (leaf 59926403964965) (leaf 33538393350181)) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 103915460059301))) (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130304812916909) (.fork (leaf 130304812884133) (leaf 8707709976289488486564)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 131403519221903)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (leaf 35737416605737)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 91882494582086001678942224) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320616) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427)))))) (.fork (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 134702322458773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 101717107859607)) (.fork (leaf 105015642841255) (leaf 105015642742935)))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 105016045559979) (leaf 103916399583387)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797)))))) (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 68723570860085) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)) (.fork (leaf 9298023808193998979228) (.fork (leaf 1564735) (leaf 35738356244527)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751483038) (leaf 35738221944865)))))) (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 7181279307) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 123709085556937)))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076869)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 117112149942421)) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150562459341049888920)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))))) (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 141302345490649) (leaf 141302345490641))) (.fork (.fork (leaf 141302345490593) (leaf 123709890961569)) (.fork (leaf 141302345474257) (leaf 141302345474209)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 141302345375905) (leaf 8302034753247350751392))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 133606435217571)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 130307766132963) (leaf 130307497681061)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (.fork (leaf 61029808136231) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 127008828350631) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643)))))) (.fork (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (.fork (leaf 132507057873069) (leaf 139104127639781)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))))) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))) (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956185273))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696219)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358953199))) (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841345)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926620958785)) (.fork (leaf 141304359002337) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3547567) (leaf 3162383))) (.fork (.fork (leaf 3244303) (leaf 3178773)) (.fork (leaf 3227927) (.fork (leaf 3424537) (leaf 3522841)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3522847)) (.fork (leaf 3178789) (leaf 3309863)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3359023)))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3178801)) (.fork (leaf 3309873) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3522881)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3178841)))))) (.fork (.fork (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3195229) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3342687) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3178857) (leaf 3228009)) (.fork (leaf 3309929) (.fork (leaf 3178861) (leaf 3244397)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1138823) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 14228185172) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16644104312)))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10604339230)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12483387450) (leaf 1138767)) (.fork (leaf 14228217940) (.fork (leaf 15301959780) (leaf 16107266160)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 85771570872336) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 85772107743256) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676))) (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 98966515908636) (.fork (leaf 102265050841116) (leaf 10469629980)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 125354795368476) (leaf 131951865233436))) (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 102265856147496)))))) (.fork (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 98967723868206) (.fork (leaf 102266258800686) (leaf 11677589550)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740)))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12482895930)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))))) (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 17046683727))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 138552693194836) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [5, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 6 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 0 (by decide))⟩,⟨(m.bitC 23 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81367350284298,151736094461963,81369497767948,151738241945613,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,59379265671193,59379802542106,332092513292315,340888606314524,464033908625437,340889143185438,94567933251615,367281180872736,376077273894945,376077810765858,393669996810275,499223113076772,499224186818597,27651706918,62015180840,53959954473,62015639594,62013018155,230921334984749,459649822396462,477242008440879,442056560644145,512428528144434,512430675628083,477242006474804,512426378563637,28725121078,28725579831,398961164933269543421546553,58794086458,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,204529834561601,239718501879874,459650896138307,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,521223545458762,25503961164,29798928462,21206896720,32174977212080062009425,208931102888018,195736424386643,208930563919956,477245766996053,490440443531350,543217001664599,477245765029976,472846644777049,490439904563290,543216462696539,208932176760924,204533591281757,208931637792862,486042931925087,490440978436192,34536448719079703908449,244119770468450,244119231500387,525629111111780,543221297156197,512434432610406,508035312357479,525628572143720,543220758188137,244120844341354,239722258862187,244120305373292,525630184984685,552018464051310,521231599505519,552019000922224,525629646016625,516831405510770,552017925083251,31947657332,33021399157,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33019236476,26576785533,22281818238,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,302267762492004626020765837,274910391472270,266113224183951,266113223659664,266113222611089,274909317206162,274909316681875,274909315633300,257312834621589,257308539654294,547622564827287,547622564303000,547622563254425,556418657849498,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113761120416,266113760596129,279307900653730,279307900129443,547623100190886,560817240772776,560817239724201,543220758712490,543216463745195,279309511921836,274910926442669,279308974002350,279308972953775,270508584964272,270504289996977,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,4107749085576597692,30507002302834934255472677865918653,379611858025047785011482815,3723878398533908715133967536321,290175846595386509626740931,35421892403824187412678,2416744296976998188237481873608,295012731564574974149791946,2525699939344351588941450088652,25962752021863400147132925538177229,394127675786517427570020561,295005647204103767823323348,311907879299243541086212310,23909610725211147210967,4026765529,6174249178,10469216475,36780085469,38390698207,40538181857,44833149155,4026896613,7248122087,11543089385,37853958379,38390829293,41612054767,45907022065,129756600832242,116561923903731,116561923379444,129756063437045,129756062912758,402469848453367,411265941475576,398071264547065,398071264022778,411266478346491,402469311058172,402469310533885,411265404080382,411265403556095,391704363136410020340699392,31289353326164871090433,394124871286943072905269506,33945864629959086248195,200133935993092,472847183614213,481643276636422,468448598135047,481643813507336,472846644646153,481642737668362,508035851194635,516831944216844,503637265715469,508035312226574,516831405248783,2525699939344351588937154498832,2357267556681259372349974155537,110874169620,86178107669,37635807919851809476887,257527913381994995692802329,2079965361398734984301899256091,111947714844,111947911455,110876397856,139587144321126226558567657786004550357399794487586,3733767402735228284338795843875,20203726429766389912307142815322409,295012141304800008190693674,114094936363,461828554846805744978694445,461828554846755158853521711,473913975381508598435877168,2476177510334555939557612818737,494455678061052546466844979,2297839181240535331792960917813,295012731600610359648588087,2060145022143449308805405741368,2476152119350389026202514690361,2476152119350389026210031046970,113021456699,116243075388,301056917940763964056211774,291385511383846930658562368,461828554846805749273661762,278084965896596592349352260,2228553225847193157073919119686,31288614639056880046408,3268312835528038054057002471754,291386101679666085457367372,102823137615,2416750342639168027681126224209,113023684947,102284235092,2436495720376259463441191375189,297423793991242605182685526,2436538037502888989452999004503,28042366043830084112729,229723062631056051436032346,102284431709,3773395991840173693419877044574,696981374102783336584288512231770890441055,110337495392,696979375635865440794415236090395668844898,478750269027835068952154467,484784271504135513069195621,3819501137640591719,295004909280271238586569067,301050571450086497807700332,308304126367774272855937389,2525627403204806843238224007534,2198811231504886504404969623919,27747218134252147839345,3783299521305122794240196153714,470287788290532664729211254,470277161668759962972721528,67797605706495997883648211980384342396,3119739471842978618173023195519,102283776385,1881890119114936044387171766658,27009186215327559356803,3723877189608053071708579172741,461828407236833154376339848,10304702164991478401066422056653195,111948763532,301056475002715806500065679,10304702166201142054406405964435859,3050424501049752422387882791316,111950074261,3793203041324257920268678074775,102284038552,3773381483992414502928971338137,1743223907391919235605163544986,3525797111177821447951515521435,114095002012,284125610047548079492993438,3723878399419406515654096589215,2357267556681259363553881133472,1881880445346907620353327534497,308304126367774272855413154,3179184781248341435960600039844,46773449806549502104435078530350984275945695023527,2515715411848028972333639930283,2079960525695456527984223687084,302259054529800367040696751,34536232493505190302129,297430878405763610013012402,3050428136091370625695795515827,2466237713242430244858865783220,3773381483992360453135567819189,2357267557714277038278685790648,3169281252668854067275066937785,2436495720376259463441191571898,2466273982050450724810612576699,36749283289814641971646,302259202175839138057359808,308303240906033336071000513,308303093296051949375623618,37634654943360616010179,114094805444,101209903557,295011697718145550341771718,696981374102783336584288512231770889916872,2495908376090808459675139051979,3763492480381408740881655828940,302266581756288516842918349,3525793483219698919142050632142,308312391481982579375968719,4120019211105230444888229417424,24989077542822864908519858592584145,3773395991840173693417729036754,70456386216624323759461067773664432598,372358007887384040822149592,388074043542374220093329881,2436495720376259463445487063514,297423351269384840449135068,461828554846790351815905758,59818018515166774244110451217749119458,3783298311641415349487571767779,479948568225676996370371045,301058541254246842370396648,3733781910583041524623105069546,30506011848043778176238361639555563,70452816175774495827795735522111001070,297423793991242607867564528,101210690033,24989077512599129068293976579412466,479958604479581744309408244,400169500385016218778800629,70457359891139638563532955323616924152,110873776633,696975387951878086046353748768250269405690,3763624253738522702411986768379,3733781910583005487027845075452,116242682365,3773381483992360453135567294974,25475914766627096899847914417197567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 155317763900722416341587377813910706805459135305956323668149340693630402675624487134396436063532935157291272716271308963054023281608852276492328435066937222189753761749263622225614154646300659696177032727640875584357139626216010584029432261992298439377056219719001591719043500162618782836454631596430894395789312580548761487970122534236773593324699614117903206937036377233095547086636631894213424329399901021147291966392698286914856558790050740109813298550097710347282577952701028542884122466592677729563883987982027940944598379005619511787648642801526964015033863631381460448331496005498712532999276078934559287158690909532701406434793004946105437969077182173490224809920427745956833629372564047711499039870334186952532004791838867674261883300570911643809519209818565785611383288307800012010323389993159284675572296523970463859748157642979539618009120396976380880717402619513445457348870076842222893857010957643596932295141447434592709426471568672468453414216586508866413883629606993106856103844489204282663708268550502676500050973318033078185698699044219609474263709568866720669493896571967684019277639373234338773777673442867707153414914557166793175083468590380166268886109478150792891873672744412859603879850603102404185549026978233845285840379362674252151282754260369929831258287573981096965418646494687497279502867994037478319678801028464419580281793283504867674419420363603918685225585250203321116241053771060707831183278332914537577982241061581926471293339423099486121667073263911037773753329611903036978867000743107762452371645392754913046727686150796196454647949850238936481802401224562272374649967904974190717919782942958176024245685718008905581201716111885001401698223008044202386704225283702847980516791979938765804306020997458961644004837764053714168108534457954689109606232373739893262851783015212892169332096277011220435010314055228469429743704306055012546362225096600437458884307662404694847259678581106180201178696733135509424337029536927825998579230138133232951717287507067810843201512554603619694788550678252454045356512637395433498374115376315185211425220496489978733166932858892283261742735294104106602559722165581579673134072460715832758660468080170270727580096527196248898122753792032965463982274563109932837774916155542230022442281148284616467126732926943655923084002942386775874708067695423511211602740934529175053255453086161707221148636783686492079886377524646559227818469590561067738194317662948882716995350646605784297275648501607025046302118896289032670425725276682190542419742632911060457035643480163843606542297537016378377695426434728547144187316422258512540974442825419104665477171179293942214324179735074888338990791918758284699944212689465454488213270256525253288365685388594585290867028486322405541835306793978683839052796057652064991661817747506832681997193318771529901604709053037984850214692740684421232456884415102461549290328174944448065214492364656961817712488798879988017426468670165639116741851458173091784322675594565960567148026864445287840953438687263571079612680778424705036155885113126219771472154964652239151911173532805673089319218303600544467242595324821530467833637861168087685195583426210181570504483599993284758107140311715152096247741209884178751721816862968940635910124818587135830765758832345788573020365169518315860818603855665278874121480670201783544695262811367278790064506448832272486362910801709606870178419649966146304942076889563233305249504966074504556072454237030500616534127355358609364993410433960336282232956136482430747193066792625881593368683139927930630418122874485289985381903437415201538616301662309987632869841639760110548574243071983980152897289959819176257923050523904081337134392215877748547126365690981973742844073486417743483947727067109328043671861629329353263661900440171851853379920439893221259946079216790773724402030767272291211116474953049020912014988277607433039201412937721378906735781285175899571074342303352524540183059832977813077601015505574702118125229213632839281368402487593817055045919879048364846571414338345327288696593916468629201544098234298041415563332504426976241149622564163937340115797461150788395389172446332763682282446859459042339999875849482136785886763846761170967405373711435782675987876422446436160203165903977831277431965665989968695762784817615515940458870096129095169410320309827194764924179921766402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1938453072505124126963317885607733932200448,3733752895034952956850417570306,308312981777792938081489411,302259497341767518455140868,3733752895034952956850416652805,2416735828444972180940004954630,696981374102783355927101626065835537732111,2436488466673677722497690833424,227305210955793596409877013,303466651661380148934578710,3723877189608053071699988222487,276871759909884336914338329,3723878398533908723922275439132,3723878398533908688737902826014,116242879007,3763492480676610742045980365344,2436495720376259463445486866977,2416744296976998106867177787938,25962752021863695313052498836361763,301050571432061101766021668,2436488466673677724694029636133,253892933046530587658666959617190629926,102821302823,696982703330828645146361929322973008728619,696979375635865440794415236090395400507949,36749283285420354081330,31289353326164871647797,213351479155282403686396023352931914301,25962752096817538850997489246409279,111947452992,113021063745,36749337333016075899461,67798417171261757632956485501488140874,257527470516024240295744075,3050424501787622185336264856140,305885979562621034839183950,113020539471,295005647186089369313841744,302259497341767517918794321,2476107384224474260752938898002,25962752021863695240977312612127315,2268127411667032521142139195989,461828554846790343225610838,2416716485041508486718147039831,696967412583903376551116235834102146798174,3723878399419406482655862362719,372366714822651027402134113,116241764964,295005647150034184015811173,36749283289818937463400,163514598081719703039442565708676731499,305893801864919384413311597,3819512132756869742,34831632655246777520752,3050424501049698372594478256755,111949288052,2466271563903663596975080739445,3624823851101936661010415194742,3723878398533872666545202401911,285340734711801393967174265,696981374102783355927101626065837685215867,83086648750900355681845256572353122941,301057360662648111433388670,489630011036498777707057803,3723878399124258614864468775568,70456386216624325530816945786311742100,9317956058027188911068416241286539404453251273538647954072,32470161148251430589082,2228553225847625515833628431004,25962752021863695096846731642180255,224883225155995071631200928,30992789678531565876407676504609441,454574999821002989960434340,379620269776376397172642469,299836625972093283296219814,1257893374844260006642536714919,116241961642,3763492480381354750475570647724,114096771760,84416120135592052156078966266611765947,19959772940113096557003625862894270,23909826915584906826432,297423793991242611088888513,188614860271684261275112130,33649779844097590301380,35420667275173707649734,36601258895891119215304,23909718829193849737933,696981373615926245292694270235690526577358,383168100815253521239532163320635263188547134939370191,288967363785980987213877969,272041074722333990310548183,4540129834176254681,23909772878986988360410,32321614270791040504540,3783299521305050712447506158301,85080896432399606458278514808098427616,83086648750900355681845256565642007266,2436525943521749829172438078179,696982703574187872805471228394173193687780,15416493386690639906371913330037480,2436488466673677744489534001897,304672329250560597161808618,37191554706249824998124,34240472037204135482094,3763492480676610709047746138863,37486702611429177889521,470287197922664710911759091,212686865117708156677037263273415971574,295012731564574974148907768,20365421132186129965482570888614649,25962752089563983969364899496497914,680637185043761743939122031412482794525435,30506011840789780536690616122512127,1125473186451626877995780006771354576774523099680019210,85080734133502650030519274997690798861,25962752094399687247816819125555983,2466254643221347166923028042512,2515784337298990773598057009938,2515783127635229215281160000275,2377133843235266624492458087188,308312538371242875119604501,278084522940441686430323478,2387030109256473946003744887575,2466258271770738283597288837912,2278072040624018564600384328473,2387030107042054009225672004380,2466254643222373994235138282270,30108185147923100734240,32174472685761461818145,27451601799733551108898,34535655966782998516515,33945143970446965805860,34535439789602838221605,34535655966783267246886,34535655962384952005415,29517817271173190390568,31583672463447323906857,29517529023204852634410,30107896891158669955883,36750039967126250623788,36750112020318482076461,31436639013189729227566,340930363831955191593767727,340930363327552033328272176,442483380261475680100225841,336094070185633119124132658,355439244482730615270085427,423138205676134613663028020,20203726411630140552030784188191542,308303831273901293110203191,272040779628476411782599480,253902021312832249476518713,295005647186089374683271994,297422908529495076428682043,308303240906033340366492476,279289906697023172663087933,297423793973223807016080191,1257898213499540007081870234432,1257898213499503969488221246273,3783298311641415378067088446274,3109856503562975099229216084803,30911660032861337989466484223644484,252583825181264243213455123227094586181,493256788495342665231176518,493257378863210619048629063,113023030088,104430670665,104430277450,105504412491,105506575180,475112864947218479671546702,475123491568991181428036432,106578023249,106580185938,106580710227,484794307758040261008233301,484794898125908214825685847,108727866200,489619974782594029768020826,489630601404366731524510556,109799379805,282920816586768161509872478,282920816586768159362388831,282920816586768155604292448,282920816586783554941096801,282920816586768157751776098,282920816586768158288647011,282920816586801147127141220,282920816586768127417881445,282920816586768156141163366,282920816586768141108777831,2317687329479129040465861415784,2317699420803900954982858232681,2317687330660261093148757726058,2515777080644479486748745667435,2317687329478804754899579442028,2317687329479345213251196425069,2317687329479237126858528920430,2377127796244516895956285657967,2456355958758781233551977091952,2495970040015913402349822808945,2317687329479093011668305580914,2317687329478804772491765748595,34536232493501968683892,30255578934535570723701,34682797512225863111542,4863953572553266041,4863988756925354876,25680714368654209061759,23319495072034088424322,25680678313468911031173,299849023030893115283379079,32470161148247404024713,20284796639806441709928708836299661,423138205676125801732084622,1198451700629332496592531133330,2505892906980683557664488035220,757359658440482986821891216259746895538718413526274975,4169536812676645655879899419552,3179184781248341367782288167842,2416677798529620899475105158052,295012731564541987458782117,9220262507591612964509834761661993774069212101954151158703,232516856279762391779100461180838073888894673408472321047890362550040579019714,18661797760679285456988463264830403,290167876593017188353741766,162185288391731631983517878772501844936,19798008839299597093483035038585801,1047162827299008289709746827681720887630867302525333205279364327705000761082225021829673522169,51628721088369064013247008718858587844208030949454650083120127]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 141573874457303447236417302637063691018187400395497388724095170705397019876108666585112911182086790376353173329178769154265099025437225885976399477581041188856917636151469703226013360804799539547413950510013171467571503539729861928886502757200580661569363171290368726851782071685208957199261533289139418843429510049565843794476469984756086532290713097335137670809166248235290700298987196755035694542559112587309434368854128810609491715430456959242297336510964561731305200762047893669989297904788743704302214182399624447895107322182873737871947903241424255300498934324199757641676237847408030037955331196668565853590676453292900988497009117562292365088391947474664393796647251601459095802595727059890688621226148826035449907488230807137133492464649899912659475020362312737919790734243235443966761268105725646356518805835013749450840391620435445359695300892658809075570831326970611160746225675841586229391318319160129993319080431336660302134347246015897212671345344382566056835251081301844879078958463929233065096230450949147734586702766157517195908887910247928701653822629625644545778256922092884328761758474785269224508637965780415179160862497616852251984966675497641026773051555179022385975481085782778925186199786279949522366300940671146210970959575084126947996620821164502516277180016898423860330800947424123176289370374904520878065143706489232452839917416218380330197476818785734689625305863003095403093054688482217763531475088683697100020317320239024233782051030150100992420368203350075319610735203187003611169895310505135437169253269876482835945806033586614791227704551100202318199861518104323882111439174207352871648217435880907010551469046689080462891136634763532685400995309635881328603714689900392073337641148036327850936380400293367334684337138141236601048203961214010478342970126333477554064583567260777614052330037586518276694850758883955189860317856037514388712949487214835099098208361702823670448193481949498621272176430950485922950804222392637998876377994496408418609821949811944472000997018133424847929163554228275026721934747336332828452346648141820103965021824036496703114288432698183647393120844598678484704650654102273755583611479398050196677372202171849297047550835998526075534622921390730638346359092597016362219546813393240161465922842860550552852906122067453097456094798218973444273986747362910386924832642917247415814979408614502612399174739431125364678251881671212582350254271929101017522346771086925281744852493244755487342512656417196657597086504104532307944929413169009069792909290953074695023245343821936542437886002655829850190547076667206844284341908814070788086292873376812468310060393792739018712058750684269165721075708256724456895326494620381808849655123021972190846509863632611602456356315424839401540661619560648346150263235514264380368310460848260836624177095007704854872117292969149694236491546025089006722540269256205164708326656906675159372872221051865938286826327086686596090902563323806950329868507163290167926979055283067156499740989722356320326573457668036281976463433100218864626059332920369284036001893081831758137143082426792442547314300036271781644050289150594235975309537112507531111694868326591530562363911137233820936796938456050443066297875353593601918860718333073859061264975065810125256039819664857923185004428037350723278560045790637269718142842171559488483387215839568364003025352423554403235046169617179671583772247921577951793838768695070978379210572130591632113060535422754366741897376315440914140329551943174902512066632021255865113678058997030955842345528920318294291611857152453710366289780375284138490424644753524483562166751627936009150982744574970531964076381039207684016247019375836669236883624575578591659121445675639359007685952158928531224904294624996370383853215234550121508614414404524039092447254866567071118752110673499554603917279995372583178209994)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1723408403692193909041206793269,24795342688717003560010,305893801810869576514278495,278084522940465881591714924,295012731618624756815860849,763345969816034523130955364752844573229815853870879892,308303093296032159240262810,388084079742198385351595174,2060145022143449308805405611272,2476152119350389026202514461961,2436534410725430145565474788618,3819512132756706572,25962752096817538851023880478266637,91354736381896747768182624607240354552355786462481,2416739461273719756116578145607,28383324403065613734788906261872242277452531996177246341161152614285317457,4576066273292424531,34240472021809630516618,2387034944959824477513550009740,2317670402008627025684533745053,26043881732822558899625518589285840,20447046011897116604632826269275602,308312981777792936201655763,34240327906621554660821,30831778316589461103425851427263962,25680461966938727683548,232516414500611148694479214551361487202070419094490616595434640269171546265055,1904774467147335218642329905805178798597553524108450603376202426845396051117872639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 31540657449899312982901771199931357719663365011923662816402798837601020812473419811303640717223841439575345864813153915083461278327892648634264255551789526210340349241905779275780289152838807572189164592702285428015053607098128982605450001185773224821101755180144773968216556169535938408743702549375780471629843518589630466451725772536813577323271751348548109348347811886860539367587304808328947037094781962723301873409757493222480002145841677086782720810911922593743717361417856731716534154237726799472590266372454274383969256049954574025690394265347855389563046545103116682723711159549273598726899662384697748149688529760187916848361683818220155648494042817191456024063304876062632474485638880510156365561175101663257081086865006416212229512917624655663022191139779277804740250051404390592559036492131018139734563615269868132900550379749856499490620590600010899336333659889474813664093374521445495317161397289416467006252645066977870304524582956457937788434370991400322376096075083662866151423299004741333255891691109376335735264113827224348746890514915671803001351364038748123925771993649338349694498318244850828551209805695316573042561826738746159373682733601333137910724517435766099718244897841994105283299310750385478377861955245736070274721497842315801060940234779218000496683602038432018304233093838701632286149371912534860758432852342983888519553395891876578837688078987045592269671629279756136065870517047416447631460969962225550987138274501391931777039061626950253076158753199233369130684537829506908788235398464855065499531381997466700468138873032186580832117117760198545160835164505639584633161251211960150931117585994066459891293662618024639357109623322998049977092046461696135439170086405947068810154189392701705664333161051659692860541972917269210308340537700767977343963487866137022098528879598083081540928682824359752526536300342149776985001743145732471750033639879513747596797006207397517696681099498889233778451052427834616449382543389121738139659431362570238967766372880025715005611184572694810988111056103102003085265877832833345712542767450689129800147769616785206117214560127925424634270410244806385897606319383760704677123069746889274800623841376729183585527822226841387086025829532303972922146626923855749738694868401215977620433345081899085603083884363229267824946248100953002399200818972882080144863383472903161284002867398523157938363588151228266291460666070129175042428309775164062495148303355492543530540761626310906311026673659223606325848947352238600636756481624349071267574741698773523815702132679912684176474441395170743767425104515090181086451640043398895626161624430633734836544660560174761172305109441266524002019140855649698446584098917313899985983312351609660347618379118447652360769931771302312264994872199115973877320472329294357872020350647218330617881030124828718238660410433928747120889257261680260889554131262900230385907683730554646916163091020333189903051955431779521033445962560396300095052073692996716531902617096133020736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [162185370066125326029101556459362981384,2387034944959824462117971301920,37192960029468036306466,167502525477800362327216208234809529928,155537688445777277235920120474265065034,295011698492852656843920972,302267467019820483630143069,302267467019816075650635359,32174472685761461917280,2416739461273719753907621893731,27156778182317086840421,478748793378407555699512934,1881891329073773311748234581608,2525624985795799388758018594428,162184639830051325739460439622682809985,155536227646769579642156153874609477250,1703601363063627824642283935364,224883226236867782588110525,188613679680063543058405076,308312391481982578569746133,2337456890013122228009368131345,2436525944407211570107343935250,264782796933714012697237268,308303831273901288814614294,34978161647371867461399,2238410805652363463629657446168,295012731564508993519982362,11151717557364347468128461730841824816100415260,2436488466673677744489534297885,2466254644403037672546587514655,696981374102783355927101626065837685741385,19797929666752836502499743209002828,218840368692951995351570276,2228558066273847025726294824805,6302334118695614481596126564918823190242894002156418766698,3763492480381300689674970961771,277154422952952319775224271699651991406,304675872664733013758580593,10170294133399294109311005329875657360950990734,299834856075418936533096335,696978715322273223973710376501422668945297,30845766654107052021650,443691420259010822885676947,3050424506805154587783772379029,277153449228916991009379161167478527895,16770857370669050256152377948602193532389824410,2387020430027524740010880538523,3842681951956134581177951197085,3763492480381300674281539540896,18986563948293458295217011230119841,2436545287220307378776486647714,279289906678997778231400356,680636517184281176642360187802761217316774,14604939473534092629258219501262761,1812561850579875405708351379372,36601637270827585771438,3921925832277013384419533461424,34535493832798366832561,36306615475246240864179,33649960036439988279224,286549955535098258517792698,493254131984038871016019899,3723985993964926174641591162812,3109858921414632362678089488317,37191734672094974875583,2047343430893508856518516177117276456228800,2268127411667122595333709862849,22392978635996709780170508754622404,9612937585880030404177053209725538007038655396531092527052,117291216067217618419757989511375169434893341104097,2052667653387236356515124800078343146805223,380168002392596665094567311982422365111180523290695662,287759176754973586400647151,2307797108824511213115429230577,2436553755900015493231129434098,18662045389796670932001409809127411,295011108088942715088803828,2297837972314715717163786213365,159526183382859106899611762777817356279,17363723546047054487551114667235320,158193547863025361476930837198251366395,2238416850724183394544560216060,37045314008291889780734,2357267558304590876233799243775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 55899654814606560429508964330434675037307174160471442794108338168340573595085724479550108053898534812186671545780847804949680345918145234818413017820461472355893221236159316770245607279282289068161333601000839221577917382191636342335970956539078587667018996860748350812048940410988308524099883119617713405734442044939299398237331315771252643075440319074906063840161956278622569154595984829408851677968693830771375921845218455520942099710618261723811279572994834245630389949112471709299779227296088639738821554152255408116295408130363181881929178733782700737268649717705980535640671808275272183981596981191539940434795719347389482911179781046247256370349978203498249861741100639230068468727661644310777528249873937263567505344181814976029982106959035154247696172234982475675198987632238243754624635015141006346553349092216064844518111286307774387169426239044477869492858718706050581772743932349014754682544671222644704992594172890232376467039049803844421203907424327922731399253480248979271164069053313366861007579568440088308351639430047683306723780047089875516914197891272067179835706373624969924345714606428255184479251531619402543286396443041948730983050363880789299870249986716675677323442684718452397361985969277831244310988531193167661236305295528318550157617372580034061560174181941112606185965352605326807180000477414649473135641593243048329638331718822118631620342027870369470459909890531009695342450107137641372976633900300456376541988784728521236418171196966973311751251543093646524196148359700172176647906244602349913678490839358851361040028316339799381755044341022071036280373168107860808312251141313770470297809897897640799988871008139391281579742814067762218799909998383041921067374396685688578612447236726499873297646325395707892462394590136778428531925447804399016135274518158792108789400953528412289785989475235109504265702784860822322537446901343111509934822825171515046156478081595537521667812751339838836455123717292743459448429589067808846427518046544049720790514291278344208249553470348643062248358220326547059006775055739547536329955864696142666311609504714799105994574786767145213518046121852338283101287731721794736070139026128894240091353431492820400386060944559416396528485611946550310493403835027738040350828476124700505065363851118582683031745801575010762575309353657630336340552713227487815111386677158879827215456789030335497729280683299992067743991284729700737859095110806342401918394046394942344590086096247900433474281467480549002685102347120203051955100959192873757847783188137617843190101212811460778809436447540322778574270273131068886729959740681809426612163583510129400969044632503985705265545624482364911066899130972307548450385836317281628814365274900717074388412860751194922163355396392175251926812568183564134060301819191265595829499512304731057432450776430356610065969918512655372896086446237021998802110677028441657463828683571187514623916471583078255049476731479340960990262898290885700430261835948135560523069381216189778217213429885728483089278509987377207384627441305814835803337753007310584953711908983918797332134271102312929012880808478095342687990204124464340675303497684420054535848306268840583482286175628977815426134994844895145235709879491938590200818292410203631248100997044898381840)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2357267558304572857436169508864,2297896001934901052658784933890,295012731672674566862411779,2228558065830944903022669633543,2047343430893508838378135556919698744547336,2416724951802412882353000192010,2387020430027524740010343667723,85080409585200949090504828480282990612,2297893588806168727225953851413,1350403942564537833399225782042702287706136,164178806342230369147424784305559050272,1361255759516408360197053730528824851634213,15172846946064592977805315045988393,1285060426603059688524797302272658282256434,696978714185903634628921937929201616295987,298634195532309352269355061,27451889966313866500151,34831632655242214119481,25962752096817538851017280992876604,2436495720228595419067758450749,277154422952952319775224271699652515906,27009258248725089687620,3179184781248089192591434487877,1344952781555551184056441846957677208279115,1339506269842891821955375832548627236919372,18661936393038280880805719147681871,297428959638095568348846160,2357267556533577324573147830374,25962752021863400093072131648690279,691536856150918650112532729344155108448361,1372184672503439754331684607323863545419890,20447154954256206821151155791468661,286547741313379242513242239,11240887867063642683024572968393409881541843073,85080409585228759254296400410623383686,1372184672503469469728330842999769879419017,628608254103506612568437919512816461300472569293975172124856490126,10527198652596599713235415390472201395166386327,3109856503562993133419739551896,10225193418219527299371861103900852836386578946086748231852,28042438110221288937646,27156489905753658497201,227305653569584767202826419,1328622551013761494998710298979745791875252,290166991149301650295330997,1361289658887129437629985866436475190384825,2347411190672011249859039205562,290167581445112009000786107,33208084954392925542591,19959772940112653781115855713048769,2416720116099134423836301367490,85080734133484510092530887390011889861,85080734113695610434880810926969329864,259947093583189105867266250,2297859734160186512993977931979,1328615239529489181624257078492144149076172,276876482852898333780482253,461828554846816746537982159,3050424501049752422387882268880,256315296249730074923407569,303475950225690120426756306,2270449032992933821782380903406934020233435,10348711021246370510237513185334371796296538334,291386101481408735602809056,691536856231969060364920366684918390986979,229723062631075845329590500,301050571432054504695732453,1782829525577892162237975369958,25385746407323602491624,2436487257009826217531498338538,4143813095423580395,25962752060549764298589608973474028,273244834714925284021344493,3050356800613450082206221506798,3050424501049698372593137064176,301057360770741099560048881,11463938871864544488547334429127155217555396855,4050661917871631396599383660793,3050424501049698372587767830778,18243686561005654557808087485114705637470836991,37634727000958949562625,276868955662456577206393093,3423140386208717063,37193104124854432078090,3763488853161210035830299433228,20040902584573217726409714872490257,2278081712620871291992487631122,15416493386690639870343116580034838,17525824341162468728607610947967257,261155133526676654541412635,222466703393909317098969373,1246918889252986142212183549543236580022558,74445774203715787254945616538280204575,34241282748907394603297,5709671416650001251754816520731342320740636963,3763492480676610709049088317736,303470489178635823590807850,3723877189608053051911195859244,2227012519653604516969650643044061765900589,35273525729731649313070,299849025120701883803277617,2357317124706043034587751717170,85080895838114635599865756829499791668,2337456890013122232409830594870,85080896432393560500852723380489984311,3109856504005751019983640271160,37634781048553328580921,3050435381382074904257051629883,36749337333015270103356,291376655253133543167793474,32617194543530491058499,164838876416803102332665157564029081925,3423138174298003782,1604558906218305766707298179400,23909790886787887798602,44214974365898902536844484252674918008472383723852,2387032521352242679496432884046,20528215254729396253992505972136272,44214974365894249751705042562472903095274088569172,305895130138592277502957909,297423351251352848142473558,1747775317402065271117677949745274446715230,4120019202840080170391631829344,1339509593156626763700139307633494694173025,93912587309125650587803057245096615294962810886499,3050387024349290319090063022436,203121970107112593835694437,262368634679266714182949222,36306507388855183972712,125627218587289243271293650236764363116,155537363828188413600327572470822213998,297423794045288006176938351,302264220284781517201021296,2228552017806835285576793921906,2228552017807249618943145875827,2476144861367676229619079420276,2228560480287842803958927628661,272040631477986096472168824,2466258269556318346819215956346,2436525943521749829172438276475,301057360662648111432374652,285334240503053958726719870,275661653210286653181663616,285334093019179959473772929,25533266393684369480070,2228552016921805903403476588936,85080490189924980418096507144166087049,1252388661319736990660199938213512211208587,295005647204103770776639884,17687865733289146659803410784459150,74445774203715786664649797383481399699,7871280268180496024175118670146138375515862691435361016239,36749301299813494135217,257528356446190115056556466,33797732162838648166839,291385954159734693022898616,10385831803406085208803622436247993,3723878398533872664338930375099,20609315192253432851066100273519037,459410703171492704633395647,25962752021863400147132925269547456,383169562539881979214369774700025911154196340841585093,2436545286334863663240038783430,34978125583382422362567,19959713518990767974763075358464456,3179184781248305345582339824074,3723878398533602450560311925195,281709381649664939238496717,307104349142302925967628750,2387025270895963620950886193617,217629079942488143663765970,1355847134777367443422545410804162556205523,228514579497248373164874196,310727142590811251520969173,2377133843234203759587235862999,2060175245436675758910058469848,11374741344232818468497021371723740561235909083,36601078573765005842909,243021246520722781740603871,308312391481989175639513568,1034583358044311657611519524814524665928161,253908023169185270478725872963636599267,276871759855834540557343204,3723878398533872664346716019174,33797822254624552360424,276871759909884328860097001,34387757706632512018922,20284826335851861729320266833140203,37634654943364911503852,85080734083975374691255843334925359597,299849023337181873363261934,1306806592800532490596534918935188043864569,15416473566350498960768513977293308,27585225980556892053241351174396413,3882326258719940343936451811839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4436950067544766056355052023100134414314639956499850209336055377464669607446723855370057377940103139404622775549918205543325716108877681868496317248684099744538774579676007772136697205924059841367312310567886945110983381024340520135065131432461164086749229122264889530876132194778713207883551864872427326373412042343999919699234884326293121417586004241274957282333143498873863483687148463304925467746626908960745374392592880397242246560944653672566792506415928306779293687948597493275044005356111126694663066169584589068429130189260076858050707899964183079686195115191400721689442514366484849311199514716138575883338006989426118667131958311908450569460904813253840570389790949787770795762403926840025660285726573165537062906262115514143771724905531202650673943500820997808951645770644033911186201782579586586980984312409060759319213211109171287321822764180978071298481749519635973164166452880439746898634133672739618495526586292044082777808294260585756246471693911907715381035660942193778358917194859699168778341233959008701850709869590542383025029875422879597600310480399595472526127848792189827321793515161136400870157383621965470286831671363657785757836908208561070424243523048841940746988864722065415375528427705750501707475852128250598987102123115497619863289032110472767720681649530323671061091356635307441160363225130359174432877859175943704391499288757846923462926274434727818995945182443988856164606881837341532617195591626271698689294548346973199914064209168906051930185660348594828374350019742753934141393828855023307317979055261197869065276081900469599216487857095800487579230315269788951557580677755235192947425491987897302053037093007712428597378164941177895446736600987136191395654454765575733468150625011668706441453466924920395431938522198432518075020714365182022644855067302673857168512448961421146244910918835734107219701030983251237681382027730576682253192182842588887356103572392933065079770385840446870767599976884371685396173972792297265424654703170664445579325203694396268965761680084456461937852046574783889428973583132449178599050181628216386414003758095759316044898802104676564579406999308753351310802654502210520459526868903122871940292323526798891555327658847385156900113570852067599866091058868997210289944674327171689372098990906074274164996618322928880641483123010848290574273238937246272119806834669696071618559455065645544064666147587119745296836786886512908076753697081127349414896654492658468287134394787264166892019213166742559629846031938604826746992746669944447804270114002604317720016034488401313689079492837101788516549132476465651435717370451338495378648337412820098773738881636424917308691414744643633994566787773377879323832449957299568720972513042158106702707068786605867190504445935743701164727464668223242804351745120681583514308263027552402820931205465934641989470685536178564597393124363982180381641246670422440862795948637181152245528139575369574762195127647218232529282242432844020250533509548166951874180098838543103661678904693117725148759996316647937087581580115582866107196955550194295454165103671998035487947878545986612592975339552279257363646970649467320808567940544697704520529977321974646606264074270435240943320163153934628556376976042510119100360120753504085582237162958540884180565487481712384093622486633713896017453747048944779522022627052260602895409537136640246524352146598796966669754716248390497587112572868311387941277166845205534778829691656913648859309099959004957153718228947100125862068670057457196069085085658543619742058000871137075113467159327873476401282836435998093594306081126333285948874197267446433177283070050378321508445579685639882065803438348045704)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37192960029470452226561,2297888753102746234897924626946,290177469963009358474123779,11062509097488693951017125307846814380531063301,33945143977044304173574,37488324131594596030986,307104349556640688754137613,221259843537527143557634575,281713661888771788001647121,51652612997558112590354,31436639006588096059925,2387032527107626828289685723672,228514579046659712009247257,1604558904890050121407663053338,19960278086147424687326398017051163,442483380261466868974721564,459410703171512495842433565,308303831273890294772242974,295004614078322860752017951,272039746358481350119561760,20041358196073042856597324762585633,297430878387744801109088802,276871021877967608932833827,291385954105702490733386278,459410555597559907776633384,459410703171527889005484587,259946208121428378947197486,279289021235282238562310703,308311652477198167364377138,291384329711228145885452853,264782796915679820830972470,454574999820965605759785527,411053227052551430178740794,1267801733813949090692437678651,1881896165367509754192568359484,2436495720228649453464509323837,2486073775323033812326495164990,164178806342230367819259210992565754431,1881896165367509749794790808128,132938216022349793812399602693749742147,165508034338067274143234313648702626372,1267792054142494204109090363975,159522208010768541617732994885961521736,10304702164990592434862950156376649,8600633083084024112648552952437322,1312287004208619690570958978635682527713867,10385792185696870026159227760056908,33832327020622881016240913838643789,10385792185693475230774514389129806,10385831803403870788840456084298319,1263270388335738587675477683756637178698320,10385831800987052239343518724790865,1399406600569392482941259569198813307345490,9087618921352024811390322480585299,1388518230010332960713868449284855203502676,10385792185695836269885367168309846,84415876746671973370733302711711668823,85080896432395979681468193672747457112,84416120135610186781315010644698667609,84416120006802767036113277992681085530,277154422972770233947747054236986677851,11463938880508502269018927886364332921744923228,213351479175056795790732156204454550109,490041835666744533217854950847330830719583,83085512351595613066579389929799948896,1241490983080968519200789682732888321464929,696981374102783355927101626057038639700578,14317775398827192630992840816747663542198671971,1248192555934793988723529972610682611881254232887859812,1842276036823921285408309910121,276871612173769171545463403,3723878398533908723924691360364,226095842306254599969643117,2268132247813176961412035648110,2436534410725430145565474986609,2228535090779325331316591237747,2387032521352242677289356565108,295011698492797670254877301,15172975706336231232647801678469763,769323143817818720573668619690846674113382444027353915,1225142812666903336395916542168820553227081,2060143812922481788996877982549,308312981777799533271423830,6302313165145168208368849029383498503219744664537577298808,82219369806885551952430649490174469519515274648446,51628745608298448796731481117129094977951651490580837610298281,10385851610443466499399507460266925,51628402230522437117182808990233894683371702907933323567045573,168824288368162942723063004637239712711,215325433732805737563630036126583280277447905318875929363678108694807657061331,51628402323310984131119830494432720233888625644506768787381247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11985935787234831387717509915988829828491432811726883462755574773433161082543124717710218283092893823026523504066807773107206007216061692182989345120695499553325236818061017883379911640848791913468366598556161915916943229965978440742401896703158537608990657113273669460069363757687075074899745746684196384341134733511845124020803674474419483524839632044965547250766169583684331573907340720944608530496528072300429091974127292367056315036446375203476929258600264542706630511886070332806674256455969588881263617784152440528517292210160579620932663657237060335561658943051595520100986177266587965486915897548060918833862494578260145666624146521566543587799132799388377586272260071385559901114196204013868861048920072019933987519822369934577217733608936641539756347500799051547022765669154345876870074780447988605145623801744351568839828801085872026836296180436979925194370355108906928670057537926686993932374683273693492789206953029975318551136592920955868623839464171764796601013402276046011340981430582682668326313014625783499963083189952868900699356678700516968365281742598527291721801603638797582819466575637640175787126906834662027953167043197985561109424965587930794489308079360324365595857724354031529645982359139212409620092066689477766892292714231657731108336523903894900949096589045247037411674161687181895503912230337094257568751074355878589222913997331674287180826542501967375217946165701434518784792491359332889259627931914361356276986761256686266107488195334814613414946259516481259514415298457963936188029710183277449414922623767403410905961670152982676065735845010926221991062283383036484928080581250825965154189937623684418370956493602387454536160625593527800034106718233156843596178095772056186829683999231451881133303651818810700038831198329332146994820846200003082303595760365285939427021871477197868168320042699949869202105741399434190980233271313496630770402575465214364138349684636403922976228441392441190611681099288377943946616600061047165214950644496204375365908116113734228055576681868365844376921219829644521949256450117852150940951290366411291527805011254862630553951945299928180911574539814121167718359612836879986957873987364277241060875025987172355110714043404809260700466120670885428082012479148606714491742079709225100969038697801977090626663774206541466019855358278551529896679079634493174772198289949412589232718535281164681282112304593209609002274664783454466699635259164330191789707123731810048195068029961806522526317416139293366550933701766231115717845904711727552514129907482557642671408927022780552687899507088879555560105166415741111538983660458244384720304278200180155955947348175265864045016086420985781675705063504974528370419779504772151219576957529163237611325484918077986572700592161037016937817587976981730544792503110763323061950948955192622547978124803113468096025479696452718863029332623191956259319449274864359090122979850503768953965585447032385095832541052725021916315150063957799824068568632567647097280431716659546577834401209768964530158755878691594455360812339983350111044443948685830713679301426862525536890715051792800044438367294058743449770519992933445763863052652162529919172016256178074404563227976357045683426621767927767742147364842345338774228700205097306167838998)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696982703574187846202461666431055875578972,307104351141907755173977182,272040189134397693611646049,93911516579318921016999292037069769387957965036643,16552139934422512410727821809163364,290167582454021683920018533,2228535090779487476296339364966,37340497948865331534951,10259567954076958505603397218032326321330068585,280504588657422124186737770,25962752021863695295038106232691821,299839283726515924628970607,379621450422038109479050354,2436487257009934310518014188660,156867889997223168094144632985731603575,296213834703536110908841081,307102431437614166920010878,1328615239042711351136616988286623524199553,144236167139355567821764193569286790276,475121129304775871720660101,37340209683300512242823,1842265156787323341012868406408,36601583168240442186891,285340734711847580704873612,26566410217580742483086,2387025266911683102404143881359,276871169560024181851692176,142243623358559036933178856410859838612,25962752096817538851017276697386135,2386996251363792715008245800088,3050424501787622185336264334490,275666375576769522827926684,36601583203424814275745,25680894486230087539878,290167877601926863272844455,14848496748621188207568290476596393,2416750342639168027689717210283,291385954105731089848114349,1372180684819442497272825114518492808092846,2971186667866800910915966475441,10526975420052253046024065542776621261952785588,310730685662932197788753078,297422760703314519340653752,165508845664166816708965192033545100474,225993748123297664182642430146966756540,2297839181240535336186712071357,279289021235262444668558527,3050356800613450073411470662849,3050424501049698372592063323331,483584496656866072398339268,74445774203719413442108641271005519045,276871759909884336914472134,25962752021863695240961919449341128,3842681952546502449131768650955,691534196964384000777236258740192720133330,276871169560024183193869523,162184639830051325739460424228714716372,85080896392761338715544414417597963479,302259202175839142352952536,253902021709162212166835417,291385953727318742602652891,307093872184388361979370717,36601366995458328403170,1355806588373904636289139329727618647727332,301049538324314381729176806,3723878398533872686337485446376,28883300214535330769677722660805866,307088411101245885639859435,191033303629931729860304109,3723878398533530359980925164782,310731275904547628358966511,155538175223607763400414897693747191025,2436495720228649482054496197876,284124281611710407660215542,2456268905473147156973986553079,1350402613011954167763103355187189065227517,849412585440368900802466848523251121003774,3892272080959114297225393609983,4040824896299801541337764732163,3971500254099820245943413775620,4011114335356952414740185750789,3852658010328423739553097850118,3892272091585555908349869825287,4050728405987642972412481510664,3931886162216246466022165585161,32128881893141095034789059252591882,117292464925288271272839993879268486031638643547403,10225277227665946044080553315873211386386178031136381541644,466978642334430076553166445488342163859895249619066126,18243686587591431418082624043614464056018279695,849415244220879029128342661379044401093904,33183567182852490835319899040193809,18243686587591431824131793075525755283320282387,57003961191643238010352852157888464634633917701396,103688871290144790111308341024348052759,849415245194553544443146553105021904559384,6958513139126598181903083223097701277492256025,295009779797226828402892060,6958524029490594052434101684971610074817699102,2436487257009934314915255262495,56377825827973983313184,299840317266700586930937123,218841106670827722264288549,3525799527258447132141183704358,37634654943360616013095,227304768017763045266857256,2476177510334664025948669975851,996465749962644021962737251069021739818288,10526975425369165019254164976634620072929664308,14848506667860637198618251117600056,19959772942531243344146863953222969,285334240503053924632272186,6958491356401762521767549457091928376370994491,152372072667166681475354252416201891941601848761665,760349525727301224541858908696521229778240728164343115,297423351251339651318586700,2416686261453242200233012403533,19878583880573357099700322149080403,3179183572322215534766731337045,706453362241660762742220062002843384289192941122886998,1822460534305670535827316448599,2386991416988733892787251748185,2416724952245188803124070227290,849411252804551926388766871377462176128350,4040782583748739252703300099424,16815458862395420647613830927671497452791635306,14605048427976389699159347281403244,1822468996195931855299094814061,1312271049091154754894178213048485594144111,1682441102953482770619957652218176937106812,950852806093569372071737761151,2129479336930903436314551295361,31879288760580645821827,769323143817780600971258200376138031563454053744123268,2921727090159376161704480218501,296219591114641966700993927,302264663042668083249225096,2416677798529620899475105619339,1001911597629351625514011511204796125027727,31436566948994058132882,1792741509553738363145053379991,301057360662522765765615000,165508034338052759654557145047929593242,2297839180797813474023931682203,516750301938973870806373122228389244585609308168749500632597208487,229721881895335532666101161,849427873185061764154382066808130265226668,297428959638095574791593389,37635645818847963880878,20284291498607521620078488072297904,3297028567968914865,2228560480287986919146734951859,3825492039561880499452253962452067051686267471092315790773,93181167353740784086669453788118599968757421841849,257527913670236370182446525,31338430788106637799865831270583525347967152234863884853517774,308311210656097713647492559,696981374021653717518250292483452143017425,1034566075889628501795970673167860230921686,304685908125993219816988120,304685907621590061551492570,304675872592813963555413468,304675872881044339707125214,224886768786349069925391840,26566338219360332324322,1604554069186609381551642025443,17282643431280419404746526927560165,124297503803767901444785423395356286440,1034583358044182888875039205315205367995881,849415244707825236393961784258111598370283,91352327634603354250648010550761300794655812492780,69429535443916033800614049841577928895398331424237,90986952208937075152320577257858628452220400442862,10348798153470803336896312509472634240458694128,16633289379877747658523402899955185,156867727846897155285223456461086924277,36749301304219057397238,15416453767772203485967539201744378,506846741791300812164311140223227387155648060878622560168144215550,303467980349412797192117759]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 205980410923868547160655096932274414201243226811834215482288054825463587463307900481040247302509805958395382696448527022655344037241695183734914785356530831561029263196762919233924499426826966081058536734144291104655036232030754896122691763359731619100538836630217503145131089468186417810167665452600504996362734989864650719158036475704148364924823232071054336225340207773405438226579806108416356931309425171448096656291334302600497844614465821208796414311564434822299884327255977294460219321921131230925557889998062061294575367070554561806280692480780470850768822567808887166832191778691417569076596904229837747445402192173936744040690426531324918784693943026991418869902394974064692853480127708227483980839281832163501022390199001643836783324290812587826596708722068297175797301380832776524882181791885737816727613540669486766819317100513297285076168984774417415545537419580463324583602350146636811079318323050505039013772693251853195497918862401840816502150139645169771717047575144729756737739181818552816775062572998030148302666755184685251839255538887947782047542991569181495482800254084979419377436709846532245472317288713114072645810352994130858190638685106429933370879593413099431915561784392351984347779044832792535645431520804038315475463442825927951125351405271022805367039772146476280780886034496229883543945307278607999388236228721378673131973379422128098786557089837846467277592840762280957883189831985071322661170217149471300403902429413621766479474271282484224241475361301188315885001099753008698016037195051298155738164017317044393324045972195799461505294319620034722318164227604694185000137343378778344594242152998874500128483423046976415964843400450714723647657781603813255833861805558053675125090083038090403268620389328914379390295264780710860728939558527878784136147770642572386902495222420424112598483203425316686018848683691301979384833661191483981270223329686677565852935943725108839395846527508236078348038636604779239633418684746833197250298335815384165105947906956213034987751833714343506759491663140552099144530244339387984585664257439143023093578355851801862022971375654265367043719492950717983927505327479931278914676075857300481200124198876751363842604608541462150057128784065455425827262918185260036814901215919330913371506276808463316887228904548843577332836398817285690819606418020006178378554199821814042344051093228783297598207462201236811551721177293416773259972869959563564591022787206284330116763725459813956815004029281041229815113347534238843711084568891278530045226537963616614290374731372205637131545640108565185944984426868961009041952581484912838278348185782629669718658665196314532659596384353011590063221353111512004590065984618416899684906857175881556740055721284658158325962424759457167092761559071467498301068042882228541161433073380872025531269022851559057017387813705328625910747689607808853674442564656239177450381115956140852714856267841127619137301006656367460995502762201776302837956870446064856298959911242343062763793288470657028353262585843572059469922673240647270948246772658291490258450513769384308278369029965571056095711147966220574409218638074167584040878103169691833324953278360629851262823546494676978491910317403617223452088973380202019183862731482518218537576984445107565736294061027752985524799139300708976917122266397103687379516925289222953795649258644805135798553850999047374710163496265735467691023825512592448625356248221653780317696749379571424464675741336417580737411564985259891982919959156379875647707216078249479805441873179733638528832989813508009839754424527241409850941317356775232974749469475892042026203063572171036208829568603898855712325100523342654145555952168496973)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [299841054757941240663940609,299836627539363550102167043,299838398498852220257050117,20121962888672446874397580663234054,1355848464654430051053541569529105785691655,297422908529473087269969426,20121943073168304481256468979162644,31436548934595548847650,3825492040294727893093928476017744974628284499389768932915,2456268906358843221427883908704,88063681319883716211778064661058449545433199812194,89893100656949148249556855375071267834986821983844,6302361061478298633235280278419446212157468194932901420658,763345238931160908755139966327694711092182888653659790,162180501713343728914594683305178570383,30992789678531565876379096182628082,119643664167198542144688481600547987188,1252388663348007665213530046465288491114230,299849171703789975072710409,6228816243121226863909629223116287410403103902066188361500,86239034538306042038014654771607038623857062584096,4107749086650343202,996465749881514383550198154024733618609955,2456276161389500435099696275236,304685907909820437703204646,93912007375388360600120706882615815987138466291496,1742414544708890681414017436585549544431403,27451998048306876817197,1634276720863646549063301472046,37487135018548069375792,217629671319180007539875633,4107678717906165555,5709682307680071572554312752280462412087303988,307094609675629017053273910,24015472387221949565587707439226679,307091953200501355758264120,736402453838490677863846527383046703075119825670774601,2436488466673281339729984233291,301050128710209930880229196,275659882106533243115151182,310730685608737269653315409,1248202786580315679209051918441554124314705799506239314,10304702164983951516895837552582490,1383027183804109728414181303847047153000284,15173054946590217608693901331046238,272039745962226158515560289,3783299521305122723869572931427,10750244244124115613545492433071956251523293029,139218781199998666204364634943507388860629688000371,1140480255590481630351336798481887972073586934232653684,5149968554477755768346564924052662238060864040598127668312204087533436,210377887847369659181309822,1742369350957033994274338707145500012715905,2292293569202285327882115509063844910473094,6958491358395361057160304187082307336793104263,11463808164222122660607503053509540095061794697,93181791861713978119523921670861170787634744532883,249905167870109046894199469206601998228,696982703574217560394166525173456816283546,528238301330901232846519126872125118395405420268477528930356436894,5837251395519534929835714535455787231332526769274773500606870610386858,11151407181958417266929642121435045386634796973,257528799204034895367741360,3825483055347323281070230066113280890452743019013804859316,422944090363787609209120049232281089905143216799959417235090317239,3464757988260148094642207703343316056875324844864114610317559354761163,257528356446190115055902668,28383297439827133191299982751305322353571659378555515406807491836616908752,209169109764037318189916113,51024108397262505091727256378636129757087843464177052990447580,257528208872217734170648541,1312278359033765847422600298639397885878242,127827493514891378224146447974997395419904607953301041245873753702845256499390477773873138,1713513347186993917326355472371,127827007810614853235937535573977974337397816838544883117988460257116394890786974986969076,4660929030706096630794865178963155892473159464312639949793057785767127156260055958149752863788849203750969343]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9591212677677239223831523410465494454246198191389609585117594716962299402335736458109515975008881501441685717804810746109096791255703053561134404319542781711617336152976439653895895482480709671356859790671810542011120446765826158095231402813074394934001045110196669086980707591654823740171935826004289696755394808654228273587623648091010953313546061157102160323233799611487335250593703134168085162171457008623757054121778862907533362737906191313626856659520021259071278361479225618469986760505816693372062628351373846701027848120953504348391802437593905019841476838802858942349037166703165686183190831085823486165201761509818409205018313129506384668393935180183100042380504795714531151287549821527632574776509740332400529881453841595809016097652509442489112820659178720681588298011575377812849325732910028480013074361687981449004369055988648612530875345947909953499468967025264214831000927379904105611225086619547056984393606610758944434818557742428117135770311978708042183224331734359876388528795578336024383713077512741683935737439994305986306050192972029492700476654144996467779186576832599594071008355746677035001717697499486733700657410200846930626750191342757965439704766119072275338392489869059326330518860442907562007133273451331494421494435575540224300704731753335299822911792143804644536940258929639288741162354953364943431694623564874206147744471165387401374400943412386155695881607669710295434473217076804820374612668569262118919775633975492026998523130507541145616612471331504380302572774600275217367764675050573964073461349998998584531031040775144810852887558185826380417225077314554836113092881248688970447195113535178415698522312809211301067724079852523254279022631560349569295783383036201282128416425731251902838433947175185522427791878147141088202052035164273066529658545551856137845603373708954990387449050273013622889572932719576224200410805226548299843613317512597316171905579349453695318386500859369442958647367527794276447812090333173152118500294492743365330835170287004725081907561777966827441192893193855840812558467609962540363837724187244632563039512936990613697612063957610227315282896983276470436641134129605925591165817381704003106478057627984163540955969793722942665102189383647677080337827201359637601762803558969914787302524807669404920181828155949394361393624698824258018405007928650484785032420926784362914314611663446205588515487327149301245156246665277276861001900089602266222903359695780894856973576623819993732848646087177709339976641952458165238837635844682550234536292836871598276764341886164136021568894413603096376226297109793870862681343603712402352714330429719934137855950427718109223917657746860349099973430390203727220768302765491449385515855900142974738651649893243322496952983841605587080606813263322687349775006640144156228361666232761511878962684120146033462965371161874149634639724853379637062206826263619317779281283156796833176101518330400354239584319168448882245164297010685873569352571543321531963529228521536366413649802527820496931472207826681801445068277882464625359686748330674522333465303262104226685111229515854900876805902535427179515895891440499426526)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [49419132132894111096661358839899395275119879180593339476877511,93912497991776746585599432164971449635271584129231,75533640685176938608159176955201970414494069156806808572207362,302259054529800367040471311,1252388664727449218466307635135973992309008,6302328130921934438697124651611922784294236926525381157160,297423793973223808626893098,20122586822542685313593388487680300,1285030514997267405938261805278634118619444,72450228210301701258760147431847207227,127826400607975125147793920478231358179047469914844264662501872392141095483783170531041628,297422760919513692418056541,422945697547064091504613536839060736684083263397660573502970667395,310727142590802455427948932,256724425065221414460424085762111133693254093450148122378539770247,2467123115283533921847986571051958657430052628004800419814084881162639,75529913572210645113671643266441636129080784672445159966908816,10437935793404823669523213220000890004599349673,1350403942564537838235371818403174439133611,422945697547064091504613536839060736684083263397660573496528085469,1904778084766484597107653125132782421128732370767392241486182168254673494186172915,721430101251594436267200171542796993240236085956452852,4422393973732167710169494351909706352513386349831804001093772927421715828202889095106847213324681667031212543]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28353207621022452516575861268205716742822356993507240559236951407346869327083384966996602147555396750462277941582167989612875474638578177569581497224728742736992406221430421229567180144495401222671221799085748112806913100683362266502365998112229140759466560988027312532781218689735703403576721939053644695152388755075000414181511531075261514698560972677060190897998224971017242501180597381725919276782288738762216224354728902655318952953065736652834084655242444904025929197475320706662730964696748702066091705367717639881864375928337457823446298115473762851620070612644354848352112726974996563432436396267305054173415372219778608442528711272861462848580015100190502000142876606273682353847616717644052907145880663033727255331081724036633576696160679501671171164734484727836537266461243311410571349414159573359831408919418637914804411198132787115032095250837500156016314637218412362345420323706647741586196795810538678762911430072257799588438504533549518739348514479165472461353326579740065737110248584087998037060851534164189061736307745869434085816262842696477680916638597914310460583144190358075760203564713614062118738609494372727710736025588528886795154487335453215071993647960112486050748442626892857293098382748873109632197008769713986738255570784455801961125223476869717377117099814924681448726109098856581222362770086980516490349378159509667650523169373910879789081518464747431913379874521844355933977561786227687282642177628303380159408130933424599597810703851830619807819214473611806596487390062787506050067790615335270314675863088687148306443873328579367785513325287968782828274498417310994319125984062097089478461096187770066334860444206779260380754200783784342757398476113567852064258570312186549056536854360639396094246633864589147878895596697820897687475017678485402489693529911663881012470760383133599425530094286888017164015662424737432096427473902533962449167645702815871193318278652299883842194438037626797255860216279297340167539704372151968857691258812884617673889120368404170677140130293489591896834706457738471188960316853960145726809799276598839390062282385892403357940334602797635542318970756214278480512906854707363529476701130729502874958682812856475943988634825737120982190272176095752392376236240840052721997423137715313769204175747170263570942416689130246835840081681165296281973158145492610440670747442748723079854071972667764214924831010686371019427357742122254487507247998582225700357141852752912626600079126466735299596077366085758914789903509259512018352458430386169073768879338237067000231540050247056058422436132907135891956029741498237112150178256098468194814665315282612936590334463983060393423638498041333005830883558415897285155508306727327002072418295855599164811057343027962237615299391725475598518432747503529804255457467860768174401458740311009357928392064223883875501285635781738270232251892825790429448004399144880460403510119348454012)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [31338430794094410944875973737767286659651998662396132132266577,466979008825040026677786605558324281185314102087393885,11463868087815961987319422226881813474991547251,132937647976213471802631396047627101045,155537363788538061616839482492243026807,88065509986432519751597195545861004647691604337532,31436512846421143692157,152368504221229941309698719303516429405370747921279,33207976850400554951552,35126762546024131371905,93911516726326886026619106391304401814351669764994,31731696813386354172803,27747164064665387049860,26714002272551601185669,33208012896797813875590,36750166096499361031047,34831578539479455081352,151133585719689195734475657,272037974948632716422620042,188615009359097020036293515,17363723554511601188132184617001868,221258367852090647583957901,259946060457416992473523086,295004613916182279050863503,20203617472906831012519182473241488,160191284693422927431077164956466946961,1267801733813949064304158614418,154207811066227980487726107126255199123,170826001046068418327790474755711050644,1257893373811242338514801828757,2456291879048811208123413734294,2456294297933648278081895179159,1881891329073755308344841184152,10385802025136883935279261779665817,10304672454427731124352693495112602,10385851615280202633383372511421339,10304702149267915897954249730958236,10385831787685474004658636735685533,1399406600569848070265815528536964422575006,1252388666269159973828392071464449330783135,10385851610444499300870662751724448,9817716331555491848114816317957025,85080409446521439331226377345578443682,84416120105873029470470410794578518947,1372160081785507831076795105509058462753700,57004139701048007343242416717052911707313118847911,93911516579318921016999292038250955587190214501288,1125538955407991090538489326598135263804447625459213225,628658270810269925958467859510202349334260182915650054135846151082,1257893376467573485131124581323,33797804233626825139149,14168810935221840749519,14686207776951201360234200389526481,18256159472128042125131809941234643,155537363788557405020519543033614443477,10385831803403871311273408169550807,164844068971185809575949916491965309912,466979008735815253851798642733446303126499634337489882,466979008557392943422764766204135877697521478212461532,297428516934256595875505117,2684042602616583148923848369118,308311063262366074879845365,51628966287656333172500317055858494433437044099987218264630263,10749993766391024086415186473684822071884784633,1260230946304407103480140920781267906895938368619881466,2545513032424336043826134098939,11463971548945603791223351654129248857957999614,93912854890848102463384089783021138013389786457087]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 154824482632414660315209025524038207874666428833030086145291899698266645529385245778894546196882465862320765830555965959898938852221357631030968094118290031529124853006717514068617046805775312750742282870189203749141273436037814776471793182212687666784209321523730689310944147411142239131059365421131278509324654014780906975271472305690175889281110232558861735646841706307500943817560035323740582282222466654093518526537764051042682208066834905612670405854075224451142534419849329657718065480134121070999840010569739445628967996496740126337160980260591473333270941407169866459025204232442619654868796010224521444710873714150767302676591107767868685927975442878974165814663629975177134090180677922769113018980213769019608561237811628816969990262136621728883256858605171301787650123843431091005241281292556933132634249966265146115092260848776887296618953069643387647731798593530066341806975323488945775390064806405568284478000890930680848472392552869152405164391385307792875303816988231692129765200183575324203933608493891227350330884915398164060510175100478112567071422955089742327452726798623078031202831624592456904191751406148260009981937194719618343325985536166101091372191378586580178933830084665912191528116713031152335101114360302908825415070869763076187388802380292365108304247960353525655329915207558071066256795796387166798160833085263584814526034005116111581380146330568422005742616588145871689689366389678782887085399631004056032238307209770914321904032663873795178391552954329804589659204504833217058739623718767753210599710224617844753887654803453309779768687999831250770744594588685425815741981245474929160433166240977605041690935126587228270567800344234901127736289587675370071105764690716908627121098034976629058146160775576068487993230693458201233135559059934738871569489194274476368177455800548994209195617678134473086200018843765058986027908604010291760285867954251751093458253196799168311862295907527089353188614927550847337876734102091721556288839928762031610969982775479118073490606244108393178828433609252685048998556974763651214067827905603988928001237359637410819034489935799702674980439087724866991105245371254412295712397236102761805172182611960158821858691440899934989429034018415033835941926390382064471905663412951604205386516846301068556040493965034303639797327396461797135196149946797446033366420036958704623689033348992289273455445872788003747389670663557071974906988084463451010229617592982898374146240658858708340351571807715269003554440660385168956620750353252712928128602319799823198883008159514518114021997044295990453826640751916930356917011814259268689506242039505198263490631287271547797378107885468099621441884699660361260460091633829661852249939327064393896560122940927932881376818949482413951997091990145212386875693705815741984390190880421338207944258800714304970993714953840038511560130181029677203341453196923989244665331581885415163103147525122056001577986178087527910294916742068598831494169556152742580048759802993738982016522996965555697380404444043811414411503539214221242252429107598507070123535145333606761455065191547889780784)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [14273859984150546404214073169727149656487240717,137392484038066351013361660664827753250311384212560,3464771154707406148313810933817865676428480805305441189154211549291615,307093723817714255209833570,2466273990020326973540907394212,5149968548853448087524768800466336656951495453456585930833270789055668,298637885547795384210629894,626962950462492773579693691499985039325782430664754841797974500640,88063681319885046007711031458710537396011471349055,76734430544409790058003468433990717315016251138179983305024833,4468072241212073302,769323143817780599642435882498693757503852821762418127,23131806277053304269950975628426934578375266431228470386561995583423334648640011380205,301058835699517911549027822,2476177510334555939558418130415,20690514090020866305029631798715888,85080734083975371001907028593015399921,10385851610445533183256310442141172,760352083399484919119240203273291500051993490432861695]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5792118981926154383037765542358771945113658855918163264354728577150513143065351006942916606856239576055035869504979872502153435907623654723379207842624857670139693740888962537310158396338524484786499219427142014095451404297153018161873061662676202874828061396293713782318808542053687087707788744246166634193654249932023864366541162627637977455149767405937410823695285193042716597192194073486581446189203645958137158216699765801494932614258640237974028377901936683853141661082425451021432282936769135337482939377253678293364085733200503462366758579233012999686880146037711330432712989229639441991460665949308369739007074717295222257752730642970735661510054909526143051755744583896709462701372647097535892479829344908555311122308918770962457143054934408323492663101853933864700478197116681495129836862522455766715883379150860654057938694080917027635230308139703810445257770920685396102658042684195521681147684843023168222575818080280265438450411477348286441069623585759970457108261737566463436941192412007684653468969955538716248276067557310665541627550483571988765319985657595301910603278217187157017732901658270289938958724294907475115032792254910888584800097005383242542111103012988397963619680093415946791359112502844741840928855223951383958899509028149813090672921872414859319719617589796516324180675011505355770462186452851049323777802187435063410936687356150434440916584682446346399066624052093626858159706886134990658212464323419530988442448951573082705377872720271557271460500549582085925806012049935031904062827288383158879016563016606072205156352603057163157131237728847229652602784017617956492726165871059896856056029147955061887045227617683321508590970363543315352749632554610170785296405162652707304594609584450065524102566551223242914571603044960014059593035493656093805209569241611746268272599043899590772884430589804599066042866107346715987856044144551226085995729333085067221902763040066191904077802462095771950506409770740074128079044060171625156555567659599175925499595646426412172538319717714636888967691558585660617310054296054781491682336400584382511143587619916106961560208303675485619409977365983629053455672643231519884245530318520052801854019075914135606090053137807504140229665909615003415123232109932504838983327574656426976831872596241341697704049543081362824468643506393994429315113196167335796457200195326904379349798397378472173941381405681268854285976101361272886119116550188480691090663814094544679938673933545194699712824421849616275038529760723193327890514002277586082656310933998285792447756653780758670416697516913675066697571964026412736569579883052795641723260191178215613402637700859460363937173036884642034085877285192189809495341718052955262243398590344023608003370175518235660660477675390951149365169298658108725159140302911964978772207275959512451690444943459664372386635159874442817528963409479682746001435337225518190564)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [264781763735840319162918404,20447046011898444968406301624444517,1267801731894731082500184090215,93911516579318920854740015204904926944594748122981,290164629966060217620408300,93911516579318921422786137022904147070610305853422,93911516579320915508168729640533547868567741802479,155536227834967902260212982032114788337,769333742202563393303801083452672856815198520463992827,6302343096698700734374237204476860418071636877017439152127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 786027926435892444354771359102853421704293595623063221883128463562366740698113645062742346147199443792278203286637728078346390223232773062016361619981867250990669217975555730708934493237957919183351010552630919603093076990159331027589692745307696383769653233856999460425660269468172514279314971089227718386909286980470131531722494218408987971105566279584536140721912904157156895673160036068424093337500239535336925075539703329120453020519637332572779776878531834297938932125129676602031017234428968522209832547632195933545905922414605627656998404654051236873383598868006889783817643073904901380103711239319696822018873594654656404986564423075106918059169856395969910991298515209152680166192717233416626169893677390024800168737133298982814672080568038995914938417861889897608311720707313159083334543240926610353731325089065734054788465362631070537973439591954724700399051518632980474866407994598585279955680242418689368344886402924326524138463940512147329793483296756891402351471987525590046404964035390291139960836254821962019783733021191422194452045928769486543655496341793291688548054171711451258739512552399068370574881364347179671952332599651456714308709536910692794398629411364440213436072945497918945109094066060984348365695341303665643062377497888828406161191494120689563028457685857473292824244766819389227175991514676358295624885765358712239038500949821048957663102373246977666606254350529151723289941005498900624217997854858728554151372812659189435673092687368802349768528044305390388085372136922315565409319207314253996801565140575843328652632773141796658955282396312215995390670950222120423837096479872672832979818591504356107119709073119763769426929476402487189882902353777811145175631076924551635682380860257375980904532911798978496739317207866219869944485410268832927262275817739557426663438421459425136255750592691507160490178574544363480748756165069786951225125116578115553030529354829521594136405246556956856965997253821874017562162157737555029606997271479514908472384283292535959762064383859936267483727036339546596556242782797286049859749026312649715073746199128328897140171123544842154762311635081082708846042251387095675966278435220130075355508708915685003460293858421533503596731064261838360057630282439447851914837377735359395121710728898107549283692575343108973448797506504257144017965134363101144931306165355349582251071795016958062458754285977650527005644388989776117571003133763205309869827645381343513117210475777073096970381022847003029517194345521487083291287138578440367046265100155838019726548283595957183771705611676137207209870766478809881695244866285501941136693821281667781664348452268362896353170266567790592179752170947680088655115096229043655865624934876571856006694614246015847094269276709154027233158864225457485492456593284283486242975579903523263614134074169657142385192360352324415376328004095427490637864)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [137394891865125884497274740730019851660523482163288,276871759891869938404862041,3109852884902137712962876287066,1399390646507127893786728608652735036663899,164844231250270890557362369942523750495,286547594045645034651265120,10214906550055186771388298875698439845550368868,210377886208041803706738791,207960034568812545357260906,20852783346543937684947298684774520,2466271570397674122256652740765,6302331124077287692376330543249447377604415385958137866442,276871759909884330202278091,11106794799866996250245431368944161176700201172,20447016290455841378974566117943510,295005647204103772118821079,295005056854223827994552537,2367221859996695764190116358363,167502200929530090801243688399400020188,276875449258699078823487709,259947093583189105867466974,3464767862091255381928121154490729274901876349340754090707505738819832,199392962369014254456686341409119447301,1904776275625558699813605243279933157302263918393846045321513934414292709681277233,422945295297502811940565056722205255028171107199716970423672252755,1663987281216199845492444408156,18580479937245705474918382355392862,1372176035442074700882658120015388145297760,3464767862894430066137450953350869868859528651006625410649594950199659,3464767859077143035417108944668308772747574717146010153696442759129467,222469359995307095705201021,6302331124077287692390952294899021548740915511847459629530,2466253435476623642149627144671,217632033277264906562972128,15603816078659424720737585415681642928987520420594182156097357306987861081874049673727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5128029874127050061073312084031450445759114683338405523203338221280243376121961457189736626628006268853665394735601644708365099977677405532367409335995307914178563675347941824882017878384551493455958654823812446555542744807411918673650120844266169334961130316038156889581851015565104367021494710496371645501860307683756019179897343441229087083499082743051019784322721035175303134415843444920869383426777471519535045264159892073217423624515005774971829344343451526565819011197169335256798552727883649892213486708946849446994294897797109222401794150921037862191686655135795109183270485324803951537471967246727200633615860302036002385574507042000631314120295641147175305728281800301978111725429631903159346509101011382961538210303880409762370424103237088500881839748165491569819550225542980435153921830178893821832365231389902132654463304528473047095731659752347946192495902592463983829437165118457461043083453665143732678661739673036079362296340410537715005630140335032751813682674041218841792260175107119947341110421643294248531325477474027050787696713507590716633157848357242056875217625276476845654918665317375468921320583756888183929058812447334990953414841114148307596687330137992408595604732532206011697444239909817668121457818804102547788820229347277293504249931555833693637876313212721255067296605876191923665049718571371989325748895676394989434918419569145922307505741223403934484028886129450616742832757718863194149704163578288410044018415836856485554167320254366124980440478732217897844074951470170552938146484633851236408983638770784911912847192046041072174006138089368569303044818432160294324971951851456575704410054262534754157346373105888001367434309840509796233107361784592825665714219645526025680224441126474280453601518679931681977684057233691659512392687550706812033025252472545979418365057382715355860580469497532462558506326400298746881696089586917748813182455070532553307273991719419740626464646344744974494264126900448699598581199465194330241864441344818946465250830680479739660619824236500454993535685103479999848715533664687518819951648295461217779913944245218209503140030744052110367741493914183910562734021007991334274041423919867099194217112727233079836182808423986863756184303714020309325508962419114872128413778923925848450981630826193060568352681563318955764338984467045695433395374110600463421282004643956704451768293716657682797064558033934839935582276731412899089988889861825516665265005129619367756237608004913021467389442263194898131647067719277116235009268649374928094774000305365886005759793695373420736586185463751173341772266721954778236911114067229653620478973922077469903203821544600767194814550196998720829417285952933487018943760634613071827663174824584203416794143208314663331289559674351493985432565033898266224579586894015731434299827401770561564655596992894819264548041428735571791007178404122189869522106191417843452561044503371359849545402861554486363124800370657424104608514087802513586837188402082742760)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30911660040108546434440618560203273,11240904170040872927755462138354692151061555732,2297893584083135722607916264124,422945295910599804606098058526506697705499778666753422699352959677,224886768498118693773683415,15603867956232924359815144927964020219808207997926898995278007987812646513651917662970,15416493386689754300513593473182461,24339485793635942417332289520446206,51629064367370948634005081258464992621752811486795545826962227,167498306201748623884525999875978079028,1312271049172284393308785020851666335705911,166168672528053819742415013560416152376,16227740231471371069657152834382662,149553079191819872775490958657376365389,93911516579318919718895363212691075233063036136372,19797731541939723078021076520545205,257528946796050267701947319,24339961226687048228242968230931386,422944692793914705753806052102251251099074535054745637662938246085,257528356446190116398083014,290166991869980949062921200,769331914299502775470754122396511618476225982291127283,104176394125668694382927318767933274572950303613089303596230073672970864800333868643238575829149101055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 110271005687175988410617183970238376820705971938699507617151475523737148494771139876094037295151844868693124943207099176154835980329164945791435206150391311316486845486788532534583341326413246348464282117314437322372267497158388996021005717381018653596816642681397291299941476442660038178032149554063102471597391141456590433116670598758240735470751256267164358160667302519054880893147367811691532194304335950461093232891371888409067269922597938129641242988787713226091964626211431755803088629744422241694692925937051683915955856672435871218809730400068351719934420756602630590964506186308820696248963987655571042827962268126982511623229015730554265440903127496357058795001161119899588744212468180919714040001664149168757475198049743145041251083012311094657885851829532282140077905812387202097097814623341653133768346346068228462424113689923145654396159723631600189449235103755738240192458640211477931993370051212382907192481083829028551317409030056528146336832668014166731643637073757647794445913928936981560046181734125637506824292357035105273630799557936159007545089095629500538638530083051185978182944447680667065626327516293314924168036619095002602639137315200583525280058454553062812857043740995661270135533884014662801201665587339592252780564671193446204623131053167281377239104232895981118890660414612821480829536810403063347248364768352376440852481243029707623073798406882284684000271562787235172693989417069961685757998755424449995352341210752739524550454825106518950659662131646681938986784678472494911313731751257154037053226490545870024101603664033797643279692793943202506174601573811016634084776115036698957030393293665532785063259440153145291952565378723214382388413670906735991235797558026757376477884446378208391372242115074680555625843166221325484258098909755466344968059952889076590231679623899624393199989724201907467472205913186846303246780355900713492269763899002417929549769501989902601625251599178167383728214874107377062801881818387058272972522291571715601438732297784524227653330883570697503972805468188082619872526808285278029152300867811431890481409213518356575972730793983702408253378599064118642661450061965198881085541069591390779201514941065775183568408469317540484846601761197522567897578333890060846933233320488513330360554166793514808859702572036741450043174033590801591051608852377640309585392061331771724355923015530814329119529212899881492829852520844327246524785158694922339611351871162397972605572074745881665592774684008886373601342516842982923529514512960091718003426089720686130179235185251950832177125489505512543297452589218906307818402092724749554854919093981059845783263330142314003899064357499614167704131827184610654303045041545066910571760025643355955861027266580135500783762075923989560930465393969182448166354638728376954262534099951196732276685002042646115536838074994767687738999589524844882456630917639361586511979414585944025685047793154190019873469560136806730885388556384543773297085)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416730996874286876269943761960,304676020473101509591968852,152879475506377606607457650665195449441,2387028896198043255503705386099,222469359995293901565766772,1399390646507127876861323619453266903837817,422945898561406259035159830229758430510285618368675743156541467770,307093872112330767941446786,252573441607618231214372233678394141827,5709671416650001251754816520731342321277643908,28383014287976490353478235612833819492450625141865318228899067378141113479,2228553225847589487036609440904,19797929608717460338546900405562508,2387025266911773189790659456141,37191879022579613084815,17228484527180135032897266114083213329202695506768481289583218615672253600,2297888753102746234886381808801,618741051983561578488737469633438086093327823807750568452659817635,3723878398533872699523302993060,18499221538553999761570386641038503,20122408532576675077981542426750122,93912676397744316843432541815734291336826725477786,276877220794718876200480156,297423793991242609478184349,114733454310287781233566183637665365503833002552735,191033303774046917936164256,310731571052452807711796641,31731822944967077965219,379619974628471217819823524,304674101200849982505528741,276871612317917347922947495,2476164204180808097878546820520,20446986576275353113437286687452586,19797969280834093634738913020620203,11240904201946077245576854656297719891614707117,276871612317904150830624174,2357267558304716979222925651376,2387034944959824495105736060337,33832327020621847998572786104053172,6958513141121170530517256965179749635141283254,19960278077684647973476274214415799,1246924871428073599037191402203115724615097,696982703249649497591336151901919766654394,279289906697023172663291324,3723878399419406447471489756605,83086648750900355681845256570205646271,2505867516734332337680407637440,57004273527292616657191352621250203237468151688642,6081678710073506439036131109640844150287663579880095624643,10304662507381364878620179015970246,46408252830416905764208795625849718115499338051032,3825492040294727893071331600069589527276501608139709427177,528257987744186071098703847397793241306863315598848791299624938995,137757279540889691803220888449577798779914090851835,2060145022143449308805405519358,257527913670269359289576959]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6655796894874520413100614799474534012098995602667229018005046658536331627574745938981496569503695475446120845107116040370248966964289242407352902063547851656250055599675766288885978686287454017601398867994269967212749423874813847004527583536324081180125227827535175944997659281418045178026477241306972372879282160538849434990752875418233603468715874871595099022123976591142837200370379136955723251872325722641383350043888974213881140903615652435564915976893605697919475860431980550203007077932774936591614266579967608490292551283881884914978283883036425722214128292703466931561879522506552297772812172451944700944962194309583910902919104383930554916931482645144796470696354242836819434083533019348890035369195920286361418194797207248868091221578385677102318113786625193960725540791758004820556345501405191597882687669744290188219847852241705138389341481574719569214421685898409388712877234483540822335188380979715266483768879646494146164893409711754456861595943490594099074880390830547511284644229005387697668913665306471604213672186824260590026469149561661126907170825168493085551032589048918156167805575790645110536158667932317520276792575075473459195196226309836209141236575653847229818972672436543231806000960492854362590486475508921823615102342288817232778988081444599104763624490686313737962109461556402875886700938367945498380606335460072694427410210629300200371378808000531539704859841888388454487690665695132482474846798358658289565119824950938431142620035409717378183436629480168819979539516776350984416089577069087221293179283783906944174830236790000258639685846463630233067752617889752684720200443526257293743226810151858993216926915981624647540503838641938236308615356145734166749076390725780821301829093694611797528818241474039225228470602685175515149946538008124899026230830279175724284800877343903873613370070799928604893032871701059155772900852280542226263553475810444521044303131810548814246130531572635011925569708117088128461148369681753519173381841736206939840953438174278914343240034681828990959336010495106937744293645355067063901079035339469112326306755820189706538998338996546261534478618825508887321276385028632679103973324540978076944237718932597734298597013003926044368632569039862171442188561043405926328439785544364250722659503938604609321621322964694295096298743607248658637147300547908032098135885608178043970660939244841636531334272708167423240602090728507582090261491347062834644136580012451604056738160987234902196873145106876605241035553845753348528571960544265900231146112057372104443741960561423828810631589412503702698325538372548852498710749882624005956077053701922924609629432070547380726812753956523811463822579601378224386169638200556393206742956893854366613035439113139841127802412132786319171444854407357653543978496647206519276835998583898962990961447489930900497312590653583945753427909512493930596025090878028889925252783290402578390886993336157129631834852048948181942379784268734515989953730761736909696184403503955297247183448007325232037566863859810923720082219948821980645911571317975282218848355524)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [226096285172231957805477377,422939871072418844006631303539412996136191787999001434132327575052,10304702164988673973479291074096653,33832327020622881016240913838124558,18256159463666447011697726579060241,2228535090779595582482363756050,276871021986040802896424469,30830530401702795198710924717501975,122303256102468868907311967960690470424,46773449806549502104435078530350984275945426693657,57004273538212893799881508569539671062247340125722,11330118039870736900258375333520554983353331229,257528208872237526721670686,126291913823769722112944677404126490147,212686865177167964631703080961911336484,1399390646507127876861323619453263414177317,19797493856243254465378243482365478,3109852876785516261938224770602,304684285785520988619189803,276870726549887625942937132,228514579497248373164879405,218840516320954349440085550,218839925862963826614218287,19148456740462296726808675782372912,304677644146900954252750385,304677644146914148392283698,290170534095339431124184627,19148337890964084968898972359732788,291377245927299041492610613,214004812880342056900111926,218839925989115193715469879,204332816153739643618995768,276868955662456549825982009,291386101679529702525382202,291377246161510411371687483,291386101247184138297814588,291386101787616093582274109,226094956790444053603692094,226094366350518506822184511,211587256515142956725710400,247852817170000828301192769,276868365330617394101366338,494473682371538448780766793,479966572536162898684292682,1372184672503439754331684571270876461706827,57004228800589608954243950865276143049303619350092,19311191457601483733315496409181773,2227012522899344655527664067824031256849998,4050728415875548197670886125136,2268127411224184533964024589907,2268132247812780589637029473878,1372160081785507831076795105491464125591127,18580549281233080221685624165248600,20284271691566893090003064621772377,34977837320018503052890,290166991149301650295271004,11240904201946077245576854656297662713785921117,18580549280024154005747630712172127,19797454239743702809986264134233699,103688871230718832227111657741396880998,12657233855728945638843095019826791,493264757777030476095958632,473921944663196409300659817,479966573761269555174190698,470295167204352521776541291,489637980318186588571840108,484802277039728071873015406,493264757849096867300650607,484802277111794463077707376,489637980390252979776532081,470295167276418912981233266,475130870554877429680057971,3921982652971325077480039919220,2270467642266004383736771203304027472146038,1173454295151523350100478523366777042496066814380748408,12657273474646496345280767196278393,849425214404512010860423455293739280510587,103689601367738284494538955503528750717,12657273489155673152846862868164222,849427874401927088030090974828297410457215,103689925955632301895366345899813777024,849429203630190267994006546706588156898946,103690088234701664036984491982849977988,103689601397445212166333037499316842118,57004139652063299433443398268718696713600031927944,6958529480656876188254014791115499169859022474,16771837404489384450591941573863827669372415628,103688871290144790111236274634217107085,9219960152857923187147639239332647414405950425437859360399,939907785061294118530882135448739313429051478240997011,57004228925830801811006876685627080265684428041877,64484617644553963757165996996800932761000234917052048202411670,57004273538212893799881506151097591940427826474648,3464748113022455171954904060439726525509712395981001343492792947355326,310731571052452807711796927,25680894312502955257537,10749961098618780020334642410341100172902018755,3464723423825255170102323683207253356012039201885937677627207529148102,30830530399284500837718460707811015,11463955200101893747549143445792116540594597576,88065688615649251896515383645048860237034720997065,6302376029812692810569044780857063547212392925944121012008,6302376029812692810569044780857056293214339049234325450625,422945295861559954605987004694348387378270104082014671268494585823,760352080589493011482485680559481600197977720973307875,64283824152367329314683585994553105504852880538213360061001700,257528799204083276832157669,769333011451761083338946382899430022190181790369329126,103906959377818584804186096753066219919387160875450941738727914811205198821314948760233468384370372593,575683852361666980425388962151752164637031817156571721253243140423343750860656796801599605428938876006399]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1563121263376448080030679284691550006816619959481188468092570223905782066879082184562747371542089393605619817508423412684200134907522137670187448667240722001131078464438868714364090257216489611640131018112054708244763263753344807874861198042969437442978339550716866975900683340726349998883492040079926167956294524729089967001136585936002364546236770157206230233209139170609917014926856391096211340215462451833026594733142878033306898752157976310702340209367288330420168881062518364432568467243575555207552216911219702154018353797159092394181832614558924437098418998524197213831941493059260852271270524517939299546529776027181534479562915281379873021980835212364079385295731862167924149350634586580686195291858541092488590429142646527457938271243035041125364757723280895931985123146214875906923162107236702152404032085265933814021389788969580998252477971489066996624549580640773654362496832594709391686971109601977083587879671647754320626176868746229268649177246774575416373827585369227642001327468979887936889648233946294651499472439398485913624307978500501737463194828240235609165132624784483861129397272281977531990636523520331486418768225452144933435970532899592733650665786702231775145729814379929836874057209653291257572879457658748593507412025400633616700027426999587914605281230196299381439216926528999647316697626085728763756786572247946377084524726313980339891578128659208857465198404367837580078558441005405151742735377591666213521336338407289531530418352096075883831955075912061826909128272178795855230536883363290838964364255638276527620353304188580323663375990888738789215847807220367869680442839849908351623643164690141368794375952857554637699008464954246379922416058614102679647467479313601046122478481344210135376680485309717064419967462470789875319548145396545165916706619244776275048560880133068989254576224562719307061975696068809524209328095098759706904017015071121120768494688710954811189310207622337065686554421245957772983886668459652349740826896734481831532615052907829455500665688791245610999685806579286448284044309793523616437110323609427572000378462720137108673418332018577539037286372444823597046589398801363759024259702392044571344879367038645804303197957798255582957582139699969894979948129448684372925338734565921344624917412827726055370314267554244103016417160562653747626934327134792929560058444431580086642540749953865924601756160498564140659854906185957619686588504225136569659964862366802795576706390088900936858399393340161191507490163877221514260284911658756810865831147125124122385101721257148837530297798659426206328937353062707528299292920661807347356207878467212680818506060995503105817493060629892793749895433918478790982216164377705963607657720680733346749544485653638659592986972764447771153310629196181675070405018909070942330471193791027411136821573731089445909057146741297562305290225218229277109393748074531045108489963996542295199893262262342371336538141642315762745786614869292642326485231637578180211328876259515837857648193410406935173760593947765395856463297659087755144422013933778631757628290528911079680307172881453625656746427262395544688212837453836589528128337786919794365723352563431421183649123847282301771981446130292413848378697785171755264225044210940209554662899804013707536064949566138646662649788341244689648869788928251868205484422778117864610168358715350556037094510300954)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11463808176186716323516339143186527077532577919,849427873428420957952057017859369429250176,103688059845187285230020964823627214977,12657273481902561029092044146880642,83086567492464192736482694372107759747,424355986058996613137707140,103688871290144790553958132403246346373,310727143599617568053801095,3109834742898240070094595469452,10385792149422749001145461331374225,3825489044946542233333569660144767758420207616052236693669,162184639830034396645680959728705974439,103688871270337749187594351446072373417,150217206332653681295584220167311077547,18256020822843642162541021239324848,33102437573460368920588913474416827,232516635113833326995899239706826158089328790052199070600669457356159431094511,3050356800613450082207563690225,25962752021863400093065534578929906,297422908529495077502529780,7258365859452879346625783512471655690180967241662000410872,3783299521305050683868794794233,2317687322395056865618732921082,85080734083975371739830841334800855291,278084522940441690993733887,37191878787283050475776,2387027691404276312178948976897,33797732176031713472770,31436548934596890374404,302267762221753456221335813,284125610047548080298373382,280504588657459513487667463,1257893372483076767402978750728,6302376030543443629234496239949008487885349466718767821066,14317927846660290247133925137586954674996326671,51628402230519878418778235295338500500068306656752741997490448,6958524038797704833726093827901603910305853713,466978643360411378937680118171903883548545946309505299,9367079724781137725978675049189222456799424175062115037462,291380788206617160766238999,140913421747689606190331174419957952792,57004228925830800512932662052363075172198402371866,2387030107042054009230235414812,1312271049091154754894178213048490157551901,1285061754857093722194208719383878372831519,2990994923619346664105025155361,137388112438588189887150912995674580003311439458595,10304662511008142319449672326230308,103688871290143580890268754824078962981,139214989479807300664200171864234812384533287940419,152877447324839575794104331273291837766,57004273538212893556938248112494554202790798700872,3783299521305122719464814522698,30505942512520507678364206554198348,156867484329234935945228256629308141909,280504588423245939216593239,33945864616753132089690,36454819997761696739686,20041199720407857851492659761131890,276870726549887653323354484,340167645459034198407212241501421364838894083939837664407435427237600974221692,1812540086963643332392595108231,218840516320954376820502920,36454369571815103017354,2109677132005669840430759293323,90258610044997578042521661244591799730719884718476,1344945467069591169935095719466237441225103,92450996376235877147147045519553081901062578155927,28383391817741822627306188995451939759745321441129038804394925871665656227,28383310908281935086077737361330910756558965330528062681897730899561984441,28383216548468600279544755598113266524849727544845333830344447543577719245,34677838369699617723242315775718348960325304421635385267114349864155918813,28383230021853286343983461094316075524325210952727475795693543928974029286,3464767859077143026436180714127766350274091978582221466636959280411125,6179752434358507545543604024402960225617687799900962730495]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 222515249238889397962475661191815446161046427003134294206784505357572764830426166639662676956620067792593940395502236363793220313281638516975844852418188812666030304238408479063552401835895568931963784972104069039746801237666529777708146046891425329333389967005916544798047219033702279622645847609127236686626663838445834712607143050718739323457183730053372285382105321560860885185973004188330166597537124935972554329455961717377675831067141964265166658918641732659725843305327750819129860028865372179782852199199960438808185635143977288248945160425442772390551368800267281548504855587156777786790261574845705853003965984980046450661597533652467993678600194484488591447636665876401823071688978702273935174074746219852767506616111948674261501998693213994671652748759984613846875621399290332887951412177184446045194933475545844749611088183404089271816240176668374225687963361103029067653497651932916737044019010979621813683025069145554739147903981861926676035919155683830932280122133840252742388757047215336185749964999018196986627063383647601220093727308017344183589487917649224556259623449459541968350567930341137180942516816758390923238694729550089086018111074119499599201405510446900998075891720328098666261454774616632447035728750918683555634972324671218483338457481631058715447954401940069556179557242155564206557193396140060162430344132751507163879912691886095164591893935187018181461979092211542120209802003916464399406130345692488993629199424984156697328127064044371115018487833983075665108321267189325054029638821497587595988249490144138335544981493637528895072016472790527587861782797304129756412518225243695013617283784258925681075696774722318896285326839178317982707427036218663244743815745390039651991996084519420661391998341760171753489149857198131549970344572427050533717406948232531832552614311362180508957336927929174693537364957114775229286455063439759999175318640322322748661633253635760469242110072334526567312424740116756129016101658830676654448654811379748958827713258546804177343474142872873276119563001820675249625756747634694329143393577599453329195829637180481945161632517875094816544619689883493519386053894074593755159085449980297317527627114643097849646149605346158287291330289413113410789233688273128943166162944470600998512322700866073407563366442963859466329756190436774705446081739896574956641685166373050910335424913145326360777003209882533726401267037028884651072118721867887109729027768816832353227428269417417369633337266163888388173150603468169851247253675430615564291663191714086237777319920417875840766629284757863959453315400495490312119656296812107541084011112433522743023746117962855328298804359253820458328562166458775466580637916125994525017945354921082339230720099660362109451807520130527226900509140766959434744680151383582500129529273967694530792291362600734163582959501341276905641086403761087814646824032713080993511769244488543047928196051469970753851066604701842315924939333892256166749609610071594161986167561092485900278920637675774262437301204885760802341982568993637612563893825102458904500178551980987413039311581520192073677564)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [103688465552808943958066601472677524096,19554055420979125922141711228613414,114023194733914029426075493133988202683252438375203983007858756645795738861270321302237587779153900337,1812561847628342134795824018261,345608540688361236574220035978894072163262267255834984762034047520597349381060,3464759631554356420398296520293733721866795964756821259107231022855167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18124873462649163556819673954934408063488269780652155647054011446170040672372626790953374687718755021587138471634619105756757470080180172808983062421536912123457062296703928249795627247917984734149879862869285920107052884827004504442569491516732125232847725919258293467336345094112655166869259942867116380265666332946818136856494040481683305567157076058820392110234777318572890715438827586874380888139435699420204166970223303440988090008104349361072646527974877830472711614373603249647821742825951273688095943926511185163611383891222774461913590987324501116780460568248892313543595095925016250255978883339407474530532997266230956933842852398007604104162900307318549878977345717994511730673604607399252520767418256614245763259798292843959961864764177144815609673837171598049836709499787252579084746235242232956002814180024325665616621486048219269547777251595657728064418581682060538232689643811065676199820028013822068357574727395707188410688726749283117424515076234460775838193812101864926972888455321281968608364113344506751183262518588669024036094802342473386153692044598012395709269469514483384661982977914072384867931912830127798121828154152792325831146880553015951661526521325021859828600709770977473790944950332214726314007501478545770438627849932034763797395919584561516253868015610635578581537352660182057677273817279110208824256896890442857790617339140446831689700439556023417070499330984698645914578126433894273328353848076372957143531729465421922369663031329609843450154681395072419996537911289788047600134311304711540202919525736267516279680758133267735128448363000084155521286459615937359812677956508601833447885976717156798410049134660686609347487846812231334677673596073780124806992856916670713642667266242183989901970363410051590391643601304179529708847288240162523604946738256485468854049652391505073712280926245924112848168292086849077513267695644935497643096925707479654513626550592120731158462605662559586702547443797489872802403493852466107564897067922945840399566840931935868185475824444550402855906324022147552616527899856666677253545856328016519733655109045318828697907591026673356889404655027698937966784304549176640135726219829265623108229857340602858266629683503118433249647949814473494171939864547143605280898469394634421323548171184225533475623303363136868038053117380153884930124808071557307127028092593024561555877822968800957173589363774385158711745578681909192025121400208396448144952581847461174467671676485007237397752570617539906228337021114859461083559109423078407972557512937579533482204440954594217733011040885207677558407244745984420940960492523691435870830942534755076881976257057619618428254364506352309508615382839699247619872488231899502392140833930674034342175359609726128433425810506512902946761071873323301687364963438381)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [442483380261466877296325640,6958442361723831200473261129844221413451248658,3464723423825255170102323683196361661571188672681359821737972464399407,1399405270692448739315437790017519774217333,272037974930653506043425910,218839925862992413916542073,422939871072418844006631303537419154102882194322762778246298612896,31338406268174693961219333102015098126833670512461122297017508,51628402230519878418778235960114797294319259590037154638476458,3109849254287756101743765599406,138253424055275183425130625803559515311,64482214517932279534014322887235009916750632089169926948795581,297428516934256602317960383,8207670698145185939020286373785741442686006481,20528155833606477321803828464334039,2416686261453080042056167863514,299840168900026480161600731,278086146560290297763214562,163510459935312423832568265031564539107,3050424504739119251528302048485,27009258244327043118311,64482214517932279534014322887234900974399511874987926638966010,256724425065221414094647224883582425722271647367067067164738237691,17282405734701847131815417668842748,162184477570773288781391427703577392387,310731275904547628358972676,310730685608737269653320967,281713513450128059401123081,696981374021653712682104292167166415254795,10036369919372781041550745133534963490641294608,2297877872327701888645745259793,19148862829525290209463524674909458,256315298033360053704996116,2268133457181772439619415979288,217629966953473944232965413,25962742190879372964783418978612518,16876945707096785960011804034151719,84416120086082913803378940003683939625,25680714168521618994475,37193104124863022019886,3763492480381408793662777603376,310727142518753657482917169,257527913382010391804917042,156867727846895942080065479104049067319,10385851615280202795499763614627133,1812540086520867431428037424448,20284846146524433545214508183237973,19797969284462788654158547717600598,117292464925289604314483427359026775144189662213470,14317927845331143470183183605634862644076623209,153836785437549695249020813357709034418338196764011,150217936578627575269983819861901325676,628659074279295050436014347696672207442204302457606147228860036464,214002894220727439735010684,286549216494302620199826813,214004812880269489132680574,281713809678897149322868095,310731571052452807711798656,214005698558268983091279233,288967953919617763564729730,310730685608737269653321092,272039155179947862596138373,214005698324057613212202374,310731275904547628358972807,18255842526834626502712636761585032,16308879773406439554280334918825353,2287990063621260684822225761674,310731571052452807711798667,9244707590550932302453196150799575138665881088822690592140,14848516578636869276147643461809549,286547593180824133759284622,121639047822096752981708722258123306383,1328584664283472545002717406556205175682448,19311181543195081131047526446544273,133602343173076241133681646658000926098,152211535163591127849389467253307487635,286549217611292103064565140,281711299840839214254929301,10883760123962134772498856408779416595044644246,154205377157260037259005963043150378391,154205377177074333361311459647379355032,1339503607654788315319242807346845207901593,18824344281917985852681858799515034,121638642104572784193401174363537814939,121638804423277988847380559706566047133,281713514260775992327812511,1173458680905277073926948030347275414613434026513282464,6032471215236762836384138521649226520691948293423559620004,1350403942564537833399225727999505953961382,1339504273648138630557972653616960138786215,152214131628957225607360644957978113451,154209028357472142614161265270209787308,154205863954912074556499510133024241077,1328605932580462032523194436177461393634750,162184964378319172034015058672116184513,297422760919493896913401283,3825489046408490016249500160089527118792211530800216028622,25732797665008920257890925219758734847870740827736042707136389367225791963,628659079673763162633834248751207851000522055731429311174516028903,149552997923518875142054992592608572904,6958524038797705299195175376663428960340194795,1339503610007627072015264815574843013346802,132938216032259360084288571514117043702,190101509330620783361684669043871069687,310727586555662517706831352,7258365859452879346625783512471653272181718031016955622905,849427873428420937401203726288995853645307,218839483141150066235815420,124297666092757710042878931389496833535]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 989514933191661361687196844979171910346584994122961093315175367248016791392294876168259271455041619779247279248440228089180816642244422728857003687839715486608596349169529703459935362236535012344549040034866992884352846420936814122858291697324943631972044073157133758427397836598131851633326737997921344916810701968591029039301091738074803122883542837184572850640208188410859432654161944774244852374611664047896662019273085321845033335058515615111672117579344126899849412805914905685480928973359899579168697675975963544037985927675688194929040035838102138738704250418456775979232718517579256133776185150164877483463008895103429933361571340856270202014005381647195319766472317383045088136240050695911166256164331471744622364063952797687032436102650808184765331987253884550413886390355875414181314848256553939998616513351213493648777078802770047894936393844956857654250906165224882692895396340570357671281734019527319982714397690693855207993827596640442385056964724657666355685603901310496796924238503276311185907272205108360928595661249366974257740977232688910230683748915953947814438715681585163584903059196338863531645259753464371050418508502332967722470543945726789699995180836284641129287507815220489581006023938362114122487537387998337246483761281426121336576415755724177842902115739609413278645492262251841850184746729327568764310252401890849881753305507496167996181718568755112518631494357293221578762939457432097193247278288545344861961024188220402648196075721190910705536437704601289290227959975327737465932363153438776667821443315952758513983092385053107529046287553480232429144252963667219820316932655307577309496582082961278240852867366674629108703058949035351844666695440637234576553693075697180038511889055004759801169458434273643950851502025498846343761487875189784613752659785919872328131243953078624934490613102923904014261473517571536866472500185968260607305308578018076671118542416487887182159811776163472290390584824233489942768749080416384967943504927801365257239162509331905591359750910287239307633003521986328621091189084651637699136099543082793956024958894073014541246264865048888907137554257178202299732972391000830757814838988703281823171218127796082569953067763862383832513534900395036154096051688859790767565705677296269635972640991015530878298889633159845510054703082456231959963606431014848165643492204521394575327716960421986514797136586087881631890589611069471826268378042340365296278654082596661392580307478969907325634170311671807528554934828348626021125638314392946714979003648352312924648039643261526870105053015612992130539673276282428409907435287591194902331492304629684343596623070766597443057653650474593289401243513976944004526546287107180430050937704474644983472291127461370824742383364975405081737711958339597921155865803957716216027355264137441722936337069694341812312303167151357909843683604879618414713237433165275860262010997448407384347968655703407780294930945656943517278417861507433662776791249742726915072425191894552198544848125523720148469093625203673621660902032776214145768057802726002500026750642076754933610656947315093137120025445987609011081556316683585832557645836768969230817212474110219541593721852314053542916699134353227186922783448279602397855469001601980547385164569402526642644778869263281717346358719930259573621565609360070212818305509045811667058053552230429354454372700576261099910114839568)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15173054939335924514965405270160896,18337150461258248916294375022933505,3723878399419406489255348450818,20852545575000747191836182756341251,310727142590815649567487493,20852545553233588193959237661898246,14848457150259510090639841128494607,1246916231040423104122923782491577460340258,51628402230519878284815871756350842676724889104752659810629165,93912542593273125334907702784539580315969180809034,93911516579318920530191697783943625775304975857532,93912542593273125334907702784540228860705948710829,620406846512325197770708197695877491260839052906738679270895138749,77590196496766812099415301459793881201558100530258527754792444490413509766402500211914696,127825732570982385470657069018238837895102565017023839032337586284096200140945143882463205,7725193258237943359217646315933368248835435183540823300859342068028460538737033162487142766762051155614513151]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 193619456133497473061805166307218556738794761927028785438021492822424085956253501198012302110636256402851649717793920761397952753578784945696083777348851798165114473408138234362702127034107925032852271122016610771118616859120256518388563113078185944212778327653414638041450653474732745327985036279730998871533789472804020726606324392035732248625024957551913807908141094907089527396057664569467021334468501398211357267755917878732178981101614088768480678476553797737793341665180060302302656922596793174420209487076697663828250632440084758323413441229901379467283099917158945136267704854281034565284064643855856988374930774999739455219874244071258090936192073306231493309250703562101872567355745577738751136456440903684795669844928341321996719447586872812085800770769839769981274567661104641769226659686375476611547832467166594991431515336236462394705753749293694616952877558038402846617536595583533885770265786937431219867082692653533511699222805633986102508975974019000780444090679945662711570590869578189362957885478667233717242162792126912053219762834663172569403346209534657896893754505357784121821413680146022596125388602537558248296255751066363579084251055916383695476015302738966523480831645408264137274987096661391924676137865372004077531174592175760162223809187142991289364196057445163512157536385780918897509147832481651150050785373496740432348798908612945634679890925720843393073641598713971529902383362030759121929416462680359756324675162324647412894552799140861722530871447441438901792569805579441644879556302107660628365849137260385022592703067045540336211499576701648544475976556714661032073926909714435496243568816705171658759644491493396590785328990757811651222798776583955417609594919359490915949336270863524201318456589068441440108395003885262161898098924289925961631173725108051524095561201564736607301060202609509710614401800499819578564249269269228393752442661518298596447563675191484886373319381472981221086178445533455819684223789227778569830769430647649619526207711738989912309377717809047453889071974350635260606204744364792794743916238819291718820311072625138849103654301125190365894320570105731852669813706136375356120818770422250034760704588692649024436465119628594725720818631175610477283871905643929359755722275757501702665139233144990627062118937192778091457291480878637179963764158324464308421847780801844822371977823699555141166394517821722359419760179949214826166410779552505805156131052913813117863035801477445682149073961328900382033226680297325345472985200257016956623626467489857760840812003346009253719247569569855080729008274183129884423265967718294225118626911843480644420032455510449680442653007575204945261360324297230396830262315713764597643368242004841406899762088609805031008824039802157054864493810926365382765640883127276)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170824053528702132962408698729529751652,310727142590811251520976997,188614860848215382859593830,310727142590811251520977005,10973213565207112969525365968790493164557187213,20852545582254302109523959415191694,1399390646507127902248766047636617926949008,20852545567747192274148406097492119,1252365401858319129391251247334542352988314,2426574063960712576579656366237,296213834991799473751570591,16227809574250410112454148848760992,310727586555655921979635874,1399390646507167519957243936967823555704996,18580846421901357319646277689817253,6958491356402330528286167270128642792203532455,20852813031704449706396852817901736,1399390646507127876861323619453259119081827,1399390646507127876861323619453264219486590,28383324381666621371270634010825578522809613079254546259306752216165824985,855668350982856142626843072109183475932457237513404688690472334062979313750196808215619785490108586539519]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 29446044067688596174677372997275541036111570233828054078698538350125380722801844575916939672642913405978607344057466347239365862132189180067975676268333515051631965916044820562240368578779102597165125309319631907660603276143405808422544975993106927160626176911310483306640553848100309402678761586382183774385098265718098487114300439338972482181449386493302912910506977236345923338723195952543217163694415846946132149682546900710608623017677356807836529603356049514570552101380307566622969904354734336858449577683353681762326382695045830633612814149756340771351399534954550349205789375100714372784875796135907931839917112971626544502451440523952450103765140431958653828159564319799120386511509559508771282649539246618464544225136035900753595097521386957326873409476349090839580033014291887061016293784726493227359562843946892639318025009832598078305050863546467560845296987606029755053719024131808218507851133614561690983071935586715001514312921769621615709628601710391695292329721610593225296646980624007672899375691101051710722891793190312671720310514438099959460278676863199979779221088973550719166923651228964526506531712516797488434148554934353210328900192443956363297452034607003296959497683444669755043518719306402574030751251487222525037531468680328146049305571385766730708376053355264153769068235603633218652077927629891713245890206891746364589115100714548537727569023948122414130032251598077133168977961882189506972011836884768877467795916330160377644197670810615476523772839923091981470744911387503073405207761123139069127873853857113825709463760300778075660993229236375263449175217879585015143190087591847929094845572529931470112414461095923415537520976124020620457688887634518045286979762294715354973629708021658008412603819798393769399360426004320251347299678456774174850185495605434243068275575276627558284989653999955416463203039266123308743167293418307531586743497104812057387411103536854719437755724625304673856148409495743251146221758049387906441058537973215359795445672529933487671762671974242275247287893441738406733023179286819096259710030638863915864782965969486633298600964892520709397686821433527006257149693118917624097889658155062173945999713001443133833379216540842094963081101172375093126363287395428793665369508244626820733399324917969462390726238574404176606344245682829684128895083580989566806714392627637959015454563499456359122170571138072230923746330538216042621035348355220985624543544600442804097717652843015599107893840309915207598913634347677107882182691303558957721360355472819605878405803680605638790438250388042539652495168455654282578363961083915770704472006323295345925632737269958934566928596626015190784330090696752402941059119562267512044997801264573435086632308146061707494540541687418321097178350423159940513369222948291363491152738316012717763049702930020042764)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1361283676712061772126766497270489234160354,93912810202215508351719684266289559077659257748195,1399390646507127894995211472222414558870244,1399390646507127873232775831728013297203941,6302334117232640984193084397399368894272965240369368152806,1399390646507127873233955864799014231620327,51628402230522437340255603831918218392639070500667679201704680,1399390646507127873232775273178296820316905,170824053528702132962408698723355736811,51629015384396017230009129089612484903511044999862645789965037,11463808176186391715800767804806808666503002862,11463808176186391775237612220260647107707157236,28383014287976490279831647049677540070912697354046087937227366357768387340,18580499760003845741785634285959962,14848516578634949751668152455674674,15254184585004086114337955953654616,5122918125349923898646142896462648341277338117713259926752898895985518,1274162081884034320748083706564098919381932,1399390646507127896204136733287334236011518,93911516579318920530191747361266649384971144150015]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1694104876362435168705858190414451265796869705882319286477191636256777050634661354834824996257005679103292414288127548265403278406700383459284921736798950656391115900477833817764789024278870407249460098089573365220337897904114919632638920086273882180718412339074568973477838574509818273558038124326472622064210936065451757887243744751073106725799646847993565571755265489638688367398714127423011898677057189672932216960447002933838483273936916145892741525546638776020273001328071178937246011537991050073513298062963426056039556283980081368060236825720777353439917815606668449906167130055054585064524628820790391189197693302253318036837724394914233732121750359632583407725332514490494799482976389103064514219052022475881295713818769223058936385418746673380668620986644455450938113427543337159030750530710192557505652408179159620676088549357861587405093035529894318737352009603248894587391388580019544728176818296585480100334159177495911677022726021683995821986951861317335918584406613246701326217261375440722364183642487763677991298160222878616730813752951169134405603976033932105538065739180746475572216406230933824813028976298031917801771328167931011043262828619551412143924229681297132686150921851610158128996825383134174384317076655218848212342985670668231906782590721975430968757007468296560462092148493645747538237272917919351834755740282744526781335266471864636882967384371161903586220687875962843506538055948903080814401095109948112868902528367853692872087415990391621268960683187736548796896309746636595958991646312067060637035947806766211170405903073237288548888379552549463922249186871431313370925318162498020155936549522176888820380894050717236008759222369759036075914969922529810380333335453924158605048353307020704037476526228303747919409229544652767502565498754896903788035518597878711215643014730779217994736506004091163978115393892778855637775145064659566533812242185211950490281861771606551152830668526919190938126957350828297336187647311570521195403046253964348828409480005854988211603092946239656024206120505503831054212907892505679763000564843143927662154276168177041742642744144237166620127400045089863823944873581349580750855521313384119824247920141182429537653596619218930624720761319990368793045820720998048498251982693029429892884887825506196832674017735911230476244261151687477172360972407496189508642896592383113125083735007254328695561422655013294294207285157150210164488904616076751187053856890089267905091548452051203057328662187587222961867051544614903573930499285812444836939381724950497470526047392962288708147109385923414590805548216892084298516288715118103035887809208564513269585742321672873913453830477269130518031032677726812093377362193569240763587384955416498810844630143411932622409030241321158108174999869075908356483741935732804371785323412470085147521939488028034797093720847236505291974717082549620022667794592243447888119670682985354130748445688873660)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11463808176186391666283170661456856481843264512,19148892559435539750597317914147850,1257898210547538438770956188685,625356216473379382158952990290185851300537057522065609775517678616,1399390646507127873230266515984280374361364,1399390646507127873228052059948327142997269,1143479256459488584335273196496328458583700656438000918,769323143817780588340995745318597807975310042728283415,6302295194155258579689437470257671225186143689539901242650,7847146492377168735383077855795351526806168963117243481371,170824053528702132962408698732214107420,28383014287976490279831647049677540070914238846888944849161921945710509341,170824053528702132962408698732214107422,170824053528702132962408698731140365599,93911516579318921422746519310737251094874985217356,6302295194155481755958699696951152341792046467282172263757,93911516579318921017098327237703842615929959497135,769323143817780596983330794389543382889745296701406672,769323143817824162431947360024482189795005614688976366,2505816735355807807219730103792,15603927259877336812711242533981548331894341690392287381244664344875883917548452724223]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 865322994644761315883241317070325406980901855844410529876144081494271629511758938279787907997859028482472621012743783855612914411483898426565460979068605012878991645526866041146302053361171455805919794647004353638926297720210234567668900379832156961907443521827876093561008796524822693762660090831339345409516073115558347185193798681527428005087679389756769134244874387455961636176715481196929044395890008926404730093795438282494814943988854438420985718596272669514379139418720184493620324714447834272085893435074709734421917283899206305772578852811351905090477489570756892832514977708353199344267027767404119014090406279661013353898865255057748434324601451792997693835345031719864226035905791026031244446544321788454402874832466856825536767091651575633890683836296895522145096173254801751039690212299549571010242789133836311039917537536384230637861284984720765234192992744957360517649226700225568127669555127393754012639575005917647632310745151658639410070256178428071846856654912559624840576538947314447699803604805747332860190710550471425107981291884372454034326307755301608070736302463074502087869556286007456238087348912938638735392528374056249969368132070398734870098323741068672928125488454170973957102854201552736250410905245090834983676273729463818977373222224509052687801041321218703451438899088924406831950044490036985086492889684425992504582012435885337783738038525301955040819284180306150050711573244204746240134551441920534159129602364424321991562213862336232518249006588396994173104153411448630659759688161655503219664179028965308318246810796782991914782328611366611398195304529075804611790870693689813396314433626817760098411119193566840098333662772201613289912268342429947326273027659784295519273183643318498542855210534872791439411060313389933352857472300216798772720672373275159337347841630292835740260558113614227278972985081664283678398583964064680079853927025780676870285117517527558746802116821826997686599350941593284348848365959200940064490214866346952823996975622270307317889095685297813134915208698249154913098051639621474404881335484070533662382160617182640174873192471479464781587315207743984754401086842285139470149672356612032342173099900490308556314448481704519535790248025717943759971649393064575158008617944821025771674301209913477533079129502658295227915555556226985962506251472029324052307773825773970874123656835562810606894961025586890000696860044368959775093614799351045096613178528555077589008871065805927947808074117083846179689268603779600627981248999662592632708540980617136348498018687867347501599871320190201224927017340102527739204825119603604091407143523479390997012600104036641347553388956035357386898742128062650054670931598136508539442196986640688275136594670936926352203483983354551553635306944447827395504011885274882300848343113397085875800231365048178697411032248098185326462025243241526893993466317420562535015276246425305887985356098237373076139615430815533323795911982651538522168892126753012905208733)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20852545596765397090137780605828941]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 334 s23 15872 (Replay.Compact.unpack 334 15872 237171148985007459791957524500635246898715436446619983318029046039828390053108273946502492682605420753183190007598651605645324516986380416129112598031332372959195728490417271958124067731561893974802361266861299808368813821514006131325064684023110009331246904858797853060307578556856171379182968302121351208256893440267123827579368149097868394493368400364641211269031853782335834346735699233129646572792357499243028627393733009036121410844044761543963397368413918811027684786299279530973833424434511912907069892232911670104560877478030543441295235776793219612278090231737405879319728022878293710355718214715166041992027170947756863063160541172978027837798181081451920495956589795369527122876479920901012097702616642877372407736996856808405279223933059692675929477241954222154791523969142995170242673122752114216882493420534653892548532800923524024345366285159540946410412584671846765996959211300456409297648035374232239941441265335332591140019520815513865076258214392045473933217844797184465914857854439805421103763116953767172362030226143925404724456194503833205201974957312304391106776150872453169056851090475946741080494543623875174820771383106405285918802669162440144434731751230862755918284076164459964576371480054893841529944005329567984533045497810274432589655752245131173336013778560615939311065316601079234982022721066428300113680466631445917575684909575385859263639245345165744085861147597221671476121029286879802546382144553629650212299096886557245469541074331256610359085585628272531039650016056074238744071534227831756295207747910214629583255983587428293595942293384061576469971396019467786624109332119685897466022475944658016279389504155789247045018145987229790634500848581741607239244523290980610378145634057649855409915635433115185881684111289943047770606566103684481196221230147714847125469863658191247332601811110516240)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611306514797607615073502664874650476908042847495651328 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16205
  rw [show get s24 16205 = 231584178528552284187732611306514797607615073502664874650476908042847495651328 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have bit4 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732611306514797607615073502664874650476908042847495651328 : Nat).testBit i → i=28 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611306514797607615073502664874650476908042847495651328 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611306514797607615073502664874650476908042847495651328 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611306514797607615073502664874650476908042847495651328 : Nat).testBit i.val → i.val=28 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
