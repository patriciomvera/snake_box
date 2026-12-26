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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760605869319544422404)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 7526974222789667537028)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 79724190736521)) (.fork (leaf 88520417976457) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 15944596496403) (leaf 29138736029715)) (.fork (leaf 46730922074131) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230220957683957892) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507017) (leaf 101715631349909)) (.fork (leaf 119307280490633) (leaf 119309428007061)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 102815008776339) (leaf 120407194820755)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))) (.fork (.fork (leaf 8043618171440365453450) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 33537050976269) (leaf 85835946946058649289785356)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 34636831121435)) (.fork (leaf 52229017165851) (leaf 52229017165847)))) (.fork (.fork (.fork (leaf 52231030448159) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 105014166282395) (leaf 105014166282391)))))) (.fork (.fork (.fork (.fork (leaf 122608365609119) (leaf 105014031999119)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 88521357598865) (leaf 123705863954585)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 23641983311875))) (.fork (.fork (leaf 28040029822979) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (.fork (leaf 55528088969251) (leaf 29140078338083)))))) (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125905692565667)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 88859811120685952419553286)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 128105521225897) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129204227498147)))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913991695749628042) (leaf 1417261)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 103915728511141)) (.fork (leaf 130304812916909) (leaf 130304812884133))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060971) (leaf 97318524510375))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (leaf 131403384938639)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 26941189333009)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 91882494649641645491191848)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (.fork (leaf 63225878437923) (leaf 63225878437907)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 31339638579221) (leaf 31339638464533))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015777091751) (leaf 135802505339063))) (.fork (.fork (leaf 105015642841255) (leaf 105015642742935)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 7010591510958326464662)))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 94298575369917379513745432) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 105016045559963) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061)))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100905971885) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 34638576148511) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 96111964126363120197550110) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))))) (.fork (.fork (.fork (.fork (leaf 9371810785588751483038) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 48933972369429) (leaf 51133264076869)) (.fork (leaf 48933972254741) (leaf 51132995510293)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 117112149942421) (leaf 119311307415701))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136903761928345))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095471648) (leaf 141302345490593)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 141302345441441))) (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 59930430971973)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132901) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 61029808365639) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 57731273498665)) (.fork (leaf 66527500754985) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1925227)))) (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955)))))) (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 130307900350637))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324327) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 134706483732693)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696219)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985919)) (.fork (leaf 141304358953151) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70926889590881) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969585) (leaf 141304358904033)) (.fork (leaf 141304224751841) (.fork (leaf 141304224686305) (leaf 141303956250849)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3326217) (leaf 3326221)))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490067)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3359011) (.fork (leaf 3178789) (leaf 3195173)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3326257) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3178809) (leaf 3326265)))))) (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3309887) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3490133) (leaf 3490135)) (.fork (leaf 3178841) (leaf 3359067))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 67)) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 11275395112) (leaf 11543830572)) (.fork (leaf 12080701492) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 14228185172) (leaf 15301640199))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16644104312) (.fork (leaf 16912539772) (leaf 17046757502)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 12080734260) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 15301959780) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 136349106503696) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 105563719991326) (leaf 136350046027806)) (.fork (leaf 94569274638376) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 105564659515436) (.fork (leaf 125355869110316) (leaf 131952938975276)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 105564793733166)) (.fork (leaf 102266661453876) (leaf 105565196386356))) (.fork (.fork (leaf 116560312827956) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 105565599039546) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 125357211287616)))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 17046683727) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (.fork (leaf 138555109113976) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 58] (by decide)),⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 23 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 27 0 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 30 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395867648,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81367350284299,151736094461964,81369497767949,151738241945614,151742536912911,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,433245435105301,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,332092513292317,340888606314526,464033908625439,340889143185440,94567933251617,112160119296034,94568470122531,367281180872740,376077273894949,376077810765862,393669996810279,499224186818600,57720213546,62015180843,53959954476,62015639597,62013018158,195732667797552,230917039886385,178140479787058,230921334984755,230917037920308,459649822396469,477242008440886,512426380529719,442056560644152,477244156055609,459649820430394,512430675628091,477242006474812,512426378563645,24430153790,28725121087,398961164933269543421546561,58794086466,63089053763,55033827396,63089512517,63086891078,34536232497912903700552,178141555494985,178141553659978,204529834561611,239714206650444,169343313154125,239718501879886,459650896138319,459650894303312,486039175204945,521223547293778,450852653797459,521227842523220,21745864790,25503961176,29798928474,32174977212080062009435,208931102888028,195736424386653,208930563919966,477245766996063,490440443531360,543217001664609,477245765029986,490439906529379,472846644777060,543218612277349,543216462696550,208932176760935,204533591281768,208931637792873,490441517404266,486042933760107,486042931925100,490440978436205,34536448719079703908462,244119770468463,244119233466480,244119231500401,525629111111794,543221297156211,512434432610420,508035312357493,525628572143734,543220758188151,244120844341368,239722258862201,244120305373306,525630184984699,552018464051324,521231599505533,552019000922238,525629646016639,516831405510784,552017925083265,31947657346,33021399171,31410196612,31409672325,31408623750,33021464711,31947067528,31946543241,31945494666,33020285067,33019236492,26577834125,26576785550,22281818255,3664450022650534889795930886288,66311590033,67385331858,65774129299,65773605012,65772556437,67385397398,66311000215,66310475928,66309427353,67384742042,67384217755,67383169180,60941766813,60940718238,56645750943,302267762492004626020765856,274910391472289,266113224183970,266113223659683,266113222611108,274909317206181,274909316681894,274909315633319,257312835670184,257312834621609,257308539654314,547622564827307,547622564303020,547622563254445,556418657849518,538822176313519,538822175264944,538817880297649,279308438048946,266113761120435,266113760596148,279307900653749,279307900129462,547623100190905,560817240772795,560817239724220,543220758712509,543216463745214,279309511921855,274910928015552,274910927491265,274910926442690,279308974002371,279308972953796,556420268134597,556420267086022,560818315169991,560818314645704,560818313597129,552017925607626,552013630640331,30507002302834934255472677865918670,379611858025047785011482832,290175846595386509626740946,35421892403824187412693,2416744296976998188237481873623,295012731564574974149791961,295005647204103767823323356,311907879299243541086212318,23909610725211147210975,2416152801,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,11543089391,37853958385,38390829299,41612054773,45907022071,129756600832248,116561923903737,116561923379450,129757137703163,129756063437052,129756062912765,402469848453374,411265941475583,398071264547072,398071264022785,411266478346498,402469311058179,402469310533892,411265404080389,411265403556102,391704363136410020340699399,391706724319651455163306248,31289353326164871090441,33650536567599693697290,394124871286943072905269515,33945864629959086248204,191337842970893,200133935993102,186939257491727,472847183614224,481643276636433,468448598135058,481643813507347,472846644646164,481642737668373,226526510551318,235322603573527,222127925072152,508035851194649,516831944216858,503637265715483,508035312226589,516831405248798,2525699939344351588937154498847,101210296609,2476167837747515523381427867938,110874169635,3050428136091370625695794991396,37635807919851809476902,257527913381994995692802344,2079965361398734984301899256106,276870726549865660946780460,111947714861,110337102126,111947911471,110876397872,20203726429766389912307142815322422,295012141304800008190693687,114094936376,4209126706414113260082641113401,25475964284228668315065503156441404,473913975381508598435877181,2476177510334555939557612818750,494455678061052546466844992,2297839181240535331792960917825,295012731600610359648588099,2060145022143449308805405741380,2476152119350389026202514690373,2476152119350389026210031046982,113021456711,116241895752,301056917940763964056211786,24989077512599129068293972283920715,2416735832577565334771339530574,291385511383846930658562384,295010370147117758516138322,85080409585223917500413821525277938003,278084965896596592349352277,2228553225847193157073919119703,3268312835528038054057002471769,291386101679666085457367387,102823137629,102286266720,113023684961,102284235106,2436495720376259463441191375203,297423793991242605182685540,28042366043830084112742,229723062631056051436032359,478750269027835068952154474,3819501137640591724,295004909280271238586569072,301050571450086497807700337,308304126367774272855937394,2525627403204806843238224007539,162185370026511246986551563982979010932,113022505333,102285087094,27747218134252147839352,3783299521305122794240196153721,308303240906006947791933820,470277161668759962972721534,67797605706495997883648211980384342402,2416744297419774144189433155972,27009186215327559356805,302266581756288517379789190,105505788295,461828407236833154376339850,3763492480381354750471275680141,10304702164991478401066422056653198,111948763535,301056475002715806500065682,10304702166201142054406405964435862,25475914766627096899847914416869783,3050424501049752422387882791320,2416740668280843793302265926041,111950074266,4129922732009881355041239863707,102284038557,3773381483992414502928971338142,3525797111177821447951515521442,284125610047548079492993444,295012731672674566863458725,3723878399419406515654096589222,10385831768338971542009828030419368,101211345321,308304126367774272855413162,2079960525695456527984223687083,302259054529800367040696750,34536232493505190302128,297430878405763610013012401,3050428136091370625695795515826,2466237713242430244858865783219,2436495720376259463441191571892,2466273982050450724810612576693,36749283289814641971640,302259202175839138057359802,308303240906033336071000507,37634654943360616010173,114094805438,295011697718145550341771711,3763492480381408740881655828928,302266581756288516842918337,3050406367162458202950262493635,23204007592449161808782309384982983,85080896432399607344424866670119424457,3109780340941191454815375233482,2357267558304590876233798455755,308312391481982579375968716,24989077542822864908519858592584141,70456386216624323759461067773664432593,23041728506159402222755218484400594,372358007887384040822149589,115170382294,2436495720376259463445487063511,297423351269384840449135065,461828554846790351815905755,3050356800613450062417428124124,3050356800613450082208637424093,3119763659362643182765442077151,30506011840789780536677421177147873,479948568225676996370371043,301058541254246842370396646,297423793991242607867564520,24989077512599129068293976579412457,479958604479581744309408235,400169500385016218778800620,70457359891139638563532955323616924143,115168023024,3763624253738522702411986768369,24339961175909507221069350174233074,116242682355,3773381483992360453135567294964,25475914766627096899847914417197557,25475964356764217491943257934303734,696982703574227489305465605738508566008311,308312981777792938081489400,302259497341767518455140857,22716853402797709424417319644860923,22717170333583424789525594194350588,3733699698756772744452634972670,2416735828444972180940004954623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 57878401042421397403828270995818737053634347098737933769001538917720239406726734165652191858879884516565389537289060270516343570265870511935354851157119517334723122920123725816195893218599933359944394295249531883076143684966558144618057537531573782447331018123079003472210472040461662554118912094179856693593781411535002934895249434054665036057730885111684055911371103935814855320693532376952003437662848430818217036405959108758269915806516215584862081581366304958133826276979033989432522556183184893786344052086927393143635991505728600591050545301001301413234287923500564916922672303027742959529238070562380025933846083325730498259260938095211982870333000491009421902037288193148888866740077767949079362296407173272705551036714442014804199840512825000452668101034727436719316326036008522138852975887520189391537126377816886477815949235467510223260616782886595994144580132478673781845518813231381057643071245809436241813966561600310303144101256257760848554427058281986404712235746862465405321800900334545011739801235684841596975841513173094858216996037857235569684266504789852045096919278913657293545074384903108889324672124252563095130560734870412884448273062154522370762031835080385183871780917630067445392647685859567397217418601807154525525438185595868357410035823100131021472383665030674965143838582265073015585585809725335862956227493840700705757832289570854218855528868396003763619018638710659576749004266237528590093696381273933523023006817783782168949444880282493895491659704151503660014109787043304423912617029811511983674657588676664663961325478247218589125469876039984260253896783583498399449415724087255851314266050281011142960016331349500880492401363077663564814616874114957342073689218038807374878559817886087538353314678270411920932242831887918342994394093858842888615383552979852157039336403202331303053261250246851390516478599698378429524381729964773523612621838030084862364210857811008918675328755155191020139110785163730426773882969745514278717030736105694360814992588917064772584113105831468583185057809377664781606373615818314635446722907470666791575500064214878500405706646981783788684838374267246547657877371400075082606808009343750550124439617415941869271536600230665932261632847169710548538368497029720017868804451915360230716493301772402364772640059204861076821843875079173553671563295379417262715511479532226291653458297083606204663460196864415841704588519343503370965656463643159453919945712887956619294587262682744534841999172959094085065551849796440128585035303376368816271831600870933946781149384130245648962710321917594853760555601857713621805618053880556822040327598074438303056222424721359072319229130111090659272492322215213661723991105277824636106766977109898383912679031923279826755050508242098079262698597428993209838083150253653125202815140500243316923867395522246229856589842357025548737720720369636249002910449925019353426420535206094746054314561686643610634796818140252731083514464141401411552202612533525664191766425401278799186224337706048859411149916198568549289328278862381929911702749047133278903823256550510097327232589778276588014931228700995125472092658361056454884892999161543930857503825566765672243556964090484539519560302276145025180180839792705185026312596718147392009198776026815385871549186485424408017099958613955330764282186992169272120736750880549388441944277578062363523636618986991109107386393972512138349514314546617918775178187696566605030678217101545284014686922993302283372483073696211920020109395399904814249934853637203111175086861042981432726015735947727232627207084163350596726663277755558857001742653604492625994471413852243772977284070633378968816949680164562813424190780143110243397302981875953328735350078261753497622587126388295883066057975444355171893085245063927985276560476581491067390039705435342425736841543768376719642154380638693463560702082728686098292751853436683492072737836610015183188942877577284672869031501089199101288915892429315185532561339589781507073473778031448727469093070004914008700470904275618594014412635719650998542754847965370082371675847277977324260282063807737375071755422600908851505434009103337609328612854031423711215081412726363367141030042311850344485570070208559659378456476809677214141489864921634907492699102726164520661255706799943711587578151529262915427626678609926761832306343304686703081349042480125557650689818820424277614783951879404888456146451791875111142427831837898000219428159502516754579458)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115168154112,2545513032866859723422497837577,2436488466673677722497690833418,1257898213499594034883698889229,227305210955793596409877007,303466651661380148934578704,27585315141253940271372237661835794,101209379347,276871759909884336914338325,3723878398533908723922275439128,3723878398533908688737902826012,116242879005,25475914766626949163759140548284958,22717170333583424735482398665904673,3763492480676610742045980365346,102283252259,3773352469772257303686535320100,3773352469772257303688145932837,2436495720376259463445486866982,115169989159,84567298601,379621450313938518376616490,696981374102783336583550534367036677165611,85080734083956028483959120700346536493,3367345621852282965716307153454,2931643918988356115240303333936,301050571432061101766021681,2436488466673677724694029636146,3783299521305122734857977958963,36749283285420354081336,3763492480381408725488492253754,31289353326164871647804,3109780340941191465814249509437,3763492480381300654490599133758,162184964378319173067663356096038965823,113021063744,36749337333016075899459,67798417171261757632956485501488140872,257527470516024240295744073,114094019146,113020539467,295005647186089369313841740,302259497341767517918794317,2476107384224474260752938897998,241814238730091270764696143,2268127411667032521142139195984,461828554846790343225610833,2416716485041508486718147039826,3723878399419406482655862362707,372366714822651027402134101,13203369744852706074891194406604502892131127895,116241764954,105504739931,163514598081719703039442622885966910046,305893801864919384413311584,3819512132756869729,34831632655246777520739,3050424501049698372594478256742,162185288738393533331874391573643825769,111949288042,276877368242553078756577902,2416744296976998197031158059631,301057360662648111433388659,84416120145519756447639098199015985782,489630011036498777707057789,3723878399124258614864468775554,70456386216624325530816945786311742086,9317956058027188911068416241286539404453251273538647954058,32470161148251430589068,2228553225847625515833628430990,454574999821002989960434323,379620269776376397172642452,116241961622,3763492480381354750475570647704,114096771737,84416120135592052156078966266611765914,2436495720376259463439580762779,19959772940113096557003625862894237,297423793991242611088888478,28337117550869238256288,2545476756236518946122540257954,36601258895891119215268,15578703124155107335238112896848550,3773371812585659403318149386924,23041728536384761322409794609124013,4540129834176254639,23909772878986988360368,32321614270791040504498,3783299521305050712447506158259,696981373615698460698393135481845781009077,696982703574187872805471228394173193687735,15416493386690639906371913330037435,3724005336778040008708384887484,2436488466673677744489534001853,37191554706249824998079,34240472037204135482049,3763492480676610709047746138818,37486702611429177889476,470287197922664710911759046,459410703171527897864082120,276872350151616307126080204,295012731564574974148907726,3723878398533872701722326569679,22717170333583424789525594193957584,10304702164986902995967419068748498,680637185043761743939122031412482794525395,30506011840789780536690616122512084,3773396000105323967916474634965,232141208409159846461412056,2466254643221995685269370573529,2515783127635229254868411618011,308312538371322039957983964,278084522940520851268702941,2387030109256474025168583267038,2466258271770738362762127217375,2278072040624667082946726859488,2387030107042468368978693591779,2466254643222374073399976661733,32174472690159777059558,30108185147923100734183,32173968282603196322536,32174472685761461818089,34535655966782998516458,33945143970446965805803,34535439789602838221548,34535655966783267246829,29517817271173190390510,31583672463447323906799,29517529023204852634352,29517817253581004346097,30107896891158669955826,36750039967126250623731,36750112020318482076404,31436639013189729227509,360275537912893099765469942,442483380261475680100225783,336094070185619924984599288,336094070185633119124132601,319167042423477278177628922,355439244482743809678217979,423138205676134613663027964,20203726411630141056451534640911102,272040779628476411782599423,253902021312832249476518656,406215605402765844656952065,324003336069786156507730690,372364058473490014717514499,379621450313938522672108292,295005647186089374683271941,297422908529495076428681990,308303240906033340366492423,279289906697023172663087880,19554540751508868847492566442054420,297423793973223807016080150,1257898213499540007081870234391,1257898213499503969488221246232,1267801729533547841065361478425,3723878398533908715125376586522,3109856503562975099229216084763,30911660032861337989466484223644444,35049271596843900279592537636475677,493256788495342665231176478,493257378863210619048629023,4090272371908672979719595070241,4090301392622498481251604566819,4090301396164705704361229620005,115168219942,4248709354123799555275068379944,4248752881947676631531862561578,113023030059,475112864947218479671546669,475123491568991181428036399,106578023216,106579530545,484794307758040261008233267,489619974782594029768020789,489630601404366731524510519,109798789944,109798921017,109800100666,109800362811,282920816586847326348251964,282920816586847324200768317,282920816586847320442671934,282920816586847328495735615,282920816586847322590155584,282920816586847323127026497,282920816586847330643219266,282920816586847320979542851,2317699420803901034147696612164,2515777080644479565913584046918,2317687329479453352420422849351,2377127796244516975121124037448,2456355958758781312716815471433,2495970040015913481514661188426,34536232493511633539915,2317687329479453334828236542796,30255578934535570723661,34682797512225863111502,28337333750042583896913,28337045488880106607444,28337333719256258319191,299849023030893115283379033,32470161148247404024667,20284796639806441709977091107197791,423138205676125801732084576,1257898213499720155471990952802,2416677798529620899475105157988,295012731564541987458782053,18661797771563159662425473600721766,424348016777308802272924519,2228560484715782065343349691241,291385954105665107338072938,2297839182273679111708331840369,295012731618624756815860594,2416750342639167902335458448243,32764840560311006368630,285340734711818994744169335,93181881081058901749324779888037541112377570759546,763345969816034523130955364769770862960083554139116415,2099778444294981667034041947009,308303093296032159240262533,302264663006639271734514568,2476152119350389026202514461577,2436534410725430145565474788234,3819512132756706188,2416735833167861145145346495374,91354736381896747768182635488310853066138060854162,1388516236492877648876441014385623210922900,2416739461273719756116578145173,310727143239329597863498646,4576066273292424088,162184964378319168934655794120283394972,34240472021809630516128,2387034944959824541287104648098,2317670402747001198388252251044,20447046011897116604632826269275065,308312981777792936201655226,34240327906621554660284,30831778316589461103425851427263423,6302307178834461662877540851404662440854948203866535236550,28383351372887718955313113812110058451477456966811252075284789916310967272,92085486960978154094162215381081627254277303833579,125340270211756537856461645862926094054957827587861158559602531929183634508502044551058431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6436957138159244834796500550023311612734333487938292265998925581394235316077134705915105883717468451914716291485795884958405578015742964352651617425294529730094227106658731795791292553797924372399539670492081813121272866174702449477777306723946717033125776377471149905315966872831639010058278192795728850114132949294638954498474498047364218954980021544273880924159754235248519822712748268231444963141336853373863081707561839674592317560268275919050965635382615371812139974770752567081169766933964690238186608086620875421989551784117440624961704277249087249181603346059178463518464210151736414129982153006384811409345953814445568146970100829553592857125227434619693144366769473503887465986220634231384935197713087683019573361963623250637428211370720053221627164248965792064271928756648886796004354205341728813207832526064098028036470799972536299080082106614268822859065670762126228496626817381646832447915937168147575099030402052674986207615746129569549172099614362418328880718417274101797674510650319128980994828145869006764442289807940897067896423050511692144299331996261674894380338090144194338126348360439266393821008053585579364238032713427338290785078273733254965797864705403967938703171287073086982662186825137079097143356153375784536089225672562815320889077586408336589278663182704448944775437872479749465053747708402131549876167094486229652552779872043374209036676414422538944597011517112146045354543733487041531785351292156895413664966348239075017582360195463040398509603878008320146204315456271067205609394930117156096250474295289713721869845866783549755354510393587298933559089724911872824130706757259716654912249279627029838576606322087918564756713981259380187434662947605874310185510504401336381706690118944854629059122367411784132541049201514800595496026592232682071292390450816960664077241535384250940032177560547255704770143427725708116010957693787084800843201294421212794367341774599846777733872792730536637258782531035393178679969097725924846543023004673512060420340597825248546694961181845960355008608982125466168133134945059328050736847539727649180045296887686351186496113730728236559312036730952604653277018921751818577608823975626295019144105112034523306524053457809585629569855676250329717465543796885668608669758729922797360075675895875530085446326277001496966020089304036075186009841915586979928671265426942939427838874566164055706980282537254918162560889018815995413705148259285798414696708838210689653202560522232679647380799663843815573733653734757764356990787727544431499516352112562609573252473216388413644862127497054958300559417376017305328729952142765241459405996518339961339941075703409566800051756655248566151105189870737808547215196268469758674099725979039850428765149610729047859201971714473792510218860996719095649035122233659697389233048935642327636053301335132920786465911315272181171569576316667252258602095469089407895380649008055465173539467167247107397936868700680445568794120508223400366838528983571283088467635475118612618019362605684735527171728249120759318853861868730396913604446830303737579743197811535721876009381559998718880205802423357707621348701166616738372894138434222695399346288566860618756191594962575046833235543907141701168826702904806627074372517780017032461206594245576260388097211338615967195677240872840794011891575682944176886955157309979568372416493017978280093679496233109774863833414036540674463630330974244145649108714969487344292554080170200553188781044322933951119018906099659903471556158870796583460014241766197414614402668336459330381902619720793102927971969017746214020303577688952399491408791762495566870653498384829286050835779391692604044236623504671742389160885317018147654915441193105615167932495718243900396705795860361865210651691016209532161814411757163604221110738221949800376020129003248897327861798155772812616395223836880318794126448652185754485684360776081183162735410052840106667276678229604470750700841979882906217481646)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2387034944959824541282809680927,37192960029468036305953,2436538038388332704989446870065,19797810808792143628950065310078002,167502525477800362327216208234809529417,232141208373131048906036298,155537688445777277531608459808732091468,295011698492852656843920462,302267467019820483630142559,302267467019816075650634849,2416735833167915194939288753250,3723878398533872701730917553251,2416739461273719753907621893222,27156778182317086839912,1881891329073773311748234581098,156867889997223168684656616128699700349,2476164203885642158507327034494,16771489003870430703139054038587141633448088709,19797899951356633096873553030190223,1901683859492928530461318583440,2416730997317062783832911648053,2337456890013122228009368130951,2436525944407211570107343934856,264782796933714012697236874,34978161647371867461004,2416739461273719729718365951373,2238410805652363463629657445774,295012731564508993519981968,11151717557364347468139342801340338598374806930,2436488466673677744489534297491,2466254644403037751711425893781,282914765478284221047969174,411048357058066173695497634,2228558066273847025726294824407,6302334118695614481596126564918823190242893999957395543516,3763492480381300689674970961373,277154422952952319775224271699651991008,37191878778482661955043,83315049540807017343475755662341385107510759036415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9287161154825072241408016935013555191398506235696586252156044502186212904509616271789795687511112091653329697227601576243009667007270573199816999961048764779334022340927076767257503960665694339489247972904224572882203868000836774185642197369023389239535226103343019953515520623152754351136480645231859777551081786045916290998969285857102491648480759680230238898236243285204014677506987678407972566213977863562920347109795357102201426886624266533748653075831280460288018854469548483685496535120369198957323779055502632353291094733411814006870003576060073882241552269350679544676697761896464173300820201868949699011543583715854991494718113352916453237346923273409445907514459512287419933175627182205155144574292099273036504015983067883882657499779490295904554891415218902148807737672834219555540177677229947663251509122633856508596978897355629959810265845376322274554340807994469941322676828032562831867536735260006244807737171839707687677407050701967953084739130612914120887647119548229777329400176194028444014536816806693967321390259723662881492925250459452250362088685283685968762742164563322005906200892611757205767452923155726721193944760123518300866296319202092847684620062445834199439936436029961417592230520394737221903073903575159484682931800719172482438468277630657254562535107210673730408584635587553057249343682195293505287260643259657380531202258523437263307849456859449168614569807921107254593784156470876474874389203313905715896528961322425627480445730465046908734534727833221731123898408425009290482478659235522736357778712124022438902821054207385532723683012039565087572089862303156031701055072377641682204487969450807126213843743967639024995632306096632617348097164671621179243176612870808284302501946036664352014580503522072157386995231658199082867736910553276497177072375812028669219634306044258222546936543979098257795085515878388164240172109925326580623590459571577073726194957838688865554502632675690396349259602140220436821653740047045309118516754386159837384016114794677283411284667337217236053981968032361334842527453943740682527080786998967922538825619084589519399322180370900954701820870168193484440921318105345772248913556413099713137315633480062365243512664476135944047718689243731195244238181748370035162810000563839029299634697081239569096355128046126265164007414520981208985286099880054652801550722190848875952915432458977294011466580537872270372447635093476882461051688618274147002746217659003018792351551415485437924559719146492162899771154913874231419958883687341213382846341122563488761317451289686013589896790814059116763063478660177449214997625029850716735464124611114045553362586124352986367589667183619854559534884100087130306373301378397371648297484729092802972651524056033865883755787519913495264767183515436252112076569867401913991565850287179509158631982174861729135630996530351937340547301111681097419625075049720018325779057958785992592573803328578060307878244939830497822623705795013439614728114361917213883056515061512763481853747885428217095575000471780576159854543785390523408282008081413978288372713065)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10170294133399294109311005329875657360950990336,82961168328381060406225802022406666109332215435674762870920710,2047364697973484414159784232609026472023560,3060335275214119078536250463753,30845766654107052021258,3763492480676610673863373526539,102285612557,2387020430027524740010880538129,24339961177118137820708011818653209,2416745504574418062178744145434,620380932233207948314947548644664959738373445699232080499983914537,2416730997464582686614689027626,2416730996431510964296309413419,3842681951956134581177951196716,284123838835811646958573101,1248192556024252897750059400435963356154521565572306485,460619480228118677377422902,3763492480381300674281539540538,2387020434898185801986774013499,10385831797359241744817104956593725,2436545287220307378776486647358,279289906678997778231400000,28337567983399742740034,1901697160333869913147228952136,17769470778161000238398614088029770,24795162489736195118667,34535493832798366832204,36306615475246240863822,33649960036439988278867,286549955535177423356171861,3723985993964926174641591162454,3109858921414632362678089487959,19148892559436573398894741836928601,3050424501049698372588841571931,22717170333585195676965467746670172,2287986436843855914930518726237,4090308651047897095822404163167,2069121502376488532258625379062502541661794,2307797108824925572868450817636,1822468997229237788991648175718,18662045389798590186104371927848551,295011108088942715088803432,2297837972314715717163786212969,2228552016921805903403476981355,2228535091960079097015898347118,158193710270861040181265948287959045745,2238416850724183394544560215666,37045314008291889780340,28337495925805704812150,291386101481450518387627641,291386101679666081696847483,2297896001934901052658784933500,272041074704264614342399615,256320609110236663533704832,295012731672674566862411393,2436538037945628872629344212611,2416724951802412882353000191620,696981374102783328122250460749541778822796,696981374102783328121069797064632454518414,2228552016921805888008971622032,1328615238961551985241418645183443440244369,85080409585200949090504828480282990234,2387034943336042406934912079518,1350403942564537833399225782042702287705763,276876482852898336196400804,2931643918988356115240302417573,164178806342241250217923298087833441959,15578742729772703643040896451090092,36455018197933184128691,696978714185903634628921937929201616295604,298634195694498312483772086,2436495720228595419067758450360,277154422952952319775224271699652515517,736400263281065555128501386069791999726201117893203652,1361274370087642351887255617601463289648838,1339506269842911637459223167849955852293831,18661936420845493193325855960471242,297428959638095568348845771,1372184672503439754331684607323863545419476,20447154954256206821151155791468247,1372184672503469469728330842999769879418588,276876482834883922386097893,10527198655919913101539439535556332710306780904,19554590224376052361844830953805545,3109856503562993133419739551466,10225193418219527299371861103900852836386578946086748231422,193451598171349688572155647,28042438110221288937217,3549179592655148803,227305653569584767202825989,2347411190672353560814115886854,696981373615926269470915442552304879703818,1285060426603059688532029074533869735122699,33208084954392925542157,10385811996363685016678019982038799,85080734113695610434880810926968805138,85080734133492979066594167933251491608,19959772940112653781115855713048345,2416720116099134423836301367066,85080734133484510092530887390011889437,259947093583189105867265823,2297859734160186512993977931552,1328615239529489181629569740785372501120801,2436561009897618968197820127011,276876482852898333780481828,461828554846816746537981734,3060338901991577922423774582567,2931643918988211984657721595688,2270449032992933821782380903406934020233009,10348711026563363692348696702363771761456060212,291386101481408735602808630,229723062631075845329590072,301050571432054504695732025,2436487257009826217531498338107,3892234614885201898028365322045,4143813095423579966,273244834714925284021344063,3050424501049698372593137063745,24988522910625383073479552463050562,301057360770741099560048451,4050661917871631396599383660357,3050424501049698372587767830342,18243686561005654557808087485114705637470836555,3423140386208716621,24989127097901136785827552086333262,37193104124854432077649,32617194547928806299474,257529537037775644066322260,2416735832577565334785567102805,2278081712621519810338830161750,2466267943767591090154230519640,15416493386690639870343116580034396,455773889440793453876877149,17525824341162468728607610947966816,261155133526676654541412194,222466703393909317098968932,20365421138231644363140675460994918,74445774203715787254945616538280204135,67798741600669224645452894423341995881,274454203490631046900324203,24339485793635942417321298967959404,24339485792427016597706669793253229,2822654423304230979103673423726,299849025120701883803277169,232136189759849295519192946,295009779797257610433042292,24989127097901136677734560738088821,1328622551581698688971666663038947820574582,2337456890013122232409830594424,577178715886279451109385750502753301632890,3050435381382074904257051629436,36749337333015270102909,696981374102783336583550101968689448753022,422248705955713,32617194543530491058050,1901671769201714720458137409412,308303093296051953671116677,295005647150023188899534727,44214974365898902536844484252674918008472383723401,2416735833167915194939288622986,20528215254729396253992505972135819,297423351251352848142473100,93912587309125650587822872748944130724882552985487,3050387024349290319090063021968,3050387024349290319090063153042,262368634679266714182948755,3367345621852282959114673985428,36306507388855183972246,297428369414349415783274392,1546370692859918862853756888927043240728475,155537363828188415961799053077890733981,297423794045288006176937886,238184952586128548187150239,2466258269556732706572237543329,2436525943521749829172438276002,275661653210286653181663140,285334093019179959473772453,2228552016921805903403476588455,1252388663997044768903163283301146961123241,295005647204103770776639402,295010370201167567222085547,17688162846152130068757161623689133,74445774203715786664649797383481399215,36749301299813494134705,284125314881608709078587314,257528356446190115056555955,33797732162838648166328,696982703574227492932243028544802441140153,357850307612056555664676795,3723878398533872664338930374589,34805427028982903952681496392341438,67797524626382444011397843746247808960,3367337155682124784364033808322,20609315192253433193377055350200260,232140323704228161607473094,24015373314535170207209913720805320,297422908529501671079778249,2436545286334863663240038782922,19959713518990767974763075358463947,1328614575402279006254626475759527662720972,3723878398533602450560311924685,149555675508627120747522684244203804626,33832327020619486815331351280916437,90989450219101622767268362187481719517346709641176,243021246520722781740603354,4090301392622498481252409874395,10385831803404314033131170755811305,253908023169185270478725872963636598763,411053226980487224038823918,23123185018779166221138430469642230,249922448552426884191353136115234936826,279812878904870586479869875017007011839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9039197677433396718216756379529633012953324233093437517817481549632408151893757677187233994242991973461913711849397560749112675579754420354642301264853429314837702765803468523580087182594626401494323756249228073797749067981731845926160949198982815115039472007287798895187782906345485529886283982010492398250205521090911618438132408714639740440083812212030487514733776129243668489133535833043156132187717491705300608857097640165061335639521393658940561368911901559061812393843825143758793035549471039359363102661095179667473335547378599473072438936351770200920285243624663629157177957456211047831917941915628356960292645148550444887732164144502738561069468684620600354957261578946593354374319728268315236199206462941043787478348808611631744610323099474054187256620678169380038273907990592570534941380555944228750775079992996967781627660146861158172227331878579253102371707386157559282272108313491171317816140920473659812774890118155765573575379495833969988711709841328183221566314035253522262713798770269849869606723922853648343138647253745681836746556864526162724577067379403464011119378914322446035955053784243815992301499566073271727818511822778221472230731485605746347193525311031194258861240251964250524956097213613110415747900123083113857129459975888489605651397491864960052229102830637791834182895832970409557163876012005779546716781737314815421719657817983019067063535295457544413195488074177384921382945758140574459196380747766347800510599658514170246996590525944573742501570548118597382665702817659286786763726928674138449308779406282130503284873616898357017619111276435310446111958823069721064980455373604297496008064785638119266158689944902023482494631552097761516960433956585635253030806687903031073656940730431475961028968054694371261691264524036042154785449547204857632833182659344378022235622123130236926301213301515649241334240959319305903072794578361934901046679845402481748279352081023822304849634823866278170558108072096641806781750104719933522967081841461269419155688464562472462847945360134205690908342970947501483414667500914427555784315346425328996086911944137494466814172787351623393823987696462859920008456133974881605754582132672355493772765909143957504813778576973303301345496783006380165563312978889163356228560275275756670561165365121554709834001012170260020404735399800901136350307723676793648162003079068625181815613467369185730524809383258558126572810532410714913413673248471209956881944100890227799668445293695359091026686438021658405399797997337117764548960732951519092673134507516907574285913843453456162414654113000190174549053160805085188326545923444425538632143710516807015331667604886664004402794021392108604912978205888181229922448160791675311910622956202094586704660176492378771881559489283808195487962167415488669247877175313925248876351619435639508292470828309875444894732615721772854473741443268720883632316090045073453637766799851010784984003841174463636626130964337310570588273995012379484882943798982128330294471242726092910272236731565521532889325889490848865417590933290427823648913840866832416743946446798699035990243652216502333772769371348193007690446171966444008845106001346850186137252093094466952287753777532401020034547176182907957997808289691644637406610555068406472218098363599998306930176546184557404808849632543745612099614883390233912861314570300281026665954109075386846033019273654511254967891723024840015251844994410340756957455049964095495180628616721241350350838164679187904164653253619740146053164020934727879054952635643997188229235127551784058359432698169274338986775051485315590271645981562281162913815276975595164396399194790754929568971354241450600212825005845902702624981508347661073205800416927635393788444649563561922280)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34156845574283226654767691946825729,85080734133492976262689068722957359108,37192869922289237235721,460614315662265969858451473,33797822254624552359955,276871759909884328860096532,273244834714931881091110933,20284826335851861729320266833139737,37634654943364911503386,924931777783629687219590047155542843048823326352021550,22717170333583424771511195684870192,3882326258719940343936451811379,32616690140372225660981,37192960029470452226103,30698553024673011177529,3050406367162404153155515979834,33945143977044304173115,307104350277216629134727229,307104351286161486278301758,680645826161727554313344410589044968659008,232138551969926839619196993,232140766624200333775738946,31436639006588096059465,2387032527107716926675613653068,37045295993893917235279,1901671767873459075158502283344,19960278086147424687383575307229265,459410703171512495842433106,276876482798848542256011347,295004614078322860752017492,20041358196074371364461795717683285,372357417537512892522469462,459410703171527889005484121,259946208121428378947197020,279289021235282238562310237,291384329711228145885452384,454574999820965605759785057,411053227052551430178740324,1881896165367509754192568359013,2436495720228649453464509323366,1267801730861713414372449491047,2416735833905839001066553907304,2486073775323033812326495164521,2169124850849731419436969728106,3050430545678850488933465331819,1881896165367509749794790807660,3525804362518949643505245526127,3050430545678742395942117087344,3367348035571725408464978876529,132938378350957311183242123299696679028,10304702164988674459868046803376246,8600633083084024112648552952436855,33832327020622881016240913838643320,10385792185693475230774514389129337,10385831803403870788840456084297850,1263270388984785606976159265425265105311867,310730685608816434491693181,10385831803401509677656611004127358,85080896432395979681468193672747456639,85080734143368688774363780433075673216,85080734083947566003203784101304637569,277154422972770233947747054236986677378,85080734004719403193737504735049455747,11463938880508502269021346771111344082624977028,70456386216586847059251190246918002821,1241490983080968519200789682732888321464454,84046380658017714139337868666884159385055281551495,23041728506159402204740819974920331,276871612173769171545462924,2416744297419774144188359547021,226095842306254599969642638,2268132247813176961412035647635,2139417916241367092773257386135,2228535090779325331316591237273,2416735833167915199338140571805,276876482852902735050086558,372373504827760416759912608,295011698492797670254876833,2060143812922481788996877981859,284121477454383237738666150,696982703574088819461061451322748981090473,2416730997464690779602815686826,2268180609716298340578940164267,2139382856949714265776266057901,251482546378121309394868398,253902993706008952314042989545632241840,10259567954076958505642082991887990240126703794,280504588657422124186736819,430393531643407235837728949,19797890041790804217986280237177016,158193710132211755781249296707784546489,2476177510334213606610425714875,232136190786685404796590268,156867889997223168684656622728185387199,296213834703536110908840129,372367009952535204732901573,10884075942557275600637191778385415789967579336,10884016039567200543710345540374194136205498572,1328615239042711351141929650579851876243662,144236816255699510408233278015553935569,1842265156787323341012868405458,299849023337186274900973779,30911541116865416832086569659439316,3050356800170584100455439964373,232140323776226382017632471,15578683297769009288208008463947993,2436525943521749829174854392026,2387025266911683102404143880411,276871169560024181851691228,24339485790008722218605243905120477,150218342226820857967099706199779580126,301050276284162520556804319,3367308141019678070733075486946,295005647258153567937763555,275666375576769522827925736,299841940706251253621758186,232139438260495031362689261,307095495515865831752833264,275666375793045653396035827,308312981777786339131889908,291385954105731089848113399,1372180684819442497272825114518492808091896,297422760703314519340652798,165508845664166816709109368794273290496,225993748123297664182642430146966755585,279289021235262444668557571,3050424501049698372592063322373,2436547711122496689609221282054,276871759909884336914471175,296214573077765996479420683,11106816582590939504150934732870630285139515665,3723878398533368230394339825938,1344956105193903735217760998165697771084051,302259202175839142352951572,2693850619857224027070871640342,3486193907448908450652113344792,2387036154918481699859259201817,253902021709162212166834458,291385953727318742602651932,30586745259800272859973932164880670,301050571432061099081242911,301049538324314381729175840,3050406367162458202950262364450,89162127075855619837187561506078106772426585020712,285341177433676756256201001,24015403058946036005546125238114603,33183923690242615170442493933328686,3050356800613450073412544403759,295010370147117773816502577,23204007592449162097017086804531506,3525783811222792113366019250483,155538175223607765171518508151464794421,146896732600570261931059134124626909494,30107896902154591836471,2436495720228649482054496196920,284124281611710407660214586,11062498208452790201900005015114915295308585279,1045415228786829455761797949068030960081216,82962884726381081770431831518869366339717467523895843103054146,3892315606715947087957032311107,4011157850487343594347348236613,4040868417629307667988055333190,3922026173857911161597739407687,4011157856686458541390476351816,3892315612915062035000160426313,4050771931744475763144120211786,3931929687973079256753804286283,10225384981258663176892236027413526785121436222618910005580,31885849523972140216861078991051085,1045417887567339584087673761923824240171342,18243686611517535748265115081422649414880794961,70157475927621364842152951620961866080333196368211,127614975214273275823576868114226682196,1045417888541014099398050326985730058033493,1045415228705749342203498732358870035994966,8564166793420803048093654938728425091928103255,516727000503669516128199443003609421879353213141260218024354519384,1248215940095062577611079356748982358867748341816695129,295009779797226828402891099,1901694739825431200318865021276,232140471368281353145555294,8564177683784798918624673400602329491743906144,2436487257009934314915255261537,56377825827973983312226,86239034462085451277301391204112160010615847393635,299840317266700586930936165,295005647258153567938287974,3367337155829698736953710188904,227304768017763045266856297,2476177510334664025948669974892,2337458099824367543779434043758,10526997206099996416528345233401997018768873842,19959772942531243344146863953222003,8564145010695967387958122796378375657061816692,156864482255269084122517870610877520248,310731275904626793197345146,2337478651710892959462247143803,5082265909347024365172429729487232281520630113186123781334235967854984,6228783314758051653227638200202211861935934995940681718161,297423351251339651318585746,1312287004127351390782989340179798880688531,2416686261453242200233012402582,19878583880573357099700322149079452,706454823832555520947277273453848216498684714333247901,748375075474545556986264200239547564708832798788557219,297429254335577019732662692,1822460534305670535827316447653,2386991416988733892787251747243,411052931922660649335396780,2416724952245188803124070226349,1822468994720084232015351912879,1045413897773644867344281700130785151031729,4040782583748739252703300098483,84044908667263852819730422567269238912854515521973,32210368003878269464707326762228151,162184315222353895374032518914072779192,1312271049821390833731057080786521673439674,149555756559036164061946588572608895419,18012919148377662056769283984923068,3549170796561996221,950852806093569372071737760192,4090442841961538353041260878273,37340263726481544944067,2129479336930903436314551294405,20203181662396659634396659433085395,18243686611516318437253807616320365604525775317,1355812571035928406527611609853674123172327,20643184194658585952563981906734751869258045734026904667473997741032299329453746756072,296219591114641966700993002,1285059097293785711184809956447854457264619,1851221156783989188807646457891859437591022,156867484299498984165461861715700357615,276870284008211258962713074,257532193477002053305342451,85080734133488140559410610212701116925,257528946742000473761552894,85080734143412212612627101101421533695]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1333831336724222068717044850566923543462504784893966864305673186904240063398480785865091420551545540345726293814415020721762385669552581992323625429425351529005509307608245595073896221356464334253653293501324593205404361266552126222108928277291743563859781484179111262351874618874963354217449197123481557392366006877683128347057289033087305958615092638016640023105020235890164388681759339845900347254873289791953592749451306192148396815869351697735192681738454472445627546010132005777534690003121293813551906207155492634270360343589501618037477010560691682473658361118729402220627125929722406899730019430502413404805306015696726737257428608109551468816963712666856535580032326300782003258029887583825226567009691705763537578214032076680773898473124333066414986604136069168820103223493089640274330669058320670811604146521962104775708080176345316930029159348527633672359005774209475644197344744671827985957507128321058271340715736065653161055246474613956854713914991500522006938521691818723262895443943050148569335440167439674094052063917600282543953048305528970290205750785311073801914838745831677303104889318143454643210226237665414597485809753031966684121576924269851858558263061358174934488472637072683283417274337435586865302596766533567477564852302529887044749068807522966440611075698580226868722074985650765399699759433371075021646285879820114573977079876736557075739103691893252344483138271247721183896945052838313232244754689678474649564488590719204683096413752962134549770633151810383801343304688828887567252280772164210896960202447903974826884734333593975546316049060525392472582035554474368727331076777311270496722675117072443962728913766197999421140978154187089868968365725377887033467847667739372327561617073761030200179752719057195816627977160670678314866200602170843280773462495232818745051416497629269669884377286622326194724925740986711418229887870662964116659598934329898970831457854355930971792953862644150445041347544886907551155289787509679359450779190191637386941132513640845498113550175993492239986890431080747009329045952636804796988754190236805916119195413247588075578940480807671110564568008655037083590519197570729882775585951607871089872437505567958721600942943491196733733418486781189396510292233522663022893799217781522601443638429247375931079523369690954400047781442633827154954425274896291359540399906590785184949273572962239756934011000583768402102684550706804272716554861258227934634235781929269517906599143577065420274604339927216012545743646220291880914827820904403076871465737824370616257218843271563168948310404101181977450989233570603259917758833449874847769975318669605810639601670807496184490246396060849210106326559986490985261246339052918606678409664671988114675465276787170485948312896293176615981502205539100774309304440903216925898672207739695096428056933363432423845290888992633859592351091043358866983608222971925737657427595380139341398423533034938193565802661670393795204238061684857373314382344242551911341196090304608006457188342036108235636059449630570950845735895846621733237729497944095279214220136816609963531432371104302661518552132274458564838098891776579016918381753134303795076515441852723658132220406648316248035246150481362923778617494929506796073593752376573799721705359191458586921115250633263486744689551471782094271977680463003326687328053883294928259879968346987075732854283632948975688126208236757033076477561030453423470918530603405209820817814941012177490856446692179913554052931194593975238914419028003159739865831598501263090122269797271806369940785493377400906763542627097301723614598463478602783845718231434814429821046524877220660823003309302413617188200158427728915027554336507685559971186497081929168321428271655975106698958127816124401561596152672607532518306016336672584000458294765767483576196091516346915220434770587756992281308564065697602388063572967079956602858)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10385831803401509659648809564412417,3763492480381300654490329717250,2278081712621898198469436250627,2416677798529620899475105618438,31436566948994058131977,2466208699761007570070867548691,4708209471101480019086526886140016498650202777024079272482,297428959638095574791592483,17282514680680630446739420717521445,37635645818847963879974,1388501610765657858120197288761602993035824,2228560480287986919146734950962,22717170333583424789534391629158964,257527913670236370182445621,3931929687973529689284308769335,5517642519494754461840478008573883507754921158823789992507,10225384981258663411031096485055040515461745436156066208331,7552712757988553242054139269704901299230664407067864013401,4708209471102550558317183157802375693465045580829874657897,17530454770452222522262677401504685756263602798,261208879300383400614846670472936856175,3773381491076774974134491945584,36601583203448168159863,1045473720985308705425324419182185467091580,299841940706286437993847422,299841940490078471507974785,163510622254010374931683968393425197698,1339479017504862911887697150365171695229574,17282643431280419404746526927559311,86238811389297922294362950716241338421371178326672,127621060630484219685172311939134528147,143572851294904696590314289876491704980,1045473723094946712553538922791255473658517,10973012111399755795027998877694579765382486678,162183098000445252827989659291618384535,296214868171627981108353688,91352416853920361252712808707423496199282949626523,11151619521479013968128245738358380286422555293,1901694739825431200315106925215,3525793483219698919139366247073,11107023490221493640052469517211762977929173668,10527198677854284481817494464417432044748937893,30830530399284500387288126004828842,24016026984352613296048561921235627,156867727846897155285727877211539643052,10437957563500938634875379638372744106080213678,15416453767772203485967539201743538,12489930924367978582078125465343307333285485237,8564488069163022351290160446827219624573016760,70160420067054670123228758516098043945261333486273,1355848464654430051053541713705866513881794,297422908529473087269968579,31436548934595548846789,85080734143368687593267697174912047857,88064038137256063438405773735299152995359444179699,89893100700505956235102878732905139253092898839285,6302361061478298676792088426224743981648265719334668606211,6008103952852450051788704474053280856607772437637243083536,721434485042773687612369661152137117167085840530152210,3464761279269262737053561262495683492280258551403769888256318536424273,85080734143368687593267697176254225234,1252388663997292364165018034930467882408788,1252380688629317647415782918499366594419542,3464741531004225896120434465123278888824919433703540581873181620444008,310730685608816434491693939,6228816243121226863909629223116287410403103902066188360570,86239034538308701467591607020203508237276247235452,6302343101450543760861185406999157118935844408126865546113,2228535091960331296396007840642,422942081421414293229218541748484743155453251974142117481711410059,1904766324853425660813539321113112963997625025364797547323708738058996894916418446,291384330431837069465754511,127827493514891378776731042561498526655960444662052430386515723342791863213787218893085603,310730685608816434491693988,11107099698849445720747124425556550537959185330,2831152788084158062348277229724559102096467049883610898116048376619878803042409401,50021733905476446985656592044184847149369283352695081166445507,2436498138227898598116036320197,1339503611224888571765492506825836255484871,51628990840521753702450364125071238839860177983317512255609801,1634235612810014163531036531658,1248215940095051657335478030690127781386894068532059083,310730685608816434491694028,1355841814295224589920635538696361400605659,17282435451309190362815788256893919,3723878399124258614872790277095,15173064852528383440886769256274925,160191122354913103394714178018261081070,1285042478941784239716869188934069778947056,1128489725964915010551833495252864453897534347896101873,16994480126954909611442609055925945096745196531,15173054946590217608693901331045364,272039745962226158515559415,3783299521305122723869572930553,10750244244124115613556375569443665707565849595,10324126224499521857029019126663136767709385324173801036799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 141869880247361923288732990554037696977462265323630418704262913477177572857471815975365523430288175646754787532541799390975314506935154501099241989575198923705257348847809772207128724341886977536546070544665100422041603707382447024986945180432404578279813829128880906245212216464241496621140934076347937676161950336491937309004192363061758686395732645016941619069447959755947294890284920368391367067398606712167217599901160666589453281715244963499041364795579772864444388095340337860785214336835096627798726216148318531367465163122972319071442464849372486086102857339883356149852105517193746850654064157237642024655612068053196535383143693470500231669775124453354250134023921920680724602784620499469690758288264960587706602941069224981332962922872101204263667767253297968498522713207379461969968809332308023602200752859754312152854570853066159940976709443860676412920355488165358022035876241446509776641311476154604482493151176294056773575979640952325087921807652243677851391892161556251200528983685792329801393360475362316956267260824757169874086377098441389724059978850083927942668756188398857816938758410438706094173294581929688221627150044175093896461454862364464094308899941598499601255044855371196231748691413618670999884788819482203176154495689022903824464506732260940154101948126895994167103065713878471858159432633665048717602393909761101284813105378880449103408078531223849028881163339454723339625347587174644008570203780519815727851055268892569624142015254199184640502483178285745488498066212805728507752906271081299432292677655611109187356077523027149811694459022360247085427525205057463593148426909427090146804546834208603339072625184176578053184356268897830281486502919643712885695129044878280496505241174269972955026385289232869604844370072631488580750667986612064614048166859240054834581338007601020635135046584303296782919147964505446796012173041745176053010388864138318806148784064044015531533395646596967796467492685995717168807130290955505102060850537465610167972228693057442637964882960108157754802301377178763504067819888607453183490057667406513833208390464328972862754794183406895690096509404713350588086849128456278883880129303268265213892464027662770482887023068575931374114124062292360904289559810590740633133555289738816858847251751005521545318010569245000181513898446736767700863928140507708716060102977183311376422065712105720661763918790718619420142836151381124404565898302483373029159953197733645903735620517829722878858379393898607883278537195662490738440346138456725983567338682061554456195776438915591524715623618165106859140924874957972207360021309646951004806330122480139985909397137619001011494848643109701312337723009146692830916718760252730760525297897805187287657885479219175823276653283520115502989442500880397112862666922755636817935170779270244299813429727821892759772588353419077788402292468352894945988222908221053998106578715249409687648308455454367001825690970961519493405318815549971819985345204886075772563559063229546224349277455850270887846248992605934366906116294491307844294611041741405210601919396406979908335831367483047461393168270723047970467218659041630674376351144610276523384128490710599684931103769352)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [49419132258621982994000506890293094917042192375298254526487557,8564145012689565923378682229689880355033717766,257528799204083280590969864,11151418072988325348231544622017760805120908299,257528799204034895367740430,4708200486886075263484637953751858980217136806171339070482,5909976335693635780477973496372075088405124528486007970835,257528356446190115055901716,706454823921763949582665038766751554079001738439826456,302259054529800367040470046,1252388664727538367075573450689667468893215,297423793973223808626891808,1285033838554094122257387581832923357125667,82219280593019045320687078658788135310673747909670,72450228210301701258760147431847205928,1312285674331448143009498852656150078299177,297422760919513692418055210,38569651993259867140055409773802149925856735255044244239490104,5136266454100701203770741077518656768344662560250953357774398907227205,10437935793404986206101029232556688203568913479,61871822892486851593758514216493725713401665331351449774529616,162183666145628870042725544627421125714,90258253102388690500386347769990405097724259081314,9220415135855777749669430827325092412269382716045643684963,574732601542172836364871418992261672541631470937251116,5787388677103523044582091303589793480513535175838256766269,28383405279613801793859161419365719434751547683542755101044403204208205161,20852545596763182688109845778570604,310730685608816434491694445,10304702164988673883365509836873070,1423018759040512612095359149742366782021652762070556593801243219199844785914158477,9220223589992542253722355180818658258615737640815565249939,1188397411684411861725990042832907660724979463801216406,43844125967220249456502716864077870037632068340123344068678882580374953370,6228816243849657931320286261285815926548014936744671485343,3464771155510875170443305937719027356583031928426035698769149083688354,568959695919740664316385401757842594358315969664905999925294053010537784432871125857961399157317767568895]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 567167757145884319404310365103528973393662506235491666485309812519386630062329439122756252782864131511830041583299669923073047465606768503664185041120691964787508863594554573399588889687240733309340972641325307167166781116332852494910753283616601628450141815601567602003362988941182304403965897962820592171430437885947654390039483006984764828026168962153094992891628473454160534091836909005128119417322365714167095806989191632349988156019842880058625268524930756335628308311244684625131792547070105653729222171499703554892639022381173229133300392762749985314806872616262297998126152439254458136423922198460521034125165797721283922583105013311749345298671519811403161215972972430286661146003914404002325876540657122820441064137684688165220891212776376340242796673726940744197801172886364379905155496294807375778971444940539008536069902612352670567885714793567871872206537949705571480129138929932631569835697647198582386100741248323863915904807798887741394546769048803816556277102475407149604012722342715220125533929028412215301448243688913225137086189829661528561697812515111158323682663848251297441183004411777502447815750969162094792577914427745995625225991032043987363092880944764907043201122536507848589933402561174285106747645024705692600602275000257020104979774144360507710759164765216405243499156597704465448467717036759387176917597705472591453101936200670730429737627587847056463642232618383729327700067920911589048204725698785920266368344630183431084976703210137949716528001668782733003592090336147169340226030993582969098504893450671735110581239479676124863658716041670107272018139984958709437784634974140959487283248267353263616641507358776904232985916776030292511783084923282227882330795413780494426184599713586100745917702867373815228373182409034229903768043231882809255445946319534014619070524488052364126908270497323141657607734521088322025731932073109681956346769411130239482330222562422796263247424092643719795358874954916752709552656104969776116842845331386987211791184006627474585106355754596640539566426260201871221319584244903588138569778970654201854148475234552427073282025478666576955703141715782039497349178601071480064519874542690937756664634459760164420249342490289751345928038384405089154440397447210435520503434325882597027760683290409764734165346014555153804713864114332215266939451859837290969348704815538021321720199665939202678642915868366443645269507053100173259806984144079818003201155361036967880845245252916454625468178399710135858645087518580907785774861355454860122937566134765300542833897042967991980505496051904684035988110612550347450919919005564873691432458897734786043885327970567751056211184413089317261367113626170013568188213753286874564878004151507363310177284433374369721748696243673654957697105748039375255168971992683534473549426055202687223025224351375139468484540447413265567700547891992900291902351821879590334030144314957921983263244090985771167256157)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [14328850678956247473996632538674905259637959742880889256909276735720344975287528496803,1128489725964904090276232169194009876416680074611465955,276872350007501119050227429,6302328130921934438696459631965838253324376541851192041461,224886768011721136313114614,6302328130921934438696459631965838253324376541849312993271,1045471728847245426822137214483291562844152,117380730438325560819107898052474973410845596409015393477975053438697000895698718675312639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2842915843588026391819614297436144319085125557824937043858114694159454980509417628953595363032862153786792450625137159269393042898194476280051700773054531831170697794169274634614215051313004708681981622983097918849481612101651429446735865092632326153268111352108437215640513855952509982848469023332364659274382005888416261980862594712885962074091906828054556286884424086395964715484807758971837739919824661822940965504956465379561852261985655179397855344543968734850491297898583807913258907290965162665816783965331159109638819280457815002612299080798355708848786548403993929803919566329836678265070087456372441030832800016362602564886047036946541997416600022690422955843388653236769951472746185402095177406330341645231124124985637102728165327353312521375100192710162794581531932301018346591916053545165583730100923566444305388235285461324147835156886888946638907139013506225600237418499710269321528237573059624038252554278118426506225676947372111216575459198662351158010417571404587513424817419791705635631228404539697830389951408501094612315809656260747936823941403977827174376961891626540686383694520716791871292141444888139751860374719656928333052445195323009138284099670959845956185603225682488612578416773255086625062389981296998688603200457410876409706822822511162213368238802705549738820391655467152917237613835232204061478052101836893397110544135324732239688771393404158485741419369415761194820419301807017744130424784804833216275658006044979609315341335190639794647717379848258654201642121975048373197330000980970166656372318491258492455740493030242451493873766248846145396957024410145261802927134605650790362779917197049593733542887495816268677835381050444891039838514780344914883301251370900186434880144929473579691536885402132907197582292654285852061944306715400634259028610181657214367402697355167673999744506711666873211590287586233678634559549759936593065027460646863852760081509714854592693056539052090166349267836319381156753686314291537438026330371674459054424831134699449766402270802800679077907465148483579164051192683432098321741973864268810119079568684270872440162921953686417310874905390234757657684125093393432333162936171595317419671603941630000950251426091727956617630577119615602254843300600810125721309166112522686492736344732104495244761443792385942959376533018960406919561550545392307582782351100143155021776620280953570943452295848242053714734633275839308926134434209747040876923508055679916059568308845306596214434778953039869039365185441748135154193160249279071820227551726087041311034540288239006871370691420615094535489266759949798140902394464055603123448983115387214253784315798679833413204832989149092355200441076633922731888468701134054514215462796211321953233356623713184014668085785893198175364451834144573290996323636070440033744710827124673465082856440)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19797810808792586675075819711537301,132938378281615741807996790266658824380,2387027685648892163385697050996,11463868087815961987319422226881813474723144054,3119871254793660600490816971131,31436512846421143691644,17282514685516333725197937416348029,31731696813386354172287,27747164064665387049344,33208012896797813875073,27451998048305802027394,34831578539479455080835,264782354121709476276445572,272037974948632716422619525,372356974671531139325010310,259946208121448173377921415,19148862829528684590510480895779208,259946060457416992473522569,295004613916182279050862986,93912230382840346230969728026773088875369341034891,1267801733813949064304158613900,154207811155368126830118547035684610445,162184477422205975481192584299027636622,1267801733813660833923711410575,169494825532917219008813145600510927248,152878502029946001881809438293377425809,10385831804610435641393031767040402,10385831759876785952599403114963347,10385831787685473950608843332297108,1399406600569848072684700275548125302628757,1252388666269159973833262065943104182034838,30994017786378045936772819428778391,10385831803404314033122381105373592,85080409446521439331226377345578443161,85080896432375420562882314982115385754,1372160081785507831076795105509058462753179,112909565666949860211867675157979405747067608572318,70157788263299990480607509934066420204546237342111,1125538957013644744832694192788707569857095777743217056,620393787762087935201043542103521454606099839816690817199147000225,345599705576679450970248685269111218517635137925245470961431686599106299208098,33797804233626825138596,18256159483010440717150310149136806,155537363788559827299395370977836671400,10385831803403871311273408169550250,1350402613336522241440953136410599131750827,27585344862694772468870785960681901,70157788263299324487405764427816379472603009720751,112544190219492214267607110804187729817221080490417,4708209471833479875490392840418331920369631523406619025843,297428516934256595875504564,295005499630151183516180917,308311063262366074879844819,51628966287656333172500317055858494433437044099985019241406933,10750004659414530742772284650541872218858594775,2545513032424336043826134098392,11463971548945603791234233462497514593498178011,137392483999952065920504361519485173868113388380641,307102578254869650828960226,170825352048625964995509380821403279845,1904778085318624304850295773480540616268975330707320588725011033733669942050202111]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 66639169324115474210404557005794241522319088617476185883808186531094526841355801854695345562878381375935519059529210094477541969786169467087355504363775484514878248973708171561606225544584808560164715880826278685704542074567101005914378287756629465342469283849971278519669223609625931717556899639149945450017898475594611259085911748925415474635606832987830082231352085474153122155926071676779290510856425019066403129370673708616141023841745306522238806531930030024814469928248195040782761005130741753533400432413549462966350154246152737929987482158009799002621162083734425013211565592826636815488677414808498351343797677323867910618943584807610349846322069879264987750680655419821222385661442041763638145920072758071768266988802007341045954905921350550105794863044679743232807215644033805467027290947642594900132176101229599925600573079879729574207208424733727623206429109253313810967309080508345897838271936787027695178297420216916298614664117512518049199479250461313286871161533881899605895468522273828450749123657817844779792872368098991208175283145644274814904240320130823304907413024912004627346689939215013629572728994750380016453639058463997663665899654576067833285428299397272306976165741762310993127273432322038209136307727709135349255127208976250330616146419203944605637779086195014448019014733807055090236070679086079833217299834079961428018135052312017803077877875890117865791481931903384796548556883453934194120953721404876875391757098605857914141575790683214720322063408801958682504048150091133050539974808848042347262838276143217494238916976311605961529246007710802036429536194395495122746612112243511330844044869086364689931522914054646941200133949591866169956893543157792850951625510770683070101073173473147724850427220269553916102287163096236174681264165580890346442568890116006190189940720975855898224602462425653422250478724239643424637695210483813187786891532299895775219890292203859381810650292876746222585671653475565277433724916453239310904385348662963395821436801163459998520728955152530548587397686497162818613726331968405602077179046852532711953355946186650732890831562354100749682986364949161936140270739178790200274200434600079777187163276526482499331661386750116073534063400895137514640887508173113378552146539395663995539368031901987365539735764039810933147462864805317935378697483997964751532151028454577299311202803933693521668644070035096352111139516538160573391894179670203787256521112734353058744750618835376854882049936539487007722564193969487906919245879228627631061483640538214223862429715320941046218115462580959898158865467572733805070709748279011537977789198729293126843154767077630905132378913472155574757977845602265595995710896203657588390332184160130486022351801235439368307819124566112935090109332978465161118773145511088753638338021714145309829309826201644005829510755288453291123894839967364154834025007175297601990645071883417383340583688921757319341161121056864996990785635349750884791267161976275492907617440507127791308819893663546543952524588309693113298823187546252148637864183699550123753266794588257726551365256004)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3525783811222792113367361430228,88064038137256063600734378833785194520983415825111,76734430544409790058003468433990717315016251138179983305024217,4468072241212072667,301058835699517911549027074,2476177510334555939558418129667,264781763735840319162917675,307103760846097399959528238,1267801731894731082500184089421,32321956572955123753836,32321992601750800540610,19797979183146072394007623774643175,2545499731878704676109046916082,155536227854777360888154419647360279540,280502669871790268793136117,295011108070930515604153335,276871759891869938404860920,3109852884902137712962876285945,1399390646507127893786728608652734768260090,10884048717309465933986653676104894868440130559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4424556172487952336189466051914396147758097159369802474072940282546425412078562710039175990250324588142767926271915390658651937346129039738731856290484740589820385783982302422157455318617378339719621413856263998743253323786695734659837854868621475708319102330693400400682871982375760872248687678301725219956222277769251221784317480102514908019031691025636679638127219530599378609699086059760665488191627662221475266946600064283503477935565438998895774389251523828976459141918950474264076880576508713151050807418186562024213418536760398804689909492143524995862416938081406428316068223501760646516225910222675515470444829371404451827561741822686087128190180960528607895144389411709535517615689103293439848791804266394125946220115858379910219453454970964308285924266031515293432668127897249518043973419105912864114817524668311388019265831369724965228990927826958694996147889464973013092863627417124587414993330196390266502914022920853958192513241834457451353334955887826878500793248136591123971502649366884223724443457843210117048984993640378432406185678519013903467006340391779233130055619569761860132671053277739721151226797982094752207241124661311749284491178324844998827463815186241297581231510276514440353858565963864214379825537874340366076698280094438669075314943842131381574254507009016804680741252407718771010308596535867504932572882144191029800553723439629745023479596286925782088725642026013026266630811318141882751168460855538072801108925883082114855351352938519156586249916646420048860801358142969857940741301293292789851603844496013966554655789306958871094442610248663448327420501391698819911831821187229316011651431646012254135403681825717270404146857955353462422472044751104145933431441654030120850590012040391964226683474023441589846835348386190413694312257336263122701797073702161536462243525445627311563542162576621066141698377003187187339298238822125515303341722549307592633450287993237562316452846725241651111709212339687398188007964285360302597195641268430752382191408163019518767495739285090344540789686397920221516823765510149203263734154379703858636991481634879465960942911285054682370518192237754428767237078002550699433501025988542274077584366864939986190170124030233613682801574952984802378758840452741676901191407222259731780207605808523726961007825168955349802184605561885039830395276654729327233502509429448648073864080971276956110235717461841149790737592811332751672556482562775383062899510766021269462914058778616751174071313407039618295961627839416320707950929791934624841939934288220564031800425912569549005570790006384778101971345165439749056465303980984916209736762335866958031083608334109052198839440839126736225503247820774710166472048012955462992392015808431389207994249856535245452899280967117947071843433078467451782628324864687379320066362534547433197418152428862154279574957730891017352959438766543665102550241417336826392530494273144637312517544233290658811577630765)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [706470171562447216413640861789610167044150202883646468,286547594045691218167342092,10214906555372179953499482392727839810709890080,276871759909884330202276901,20447016290455841378974566117942312,295005647204103772118819881,295005056854223827994551339,3525804362518949643507661448236,35130341737965144285558032160433197,2971186666981141018193452114990,10259567941447994312974527878638917287021650991,259947093583189105867465776,92816416294496213311373881950473363116320399205503,422945295297502811940565056722205255028171107199716970423403848884,11062411096165560218821840554970183393888150751,3464767862894430066137450953350869868859528651006625410649594681795808,3464767859077143035417108944668308772747574717146010153696442490725616,222469359995307095705199857,769327529794590782760782537017754806818462089033459039,92815524155784623690052505029704911607510734906727,11240904170040872927755462138354692151061554537,6302331124077287692390952294899055400583172792855206733248,1546370695132143046400389236936033060922836,6302331124077287692390953025095515319763616025441356129785,1328614574428545077074591631208203300120058,6302367049616596099695026367558226557157628065263852201471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 566641019737294940762807337129867170852222455784045861236409121584856258990183232119627471058418232436551804908545977865799848344570045198445727059972415989611569002006825764854338261198744766503317188143994546732872042062923340902013842672541285085809014885631351803916084484092988348854552424085572983705123089148991074018496334115090488054086491105473936794811589315959700626891851816191854731343951377695810360580643738416356966214649658649612937482025511130710345231090229482091107206844412711181128007932666978099102351495861896763645180313206863901309665400122945390537661322243218324266096830995459012771827740053492036181000549047643359982081194108974801193525354742503958285826115146378747442720246219113136444066468555533388103928356685736236179025414418595944044648585522985932869992311320317961041487051860323672085066683451742333132991001204054210169508711558044386018763219312677391975909514454281720482191924956348289319972010337390444543620892035852237759617013371704241981111941973828816131961905717160650677480415090267498952947137960776857477491847569688802256118229721871791688637730663366255830241408618755747561966420294435729522002715533204820294715902880576254037707167113362498181468848679134405967226738069879678894246607580828431529633744178566740803982159088587385757217421728912790025498520840924137600281655075662424547489274211510652046890098218472770070950817723941968553357944787811165549498395989504268251291338244418779566540019694186192089639106123840767630011294590493030173489225550993632157518266772364279392499294814392406390499985585695285515421622879797977382678048164108507004136337173158073482734306737260255432315610298200903768243798537494541625208143328369262992231159515325224974892498195907435495478102717921389706917258177363153787245520640359665027290645084970709338480858810063985613200728325587931253832012106595506968042101532815352655385438058620525736557995790830006437793546848005382812294273285350222492591469329346376227233264662530163945889824436294331114813262924011241415870025027763065311554312991370697551069343649521443703859647122830448031198610770315803957832503652267525910405641053032486394253257499768789183517873378623653474499725360753279186286549558013517414467548607641458646355009126751969525109116128978354582362044284390797725552499451394311671770720206174709686828563759613918448222118039661548493478878629629798449057128381132794220017799820374333870760792657262615236877159773327865807019049921726911678649873184590931389556443261763555115706004705764646051804504285644094874725731420532170202687247273265203322450442284247187668746655243586571277367396028140152603365321282763146416892735538507238170200483126835162986507173675882064459711981789583939968000814476707430477410057089540591752025321188538503326382938501005120977679819509227172209164435954147275571843914159066580834052597432128819513314482320000412572467900)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [232135009168202183385458180,2297893584083135722607916262997,162184396292547006478831984024659961430,422945295910599804606098058526506697705499778666753422699084555863,93912051976878757661228337038300147316706260199045,15416493386689754300513593473181320,273244834823031467629717256,1312271049821400737251371363850716199266129,232135009168210984311367506,2297888753102674166295080216403,93911516579318919718895363212691075230864012912491,257528946796050267701946221,8563976214690183759764965606263517004880291695,257528356446190116398081904,232140471296223759107630962,310730685608816434491697019,6302295194155258677712029306676998419926119946785110534073,1350368053246323031943475165279698726725567,2592647118700233624630955820315989345308002327846361813342132430253312681064816386272082096127708058043967254178248435685,47410361569693313458096563384167954460724824800476575232436199,2823706817615765224140683822550505689278685486849114227940566946467363637980735487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2798587190999983055987548187724776943869969818965998690709004464814279268342872103293353394355583229465110437110921239045946414601585888699546105094960076235602293792564685753713949244952348221925954428487730238560775369354319311512700660771252120435938544568629828844221028181846349186146137928074887711284763467677495006134180770497044682537456946929340241419844993814441658920055606860275438767909202849009967859118357512515966597336223441569976937169943515519991727037336006246480018478206956770455506040346666564030283891121096380993012983345735336780126703383853532242475816850866416390970765701872052891104946960614189194486121259331305563121203674485826464082256826762593206059831264555353755320804873378586441852850525765784558603880507440178568770912905969774420618691223659436881363106533364418764864616264997765965177640654317520499408864797182885039592944546404330652052976197817952545877198744469793357661625089182721661070547022964761090702198950057636760824475115591660894632112326590836692142328523426799614381615745895301187837422144408708739102742556210795410349466536055559020158217296993526868657710624008662706009338184854338888421367131111369102672662149364879952828258088147352674430431350088225729185023902774599070014518948744300905119816152227473322404488622800135297624093463288194386770254227722934900047117211170967877978290267976222174044410095037362655071878520903064285960540642037708557519537662341708028516217066835762353804198224677352330191000407646074497999290830248110923803345415684924468424282539624347492719333822560781890173968269683834200302208368952942798389027488192597072613193572542421688512327771438524582994420062047684351944616558164800704426841234772785165997898476467439660766386795360669265939384187794775526053893849943054766199333360833020940918953995152216430854624628303794681191010922480576505709873316598328654957585590011283228517615733412635350284131105403527332383779198098333774413517434982808382652214618367368343393492986821009017182372298139443026504522052331266932219460823569885656029057788644258072366524049075712441513932177651039735249808095070846815861676255249805209729749953355128225887634970406235530735138103742379828910479201686811925160198633444336860798052239763531074845723043897520279146642301267315799125606807378996355134466559343160694638764534029236869485365368720547840058223044450462636761975811734533197631218520711811992600435427220947457446556969722214885136575292692430323470282954124228910753295721360914901601577098280863376963820348032786940163747070819537898329342163008420553015955834528373712131231447997230551969504837051163554204295321711342445820847781771024626956857753367526223619288519761370496880666741741780120027350202565599676440700523038900603829281975733189668451802711915782199296443393220130116645997859778843830033905181386566122442422800063482585930533192420)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2416730996874286876269943760956,2416739461273719729719708133459,188755243744327666796628100949362485332,2387028896198043255503705385046,222469359995293901565765719,1399390646507127876861323619451067880613978,299840169314399425172875357,162185369996787382841289490529268017257,2228553225847589487036609439850,25475964284228668315058909844973675,19797929608717460338546900405561455,75530796289643645501057758778377270235680738477715705429174385,10385831787681637027841510403778674,3723878398533872699523302991987,3763492480676610742041685403764,166173297392874088971662289904080103544,81121905392604040662918793280667110221602214652025,10304702164989264179208858186852474,232139436386788674066753659,93912676397744316843432541815734291336826457073994,1350403942564537838235371818387785034737995,297423793973223811311675725,3733767409819642805337721022800,276877220794718876200479057,297423793991242609478183250,3733733552221550857218802592083,114733454310287781233566183637665365503833002551637,304677644092602646525290839,276871612317917347922946393,2476164204180808097878546819418,3723878398533656460770491017563,75530796289643645501041419242022050432483816584373793496181090,10385831803403870842890248682514790,20446986576275353113516451525831016,19797969280834093634738913020619113,559510118846901304955392687907894054144892947968871321131628505455,232139142680068361895061873,33832327020621847998572786104052084,151547570192892788994280447308297841015,19797890041791246993900453969013112,19960278077684648135623458087250297,2971186667128732985183248460155,3723877190198438969443599296893,279289906697023172663290239,3723878399419406447471489755520,30830530399284500837738257286867332,30992789678531565876401078630066565,10304702164989264791711600574507401,2505867516734332337680407636364,664311603554048732349734839238906694379917,1257893368645937763517066946958,696978715322273208254870365990496103868817,315962589128784830516278162759269346825531237344216979480529545641,257527913670269359289575850,257528208872184745869027755,1267801728500530170732697528749,226096285172231957805476270,33832327020622881016240913838123439,379621450331966111025310131,33502710378242754947508,3109858921119466405711731141045,276871021986040802896423352,127620817192044119705560427697861437881,257528208872237526721669562,126291913823769722112944677404126489023,1399390646507127876861323619451064390953408,277154422952923298767151708064971565507,2931641501136716870587984914884,372367009952535209028397510,473911613621687650901109191,276872350151616285113723336,232141652212138812049336777,232140471296223737095268810,232140471224095774313163211,19148496369050663838468216095910348,19148496369051549390322921769413069,19148496369051549390270145211279822,304677644146900954252749263,304677644146914148392282576,15578752650219602876309153001122257,217631442927400348351375826,34535655966782994688467,19148496354543554003092665999436244,162184964348604982543017844058986260949,291379459914890260707158486,232140471224161745010829783,232138700336730668893874648,276872349935443502999939545,291386101679608872731814362,291379459914943037265291739,232139881108508565539531228,291379459914956231404825053,284125905177403645358385630,291386101247263308504246751,291386101787695263788706272,286550103253245176680163809,232141356848038860350171618,232141356775963674126199267,232139585888532598009244132,247858129832294062021290469,276872349863381510915500518,127614163670267267549047601204593568231,19148496367843361548555433010407912,4040868417038939800034238015977,3882412092010411124847150115306,3931929693581826335843115084267,3852701531067561998249571133932,4011157856096090673436659034605,475136182460442759760325102,494478995574276826555623919,479971885738901276459149808,1372184672503439754331684571270876461705713,158193710270875548176653072965379172850,127614488228435007823202363516091771379,1045417887567339569577760021473262769187316,127614488347291760180426065305875261941,19067366730638566166198817048111606,2268138292737368874524654053879,1045430516775000372081744987637747203615224,2268138293327772738289067764217,18580588900150483408262286074587642,232140322929415510847564283,19878663114784633073274879135328764,20284311306857666481753824161049085,4050771934844069234673156008446,34684004624271025547775]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 82065816566045054955534345951210444043930914978018024131368874780481625607743305035946405554042664972174740031889611511869568007943021471685868705203308298080826467681916292265109064635948259853690527892209435992844627285430246915652434748771174708389030044853821707809378370221132453740200164787596874815169732247295169356880599273516534586602752325540021684382799115158733243155228668478229504574733814735168564949792395454883346061034323405208845294885080007360861745835232971942826366243906804161354567636700398136999157837608243334987000510500248684250960254414798804450919331605975552221962421404739775394808362126881019277915426497401980526577223728988638857221266214123705301090272084475461970492072571359280258298690064382954872440891380333107837595832913454746649860608766973543979882034589520637983998578741270271857046165222153446719155651075457670078432654074856941619333887298345167722414960341909401002543767238476788950031269774724643719187014476723127604019903507503917988689551235929367343930818111261065615478900113236799747251313542899347498433735245042743301176819885779765399585676396065876727538282825992668518264830011726746707273127229179278951737763977711280426140603889116375992402078587009984686794362105164227482714086871256630789708368326886944815654361445832090933398336093162342731289409019210654246078920761108335922692175821396774345045465834252428658855654680185132204842078292526178672922840873200317899592151300806496232386695892152175140642034999448598001474639010445720130810511772444005067445944020062362931096886373583816835843578195906877904822312018374885743740863015453900896373636375410983515354313513765812293988301992946343717436974758544994152415820097025719714688842353553906599490259829593016976210667553754282633529149844139241424176414694777528855777603464740463647768526397134329597941761343566746580281330033834039868593831289771382425272997789856866955515029233628645110515226501046707615717070669397676195665855595569916319194632161203612816058517634441332859623846776605173831375978348914672180860607635648986469262889885177074733061892714853951399119620638620622914128285470833016861879102921135538417088788012379576382745860171680825868314971142290760602736033437217277039753819378174811746175262066097283851330835464317008872686365940507616310931914639526256332626131875604810773654658199424287661183940554296148299970626341796465367927832171548972411363288433152133566111917675094325114016897455537517837753356499869673896730071137187898144433503458087073805034967360436175735837569107167944521266760545681369513189381281040746080990727269750788075752742925241791053668388669876549915941940290758103955506016720122731796444906894941550921168242534412590423411428194578622158812460863556581848363704418157892234778592383364302584708338061859322964092874451579839112415193705679810113799939268974723050690594913592200579276039945579266060261889179438913273578729321806925028107355188645149821410577174627566443072476376413525180801221093352919949594913032068782852491745152992242061991724411992378304719304416819156580832416799313710243150781834073558739571382768657205659978971269183353313020322303130155084925477185073690385173640306422020079942152344216772615029079064345271632554345394479202963105743073049763157686007608510977690377)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2327604149305917625493532060160,19148862829528684230178511718328833,127614001193071883220737512222996179458,232140471224124361615485443,2227012525819863090485083937539107129469444,3931929687973421565516031109637,18580588888059896830336919777192454,479971885738956260898908679,19797533475160657814053705651464713,276872349863344127520156170,17282514684307703107542651931863564,706470171562447216413640861789610166972085984663349773,232135009168210983774366224,152878502029946006309082059179198261777,3763492480381300654498920671762,19797454239743702809986264134232596,24339485793635942417332294083848726,295009336624980509334481434,127614975154847317939380184832885926429,15577900838654786720336648629004830,1236243318414406206763265006525355989836213385880021536,493270070439323704448002593,473927257325489637652703778,479971886423562783526234659,470300479866645750128585252,489643292980479816923884069,493270070511390095652694568,478762960676014545556220457,475136183217170658032101931,3892315615719255397562290448940,15577940457572337426774320805456429,127615705291866770207005682755231722031,127614488228418078286394785477276641840,15577940472081513693895267054529073,15577900837447484358381668963330611,1682483638330546918688232574334658287544885,127616029879760787607634872989960809014,127614163808926223946007111551636613688,9244587835104583728328996034019015050939442744123271555642,42187464059653253292266685213514553041703345669393824557484668083239692859,574732601542172836364141113594828551154429268574775871,127616192158830149749253019072460204611,127615705321573701272928588130626447941,70157654388041425697276561763165243890509867657799,1677039119891706321648783336327243669350985,4040868419843187223391062993482,16771837428415488374720427286204427748330220108,127614975214273275823504801724095736397,1125496570611650429681804161941666457480579656724163151,127613190015554162245758587489891789392,8564183138939333503914941554267785297096780370,1125496570611650429681560683874184970613378456862108244,939920938576030096657145988421692387989686211010439765,4708209471833479859177442830055421983101210354337576528473,2416734624242149630103517407835,232139438260319105475586653,304677641894839427003230814,1383075042016412920180415109650096919063139,769333011451744727852666599225714879542719804846549851,11463808176186716323516339143186527077264173920,1045430516774881512909764895010849514728289,127614163769315770942289491918337092451,424361298721289841489750884,1257893368645937798705734527849,127614975194466234899862878536487807851,18256070345282983071697371538664302,495348500155913538567064502185722454448678415357370461297461603199,232516635046379157673196674057144090110228582792543647734040586787537757842315,276877220668611490638080908,299838397850307482415704973,3050356800613450082207563688847,295012731564574978445978512,1045414564497419437977711196818509964848018,3367323858974046723131675650965,30831520832314844661902085094550422,24339961197672090489566135589972887,1045417888541123042958391472658743220513688,2317687327707719158852453018521,2436561008569273250905637694363,278084522940520855832112031,33945864616762796944288,2387027691404438459362821811107,33797732176031713471396,31436548934596890373030,302267762221753456221334439,276876482852898336198142888,284125610047548080298372009,280504588657459513487666090,379611415068972046080715691,3763492480381408760679576808365,6302376030543443629234496239949008487885349466718499417006,20284826341901213554203838450346927,51628966350524653380803637769839519496101344254705812236053424,9367187478373854858789028370464568962913897372063280081843,3050430551729400572706068671412,8564183137609780791461230123354799455544847297,1328619227943772031500840053561825533799367,4248752881947676631532667874250,2387030107042468368983257000908,1312271049821390833731057080786526236847053,1285061754857133350783461382845347801738190,83083646369913287367029703097401125841,9318147621066146431651791807781627626442556268919445695442,127614975214272066602537281915568008147,152877447344653870125252154419914484694,127614163670260012813105925155257986008,3783299521305122719464814521306,1901694740858665034627885837275,2109681968446872131483138534367,280503998127444381971786722,2416750341606096287780224248804,156867484329234935945426469988495010792,280504588423245939216591850,33945864616762796944365,36454819997761696738291,20041199720407858049692826419080186,16308959023329323477841265385548795,2416735832134789414024431578109,276872350151616307126086655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1218854191110821873157209595962290612909626815916582188655669352106975803257897129438297247846780754390282232964752130555322898496385204800598323448583301070878054009540693088916320889319099461262220546745411396614540586911376253337587204636061339677156395648034626082210666781083806148931105755345180430172340602617721952013876128055702568316843898622252753199946087490988319967139153150935868033480550939477071990157365570584190692809466259616490788368344075092966085550922278095558444424528365228530749224147452267637413621141934219147982498879794723762876586314081034316089137443616591594450157852967748723526024163591206022477030030535493983735999284225893070027786418313791110681489989016232425144828603720562838322665832993173956884313761863985246234993254022759079449229039413768571328650072066238251784259843622389492192332133223792476664356988129642629275249698039865436720091692823859672719863120492355554519507974804835756093140320380659317022170010905456040897824093693670971904366342529997350660738274195399742357899079208083264898063384142257086730824985456399135445073912277841488472792866216280367814424490498319250653490458136266353281310460927257216023104020983880747012323584756523344085283790968059444795215974623668340181662348011797448047596084692374836548669573381094413360197457709868673317022627060646365406792361843774897333424577761165445220716730826192880950302439107098695582096806529923221454513496656516762928492166760570052283881395307051436492998126650931305868743270618885235358381843111355546680959264069996742428567413643192861180333860711628613239027947672316192843379671057924519698879194600279898712823817645320643087128794745188295557904203158318956803697564005990210118874943549941754663767581854498223960860764036041642885497275111056525306723306220597415008290738939503256706616279680645170653035362799485611958725015026176297588469767804893356814649462267454327009808291186438655218517999501244308838522257996144919297355929902150805546724581124141561165182915679895580045049482450095817149418016896731274312163160911555213486849087998044348877718030802983420191586329494751786540320522658366185485792380284040050905883902798104606660876431518876392116319167158660115476784611005949484833187122982644304876441471854373972960890730080704834438030590932595641159432272917875899783732001289375944575922164535466661118560732941322352842959065787734610139950036554307046638114919730699603598516423233845291085811716634698622737659931436533012760925684136384583401623268769506806749561994360389800279587672480615108740115113337142331957615659332783736591744947915960389359989498226383296628443074556172951355241921599832943048079136629362870081183493867480260062818790761055580355281101915506728734377042849319394341289238546440307526012212119278032991670890024436837596903138680847746090040041024002890296379478795906127867884293718566515914640344078152212447512788359344794853618816246915503865383012831336578957776591636141123894774865680309988394376418825248158723504652068099448526081829087924349244000420693850138093722624176616692553770318624004600917813697552113950738330556428939006384886833002036360806573007975773202433392491042585973319393596140507578301655711701939348108445857451052056096186023745963068491223310988450664309176122338637809702180429309705084292827069)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [232140471296223759107632138,36454369591613561252876,2109681968446854117084629052429,298638475717465376836856857,769323143817780590337190538124078829397592155070835740,2327559415213290843119338662943,3464723423825255170102323683196361661571188672681212247785383056419908,769333742157961902906739698516685667821644097853861056,93912810322016833850920373354087605935259289300219,51629113476090927122092458588332893680763097214402736371445223,34536232493511633546728,2416730997464690779610332048873,232140471224124361615486443,2119595160757989855887989157356,291386101481450489127513582,2278081712621916259063003360751,2278051485786518513479669788144,10750222466051740039487345127148180819702459893,137389718092239824256752341533741352964351465270774,2317700629729882789383269002743,7699832328814838568148893549355550288653490597323114098168,2268138293327826854052363644410,8564145017343892426934396713643203384258801147,297428516934256602317958653,160187552195214980568795924941798125054,1312256427664400092339601685364541881331199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 32350284748764870986597716866406431802251655984999056964322667639371564077725170514043218685583328105579928153869635799054921169093806382720408149049482028457472335503412753551711280382781496242427758609933282968002221527673021462548267925954376698259759339284740688455742657463554261468501685069561009341905426997977613868069825619737793074729677384280626526378271665495411479338487564820464381469789232661933226124404906201698172694908492981235147982155351744512781533302752950543212231184896848708826519048418246445145557984833418258288695947816591724922037017998411455738371077131910851357007646230989122225120660605041518953136528403347267967622370909770444138415266889804353570616624175338474563639278372846987977999924652131676954747914244775615145250636418957730597453633421992924942677552081873708292161679170216197117100191919655947776887851813924245900709281324811611874141226099061201838460791845912082049804688254785580841988543396638304881760626262887692285566999649872760264498027453206344848911294867271125834160409037089801824707486726448950611145516621507917514693549061310206418816822994990297784070797418688619738769025737160376926953234038226967583044791266828786206631986009786919177832399120717926831183944588177753592358146476326277817453312537753919595923815477784219102169690844798065710009479286526080028159711814825803895385352084032664932954042920175100947302295787580259379617850334388997219318763820052718095280476271998901436535052415151219544673558911459539549616985186067622622999413254590624989938751276273656986305257319988036363515339265942713875753112138518111326518617262711828734642332595945386351990407633593672214232296618870439531651021452727259554593674192024623002949068488640440557191586340970633484494942071424737402333325069085633746886415045386541991293054100161611395147585541228499509180989703763545562339357357634069344248291833685871623370839127174617716675764408977071957120792392938854486819374986639691792051368454097546733851897667099364525674224980876351815873283168175394936662730486755737899431673900841079115682256438086188506303069255174541202250955749989228096292528126689572340921198844637387900075518808363012648333384651799884184247610123526394714856771595214206000298602070086018868461120772453862811684053121813065864760314507056448971673778864435454107396910086895538582923282511278965801162442219050508457216569845801842744366638309334837590201046365373843028651019448647836419447805162534316220141927909311494997603176157398392910517798772177368020433580180658473204555338235673769865208400965680604661133171817019836196469435628886589845510276667896957939920981191018051204379964025019464504414432358645700005056234185273129663475298342762818725317059304703238891621815227010858769110128400942167774898648734698824404142468960948631980478047457750391859537597932951631531027922265192284875893846706366064808482354406962)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10259502601251370464773184372633177853186289162,272037975092747905303883278,18199346457978675579520060051581749399906168336,574732601542172836363573206123508304773011748571196946,18580588895314337353836856132775443,253228319048638126180440218127293558296,19959792747151953893161249061416487,304677643984516255468400173,17282702857238893879192756805840453,4787213231199713579520076787789392,2831152788084158062348277352339172167441796342148014728216696684611614744576306770,297423793991242603572080211,19148892559436278196900187464543831,6302382016124380752208552073681962622035948303871546142296,278086146560290307428068953,70157788274191020063704761289083801702456093355622,85080734143406167983456963770077589095,257529536695482281176870505,1143455502731183456435861761287048111644763196685430396,163510622254011585923719047870001720957,15416493386689754228425211498802814,85080896432375420562972393574148484735,22068024277871707647563658317737601,2693845784153945568554172952195,2832481768008691151386056273561,28337495925805704818331,1125496570611650429681804161941666457336446873509342877,30586745259802043801457001245650591,276876482798848541182439072,1125538957013644744832531775038627776122556255750991536,2317695794469416295812518915761,141578360254232202386764744876591820466,249917580774117165003100735619352637107,17282514677053410103883984028053172,19797533475160510240076926719241911,8564166801396982507377155199443922205211111098,152214456147506049216739146477110046409,23042055352555132662802367977926346,6302382017584900955280959604172762869659599808320328609484,162184477570773288781391506868415770323,310731275904626793197350612,1339513581002873390441858868240639137427157,303474916703537465730805463,16949611783395188794495026658153098056706207453,277159615279532289384752482317115502325,281713513864487812422708982,10385831803404314033098185406983927,2270613857345540795815612733941257085955842,2297896008576269410524477959945,51628402230519878418778235959952498392524472203195399516499728,10883961594388574323194604679529636671127269137,2268138293475400806665931468565,93912810349254047389916312885271510803516752834326,304677643984516255467876120,16876945707096785960011804034150170,3763492480381408793662777601821,1901701994708388323206026899230,257529537037775644066328351,4708209471833479880958837950892414836686414778727643655981,18661797771563159716468668592303922,168831915257435096656350982035706883895,1901697157677070433971502853944,85080896432379053391773967959612075835,1267801728500530117955602394940,89892610285578024314813813035290282851013834583877,127620817261376015903379433616963940177,5983569059884401792606521087014654862426161169232282660696,3050435390384896673355184516955,20284846146524433545214508183236444,19797969284462789176591503024598877,153836785633552338595481368313203176173589721558879,1140462347110206457431017316567384308695307638539202408,162184964348604982542873693709627174762,9318698385035215909248432459541208053139433716473725366123,8564177693091909690005890641115749244096786284,132938378350958520846643255107402084207,10214977356039682403258874383018677429946298237,2317695794469326204028762206078,150218342266450655259886865157568475007,127621141819554637985848484439170363265,13782905965203840308396954663437030722856988546,1176157438439027450944571241924357982793604,1901694739825431200318865026949,378422117575933932850917254,70157788274191020064180139936904362452928767111047,628659075162012481974766330111080095080782392222071972187344220042,11240621053782447811093171328805146005700259723,2228558066716586897893833420695,310728914126877222213005208,19311191453972050033440985976942489,232139880567951265929506714,286549217142820971910410139,232139881000296830157074332,232139881108383221213966237,281713809678976314161246110,310731571052531972550176671,232139881108508578425089952,281709381793815301483147169,281713514026667976542924706,272039155990699149617016739,310730685608816434491699108,272039155828466208938667941,20528096412485771998985362654375846,2347397888649973640971475398567,2327604146206774641489642270632,18256070323517890667673397472800681,19148862845247819802993957906952106,19148862808976945585028374506516395,153541412285623506918211351323235856300,2287990064949570415098832367533,310731571052531972550176686,310731571052531972550176687,310731275904626793197350832,286547593829342485469867953,162184396411409803908037656135575023538,310731275904626793197350835,2307778971690590025703906881460,1328589981276605144630472566323854947266485,310731275904626793197350838,133602992289420183425038854721934208951,127620736062405704803730866324807626680,286549217611371267902943163,86238945395231562683280108851854812062137321959356,281711300255198967276515261,162184396332156248638394712743722627007,18580796889794299598726393346666432,154206026224094842821282887910694072257,1339503608385034296468247918203407140138946,1187040492654556085497959154766195446919107,18824344281917986357102609252233156,127620736062405704656156827960338689989,127620736082219999725084368461275082695,281713514260855157166190537,1350403942564537833399225727999505953959883,285340734711847585269067724,1339504273648158446061820042954887212838861,167501308057797132470074750266858975183,162184396351992309980552058704588976084,152214131628957227231124483407156883416,154209028357472144237690945126067613657,18824344281914887105900260024659936,154206026283515965592424922625614032873,1339513577595002690590849740588904322445295,162184964378319172034213272031303053298,295011108070923909943046131,1328619228187190665770298213200332681392118,166173459632335415518696378212869484536,297422760919493896913399802,149553728228927189481316511582632554491,5713783981753916177911550518374633355910900558916977963007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 82648061876940041673990488632994332646731550254402064364001864117822606767347485961049830286942255334634423259610079772277267566177953677110427135819992649185164864607613049127274918376217008159131931147107598932833423084376991168048851420842749653432415338532254971593156973544610718545544215153606832856605985901177962224284404733979761253460677062875547959318474441291666696775969628372068329499411956846296189238638456695108713836033186254673009159089944294963587781918786218017615982198676155602939890652498261064049483232126460429472551194356546361750084951018906214375592332872070629832075596931108534738870066745762967805361991638446703610364472339640573654081501874888077703983124424233018979547143699351727376416233320749175463580120629698041396287731423312119618444404363059356411980887385203310694651971021057430872779172628581148206935887528695537456416293219452607777745886356111220706788291527494535274579355352534159625532758822801094468393147623377133972570872139597535988735348700935695208644542776979124637627093231339451615680749745059304365834471510909708412208101738634284061158511763274300029132283481435409327496398740643962959067889942152565928666434753409648248107887012863587574843004954404017484324513669831493643467446197921614404084496540668410772263240797908292100581460063708210989564451182512744792283742438731586971196177273137818597408116096466190994480997061331314441128307131653386280788764978952408317121441424285623173195223217911087724163086638913350511844462270619655730464112435371209720232176175719291309059370293484203532320064552709725198019511678634377658989755022690842644398543510835423830370632467154217059301771136094583840742412619934186261659723518676242890735162000427114124551112399173256917793868896718164347396105617517850721575046180221195046292992300524629489944855339578897106315471068672665328927375536482637309661105706114639314630846238664629741850901257601720677267331470507121779781579525016337687918147271424127501801050032064000129695910192441845342115746801786988397442794783888690826849042420646143746428085676176834239357368219538925787180004363716251019018031921056561190834146763867211421381160944465572588283992185787516152110377329226574011956027294836906170692299323090495432374787512685560848231324163329330596262599817141086761745305615547510611887130664374553949983925104804649435991017260835668231532892954019880908305188275917579790611794047805320514503997573601341033401911357400520448537513114190651823740192801465746129839509332824270523226809231806721207285457413142542967987691206817570665569500861114535426923431787521634279318272643423229762202360677028450411069482162021435766042688975138196730384069597482687575496581999975747644770941568043599219830045732400682068633190746087310508579439430510273687375756427334923319501764126747172853538251378640060606197384319006083829770218388404994547004367389044867289278357940494382910627820504370333156487455839888488907548109864843847063182187144972123289264656823014219921801204921131191448068459420962060245423577570059602605695623853157418555720238503213946616150512912370895585714663463856555657608923240498140391309786363844287102343962378261166145500079772309103774934097768199324580986521030814306198701545960531733928665256083654204121613049383621389983314400898355330631701706908376810910194742862896612972994579496335401811836143616514350410790411277453827347776764477506000403419504042557243167226094104434152382574362687591847595646267524245375617)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [70160286262581485178596160990421112574509640462340,939920938442209291912350044526231836372641509143621639,1257811248875900495148963565288262188019726,22717140643576434645281518821978128,10385851615278137120480061341610002,499305107032317927720136726,4090307436956430621619302412312,3109858921414632362676747087897,10973295252252468825037418166367798193607946267,33832327020620519869034866661994524,232140471170096582067499037,1339513581002873390441858868240638332121118,15578742755162507290432899148427298,18580588895312565709721855768014886,10884010601031585976279825414829134669454258218,163511271310933197108482555917449048107,81092725043218839398160949336588726317,8564145013355478223298180257337444841858019374,18337199983697589753401932745420847,6302295201829257408979129295580949458318985671284378054728,232139437827973541248020553,18662085013552287127045514213732426,54640601636440480550835251905709433984765933691797603220598862,310727143239333995910017103,15578703131408957869310981929578584,15578703124154960229765437852102752,18662085013552139553101732441501794,10036380811067627540256305822907825270399971430,10348792708290509262703721594113902437301923944,23041728536384761556603573106815084,1252366731573102665240482900965098428313712,19797533476369436059691555893948532,145062601688231053965189942164688999711751178989690,2292269639852828987608914107501561836253308,232513653330197663945869392979747323885908093421830262595926984901278577897615,16227829388544741314335881478287504,422945295297502812305940466054930497424874853023354789230145220801,18580846423115005920092534415044802,10438012033273203999059834076460704330638438673,20041358196077470579637541043974419,1399390646507167519957243936967823287300430,18580846421902980849326133547643215,156867727846904409283745786709583868240,295011698492808666714124635,1328615238961373706158102870196557617049954,18662045393425367500808885609967971,1399390646507127876861323619451063317213617,10973213573848230895724080770894039241407345078,28383014335702149342697654148519523837657481180564979413257900916208349646,6302376021407586497713977760318704628555888393669340738047]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 78969146417061590368127366159030448351327823810116193289909791757843696607700230482254739299395686558934626227846179443866815869484803630332105956955153035011048824120494581949012140889677935134359701458510595090998427722402189940546232573986974565121326216811385154855465529728582892180654444802682165442691903976275404797021399775581090661247814567229150789414179228737759081264019880949776813772865316958066388138620407262466657988830358173536867884453370507101302970620816087724200030201568991894431243314199387388273287877310110185109288485798763694835348539869929545292014328547084546036244141661559268518317544600319060301213548773862919615876077952709315329446675914580448293033501053857367468065708309123517103190676301963075309811386111580377319126537909100221786369325192916619726422208978591591394251376497927041180776724387412149377677781175895139480263990365446083541207988681658819995847621991300444870517462296630497118735382518228655906148726268143494538257487317550770142127274192690824810135684363934366589269208821976833215767188531391530502495481818797360620500385644167802970254638800671447258268342515662929635177599155597391925116421325330065667268526215952051747496423422057734562900583183229182059392537242783223408126277365301985434337645036773222903456510343446929998688719730511497729951390935400834564803352265452757535585321941341475572745812505819010411057007365082906323851188657811923910439092612424779769838681460956409887576498393606900531917533096089168322449388698534783605396358187239455624013704323367651428305151666463186623322000807614485301459453308598849972033713479424837867478590457359393143639836732772560941295795313438430162762639949303424890841214017720266250234469660299546798809232640555256179332444550602164485030177581956058181126752826472280041247321400512637475725893822778777407475797250780939449370925909187151949580181047594433844563963127854623088797318524161798493317435783684830690470648001485760000374767684826313264510884395436184100447310521440129196829782187452407074642315271318935893193818308576157881896258895156255647575270224472383418705035973476577351865748428552337803475222616340278913608463695701437260557152815564761392723861111689482586275974482463194642354253758651318756206947974503912598143925006236594645620158148247219995976470046826530664358666881606864634362555142885135163631873867409996354548597240416563401178292586042080617146497554773783274309998901613214493857402391565345490459311247848902949985162935687814188685771086579247835833278923128463776660520319768594138348963660890006635062615898892621001142169225001445390624418128644798405410647406145865890415407646974026087234125200732012847609641745957465355769949888721373843160939630700863783366993339596697845067686876720139956794109383758766284568395848738468702162424554692661466743260950872869131404936184214155142864551172773519906218464463543025766222805849437528502030097528593456501393677124746821109257)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170824053528702133405923293390022030290,15165552162858574738536385749297112021865739222,310727143239320801770484695,1361283676712061783007394327969698007757789,1285060426521890442081237458964152827524062,49016220638312289469166167832759881257035310044404647423685607,85080409565396324542186084122765833194,618756722106305246837256418444158113590720221168593521080574686192,2416734624980019393051899474929,93912810202215508351719684266289559077658989343730,11463808193467085946625296876092981494324048883,1399390646507127894995211472222414290465780,11463808193467085916882094788378177732766249973,93911516699104296348158055218699080625360538088438,1399390646507127873232775831728013028799479,6302334117232640984193084397399368894272965240369099748344,11463808195460927910559468597787931518715212793,51628402230522437340255603831918218392639070500667678933300218,6302295194155570964386670308459292330906862440170486936571,170824053528702132962408696524332512252,11463808176186391666283172285364913481511252989,422939871072421845931975875369511653807032383067712999442638353406,51629015384396017230009129089612484903511044999862645521560575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 996610421379596003562254561585017564776216923203664905936180934276430154101345931098017697736694261760007781228634398107983013668589399839514959796559211044973738828330477019021789356865881380282618012036167536890311364397481806154949768595184469379288879292016031084082236242405045527026346725252712656176520287235675251251770511407338362152678271061969980737519464827948964108940770019297519177569269311335883409125802772111265653543040712950464137921005579164999640654181896489718874763356856088145718755796243720458172500698415760222647118817574706445144502561016104997085769954016770985477318024097251023418165552666025181531505580149648488657518248164538497600225896834410066028105467183038404338435523539146186927406374353809756232392375421403275429412839716599717865785632736850656604880828085015610533310360411833170207018417152093913123995787590207455858226739378470023878910475799509269213945956211334644746072704799326349006603279343976571348317791821615959315572865451561954153131071882269695325755977313933861929955439589126338991696590909688095351393655388084329467063587253221840428817954348200461826095904126300021132153932013284866897388444606470027137297478802510994260431730459732502197766665511532800646568464534135541060286430506427073664873594314859629686428818496013821444731275589437720840361496261938192478584981590283230268779100659596548404370786657935250625899890711665484584990715191458544348053974559817133144417265214650972473580894619548494434836329105397108903581983630884663003820226530126184415315585979870716449360319836998430562127191599568473411287257008822928424828388393935164749425772733236561845066545163939692600319953562668578057035466761946405264983564798756184816575787938313299730767357582647333509476364096446117852600627917709394678948535967380300983297900246462886838498553601175732055643480971542766308102032900694898414062409988894826844680290403528766124218999927992812660912253196638127689160019079448190344312710648577386379573607158989942301199760921472174145179732848472458731780972869854395819069844452110431533048945630319843978997683169955886203199713421825150058623071327203284543537283463251829638038152103334254671862654623546544294387029162274433620585849401972365759893963004954660458746308843184469898800625096300769556959105319442980631245171722090641005495514160220709043909486306029505335701295992958887307287435844956911864090090691576032131535506259517474444078287698696029983153205155179878410514938823580306480875725950566942447408102387446603415693606692828254718316645518945418263289887377279555035716933129082152187291640306561688136273370328024312551356043621281321619340199974422525700311497591325355810659213988657987440082255527186481822152031238846656092433185642073244384147845507268696830291989683144012745720608157817799326375701960068995619619992)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [422945295297502812305940466054930335165598023809991397652134933504,33797732176027418014740,32765309057825340240918,31436639010990706177047,18580925650067413773194781372986392,15578703124154517507907668822864921,19797899942890167070114329367950362,16227829388544741314287502966666267,18580866232573486287597350386938909,18580588894104525928388088303727646,6302295194155481755959364473208321628941861762390054319135,1045427858562486868522265205786009086145569,152878502029944797088402782934519526434,10385831804610435425213651778188324,769323144754548023557022609169025060486222193778242597,51628402230519879266310027261018184541826943546405045113107494,1328614575321238522494210215934316895024167,85080734143377150074437397927974024232,8564177693091910165384538461676499716770542633,310727143239333995910018091,93911516579324238821646160511066013143811759191085,34093708813911246156847,33797732151842458154033,93912498013582734452777681783910768968817026446387,127616192297516913063016737640993961013,127616273427155327669698433426777748535,1045430517748655091232562890557119409435704,1045431847301258507080354331420068439438393,8564177693091909967314132175961605937090704443,16771205821806943858885179219539083035151217725,16771837428415488374680527273848826177115534399,51628672060497167061472303676444400150549008700364757396272194,422939871268605221502029559254811762146005896717408973915704702025,18580588894105411372123428577358922,11463808176186391537502343298925210433231959117,11463808176186391537484202328063243496541041742,11463808176186391537502343298925210435379442767,1399390646507127873228052041991103506658384,11463808176186391537502343299483718364240458833,11463808176186391537502343299519755957352445010,114739342338652065470526761711527142244629454173267,1399390646507127873228052636477250509648980,1399390646507127873228052041933928901686357,11463808176186391537484202327774947141638141014,1399390646507127873228052041933928901948503,7013468918146125196436135774475996090919917879139485824088,11463808176186391537484202328063186317104493657,11463808176186391537484206902873796967354250330,11463808176186391537484206902873796966280442971,11463808176186391537484206902873796966280311900,11463808176186391537502343299483709568147436637,11463808176186391537484206902873730995582645342,11463808176186391537484202328063177520474207327,1399390646507127873228052041925132271858784,11463808176186391537484205722282101481004577889,93911516579318920530300689709287612402013674845283,11463808176186635193847696667855243601444254820,6302295194155258579690102084166399359149380701099905692773,10519818715647278904360033772774169289204658117356936606822,6964429060838416752968668669884487187828041547548988060775,3464723423825255161112626799725430083619449174579699506742453409985640,939944692438237720334555231940830349286032084617311337,769323143817780588341076914571093671771158038220551274,939944692438237720334555231940830349286032081127322731,51628402230519878284804974077706257688413183710714087317877868,9367382068916130482874558106877079957821177965598506660973,7013468918146125196436135774773104122627807430200569410670,5149772753296844619624309137854559576757242424425327683270349167408239,3464723423825255161112627067372487414152031732647760590497155404936304,6302295194155258579679463310767256312955032630058182816881,54642195799999824627006390603965030548177211510235372068484210,7013468918146125196436135774475996090919917868143564239987,769323143817780588340995745318594708814203875572364404,769323143817780588341076914571093671771158031241098357,28383014287976490279834640935915422347235031447438590631047321893930447990,51628402230519878284788646507810533911482750202468833331819639,246086572643584891765368129884775942544244941521841933790883870042286247261304,150911507862591912696067961321255633427051098059897,10127499857185611356620298151065405822701467769368403162234,653316937658749318613807586792871924629659638036126856423970616443,127826886275198182132228331201473254100152677144571510058686009563457442607991994437907580,422939871072418842909256201137028611742371694261679828343831409789,163510622254010376702751543454636979330,152213888032057175150593451066916877447,127621060660204453215350142267950118033,15578742755163392734148424321348757,2268138293475382792267421987990,3464725075958652690047419837418814623581032351676593551394186673960088,6302307178835398343181194138396391133421208137489003230368,2268163684311957701234832454824,18256298154056833310127556474713262,8564509849893123591717294444309265174943380659,127621141819553428764880929446270743732,156864482245372813378133347904114799799,1339508263685113291178074456485548827620549,2268163684311957738618227799239,1339503611062609512075495297360724817360077,6670189916992166092163866040394309910746307074834349438159,422945295297502812305940466054931795845723582047419990161912280276,28383014287976490279834640935915416896733443953852872757016271878878049660,6302295194155258579690102246554454593445517192063349601782,27389162848596053363771585887161826267374795044415897870369811623232976383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 12526459136658884926537085175537786110776241521470190247028427280055137502089877414872454718444522121673897179534514361188962284733835186115127685621435913272243289822247129494890368141482439766987365723462978452219341815531983546484467289037176021611558099600219744848204573071898629584441473574443095331876546361257517987704718983653390642194109767049811577580074369002198515335720722064195875744131029888616490853939993695489982339091964582500699646971280277433066581753493035812055826712199715217625317241568679476525793098880809473209507881461376535295206954743565759756491569879718601875500758051177537050823495728800007982449264508117433721704213212469262570786833507624534617018429817627258599072818459787081029289580278907143875974434060725612342710533412429836436172878260629725841261540551535669614461243555131743803910674321353776931138392107530523558455170834919261726667821274162462173029223253404345074156044972837304936814063966640916371460885277834182475464487829358573763755492534395376501814107525056186992127700883105814553176709798822298223477632230524351827213004785449825190365258392398478353615561820856617961396312055944180170828374808463304276678590244230595664791554009567533256046967108024885695094677728637159229935263398452591914046908498673862320457906365097302809440136677205383975209204538055532484112446634821009204760771194608604131406506304027191205767486349360836984731208997072866215564915666318577824769261009495560296445844886560618408712546654097848631534542208109605936966227467982035480535012373177108957486643551253833796932010341276496822874036236722022517052371646477897939676231851389855139846178831721819435151409891490234275189566261577302628443717944724867234378865099886684732591368287866143927219250396344106000845833751032073198882002320682123196217874387435647237531095705491219830118828610433210399760035430127685613018725652940211762828308075911673518608484542728313881306906334790257065602980042754139213459378090243145361920252459224002593878584520813472689373729898769353467460417148037886828564361515844462103277146030099540353841030383661294570119428163998338604521202998487876156167002407939829610078330199916470614849336137299844273354963767706851934855691826263233703946395906519949763773894683405644990530075136209493881094413356512137924473299206965251165323790124264202172820928835317350158692542256582688053562955371804037945496180497004202069265563753259874036806634283111036474063816317593864103656881263597793162248267135551105132676627006464398501880161149156736838234278051757443286158153605928044905324336789584092727882231081284749148922629986159287045259632718830489969681859051472616179590556985082238888343006734945450944349714447390470493812544029476499528196679504718686645599418950336103186901275697761381753287677544762632471943594234888126463333302281105521971325722523265001350870282192871838960454614072546336336695484621918749868201065574349499208863086285754013107510876002099164168980384447893393448956872383019441645066053229332409198638409872151225583711824575927563145161624583940995583537808483320980002483284534395597549623197303113721669932577227967863297834042588187201985176255396087294293228247734053702736262957586627165461972852027940979462)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [86178354918582508784517406638697105601882273772624917801252564,6302295194155258579690102246554454593445517192059322939095,232516635046379157472329421516829398752578883908885154442890188018492424238983,127825732570986007066183069173485188478529265881115282063134236049081092203784589007403007]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 21226672906366126750808007065020054818342418094517071808530046865388928327399133233697182205461337911596096541821140393345154612676697906209226116958594099705530685312418258107644170745183418053879822808419086231042249700325853081266677423055578549886834920292458019314930000468919468865417275035194513515824448440930831881581167902184047755700588943786264420824074575320650092448175823929570593250862066462022712737476759508371562444919945048259443802068143343951389452313209274505222206394869056520600169755033870537021979119659106277553965861874263838585825387999327573439672142794339013115880696166110331858923295799496865858382008227711221241900240820626009118435507284973212009820655515981041617002183924198868745873895769991042420693830039181583289586271184109901972694345731145061745346343315320628874618816784715332545767675780989523662161118497177795218241533951803091958259763225103064876795878815422399356840036002722822518711698669452662291335774759208742230774981286265893309136177068569117443841828165504482877206034490007396697084802710698611803748808889429412166793875648253832244744599203437864499378769562727080638931142390477493219640593634282755406535604264323699245530039547437008959236553785212076285071857016188417259209327879465844719306848971560741733870449715542999494229700693832298702440798088490887122777887895445523520531087158077216177900165316851256149211274558864010204681040386364922300162058757298275077911821124729159617381716578310879062297126385851815666736323705365767466288839258646626047492220785653280095997828022714190876419375038380046269121984210970517326083204458944436765851143112722406183883962753541750410875837389527389968436809170127150973709216015209724176787192265430135056857189572899190384651890588993870056269841374188519731434449580002398732836551960412557910006173013412627719071753847941998603312348608232504020465570950036380353036790018585837116426988137063716008995568561881041928328793004337102421344897739834016179780397478250232641761660114460016360048037557125267822191302546535190235780029368971941969281105427835777032847278559305390506475823289899586732081194620922937002781313688726991250809172996693799162649168406239270300524303762588225579215727586666841876381251797185092079250499797640628339838866886354957481248516375350482200423431953848787159010127153336169189867442978014780452974529494828444962885817016413541815250147609916303693834372641715944141959753904213940427088797931340404543804611577016462023245227952742314333829811824603914044662493149108547732450680192273851856227447197697796425464364134853440172876046996673154052040164499810938068813536961754152483380531553532121342481363772425061029535907507322356358061519551244918127314713832305895628184426346192941487083396858183946338749)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769323143817780588341076934393854320488954735358818319,51628402230519878284821317603774181219220634291287665371167061,1045472393785781688441904430014220232702297,6302295194155347929691488151963075076740149832988790536578,232513653330197664347702007709103015960171071599579776747475634914806710712773,6302295194155437132688899896220999998685903448107469552089,736398436002474798862201445935675035797134366182095330,232513653047103408372380852630592631394638302691240285154457610014168900483577,1904774465048543728239581760548462581078758435264416082249728940112753659487369727]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 35638193759498427689769614793496217156718970994023006715682367384954689439542108464315609590251543736661512586025558303975528127044381262433400935707489289442481110945307958192418527348489768374479959234655861739335901482148409318164290007139165296220362926610468515661871435271179899470847832863218679086588313849060695336851669243800222791037715215187527806164150434432893884975155390688234922422609321499705959590736913902464908060222416569548757121764010559743210878422382436006025003332366874985911191642057115167157007610803323915685908219631920065723623254459057624753604207850539132395496098220288987255681665474852826569431884581317549577195463295104826190055796799554286828906654989917836169823727954333717876501412042080801787431334323731778011053232657150354745016418436092813668473401484362671751469061852699101083017132217600428035085052301315805069785086419394606705503170596853516300055655611278431349382312766336010433432493468591832096756321612283841591084728612123937284092845027199939770431566521219218580939028707551735829547045245835840399868633753621722165827603611999570440240875043953014204460511613853489248769161815600288412612255178284846126941736995373048378256507383206519802113682092181768181046918502181591533703449901291800816249942303658129945276664787593176033167185402218817762965158649955719149861381035369348972606739276341122532541293031586796733385553250925487442975043805319628975439868849403379000634510073852783244875677629602350110178354426734700359497273894252207579303808481441371715366218120340114614482523326072888547776510496524842472241398765621862464335703022223248150753066413304865626395931115690955330454203510428222252583695109301794445411721934192094029849079723671484825933380586678702191037384144462563076448414110747492945888656445054013926391336581005332255453364763524767595743382137628115273381006056693512798680909842043481997051428472561614532965816619148719702459895932045517550102935068695083941702772349784127282186599960060740138374086922595854704532378006234807066444980424328415853713566650888167356442193021348789637200101003008479535705902477223028346956358138396645863689880439335755919640357420024197732741731287350409761272152739840326184338242271352951609267615359790788679404261665358884784442810896187060055266721339169970910350613568277436258389902182666625816356042373015560325041536175324579315418930889288147006979373499701096045966888474933906493614321255077029757151158815055132139389494835736830137855235813160670995273233967462943136571756625606188818209945374625824267554528476607312380822954109680010276754515154896358767806391191687924253544003342507153189231089742050224816043324910419364487996508825292042935846028051665410214883133857613783747281660)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170824053528702136652550250362903116529,19797899936848342291484760625658615,11463808176186391666283172284770332768186415968,170824053528705763725156999429780061110,51628402230519878284821313615359937956832482209723892909259706,736405378715251186172918918020446096955756112003480509,155538256422585332187610363995401239487,696982703574019445251869830145030343932869,93912720999248672259146361230950289937349536037849,370281315125366894873639663041671621920061847756119137344532954083,6302376025062812630818356360193144494594681750318526413823]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 34110994404577841036669191409336957947539237185124288178209519061411527888615762363034855268424713873341017264168157133135500279821695204587649998259744866959357990395707072819562257778747347695293491805415345898829617848809875968113711345714042448056557874664909189608472616583570478107316952715996822557694446558479204615048075275689165789721720536253726860423822119929262928700968847284354246232321547988860781285958506738565094963917905105919221188681376558965523683781170655952137198886707284006359141467764029628947429463243272143696471338560640493794817214552327169923993831557918448982785479512458732687244294297341089412298039762119381899146155340269668470268372938250747018458324608222323721704625773768553608750473981400380552565609445327374464407877295512510058376378185355570468462988372708980174901826690281968025475889013320375514955895467818494982924330119057224449649130180052982331885219567177317274898303395985791459798116853390226803276309173844988524699478910544760476181420919711714402342974280386555451687269053061206721722172786448771060340047483923076581793532556141007677224822534590814071429237733799619085621277791815942621502735399419702707424069011912998385517526431207533886420895254765875872824511890515746071313377232184238888507372606394957255824537297925795076680307283234320919164982281894942027595959001774315681942700472447422502977452907823112648678015887035037621182541584408565315544524401740090591314575049038441792084930051993997914445092522251255778648847488927343001018225764417359731455629731342737291770760027572008233248582331408789822150018948310213604571951383969395715887313698601213397578109471001352025237931508859046256743618006147805343388727753734415954312862045848213911966560586569578009045124706460787882900557871984836484629963082744921206633510768291929053071214877302604236828815395540248814801142601610465496210056704413695360982198086537075718699643421644389174515781500134900717360675435507437404556712553129424452157826976251238232544344297192064265845970621095739825741863710263250580153916021888290322060036578965431829833638560481152582774415679818007037477904006550151512099470551580682097145289954424456803466530900188780499877075420751931333083228864545157953841737765946730363978530233284557514986527127758012896170282785416887263571956815776171004430594467232110829177792084971510885090813744974814279966069045400422890195553322840601291422239772684904521121978700454413259458995055981092084936643041868037809961261735421883431465057572900003720893587234341081888866147958784693754549089852004596276540124688538249014694423542839302139273625816247987790958732785482806176374802428172004056897027378835668213985224533282543833644402796047747551290545657066937605466060706841681708955751404778090530127223146514105600169975617726348)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20852545596765397090137780337425792]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 385 s22 15360 (Replay.Compact.unpack 385 15360 132287574737069974609292989587869123709406897142499364404704818186775299931333293842614371159081051680489539137987976539768676281485062432748094629662818182418126413623262441164124508686785661630247562462446151713485349235249336332116297412157859542185761266338931144159677236965296962641449596902835636657154177004012428169457613551424477175731014966980064387529137318153382145817510210451836065774795922890665974374466589715299845369390167131852441870674299335062817060954626666723494367419225488364069337504071379532591002633442768537782056730067874061256304012423279647239146095594369798128670851428085605197466989066114533073848094021086293770152184310815719130822969510624623530515856170297002914177640126531443121786463054468089505077132673922622605506426549814818571940262489908889732241414564958977981809281545063996762524736587845213606600009241778365234244366382956947675346197164951425551071892725279382903479682156104316409413702331035209274265270145173252698354942436763895266819344179205860919950087895216891097076855939172780026498776095554706206434944894040143761193824812532608770342921692656893937386437098885962181309459319426005239387858891087947759505904106831849313605667110188583363865588471769011698335963832716340609884006805538260263865485170901245091410919201278048859166934192461833558171789224598561627126079090320919682821731531762948295410601725320026674660489683147562048878258272996386557433292578430199886458158833711246833458215511897875509036825378919023066734753586976614210703752553472651169987002042038025302517001197090351919472371471258147028057479009923220534644684233463051644969874276220268565974202361152251589932479007907180599902839358824229610356011739365667516925868199358914551373517618438445781451888124903490031532315245209657915499405515860612881726924195878149182538775438144487507628737972848547810208244059669112903561989207669872619417790945505075831610478852318977263283504816086610460781059978424710356129096213899390609593730573464401514641243273342242099989907899299773339442441791267478455223629729)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611306514797607615073502664874650458461298774054535168 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15744
  rw [show get s23 15744 = 231584178528552284187732611306514797607615073502664874650458461298774054535168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732611306514797607615073502664874650458461298774054535168 : Nat).testBit i → i=29 ∨ i=64 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611306514797607615073502664874650458461298774054535168 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611306514797607615073502664874650458461298774054535168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611306514797607615073502664874650458461298774054535168 : Nat).testBit i.val → i.val=29 ∨ i.val=64 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
