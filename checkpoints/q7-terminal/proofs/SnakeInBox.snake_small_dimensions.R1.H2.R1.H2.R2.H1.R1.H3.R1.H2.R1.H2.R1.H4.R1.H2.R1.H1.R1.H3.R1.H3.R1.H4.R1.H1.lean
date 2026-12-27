import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 112709673787525) (leaf 112710479126669)) (.fork (leaf 112711552966797) (.fork (leaf 25840603766799) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 46730922074131) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 7822230218758660702340)))) (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 47830836371475) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 31338296188949)) (.fork (leaf 48932092846101) (.fork (leaf 48932092911641) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307817394325)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428072601)) (.fork (leaf 119309428007049) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 50029859676187)) (.fork (leaf 50029725442067) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 102814874558611)) (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120409073901723)))))) (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 1286173)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52231030448159) (.fork (leaf 52231030431767) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 122606352326811) (leaf 122606352326807))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777241)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 106113677910173) (leaf 106113677910169))) (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 21442960056323) (leaf 23641983311875)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56627600613411)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 31338833174537) (.fork (leaf 31338833158153) (leaf 57728185999397)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538393350181)) (.fork (leaf 59926672416805) (leaf 59926403915789))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304007577771) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 97318524510351) (leaf 131403519221931)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (leaf 132504104607917))) (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524279021593)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 105015911211163))))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 68723570860077) (.fork (leaf 68723570745373) (leaf 1564735)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866543)))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 106115288670369)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)))) (.fork (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 114912455614601) (leaf 128107668906183)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 59928820162635)))))) (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 112713566560397)))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 51132995625029)) (.fork (leaf 51132995624981) (leaf 51132995510293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 117112149942421) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 1794139)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 138003676356811)) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911)))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228831637603)))) (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100089443) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 1876069) (leaf 57731139018789)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808365639))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143297191)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712109)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 9298240007368016167084)))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107185))) (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 16577896691) (leaf 16846332147)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3326221))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3391773) (leaf 3440925)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3522847))) (.fork (.fork (leaf 3211559) (leaf 3326247)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3457327)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3342673) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359063) (leaf 3490135)) (.fork (leaf 3178841) (leaf 3359067))) (.fork (.fork (leaf 3162463) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3457387) (leaf 3211631)))))) (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (.fork (leaf 10470121500) (leaf 10603446283)))))) (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 1138767)))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 85772107743256) (leaf 86871619387416)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676))) (.fork (.fork (leaf 98966515908636) (leaf 10469629980)) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 92369580261406) (leaf 98966650126366)) (.fork (leaf 10603847710) (leaf 116558836432926)))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274936360)))))) (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 12080242740) (leaf 13893009460)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 14227767375)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 16107044943) (leaf 16643981391))) (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 27, 43] (by decide)),⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 30, 46] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 3] (by decide)),⟨(m.upC 19 0 [17, 27, 3] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.upC 19 0 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 0 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,151736094461966,81369497767951,151742536912912,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,59379265671195,332092513292316,340888606314525,340889143185438,464034445496351,393666775060512,85771840229409,94567933251618,367281180872739,376077273894948,376077810765861,393669996810278,393671070552103,27651248168,19596021801,23354118186,27649085483,57720213549,62015180846,53959954479,62015377456,62015639601,57718050866,62013018163,178140481753141,195732667797558,230919187501111,230921334984760,230917037920313,477242008440890,512426380529723,442056560644156,477244156055613,459649820430398,512430675628095,477242006474816,512426378563649,28725121090,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,178141555494988,204530908565581,239715280654414,178141553659983,239718501879888,459650896138321,486040249208914,521224621297747,459650894303316,486039175204949,450852653797462,521227842523223,486039173369944,521223545458777,21745864795,25503961181,29798928479,21206896737,208931102888034,490440443531363,477245765029988,472846644777061,543218612277350,490439904563303,543216462696552,490441517404265,486042931925098,552014705430635,490440978436204,244119770468461,244119233466478,244119231500399,525629111111792,543221297156209,512434432610418,525628572143731,244120844341364,244120305373301,525630184984694,521231599505527,525629646016632,552017925083257,31947657338,33021399163,31410196604,31409672317,33021464702,31947067519,31946543232,33020809345,33020285058,26577834115,26576785540,66311590021,67385331846,65774129287,65773605000,65772556425,67385397386,66311000203,66310475916,66309427341,67384742030,67384217743,67383169168,60941766801,60940718226,56645750931,302267762492004626020765844,274910391472277,266113224183958,266113223659671,274909317206168,274909316681881,257312835670170,556419732115611,547622564827292,547622564303005,547622563254430,556418657849503,556418657325216,556418656276641,538822176313506,538822175264931,538817880297636,279308438048933,266113761120422,266113760596135,279307900129448,560817778692265,547623101763754,547623101239467,547623100190892,560817241297069,560817240772782,560817239724207,543220758712496,543216463745201,279309511921842,274910928015539,274910927491252,274910926442677,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,560818313597116,552017925607613,552013630640318,4107749085576597696,3723878398533908715133967536322,35421856273850892062919,295012731564574974149791945,2416686261896018120986900336842,2476109802223759500190707257547,2476109802223759511185823535309,309522645737434884140306638,295005647204103767823323345,30506011840789485172599468301488338,311907879299243541086212308,23909610725211147210965,2416152791,4026765529,10469216474,36780085468,38390698206,40538181856,44833149154,3490025700,4026896614,7248122088,11543089386,37853958380,38390829294,41612054768,45907022066,402469848453363,411265941475572,398071264547061,398071264022774,411266478346487,402469311058168,402469310533881,411265404080378,411265403556091,391704363136410020340699388,391706724319651455163306237,33650680691584670011646,394124871286943072905269503,33945864629959086248192,191337842970881,200133935993090,186939257491715,472847183614212,481643276636421,468448598135046,226526510551303,235322603573512,222127925072137,235323140444426,508035851194635,516831944216844,503637265715469,2525699939344351588937154498831,37635807919851809476882,257527913381994995692802324,2079965361398734984301899256086,276870726549865660946780440,110876397849,114094936346,4209126706414113260082641113371,473913975381508598435877148,494455678061052546466844958,3644784427818549221701916823839,2060145022143449308805405741344,2476152119350389026210031046946,116241895715,1911609144309572047241520648484,102822875429,301056917940763964056211751,3793203039553154290014651683112,291385511383846930658562346,36750364204313750999340,295010370147117758516138286,278084965896596592349352240,31288614639056880046386,3268312835528038054057002471732,102823137590,102286266680,113023684921,2436495720376259463441191375162,297423793991242605182685499,309521760167592166357209404,28042366043830084112702,2535609505025548435034754519360,478750269027835068952154433,102285480260,696981374102783342633197795423551758405958,112486027591,101211738440,37783490022612003590476,2535609512110016986025940717904,308304126367774272855937361,2198811231504886504404969623890,113022505299,27747218134252147839317,2535609513438380717716632736086,37783417958417406103896,309521760131528172886528345,3783299521305122794240196153690,24501764877506079494713451443851613,470287788290532664729211231,105505984864,20771653705709708188292620749050211,470277161668759962972721508,67797605706495997883648211980384342376,301058836672367999631790441,309522645683378482124132714,102283776364,680645826161727554313344698854611398824302,2416744297419774144189433155951,309522645683402684265075056,83086648552810605844948581005076337010,309521760131563359674536307,24015571433298488652639064568369524,233350725533615477018628470,24015492190628864552925920927945079,302266581756288517379789179,105505788284,3723877189608053071708579172734,309521760077484981921517952,309521760077451992008266113,170161387157184808187556202357419348358,309522645521242299274334600,461828407236833154376339851,3763492480381354750471275680142,309522645521242297663721875,10304702164991478401066422056653204,111948763541,301056475002715806500065688,309522645683343297752043929,309522645611327497235796379,309522645665357482517565852,2535602251470738833650763174301,10304702166201142054406405964435873,20771653702081897369456455469699496,37783526058004213338538,102286004652,3773395998924588214412358717869,37192671763905632932271,111950074288,4129922732009881355041239863729,2535534550296548722723844034994,284130628156466261864092083,3525797111177821447951515521460,37634727005355653271989,2535534550886916610467797373367,114095002040,305886717522469175008498106,290166991942058345046610364,284125610047548079492993470,295012731672674566863458751,3723878399419406515654096589248,308303240906033340366393794,1881880445346907620353327534531,308304126367774272855413189,309522645665377284733538758,302259054529800367040696777,2535609513438380752900200042955,34536232493505190302157,2535592586705838537842948084175,2535609513438380695726400180688,2535609513438380695724521132497,2436495720376259463441191571922,2466273982050450724810612576723,36749283289814641971670,302259202175839138057359832,308303240906033336071000537,114094805466,101209903579,309522645611314291016176094,3733781915305984538622387294687,691534197451538212190534726467527252087266,309522645593277903078920677,33650104160455031427559,101212262888,3654553756333927461526159757801,5397422868257550026249611619783533401472405997,1911597051065744082589133181425,29856974740725743986936139547644402,308312391481982579375968755,70456386216624323759461067773664432631,30506011840789780536712606355067384,23041728506159402222755218484400633,309521760131547963826409978,111946928635,115170382332,461828554846790351815905790,3367340786149004507199608328703]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1304466782506077884550255740921301096285300138876122832558567881481334032813095872662510115560979004160520734199228722011838033400704428271398352592521941874822013295169724042727630644243882120987118109337591208194527982048391197623157458499728617798452161910715032897216617062577665202594811659092638786200709092170156235183832776112123988478709990624084848644472673801008820733719885753423228513042125124188745497510143098190723593097823826963543474148582304759920986588727862901399991170539430746279745888790309275678519885658612031717482467419959388095033996481487217026589177813611964390577088362065263426362243637305588785533336268965821508788331956161022457671001788313945706253738114534836399550083518138925557863964206380816503432078615464903863603286335172663727644223361144942192529148155667069878235921649220797050867509329444924680113667172085342692352903545421417395206318833810036730250824144448352977501210312683131714215248957344502679465439503006029099063708415826635501584204628729805804361141730165042303804901746168173123461918560365514906391204899983293023388081683356176880099432036798692367506786463025846296472009615342672669354040644252395882193699690660643766400624272739308104674546731421091945408513058102939991976204912511445784140760295618748671306799998804701384815921769541084251243431604952716053856219562186398185484051500619389017924716156324458497628076770202605589063793123446972486853420514918613817309583487869053530561791648548864208552222009498930866584115838331462778845949425031086374693256725764356868610712515684254126326239918749527183183040823732102357812498921886049482463072989562854924027937950752948674777946282244337905680963852487165946550705006833636247812578724622230998814236498347908802802612930036905706390187867455767051946244232726147755310363933603418552048748737289358862581366843905197789836028953778181972576500828206529591328479367949957702560283917988713211078376984650229395688288865127814743676205411006432932433139838630268281400586548313338072191026333724232861228200034438334054952728629345384850653157454583860868371680498415596983742573440682256452229622049865182655278259345086852543289404876077902357785457847544025757004432373448661817342156246634853241920649016967628340288378911180777194136854247897426501416426806763520120642551881534944299610910857787881438881274638689314747184764828083750564963254675492059145031275257883472782028258785944052004754759089564639111133308505732924765149951183291913174066230916057669168189161181042312389988370160661424068102620230263685424127191447947844637955411576660236505855434361360090011223637839530517078586923919480182469884783128318788938713214220150691773752869298344055014122263707133963239205149661511315291268000570021650987878870063415565328795726613207491164334965233100296630866232776925564356417241361274973190668320054373231023508698066119532673189383696832048684342362255642055116975607799046262167037859040305070508205783302456464267706315110101109239211471539621051705990155356190121810906502584180001497541520187406380234705018752958679921822488316435089331503831888729124456407149218993848033400010857848750557943286316763799585428515560123007176802286863862974437438457250253728848508962300316597808366682790628773961361323933590234532675977025084757059445757672485323552855758141716480912557360258829310368180855986565283067474334422078283337620993621446186184569018903627647776318029008345817676131330858124767049294205017799834015234516512285997056420217711415421749946603853907187131977295896641955534400396717752600665905733447004908704841897962635064209145849857718643358387955109396651488748889983761076865509329467384413663559953574596939822782501747486322479754564222485795715031386358792372136159834707035374321676598700879563475717341732008581705217298840379923099324389203010703436870478307517854357957776250399225144261487623792572620974416689047120819493117531799383449825978769790411611303637877103064659825928599509897411708095969940638197967676281412556982239692373187595414746519070366849017825828034334485003078400958847008713920063934067702465740438318575346605403597168976345833691700332505787034535117740552781578467586601327342184236395473117005672595182900678195118846428659078361924804075528420985317934832392842591251909735120662007087763772758783723262145724418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30992789678531565930422283925426688,30992789678531565876414272769593858,30992789678531565930457468298039811,116242420228,2436528362258832773967503987206,479948568225676996370371080,479958604479581744309408266,70457359891139638563532955323616924174,115168023055,1911609144309554032844085170706,28558900509164714169720504127623699,30506011848043778176258150432543253,302259497341767518455140886,301058836672297609680687639,3733752895034952956850416652824,2535602251470738844647759024665,22716853402797709424417319644860955,3783299521304960605267365433886,2416735828444972180940004954655,114097164832,29856974740725743986936139279012386,115168154148,2416686262338794028548527788589,2416716485631858346873209000494,1257898213499594034883698889265,227305210955793596409877074,3723877189608053071699988222574,27585315141253940271372237661835888,101209379441,20771237696194797561662495778280052,3723878398533908723922275439222,3723878398533908688737902826105,295006385145928715806052987,1911606725867618993227567108732,180783851349675411066701948989110227581,1911609144309554043844301951614,3733780710070000138483015848575,296214868243694372581610112,309522350535497500080345729,309522350517419321306485378,2535534551182082530045391049348,309522055369566930322854533,22717170333583424735482398665904774,3763492480676610742045980365447,102283252361,3773352469772257303686535320202,3773352469772257303688145932939,2436495720376259463445486867086,3367345621852282965716307153552,2535607095586705459660727423633,3763492480381408725488492253842,111947453075,113021063828,3763492480381408776077034001045,301050571450086497807176342,36749337333016075899545,27747218134218052375195,114094019228,113020539549,302259497341767517918794398,305885979634683029876970145,28558900526089675536221329599468194,109799772835,309522350535497504375313060,305886274800611405442912933,24015571418791378817272311907095207,24015403004543193405155310282773160,3723878399419406482655862362793,162184314905398927747515689559831188141,29856974723800044570495402229895854,309522645737434884140307120,116241765041,30506011840787714231125196656087730,85080896313544063617944993504364597940,309522350535497500080345781,34831632655246777520823,3773395996563080669823899800248,696981373615926283982748220930853237166777,111949288122,2466271563903663596975080739515,2416744296976998197031158059708,691534197289090745499707799550777822417609,658865096222756303902391921652823510094539,84416120145519756447639098199015985869,3723878399124258614864468775637,32470161148251430589143,2228553225847625515833628431065,454574999821002989960434395,37192743583977506771678,3783299521304906568672933286623,696981374102783361978372380764608531010273,116241961698,29938104371886057809117016161915625,696978714916565614411619260651752140182252,696978714916565619247766071640161929794287,250569863037254002317940862994978312949,301051014244010657772606205,84416120135592052156078966266611766014,696981374021574484519590694426090201551618,2436495720376259463439580762883,19959772940113096557003625862894341,2436495720228595412469614744326,23909826915584906826504,297423793991242611088888585,29856974733472189105270564448539402,33649779844097590301452,35420667275173707649806,36601258895891119215376,23909718829193849738002,166172485690399667443894345174160053013,34684040540910610682647,33059484033738884518681,3773371812585659403318149387039,2476113429001218344082526769952,1361288325845743537990507529104133618471713,16772098722737419833344466591986353492928369442,4540129834176254756,23909772878986988360485,32321614270791040504615,256314707179050564649095981,304684727102000548824912687,15416493386690639906371913330037555,37191554706249824998197,3793203037191682791817545257784,3773395996563116707419159270201,3763492480676610709047746138938,32026394321216353145660,37486702611429177889598,470287197922664710911759168,459410703171527897864082242,295012731564574974148907844,20365421132186129965482570888614725,10304702164986902995967419068748615,680637185043761743939122031412482794525512,30506011840789780536690616122512201,33060384698677232177995,3773396000105323967916474635084,276871759909884331276473167,3773395998924588214418801169232,1911609144309572045044376441681,1911606726310358863196350616402,128285755817447095922408494180034876245,244598398151462392337370587051221881687,93547211812670002181838824933282617792685948932952,28558900523671824005096054224491353,93547434782011028710694950358331956643995496092507,93547434869133949764495690965645993748831307174748,93546810448268390907047727965534359594709139723101,11419337390773377386031483790332132398963757918,11419370057880601796123976274294445848712057695,11419233923001571490287479021538656646801789792,93546810366584005386773917193116157530832279049057,93546096737299116873306458215235597742305137267554,93546855017088356375820241621097775914504353878883,93547211829011532865790506192590138288288449565540,93547434787458869976145961693231624666211182842725,93546096661066560951230810183835815287117265376102,93546364313571067242612676343860531195020373005159,766338759793895212468595717706767905652261844470600552,93547211872565015671907134166328398149084247626601,93547211812670003804481112036504052593412888204139,3763492480381408751883483222893,3644650234838908650420291539823,32173968282603196322672,33945143970446965805937,34535439789602838221682,29517817271173190390643,31583672463447323906932,29517817253581004346229,309522645737445879256585078,31436639013189729227639,302259202175839138057458552,406215605132538870822867833,360275538129070279925764986,442483380261475680100225915,324003335781555780356019068,355439244482743809409618813,423138205676134613663028094,272040779628476411782599551,253902021312832249476518784,406215605402765844656952193,406213243949297436000260994,257528946796054668970464131,297422908529495076428682116,297423793973223807016080262,1257898213499540007081870234503,1257898213499503969488221246344,3723878398533908730530352501641,30911660032861337989466484223644554,35049271596843900279592537636475787,84415795567524424396280674722102875020,454574852247050402700891022,10385831787687244639828752843969429,493256788495342665231176598,4090253029095270880087980479384,4090296556919147956344774661018,4090301392622498481251604566940,4209143638755366494641562391454,115167761311,4248752881947676631531862561697,113023030178,104432898979,105504936868,475112864947218479671546790,475123491568991181428036520,106579530665,109798921130,11419255703731834940472630850047929562185733035,11419255703731834940472630850047929560038249388,11419255703731834940472630850047929556280153005,11419255703731834940472630850047929564333216686,11419255703731834940472630850047929534535537583,11419255703731834940472630850047929558427636656,11419255703731834940472630850047929558964507569,11419255703731834940472630850047936162745160626,11419255703731834940472630850047929534535406515,11419255703731834940472630850047929541784638388,11419255703731834940472630850047955953954460600,93546542724971191832351791923592638975624507954105,30255578934535570723770,34682797512225863111611,1393924860663981392231650581115598026707902,1393924860663981392230764957225288547832769,1393924860663981392231650581084811701130180,299849024039699431814370245,2505892906980683546669371757510,276876482852898319552910279,295012731564541987458782152,19797969280834683930549271726265289,93544713900518076949804495344197986282159849542605,24795342688717003559891,11419233923001571490287479021538656655660159959,93545561356058875405764528577754041580926021538777,2060145022143449308805405610970,30506962616218127946426125511300060,2416735833167861145145346495453,11419255694426346494436847978421754708469879778,51427755690266908609080729801478822682057957508535666604512227,3486308759976618438091416277988,37192960029468036305894,6277802214862407234684688871521412311449011675219539661800,295011698492852656843920362,2476113429001218350678253999084,302267467019816075650634734,2179007819572222628763344966639,3723878398533872701730917553136,229723062631075843718976497,4288330689821401220373610632178,6277802208284534742319425024624300663789889100783139034099,2476109802223759500195002422260,308312391481982578569745397,2436525944407211570107343934454,3733781919438559667073521161207,264782796933714012697236473,308303831273901288814613498,34978161647371867460603,51428148137849686753513288596487682811643814949363784894518269,93547211812675321040982805358422394604810030158847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4143655178455256809444029721521032560882795189574459491995514337776680956574783111726627955863366716412615862377669088639098524485626290717453210668948548421293696911621375875516649592545301666570254374212941607887172118324009344710360804796208380755834932336955310969191163961970171700548636349906674393428515371568929334157731365076578831272267981692940992252698432430157175554425801690828025025683666114467540349659933115041281274095864470170247768212240459940609971279151483895667393687825081058686732344135901968061769355308896090849121603728956768437095130746565034570405973917784494780072976532329615727534846545055546625167501583524949490249649548170015969072961866991185301808608702513274843946678818824159522002563037533261627848813735106478836380058662257529644071163377727778889599456952645605408305086154953865543941515712499536985519779704739577279535044198613019725868246511814035278214826899018974709850608164603182214524719165695191656666363124583335020152596371155696861782732139727778055803428787814380689106326952654070396589250633092251728791396975802987997360739276067407214004642019717378673643820580085276382572578434365486922825355688635141158120991723065911722990374968146401540856645036343518701586841353694474190318202937035980408337003403608273447501723372460296471225915995778683443833512194808757966100651526351574586415835213881539557567989381575212848060009706551068772567629127932649273632104343034584424246332762885703508733856360380942044679419636504311104956245322451416563787616491540728119280914915781863365213245355952520445966197293018765385529014347355021646795428305413370344839723898506587203700507620407696171790329226716212495664918968171496815758399348496058536182970098669762153343128296096763156259308399603965631071011496571597822331942552830301040532060171538753833437378426427656847493735440943477101882834243751877829236152550807749782537539130107875261482878412173085555838319063270366512491988548153274971003809562490012298322016658765338552842214768395822217420827253281147632078290730225493106171671213748423587497304043576065874052553779122927047089664294320169445603052946578284544269677195884847493908778060840795343334951788327870523766679202888544498736123688261661288005100047448874987263868092790578688071286487578184294357879586675352374746521137943827903319310658165960092396940332830703701265448677677942854694042688880991089749626669372340660017841325121881478436349234131948596009214180584979282301012980356427180278583182187378963537670769001652672288690502211241991202818579364500690329494723949568050413573192216414476972891749186588729523091827879035133487344349397075472012459489632919703547351890010092700789950355884782072501992871379615451413673844238890174645135607232039181773226455353843271222973104741376262185581731079150402834209570916290900518814712549615191299003272073194673691453322530741677822562464523426303648687027702284420273332899640175867156317469455777600241969747778248154720609738699451875069644574698948715604959007853640168851809968112519394093687484831369889073316654262536464084587828991506670018633563527345797521078681882264312733243508268562540268693395413297312282373005603102750122211527222815901974214588778773982248204080400513426121486278909141547185692374601083682563104142094891627219349035719687488580329066162382738246051148985919476239833378342310748383593948164642251469479444417568150308906626200904674582860953812535697503326558866708958187993434786075498666320474277247087851491688416799985059834567960927075306897809256602257517333953609467933521980614319513218848385026496817762334925654548019280483092628378142231594851864595346350837325611086740318999243802788007909852393508072972298673890701647934848752611992633354017277040185099930342552948477130337400317085269930644193684205014812696489370104081072883458019757626689248711028465254617538867735130823129466924730072951244130858996538119518449731408838076286314)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [411048357058066173695497218,2535573240645593299669373326340,2535534551182082527845830923270,217629080951294460194755591,2535534550886916608267968615432,217629671319171209031488522,304675872664733015638184971,2535592580064181918812093322252,309522645611320888891642894,75729799970727545523862041316817633639645209935001110085571615,2535609505025620492623691944992,2535573237251068093545686406177,2535573237251068093547833758754,2535573237251068093547565323299,2535573237251068093545686012964,2047364697973484414159784232609026472023078,3723869935315049452601081599015,28485214011174031922219,3763492480676610673863373526060,28883389355890008650011861386040366,102285612080,24015403004543045831202720606360626,2931643918988356099845797450804,93546096737299117116695373459055642829672152699957,3723878398533656513547049145398,31583672470044662273079,291384330143556117121471546,24015571418791378763220315990955068,2535534551182082510253644616765,13381498030712307042785047651804324161397888065,24339961177118137820708011818652739,10304702164988674459872449950356548,10304702164988673919436088834692165,304682365432396758633714758,3842681951956134581177951196231,203120789155166516396069960,3763492480381300674281539540043,29856974723800044570495395517994060,244588337076039802588686110220977738829,2535534550296548722721964987470,299849025048558531348534353,93546096737301110715300135589044953452895557784658,1393924860663981392232536223011506969252952,1393924860663981392232536223011506969252955,34535493832798366831708,1393960089181281404404442694273572690826336,36306615475246240863330,11419272047920650315651252388848371182390088804,84415795567524424396280668124764607590,84415795537818699746357208496049624170,37783490024808610927724,10304672454428764718536550725424237,299847992103104139846980718,2535573237251068082550569997423,2535534551181992440460926030960,309522350535433726526887025,37783526057994817868914,2535588952401153197015162557555,2268127411667122595333709862004,766331816813607897392709527872441948347208672715871352,5397395639021407137048467986849182812005930106,696982703249649489134464017534816590238843,2535592584787124932802786137212,32911838036754411623549,2337507670653596706381431477375,309522645467177112707241088,309522645467177110828192897,766338028686248269018980849894449910022388570337711235,1361255759516408360197053730528824851633287,93544713900518076949745066968314810617426720986251,256315593253331624262571149,1393960750793482673103932692203665941468303,309522645611320887280112784,29518339723916216669329,309522645467170511610942610,276876482834883922386097301,6277808203729626483015921306938886332835366814056619578520,28042438110221288936602,227305653569578170133058715,4209092854719988327434923807900,3733781917667420008022474757279,33208084954392925541537,3763492480381156550297638573218,14118221077468883868728607644390564,11419370051901022926413805406588013020016415915,264782796933714014039348397,22067737067318784428360186361943217,6277862083450415735123109668093800547996755177431839151284,79734543541,259947093583189105867265207,2436561009897618968197820126393,276876482852898333780481210,3836152894397205858900489783390719197829010619,2535573237251068093547833889980,309518217906306064357266622,1034583358044311649148153289762184828097734,30992789678531565876414268742538439,29856974740725743986936139279144136,2228539928991865430999741109450,304684728399065841694840012,9367738265731277411833979673708073549715410738048250156238,35421784130496021435600,34481304692310739782954165007094994,29856964820279730287453196325000404,28883300220580402643788181124977877,34093618750726335108314,11419032458559335565168935115488731022382208219,2535602259293131190786664994014,3892234614885201898028365321440,2535573237251032038360120005858,766338759793944191861378742187632392140252470197228773,3793161928547610526922280998119,461828407020607583086941416,3423140386208716013,304685908990807507532911854,309521759915285021760066800,3763488853161210035830299432178,93546364357129868664484369498918288560407264761075,167497657115120075139612624473637950711,93547211872570334287662199347647895653675341321465,15416493386690639870343116580033789,15659902110184457077041474588218629,309521759573011450078991622,17525824341162468728607610947966217,261155133526676654541411595,222466703393909317098968333,233349840089919731243095310,298631686324746573507532048,74445774203715787254945616538280203537,658865096222845462188230499495441822291218,6277865081356229162188629636006496281750176906360288580884,696982703330798934589699265315005591983381,276870726549892051369923863,93547211899790263481573781075143940137580293133596,35273309543754053522717,475122605873060868218033438,1393963409573992796594105226600944401782049,24339485793635942417321298967958818,308304569161698432016258340,10142413177601617588666006243120424,80808416553,2822633862414487352197232596266,20284568800803837126079475362960685,36602664199304428950832,290175846811662643952751923,270830820106540948193809717,3773352469772257303688146195766,24352620850743750104375,19797493857452180447155474391045434,28485195987994196284731,309522645683402684265076029,37634781048553328579902,631635859755516942799583184777927449515329,36749337333015270102338,696981374102783336583550101968689448752451,1393924860663981392231207859251229780219208,309522350535497504375313737,93547390327539892419467361891592928829244123518284,305895129976429699126924621,93544713900518076949745066967724352677481429996879,93544713900518076949745066967871926625651584275792,2535609513438380704522493203793,2535609513438380717724418381138,20771713134087214659384079620969814,37635789863667294770522,36306507388855183971676,93547211899800236585814330656399240973356579296607,2476167837747515523384649160032,23041778062448813709110373809427809,23041728506159402168703226862933347,2436557382677474330519436203364,2535592586410672633673283016037,479958309151519384916858214,6277802213400459582449815178585711578103333127908092417384,297423794045288006176937321,93547390240414981093426552964251277476888669984108,1633506907816785257161012505379085090723183,2099763938661282206735015777649,2476144861367676229619079419250,2003805897119490486601946643012169627080053,362686601186334227162305911,615300976753017211059428764651775691265401,275661653210286653181662587,275659882034625200912078205,2228552016921805903403476587903,30830500685096632955841576960923008,296215310965552135168497027,295005647204103770776638852,766327430881290303678400323636210183217715011527513478,74445774203715786664649797383481398664,766338759793895204493227742997272668229419482788533643,309521760131528181208061324,24014927624686742370886763183379854,85080896432399606901774991719746803090,3723878398533872664338930374036,309522350427347328759076245,658863766021046400477284489219673850254743,3367337155682124784364033807769,93547390278534581313157455123566611237847460091291,24015373314535170207209913720804765,3723878398533818623342425707934,149555675508627120747522684244203804065,2525695103493445145635467236770,256315298033368850871621028,33059375901157869917606,33060384775652712027561,252571494337873805696006006368588174763,93547479481506733425386940137011109939507564778924,2436499348039234091454317663661,19797899940475415060339222150616498,11419359171503640836216635618841431706116429235,93546810448268387905201587813999390028555582313909,93546542763094115365461071616410331437606924588471,191801962953528163734041208915810850012372642471229069782879835758447779648974,2047364698541441415172483304642159219185104,20771713119577005320567209178240467,231612340201671542150896829982363264269283935615312097069881611927352041543165,1034583358044321563550128403124334522635775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7072130433190283465516923929880179324537777170377832993220426230906262384179317691920204363666814421534108493593861263253617340058306056907366136979633880847037155861869780936236491220147741045917401021431897013832119901817091922474762453677743405286609414460587503878491157647517408459176895108113071802082943301321708111057322569699936752432274579533942731220527869255278137617190350169778621037212285901373207040800995068394288421548350148585164766164912412343216687350119880561417784343625702256287745064608916393502944210946772581109531320834871266967560086812782334800551667353806046712769981890636978343293006323610627675528469226658509257602808193670369969104779196534487495831516857264177967460191704824372603368315939777323589025734848081828923092326859176087697095917057235107803799407688945264165123194642826104157920066458063942427166104747878375909708476196096869183951976369325114553525854131141191292106480987828484115055011357825135559726508319171676150371643270037449534012516540566023784217564368351590641236601828623573100593168665072587380305160732353970448240987024800619762656408332980397888240536705700969419714625806437752789583270868363302080744326247164659866126358866215186997350402059953936580758084753770322340051852730547785159119787581265405152588310161262098621100746492569916761091503873091607239163876432975321082498228096641829214710962997058317438368515948424397902470299514261679717179276212640112266850174052384585065783522452288258405341788663542901437549743170734889048503901893772985865804898626182723597575689727605148179103639299416077963974280315118962338646080285325872149223144522560860776750375758385060923877247483895092601935970036645141529258473198459966802505656939131906513733707850902154462820458058961377402025970210819565169397468156079448764022463623513844991266796920876005864596488321476655633748824527437409475001781607172417640726557737296695022412643596220802819557303582201488136199885984464375453620684254097396692339263530196746726812020839325821355457117235867886697293308159555161736862773474532653071121484842329002111965365039261950715733011614428664494585962647426494308976186865545815077776094278649390734239027101848171969298239031178165104537318864630195669485870126590449621745604443132749333231226737667064890864889134402602921360877981500686420983096947714989778817788373891118723021485558862461855095840599992549070167343577800853996558723720959881513172181252353388228707509637281367356986272690509327240944455240442373922320528827788099211843606779370119009830572574892280043864041379679665528597662742997921712349434365091518609076402625681853299645082724787265883078930010145451645023763909106577257353473536403295377588702685189155474615500214799297794715302759788634836439858419227568462656894472995085536056583788295981855166124642685674717670917331986967481849539986277459226740865869844533970057704313711642680133667667886632423018458100524797228049365531669973200065939003757745295266611192529125643538160337829665575461029942969231809194149016659822601725877092740959787079078303297624369370887935181135745644983573116497965951625880535687241870767817814318333832224429156810661064566129772987526531362664625143731166496841133924727417660610629019499412213324802841357512564740667137522466368234378210432513286856444858441794994122548770266237434728543555325967248966696912553926565265776327775997147826637435607117328907726346022125914656525637501180998035706755044143567178902561724337453660192630428507338687592446961204633831350287099924800641793763854717931261668379088290588405981416659746537983773179120447145033652299480048172664757729967770312992912899538430392979181002)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1165253116251117068620707708585978672944642,1344924199989635438679631536294783751493126,303468127941406178756695569,475123491568997776618755646,34156845574283226997105035301393988,766340952358605207052965443973402845349709868372203077,233348511491954676949620338,9456550547535028533572275791241056832644191865,19473341744925124201599600853816955,1911609144309572045040346240639,85080734004727865674042408792043951764,421299791304283645894175447787011804343118521830449911252072699643,2060165573882382757501375747852,51428197180698686395485798042732014248290195469323963309266716,1897361960650411398507816031744732446969098592570741247733433413250833817842128895]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5220979971932080062910032573344939896989896752424701120205072042613855360225122248136677772068271977660320538540262614507965010817269637139634153492656534665753949469188455332300941701641305620427833221615823252397020648947775469587650144901671185644735566080473639812814052839906985395955937124547882781524453505920811226301703872950772229758011852298901216546684185730673033368806231740238648169482076577134559325161842965337839332324810053509306464388602151888904945914584301801025988803022958936519062536442556431295030967910784095114846145789635426667021243966018488312965671440870049067728712489943382514451437326877243164903362814878290406046671072060904131630101780726380842795895470046355275142771514133831245419251574247080944712878171605972702260797184984211664928744634252901053788946531020362743360574109804408424696778175586324754915233059764063709555901491901688095512161738437859602446606397243486463785203402281250681016663623510857806334622017929488245606492125510380547297614656023372340233424473901460654556753096238639564701648318048491056184386483881085332441338456843612832856882555925721219890411267440802464590260384723481173976160067919550791966920430086288133026707416994714545995816399252924321994480952466766988675792450684775160829813396075503782041981064100431141722161085239729706338778667029519061058211536246207910041184312626319377064506079843537297900263253964778750188878592404130723216365258812106500221020785549921941450762718105599590380170569613779913959595919466811188346516105752032300850256425083974594444032672768566713231800935957404300549958709794403032859886943315370981192686657243451818309067616888002176874766686948775264148585948458533866149140951066381426827774584948770725183309754102845285484775058373938604837901126021411388488118326028311626268821046577850114811103898549934005261141185352449353870946483593562764038360542635537267873052727256453199541269898025662841207756429343706346361452453054425863568116526451431039251216015595222186219093963552154318950657542050653215607724354474942485192195865350528273753835013856250855116232513081115005391012652707498213519958857723394949715724589345144953785025524734663104330861539894666071437436990491989795526664733285667449100122038961919590497333385845010111334862218340630980649678695215620153292057081829879790910368622216333882699255291712991965945351931912187900301679652474841462842699424187328330129584637743590742073434291540264627797183371849371932907766093946962515776211522274901871306338593497138287620901440135605359461019527548445218534211499157759334298729274452297691009889704680675801578468762078315417632499565613661498329842111600607595487268020736552698319691619259077606445464689798228446204726906940504267870842740167301135513638061642553749435144545765566767721941370372461922701879521332314183652878454649832751216)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [421299791304283645894175447787011804343118521830450049790537799687,34156845574283226654767691946825741,3723878398533872664346716018945,37634835091749663349058,421299791304283645894175447787011804343118521830450034397375011284,2060165573882382757501375617493,251485055405562098671294934,28272950384694076001660460160803532627224782789649438862285461692435175935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 298022987577404177552167616884070340049685187401058061574182194086109194192136313633184026599304835833272625684043447892435998682300657278518407482539484731953655453380519602685565610786361315105139496805240390744576238237568944433449151045207564060532763347949570392694893990287213988182802988055810651210674472235410116635004765498399665604378246295807912271072258088905187785226059139162558608545898725008520568141894646613940425024198697586325698428587844331923365017798663062098641417154942175138683710246124243987687669599854893273313598045545765465096772947427733241066749410492381111816709584123712548968965393724161890274702622939741357631070547941160310515690786830308257325618680061285807681017622569100586515485466771258931684190508710398722892655865142209007652283683215334163475950937771290578171274966099364034706269813161392092902965137878320337812164306564518997282079910507808881443481863409758123744578586808789470653393352389722157855400159125849197880953624844934439651384501184435128301039269608696750155318498719925593459766200620042698215875945484616375407627667067814981796117155579105006068358645671855436829203353571386484608258222698520048171625108438653218505218450893110526993774696481858324366578388645047962784307981936293716371979766987953057586976681755546458262098733301715961373428475208806057876202190797373211302247332340728936801847673990796722501365513076266626439550181442245661846073711780361962330159831298818521223661374313449349076939804926592852129060497756008097263927050452448661823658821448642131948594471076664960228744782860051477276517088743623337622600137187234136430698874579972241875237188423021799645810805469012985429658720941796270494106426501006820586119454361674721520185873376942463549312107510485007013923548790428554554567979782527703270415555669776406208830190744828123926184848037800784754523117463110911170176508302775805393944059347557598658492818778782774856354208372164211617392792220862746786252909748244684862823024356592429395087887535313159232521527157285697784504953510879689160291453690399316402612818011099046575231564540500615651021691603184212545343007228134863229886565675449133015258035278559872915648329134950238291953359524514501081911474177114651035608950242593460738826072735401498073991407323320387148625902127694996635094482520231440804993175838210940002410143332402590089167197032016666002688172159322144326347696116744407264900256008309949650323863108740423094887166821690674061724318834030826535360193582681565925535816221232105310928073491540700168213685004464870584593233437111839742125130047824894745515179016015605637343476891826393198318031840521544881589351365438403448730274187471203846414652650097069761344390478705853719579030827977117739786977094550355822862553468181971113390497757013630454612215715202312)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51428197180698687242941338841187964397353335184381091339737607,33797822254624552360475,276871759909884328860097052,276871759909884331276016157,308303831273907885884480033,20284826335851861729320266833140258,362693684952237913229597220,22717170333583424771511195684870694,3882326258719940343936451811882,3981529557882280495,5709682301696517132684382637595283649372756533,37192960029470452226615,11419288384795060830765368238254754703083182650,33945143977044304173627,1393966070950651349351691593310860253731418,6277802213399790472977585238337197578296879669578902936165,24420932359207715757531639950383738,20771713065169883147688057041984167,307104350061043847020550825,93546498188823650905670221308126009541633701976746,2535592580064181927614629714603,3549205980934085292,170156843342771166043992730813152762541,170156843342771166043992730813152762542,4594082886394813103,11419250267190386865466100560339098271569550001,35421856179289668885170,37783417916627104864947,37783417958408547637940,309522645467177113512549045,93544713900518076949745066966396097032181794871990,37634745028553745963703,459410703171512495842433720,276876482798848542256011961,93547122642364290651731060778130912379240611191482,276871021877967608932833979,1911609144309626105837728668348,2535609513881102575493447621309,309522645611327484350405310,297424236767143568129858239,93547211823556379467317285932512641817934638488257,93547211872557040303932424671238585288109260937926,264782796915679820830972615,454574999820965605759785672,251485055405562098671164105,2436495720228649453464509323979,2931588307957733810748174932684,3525804362961725590651708676813,766340586358693318400439645374241970350670239397190350,3525793483957514632296224037583,1881896165367509749794790808272,11419337388782861707529108854925949162854423249,766336930641932954547449925801816473464339104202889938,3783298311641415384663353432787,2268167311384726566704895466196,3763488853161210071018967538389,766335836344594756327177381690641258897813275565234902,19797890003100454939208970683390679,10304702164988674459868046803376856,29856964834787577992600490628913881,9087618921352024811390322480585434,164175317381547294760697209019552701147,10304702164991035931339861804751580,80427868161551126159978609706995718885,85080409535713575534448336886492699366,83086567492511346599498405828904491751,84415795567515960144007297550290393832,166172891338591740477356867314714221289,80427705813114802182217774076443368170,1328590646215161207247715620122427906005739,1023691663359497750948041213714282748484332,128617809089700860333219428829049656055407378111217,233350430457805281005214459,23041728506159402204740819974920956,309522350517454505678576381,37045548195469024041727,28042438110216990333696,305886274800611405442390786,696982703574217560389443564147258583030533,2773168248785530329362929556230,11419359132954893093997459871130604716768762635,309522350283243140362935052,766340221563206798700438897801116274961663829883886349,93547390327539892419487170141737826533406225865486,2535607095586705494857716996879,93544713900518076949814402492175406121564258310929,28485195987986680093458,2535602251470612715264715299603,2535609513881102575485661977364,229723652998932800272767765,461847149182795861154798359,696982703574088819461061451322750323268377,10304702164991034994558149935930139,93546319766526514070671427597834947746380287449884,766322315625559645518186640457112535267274015760849693,11419359171503640836216635618841405310589606687,430393531643407235837729570,766333278002904110470896635535580730616424317499087653,309522349994986371368721190,309522350085058363916131112,309521760131528175302449962,6277847120231054313670603233499255466140874678043022072623,11419364608045251120981184034166819419162549042,31288920899224704031541,2535607095586795531661597350710,1822466577016127052733388954423,11419250258548457732023385738302799283113040696,308304569071606643158719289,2535609505025620492624228817724,15659882301934459951446084327217981,93547390240412320365755588712430635545518774295359,51427902869705958152000474878291461245795079299690388822563650,1101550599175946048341196394358428996023211274939145029,103776518815936970660737555431400543907329833081672,3763488851832612035582506212170,309522645611292308568742731,309522350535400734466939726,3763492480381246611295070231375,3763488851832612105955277445968,10304702164988674333771660383984465,24339485790008722218605243905121106,24502408684908899866776931010026324,3733781917667456036819493722965,696978715322243524299593896481140519770967,309522350283243135798516568,295005647258153567937764185,37634727007558166059866,309522645737434879845342043,33650104048291151485790,93544713900518076949774784783255299322553726278500,696978715322273227605948756215245447371626,32322569069099636366187,31288920806856328878956,28558900518836120726630953609337709,93544713900518076949774784783255335364544884775790,421300393955108068756500193831981802454085927926529783360625711983,290175847388020042164214641,24502408684908899884795727566805874,2003751407858846420722367051300829188856693,291385954105731089848114040,170161711170594853532497200328310659963,2535592584787088904016773520252,227305653569578170133158781,6277847120962340426444069617846710555533471813263211240319,304684285785520993186749312,2535609513438434796092506741634,299847992103141523242326915,2535602259293131206179828702084,2535573237251068093547028454277,257529684737870812538510214,2535534550886916610472092867463,2416692307115520097479606180774,11419032458559335565170144779286219158775503808,276871759909884336914471873,301050276284162521898818498,11419032458559335565154427119921378750273788867,1911606726310340861996008119236,2535602251470738844647222156229,233350430349677100989062086,11419032458559335565170144779286164183194115028,577747681917974882209426412972693096545848846276991975,231605493628855605910869209094659486680655798623340035205687289454004575509503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 89551541656730892643810949127474710333736327910496795806733688640081154233574805091607929962378838265304410516687512434591084791934111478827505517090977815583566137699989703123181514438547387184944768183678673460452069883237084089973373601369672190765581507347638332725760644046015540413905078604159629857717437148745675868950331876589202216909618145854962392492128176904848198482431430890836717531877613164122999185254995257426611847528730074389573254367162581135321133878720083231516963774080287773910249241289981066526476087294417817593575344940752823148063275261369924600537000255796064754571783767090760385788135953502412054970226169337639495038768333165552123856954736748848783487589771958577247902788531955153841615224345437035871590057332664570925205987265010264665561607113202568779326631619949681751368771315819463752976833393447201891168122467884309216628250593498190142817750882453961388722291945079435630624338494554695731870484696728530330330371998574227559260819530194136867705053332687290952331857635665218441507473085872255111434468763786191657547528313876332253838990474912946981559777444768475961318670890280368658983129449634363613323682548755082067940821630364374243941208809095797964773621236072903425246304846515893975002036758293777331062263282520839337144170012717894065283187154369289144716978899628904607866046911528733221917597072197803080875441546847829281500694274814315044881125697470421552314751979158016877757382378646928994138052585153041717688134323659612365544915108882600048927286162253405962319933695830070218905194960677708503010776459282150762213343959536024737502811552087434053784040585283873813456234331241689764365965796248518270857697584521063335858770178188857837941308190592434151296301975223834807480878940379748298619391817523304324886997351467082222194686486613586697540102840930879416194884556690904487930516298317199507150848970157005885716116168502111220738846641144335103118139730134980074773898477311850504955814031500959186159834100905405896641451835409899874102869023940556632939313981333223472421801061387490205775581494332924781379464787003780118135735215492027088898786347069449644844040943396098111551232978001102713646154846347193376790733249391592436814302572466200025755628637830388673850701627353292218741477345738009561731264330060199721654540413680909172658375926169176520249561535396596914442342715988479887221950426579608505858985668315837772607189509169826878520442747352694687473405689052527185426435883872157086425530380211817007472474624364739672471543925807847973198098026479586771783816451560561379455186427577078568318159779275841137143785066329924946415727351861120605946406851127130955729651571848341553747085606463472562908520733955185051546145170978387181758294282629245295420768726979970476550208104886009916788762553035823941226897644502193234088179755557466407090293446300736649947158863210910370304954745944144336314741578355568497203640019084478152369952829125516251849368947450817185834142781566250115315952958712241499554336173006307234454194304791562960218606123623373001455049966507181494816758594008454553670076740066823586802507542456349480149457468194241064189307910996176167008366485482537767828814145690852042635496029359926767481827989845208440074862713040581446921912206407438482055879319590599563021816872403100740734334470158690032163737030018375879245411389485583134350775171222850111144757843546094740391320340223081949764938306617376160565350201609553990904357075411009930427760701)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277865081356719887456739131059883433603599316055695694878,93547479476072184764640119840788738445512260852769,766340951867901686439464172731202218938337906558377000,28272869504863315571430244921196538962814304917363741413398797541856386092,2525699947904559663630645042221,19960099764746243782605984515333166,766338759303262479232020462694175443648212099615300656,2079960525695456534581293456434,309522645521213707139390517,3723878398533368230394339826742,3763488853161210035821708483639,20040902579736923990031048924273722,309522350535444721643166785,309522350535468915193945154,2535573237251032062551523105859,2060180081139792081243101994116,93547211872543747618316475083015585131113519652103,93546319581395625446951356510572546219769424354610,10142324016900731582968890392944020,170161873905246702903356607178482752927,1393924860663981392230763119554304133144056,2535602259293131190792571592185,286548479795708716500524538,1257898213499792219662293147132,2535609513881156653861535981053,309522350427345129734839807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 654970495054746874429221265311740980290168328709840267399642430617972570382513279933057821613030508646689034173329317363552683568673470229254325380059787390888534598338146081088163467367174642961048960123144787589713777520644627148977902894925136332915790144653721184269243431586580333275680221060233683656173300463107526286259282241184014271152938454692774236175787597646940624955881320544250451668725112926742741101028334032806131580750190705909953732875868999265628232411185550952596273883226074513561607175442831348844494877223266788368477804677362145164809739686185458129853524813976294071463998591676831305449123283571852096560159591553905451655422288336261386829167482907435638279992986390917465750448023880608886989949119301825801145177126664432143304823949383552403697133290829745988631351942690377659626228464014160116287618144037993790931429112507602975532125605224319152835565340880835084926570356143739072516802345307090849925941373671760457351404841856829525265651566438446545962441886432191917048365985972851460383162702645567059436834627385852057896503511050363340755806965443975736313693063391778468223524022399481546864739093628775275333410570531171681082118928381373302464644599902332519937909456630379150940602848831195673557625788660272858205872740606531342202378033879876651093697458639893494121344146273749353674315364257785682319351622744711895584236808430717285385340179366019992364483239165931915907366698417592748277170988722554754785600265659282767326499836281332175979686571431809499949668696742876339895942573813273233633763457375395817125478098824233405361522564752205484638028744961967503632829444009701251484782387840308014715912605202496077553982278069612179269766110860047087293164106433253755702482213518034244324487991453591044256494758696060028470505838491837369147040007438347543364094653235402807947554979413494131553130318585890110583726673644029374468017160885093928831769929155631230342880428332430353082353411701623693154100629828019651652440309402954413977743882303300471603700124144328313648541052901401712089893302469954820975237321570710796612924130578848070623289657645859260740904087619122931064316988886816322229544358013745323477188160309226670447597724600160920615487579991671127961967404730362579041972115084139463232082375093519569633146612811224838000768923935845715184991750480193366249253710680464994184097803117588600897371615014447485329946615857697094176786990173213385356861665746228036512359603068331118620728781010966103185525639199226299991350346029789791978548591439675535770825053267812969217533041671549404236767921280709725693256380775070627836630154334038313126166572092740671231565207133465301220065000403845234974927967701156502877179588030032351449867011588343801177265797176158584832570002793888552812646732343064486872454884810268379395632200759216048903283703364866995539811886094024979712110869821689109930174928419197760210994044404898285489309)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535592584786602453677386997248,170156843342771166043794317319495589491,2832589371556780382288448265844,93546542741304745444556838169834836331547424595573,28558900518836120726630940724338300,93547390240412321988397875815652016296456068144766,3451278015931129845518050565896661936715357716546264362829017456975488,17039707665120274088873382851348301961787219587,2693850619857224027070871641733,309521759915375181712629383,2535607095586795531653274836616,3723878398533872686337485446795,24015403058946036005546125238115981,34683914569881133915790,19959772941322317524549829649604239,295010370147117773816503953,421291755265310621767614993615056368814308647500687403250010431124,309522350283229941658984085,3723878398533530359980925165206,84415795567535306647334745246839348889,297424236767143569740570267,233349692191672781339008670,22717170368644487329777069427564191,93547301031984349916556245572542659348599089536674,421287938664852868778915200061570036703364130885717182077120683684,1164430977129585607728115748049004910757564346088726181,1176403598542600364434040334198616701254585745480785574,1224294084194659391257738678731775227362853742060904103,9637098279260982185443658417943254247675703380472159444648,421287938664852868778915221842299975674609705544631840627618881193,51426750325299422458363678530684370840802843702245228811820714,318456517557600237367571102849255800917737365246552776808293210262138207280811,421287938664852868778915221850276317304046815851852587008423829164,421287938664852868778915325300769132849871642511913911454525497005,84415795567524424396280674721834376878,3451190793542474701036874434077762590477538598697269787478774333513392,56377825827973983313585,3723877189607782855722345995954,6277802204265182226760279149572432268524231317799943282355,24015492194255641885658020816920244,766340949771435614530393806763371868091257203874995893,32911838045551578390198,217629671805639133624311480,30505942512520507732433790361706169,5709682301696517112872505862614483629014392519,10304583293723303614053386203897546,10304662544863821337421197337337547,297429254335577019732664012,2466273990020326920764349259469,31732093114755835895502,309522645683327902709423826,1829538788661862255573679467768619638988500,37193104151254522699481,2694010198065142935546683989722,31436620943808122167004,2179031998088632935745348804317,28558900518838481963915570269691615,304684727534383512554184417,93546364357129870287126656602139723361134204034786,233350430349677102063460068,28558900509164714169720502517014246,29856974723800044570495393638948583,9024387426292149115675112204876121785485342576423749033705,252580904543996712395385896879654739693,29856945013239101721368796059967214,2337507670653596706383847399156,270820635972322272112582389,3763492480381408787072150281975,3773381491076774974134491946746,270825949715664147240853244,299840169602647393511808767,51426750331286098718768056188204253596137854882220524642639620,203122561970316361427984134,2535573237251068093547833958159,233350430457776687796887312,766318296362252514343977831571087941804224774340747025,4159629665732531758986687291154,85080734143402544896157597950016790292,3525793483219698919139366248214,15659882301934312215355111972314909,2535573237251068084749593452318,6277808204827358506243138033729731541625986354854313467682,36749301304219057397539,2307781390870665064049204207411,85080734143368687593267697176254226231,51427657673408555610521268239204164253248392502990434654101305,2228535091960331296396007841594,93544713900518076949745070595534829204890388668219,33650104057087244508988,309521760167611957566512957,51426750325299422458363678530684400551363786551371826390802245,168829156730813002631898220388966604615,297423793973223808626892616,10304702164988673883398495185706826,93544713900518076949863916466083684555169034018636,10304702164988673883365509836873549,1393962079453541278556615975042202035953490,3451251682232924114501099561785965346279706163938286331442748993445720,233350430385732287898361691,2535602251470738844647759028060,256315297474860923352915805,309522645611336289839161182,2535609512109836822241314643809,309522645521220304209157986,233350430457805281004986211,309522350517430324744298340,28485069849815329578853,2535602256193159359715667910502,309521760167592156693438311,2535609513881066546688106078056,2535592584786602458078922710889,11419370059213399495999134841192867625218744170,309513494891216874286915435,20040932295134160737736278786908012,11419370053231467866774940379735304301916594029,20771713123199060376950009720840046,3723877190198438989235613900655,1881891329073755308344841183088,10385792179652536075982462998847345,10304662521891426120934952484347762,421287938664852868778915112943966705984070882215479506411848867699,22798626846204369433636498041347956,85080896432375420562882314983457562485,84415795567515961472821514555293179766,2003742102289320258082274358791998549565303,3451278015730385078870140370644317001338600322415944990335643109957496,17039816640556232254009918674562183241630752633,187506402908061346468035598468474110181598432720633763409291112589609879610464924153880442,11419337386787721639637101338663134539680456571,162181475368061670806605910659476070268,9817855000189346382991518945812350,766338759793944213129432332845506631595732019093053314,252573928345897506019594799045074886541,51427902869705958152000474878291461254258740880821686659325843,37488107906035926081433,93547479459729328584735250109546304113301857640351,4468072241212071842,301058835699517911549026211,309522645611318701143826341,29856974723800044444341829394276262,301051014171944261736046505,605616388474349857811844100364286092779544444797243822329467772847,2179007819572727036320462282673,1611696932590009467943383403066065230012338,3451190793542474701036873809629682418526935145010357332837496961310643,29856974740725743986942751649832884,696981374102704114470388257062384223166391,93546542648740630644695843826675891055111968530361,696982703330828668123036808334367241248699,11419370053227735853889057384792585840541441980,11419032458559335565170144926860176173611753405,309522350427358332196888511,2535602251470612717463739015104,1393962079453521470306471257475429032402881,6277865081355872219580408655039826797945670857995119632322,11419370049240944342075681527146483119621283784,299846663072683562106494922,51427927407601218213716688566563113752524777386343696550207438,217632033277260507711709135,1285060426521840917223159052494453521686484,3451261559479436801879454452342951872346343653230815892436726171967448,11419272037285447145518877092029092887619313625,1101550599175946048341196533011340173444645951165177818,93547211872543747618316476292236552664121286991838,180784176036588914836150370941794525152,22068380863840977474162800867188707,766338759793878878914983512660521663671105119596453862,276871759909884330202275815,2535573241235889101223127457768,36602375751213969743849,299839284158931855453134828,307103759549111285078335471,299849024039802788860698610,1633520203991203492749241836497716188192760,259947093583189105867464697,11419370059878176228596635327217068052824432638,270821817014423907130974207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 807547319919562316006681935018954148244704087353793694930243106788523365437299621119147699432960851447582630558538923689807566794405882973176883086473773028352830264498025693907085392368296578364083114040933989428705412931432412243718124625019555407241360710089930707000660891197441826539293318124963951611792813797961867186167882916752374504732139348879366882995342350948295010384304218547948081795514859472036168079359218172166510071939770186872282810768906158059894174513769851300040937762643845014064347868926590578620949224015458800978910306169139449266302965678843187919167325446205530664396903093604659067357176107562767207143806401187782096212186228487694117246385019133815762521241916042241545416633937863821402988784331064015386861796431091901836197725998306744695888156169146821595357545196059456061455165807203093236532565953813759670348527011416431910503289896940033289839174733947555303927272490299095904020907084515425176579944880952352979962876502325064680238136904828109719684920627842321058822920116676242911911033169267106156462460216108809710349869710186104064480302101427286941434362422657005117380899796956516263529900091665018818683776370227958165494850675916587805776735487813853578011475278338092229846961578879461193174515789874308902202946459218545723087002792245537906620515062725183764520473222931377326097838836541968439880998683769162163023246884625669012302175782222020860718825666999220731450337016549961390943529224803451276011454545468448156496161711728021510646629689062046125417841179415703298729324021856916059200159778510159796146184816722823317114449727423035964294588478241319180957720197748389173548427805135681033007335856623625937755252135769199158982204712551854311717771881712726859332823166912767224299814819570450818521918502845093250585304079053790088052169623390317314489647788013109139826443721661959388614153759928518671740281777694693593852397179969566553190170901566261746839523430575687752145324259316059441415982855919986268374197350399674342456720359860878949341347880014218802292156628834151871357926323577723966454625699913643859603814130534893555946204127749212349029851539244542511602765253660482780765489944674877162623150051159915059227594250949063563469286143551430621501041196973637049021494417256641868070793663758542550374877867808314245549286883063867227522837763475831513408886106156267917449923138510205911580533108324758091222466747287687347584396151137430914291845684214146944349078007292605599818180623714841512819289120848486742299515565246229550092489719329428073934065743323377399669403900732394922214437079000917478747568201605317296419176700819072965931870256553574034141272825328856621262438630863978375246260296155107049221933316819947335502137732800176545905463144838801790880848377875048113180286985900429894583915459126351837202701854660428597138341016647797368529346904868829544257934922545337546813358884028353977566174466706948135131942829483806750861653898291813336624629412698287036244326684207336035283757915727625632986038578582644131508423349995083034162575796839459812683619461110319291584930749796707962350388636517337261265490864474062682247319598873797978200004272913614372302855559515032199956995076647107448439424505277134328631196574885113554268783233159808391210091543980202235814128129210570542721588365997045423138761610322310265246603838230656157751565628316790751202427898328360354750882521877994558943973236005690082267607514597180429530563883222456987487158953211882023427784685022143300739346857243566614247513789318940468865305721434719289979515411653024632549890731125392933203990859746569904529319678858)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [295005647258153567938289665,309521760131525973862293507,2416686262338794028548527595525,128285755817447095922408472186849107977,147559724025512351499067132704340123682,85080734143396498348309954738367799456,15416493386689754300513593473179842,296214868243694371239436489,299847252377682207286141130,24340010752750362258767647353643213,766340952269423973754836753360461344221901511424876753,29856964820279730287453195519697106,83085918475215905487503445102160290083,301050276302181319259103546,1355836497464420620782055421478915540263230,165507384894864844945265952432606912960,2535592580064181918811824890319,270824178756166681798418897,307102579173612771977339357,11419032458559335565154426676821053685802377697,8609122229990864854196337381645449057683055074,93546542648740630644695843826675746939923892675043,93547390327539892419467361891593054930034763637220,766318296273044086372311588588717269609491032565096933,24339961177118580614634365438304752,11419359132954730824813483418415317075627745777,11419337354883247884750610622614977080628519410,309522645683363088960823796,309522350157131355680285173,766340220983333002288310949489939246912360893166264822,691534197289249229637114900060025834217978,11062220535382845594904364508678187734571557371,168163001349093792234564960436922130943]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28948127498270944818330780149022837284466691521977709826269974263295263603617288459315383170598883106253423940607651271334036730002867640945167700168508652391418833736102745888145135678732971823911560288611151166474619591048664482794114472087290458192033499114337540463533990654879177592390435450856410579886782206447956205397073872249761981537194829767388767576570329453975244735964099050889335251882845216455439886262238664290524119561572393018658746831105233306422279791835853371093985077033507091469327591399202354402508752622606313373982851165034543012562273529294962488003785408979192652226358955895172655023051172451289104732425878248210473336024914401826251740374146100444162047811787524095800552378426121631661000123339754702394318691020323967950850468647084906672086878524127958455901293531676204659565077633524555558797376411662697227152386476911165433390160959490681778405938797921968792258086070624553131095468533786189522883214587293467402804156500798075678985235558870377397280078520190849241949640178293380981330493191915114109332293536227535165297239616483604564843842412835369903482981310478630609240580490372940625273661636200530105178666080898166604312070150652545988066771495280637425488471678400958591523669909573941249647276810456448722597199544543855340692779342971231703025047017356638292002524624253635830780772700772522127306501894473753358104721453146197991678557823481297474271919181873239002835762509188428677405200511629240072126801562542662321705988431983273217892611044708604621083191684483198908610761359232985174704931893689260252768277741250787044279844648248985659848091157661788749251153510223100285763749823473073915417332627503588649225726705730359451800337848856895200605458624216173642136026330099645017121923632211088670479866364483210684036176601400189080655616615059316743013146061751012552464891400206730223549858389205226830356231194239511311464765086770749038251421308796401109983630490165709592654911976377610383724392004366000650509091570879162200411486739277781756917649338500524284470294360049593287985039863896420077565568586302078664557022411884205278663242321837615490747731959274956570596810947052434447363938587882131254395925002495966114854298606617203528245293076066157060405024599802544758338823809550237819019870173282902819946427890759327668161174839658412789556538479129416819943348248368838004212060500384054419346125344652754449201206179430044330737068950329131556127325215721231256433059110760171181602915038836604154548360610554311353211667449097904802994188423800756604276051274894946976083195012416558599287302100975307710610845762216026273337485428131945867498585545868319707757837558303204557457544213160067711149040338512286860671457570609453931877133114836378196686971498516756030062705701201055361291244502240022966595070547999414772321467162055943627256682092929172024210425312463194497257691278627705012528012644569445160626891692405228781636186330338122717370091300417219314416605333682)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [304674101705382902470844935,1393924860663981392230764975048347606229522,93544713900518076949745066966396151070957800792595,270830672514492581113635349,265995560126475720693293592,309522350535479910310224410,4558181610442859036,309522350427382513131168285,276876482852898320895091230,6277859095045790329097508936600063069501838328149048959519,287752387272158597237547552,28272734695255546280996490873638172122338874312576637011457246744064696865,93547390278534581313157455123566611264241376305699,766340221563234053191507860631418114702743982640341544,22828256795855903299057643581582915076980666053539498854608036868579565587274840351274,2786652440900378820685747507517445688107953345335584940314171667881729292165653036,699378208901155592199980883337446942212103155411737222302963507767,304685909206980292867924537,766340951912372491792034442417611488291707403980382781,3723878398533872699523302990398,2981110748332759654290761327167,309522349724715409822097985,2535607088944868643863924449859,20771713137710892668909009312326212,309522350373271147880817222,3486185447329408450459689591367,11419370061870638542992747486775044917413159500,20771693296815618697057932818686542,93547390213171121414481422382760824036150463603294,302259497341767516307956319,51427608537768449676295258880605143145442131645964435016032872,270830672082138219718517353,10142324016896008946254645647942261,10304702164991035066639934303806070,6277679483068777161016465156103195991456894740902802498169,10304702164989264179208858186850938,1393964737909532848388361782656322596643454,24340010744287881575528233358893696,3763492480381246631096749007489,303468865865216715614102146,276877220794718876200477315,297423793991242609478181508,3723878398533656513543022617221,3723878398533818643129607955080,93547479443391121538730018853255615890818588091017,11419370059209261834921178812859717605092106890,1393966067137508825054089968912005452145291,696981374102832860234769138515367879942799,2476164204180808097878546817680,355440572648317116497339025,3525789855851890149130914538131,29856974723799454148540266781778581,197400175209253154515704488907918058139,766339125169092185735471018691526890391031361104913053,276871612317904150830621342,2357267558304716979222925648544,93547479481510056495376402426693243336549035582141,51428148134855435184834084905391740642306898364565032137269952,299844891680778949317239493,309522645521136743473455814,85080896313541645766305691673683796687,2971186667128732985183248458449,308304569089632041884656338,2535609513881066581883485037267,2535602259293077156387230491349,2535534550886862549678203380438,1393966067137528633304234704482179432981215,2535592584787088871020418605792,279289906697023172663288546,93547479481511388238440497006461080584849626637033,3723878399419406447471489753834,227305653569562776970371819,37783526022810445783789,253901431413351854534927087,30992789678531565876401078630064880,309521760167556972321350386,11419359170842515412778423768987693142330974964,11419370061872342711063913146571671767558529782,1393956100523738388681543802483130968056568,1393962079453521470306471257475429032403705,37783417923224175551227,20771415959560454656424284305400572,93547211807224819697105917060080016371800184857343,20771415959560454656406689971872512,696978715322273208254870365990496103867139,2535573241531253205581731504901,2179031998089119331102979891974,20771574454571847336571547723539207,1393964737909513040138217065104945171800840,11419359132954730824813483418415332471206454025,93547479525076168671224912619199815829148009112330,1355848463355920025909220346250006740280076,696982703330798934589404045295049274860302,309522645665315703492354831,16772011610451488073078474793501454906436494097,257529684737875211390460690,170161711675680434337676440214787728157,128620753207340805412839218417745091397708449588003,20284727257128865654763462301917990,766340952447862636349189794709647967363780006402204456,2535609505025620501427032957737,309522645665328900048003884,305892915628477941418533677,421287938664852868778915254523366041399410599266627315747836568366,309521760077513567076328240,766340221295516188549848125686269000925639736364016433,309522645737366701533471538,2337507670653596796545680417589,3723869934872201469844639753014,2535592580064181927607917912887,19960000754931576289883107172819771,85080734143383199721572292067951682364,93547479476062215554651924721596990097818132292413,2047298245255517245697725011632884347085640,766340952447797288839134671789944453602428558117577550,696982703574049205384822085774369082188629,51426750325299422458363709768840494567065414039649435101078363,1043083780656840122730312595648458434004386557677757437923075702123661413376857950707982443371,33502710378242754945900,421298183900244002479537008785148464357819527695605738946977768307,51428221709604615261416190507375672182769179593331000794030965,93547479546840284233784701888876986564194044126075,2693854246192123169167184012159,1393964740505859531346040520949152707552131,4199238910695999567118928192388,128285755817447095922408491982352753574,696981374102832860234769138482382531109799,10304702164991034832428563350660047,93547479476062215554651924721744834288377025668079,2426592200504716304403579642865,170161873429871682745878610702876943347,170161873984474865122455042788762985460,1393924860663981392232683598550602988364799]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 49391673381587870662168418148221393294303113864607305337464462671412700778959631923185545459209104133871598541432417043197016810345931024475379267140381363517029943088255261086919163182770620716466398077479633076729884776224549541570394709266046212871076014567113173095416462134781598880512989275126167893811661446732665287234973841372383700567581846120268054715789747183115648151633752685983443889440999995409548374886245652417525397249976486623160010215805325450984912663274029414655896627985839391960591805997682536472425861098064466389675891216633684292851094970008797534602588731226449583125311776359739477282760589641121392871845383865023623914841237036218154212578314393801193628083776390942313293183644248069672767126549266517197166972280700235241411211937785884387859271100493235295031005340806888051866474423384025184925725814805823981363436721884566431350705900133216210390176097084175882972390589122125557906066165771093038796112464084920671137987168599382530061143807847617261997115864428833411882834581552357559574987648749104961415082059473688747037943468449997658898901334051489793608911650071055915919102576199650822753073536702693836809752898322899406437620025446772719567752291413152605950960223181818886615995601030131395470079575332017541041500151269547853403871780304112515759077832024398397720287308044409356453709222250156932801505807135580451015776553274609385903880430021509665433208140588803309640341549423634213302396507201278031629172350279345391100769411844693091637351723771668266968576962137236461955637061328962812788503377752103595732000104396032830711958325413076632828141620325244759999253564799298640471569735068233626732206346894141122057338910077530699812051794610808220837815345688021015187287973098647843309482485320874843352273538805320284815631692297461652494898155785822488670872865127772564532500827920975868791902518663018071153220466203945449596008753756036918653123474038856899864393761493607459264175940045451339993841372903500039584768731132824165695584282580614526904237950828346005409478430986196470720452516560194120941331528894150552854528283996274934893059978646448215989250634052789321121440171093295315633780120924262543518331025739423306627001711775093048254352171564599458876744382657322040156080164563405841664094021934597012583583211444839802608094607013658985938112488060917954511366586630293413120408196418035238570277675331479656430791382394621310509335497429617770803886192713769551853978443986038149473840642209260009741512387473877710862369414449059628091982022822349610708028933689639414329067849092120505159180716733466611423151522514844420123713376294236144325535525334626738208717922129378546105975033215153497408566048687145386735283106182574901849521693044910872352964045397241773457336064455373550493995492203601128675160841991312099503982864675920314058680433705603800343008527194436878175668848424600655902484832244215272393472894457620461987524439910668153377654546909163133117561962786093719767268938874372201490567418765872740220855754821208525719723712665634152820992149788199754047875772696414376119308154798347727439218694848863862757097901783736680722832433574358423365456341268541727225022770821324771968758739160795634329700578564167827556635739125549318012950317635139984798952061884851875849887481368722905335693731804005745102510237864804687285701948561426336432693289067735520143637909)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [459410260233473144847770625,93547479476041612115059159305441938831734675743756,2535534550886808506484554245137,3723874771756197669655498499102,24096701077766579878466458955326534,1393966070950651349351691575292063697740873,309522350517454505678578949,37192960029470448067847,290168320431994189867558152,33650104151658129171721,275659882268902548737271050,217631442927400348351374603,34535439787401395217676,166172485690399667443894345171471869198,149449961449543382721891928556124905683942107129107,34535493830598265840916,6277856101159507720085612651512202684633283806910888715542,15659882301934459951417496484357402,3451261559479436801879454452342951872346343653230815820372504730838299,1355836497464420620782055421478914462491933,15416493386689754300491601089570079,28272734695255546280996490873638172122338874312576637011385114361224144160,217631442927400352914777377,1355848463355920025909220346241205811979555,20284727257128865654763457466508580,304684285785520993182590245,36602159508052907959591,6277859095410095204639443480430852244436943103732286629160,3763492480381300654498920670505,93547434618655551978108433295010168836596690232641,2466273990020272877568820815170,2535592584786602442682270524739,6277679483068777155561971665346168722621422601575063496004,341072159986763556786237310851822623702365225266243731620026844469118121092424,149084586040210656992341007355325271232422845261129,143238579490887045319526268024460139153799115089226,145065456537550673967280874065355492928369030767947,142142453262888868130873504400513294765806002283853,143603954900219771049077189233229577785461934826830,1176403598542600364434040334221588653280668333827335503,6277679483068777155561971989904341298008560012044554872144,4745371901357177456730173570651647462215086299874674928254725953430866,6277679483068777155561971990023200471759504041218120525139,6277679483068777155561973531555669499186748886497466164564,1173410443189346675257559187679349854677901088038102357,51426750325299422458363661247555834882132302545135234845910358,2794063134611567057192856050558002444827533255824949792146577527131559034268296536,51426750325299422458363688499894180752001982730895077791933786,51426750325299422458363678530684370840802253334377276068242779,41524357213085574219908528141937340618788500805729403202338751430939551071,51426750325299422458363679194892680921061860695635629660611936,34535439787402737395041,93547167178496546754574929949541146626121681774002,189005658092514779922344311939373502153250683567511466803672932028312130894923301250835894,11419331910365377149735197127244995725087909306,1393924860663981392232683598785900357002693,1393924860663981392232683598785900357002694,24015492190628864552934718363149767,309522350283243140362937800,696982702843813119293798148591810379392457,297424236713100378507421130,51426750325299422458363671883327278960815337516448506891216331,3733773453414660228882807432652,2535607095586705468466754135502,2535609513880724259922824275408,51428270755451887608730202921213324431609648225050118759818709,51428221688648873677598993586452162964068423848436706399659482,1393937488735599449362822302760856066860508,309513494891214673652786653,10304583307029900516083011270190559,170161874024156652128461731210282313189,340167534289597024009490662538750694349120051466517133334398422677216780658150,301050276248127121098679784,85080896432399606900838214405924562412,15543159564204943142583855554154748667752276056255377682687271047574401583587213485567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 383708649451652747478397654520870386424182258579674798270805904444379973461047986270066245191682368050003994122894628829976433988604212931649189198295226372917830599262682271058136452060098251417294949092694663486507504444923706253436395853128708719374928962940608007070349202815473174965815006372816338405201741651449105648418837378942555513843380839709146976015637176609655603164437177231988360147287528125213321970884056225297959212665377329687750825127909836110992963274555885067762404375949569535516901529606151546226037543226969465371272981149398888440060082500277794981331391955884006592132703553811059359780606721660123441381627254672686899297023342600789083342204830781667590261293990451938801912734849797438212571273683897490632851000170987069162065557736158982894116568553693871283787737276967494437168634792970036382364627027816234764223134828436758727570184545153211976491280318003862842884269336520134919015748289283741531222033843132917978347459335779720794452563916455442391204538590822732754199689510755050630699394591052162160244349526566934719021537806973865198156346753878490683214504155242296988776313058154804130978942241554917016508565353912256937797470975742052687798936112844752120071025706770587428333866875178871037108579468817759772143773723911323575503581086403613605366701901799914568551477194848003765727352026609053372947506551813085741218734097211304519742618183740455430829853174587369050942717020988048523421332694347681186764110819205161645479857258678821931598337282996518874572437601328203807786318846197160489700766525546807486965694852740043323777655714979618569525937910880767702899623296631295964946741091976718517030361016170027826189942511804170424192635546211533393943754474030715694048742628201831941156453240280477915966951509825423876557873541803256711697769882870759607566240132638460675695676586206132441199704442816053142682837996789856818259119742599334704394441919376175941747355126923602143989068104199231551005874579029461174771532737053125353173352681434302575398216160159587821353008151606412595878230873847400160773416317200619533854776639267377186940487517078123919982751389539666563127570816455717951753709800992260048156042938435026548085904277719951915560619303857242063817694189729367164420493794133654057285358392922728889182744501549232342744365131828168690065033375201626771784492959128112331648775472406972024204355405566886355111845506269497496650097634421350964504076714570819046063492227492157489364557326320059199822668030963449067038035276847816057344220693873781176757603106996609549093874216644442281699677543653485689568318432942517600005196129896208503478647415872537690341503207217907311453358766057503133026506997045331670178288411936434613346821080749728915344710911294925892396078410365109027529879686312875460104822825437204408440488077761805857202189390573005708823934819238882816665564156564584949571035082325104338343861321819639538272551425114526408516135828353772691273834289801206610960756014193425921123885090749194739834939457145169663686010306466563412336996201824336663551752743400824996730874447927599261814672127007175514420910943584304893207673148246833218151376523798548518438166786909156935149)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51427902833784074560440645615697405579195257326056888469988885,680645826161727554313344698854611398043501,199392962408628334090450975320923481966,51427927428554767098899640321373175555959364715700921401223024,93547167009713169610630719149026644145009008748405,93544713900518076949873827240838545206425979103103,295012731564574978445977472,279812878904908067903166835543838959492,309522350427393520863946629,588069079395411783856680324378734598072198,696982703574049205384822085774369082353543,93547211872565017375679059684156280425439320221581,11419337386785125441689022837174089528265811877,37783454024602115385254,143572851384055723412567124454508996521,11419337386785125441689022837174089528265811892,270824178864266266725853110,421300394028676837107750391857974955592056964397624842049203873722,93547345415674757855615865943211366780883246163899,309513494981304259997116350,11419233923001571490287479021538656650291455935,11419233923001571490287479021538656646533359552,11419233923001571490287479021538656654586423233,11419233923001571490287479021538656651365197762,11419233923001571490287479021538683044207667139,34683500108955326228420,34683752310534458976197,34093276356190658504646,30256281531265033840583,34093528557769791252424,32322316867520503621577,36749391376205698672586,170161711725198035909091651210752698315,309522645737445874961622988,309522350283216747520436173,454573966659204268369422286,287759176754973586400716751,1393966072005782313200497918324012083718096,301058836402119036642306001,284125610047548080298371026,309522350535453520957974483,19797543379890340674634510578067412,93547390213171121414481422381875236205424329271253,766340221607677627979599869446498896493571375715985366,24096701071719736882810317157214167,249914336579042632531460572692985194457,165507384894864844945265943631678056410,1377618556631348037191182443735751471835099,156867727846904408840717657774124083165,696981374102783355931824569079836967970782,766331816322898932928142019744478372644011395901958111,6277679483068777155561973775103054367251743529171100936188,93544713900518076949745066968314648483420614076413,766332181876676112293707982771956488516018361402533887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 104006692065536829589879838989731776957853322305651559119330208975249259493755890110089839352901964541213763100406666331116295694107245774539216011687898376082278515243985873924829141018723890973538414679185960382915007189403399226103157066725025795643260370312373327798749019172249014770022158091594016099559490626153071027415953241624788327359140670176033120493486313099040928866136734397737195329884077280998480563118820085330938247674869581873500008966299851226431443784495871995146285608092825209310043090419494869756007385228633139534726114960510197660321239323128916618127993957912857658916969466703449909428657006144873369609349718119349463662016583555941231826189960569711889745143476923070510529756429271360760159133430456584784017469245361728084849834229112959735695339174373763991522192634278495048357951306183369442520333304509051748216890483360033265072105357207408662270241954167631847900336642841209947723108124189423357569864165715621051114028469052936786048790500878508204090745692927566690755064739278210065759404393140896163291956143766082311631595008938226815633454491390268705657360524293274537261821206616535201079836167976527240572683108350742122330049821624242696282274581701255426175611784779194067213446047620922404427418838857085937917983913087534697450235438114564068506374863865656894188834684055377954766094602645550672535665084648133783932227845255916590848965377890065192063023494126925300150713301444092972496563663766323768205396075744872229665160827219190573022983969243711430568112142655080388705378386629121186118077747875913725327739807547417100650529767258982670234394702274010699102715505909791469139602350595046326066599416961668257052530874532154471806195262429703358533819921756417057741735982421965888078638504515366220216843772767632992905304642347348150191409734559942031962390668412524693418436097133796662528523789636608834656331414699309729172753735261422101039008642239917727696957307562253277642407940983096558191082830975834027672129579539911816403679012522033702293271107114639128753674675406307888535198199001135785836268325025982516835697557284251295028189236340036377613215241073409762336295999411801755441293217393063754793239623255131790397750044251210988702776841120599354214377114179939284410138877581562663348643802815128553582960946498929240358655742317663447872289816556943047973868548530638999302977558131372407737691271475365866794551892135529891521356273530391508891642970582165437171155659534264701404114832840871619628855971273754576202936551567261626943380556409145014585914817772259951189983393236252399754278774379105755168269251703737999366297751205467664933283440588864821689057055086898125902467469730179146857146288910370327321760268221364791258693171403691356466017731877546511847146456765183712659416471608890228689454060173066094778252614209390008881366135302759273556902394027577235843626168340774787595830081555630642302006720971435761166169486835127851204448680525687408096267757670826005528397162477492924925534968250243843133126230648)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4248752881947676631532667873284,309521759789248006552528928,2535592580064145896618587564123,10214966463680302749065745340443648791373031608,5068891261362985134266177751701335524754455658717260418813306051274938,766340587072420623885243509045436549994143269613349064,20771415959560454656422084745275600,766335836255386332346278181096345886197191675827857624,11419032458559335565154427119921378750274906426,6277865082452489194641382252772888990776088370738053425473,309522350427382513131170114,2476144861367694263810945624387,13203641920893782702312004390577990345501223240,3783299521305122719464814520650,93547479546857563224154436570390422226652844665257,1306822543049634745993360483994110266878388,766340952447552261608360824802961059515556446971242958,1043089252669620196909897998212930037758885691915616803729350387535695946936330999941271693823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 563726945679678028633974289276139240304914315558050080010022653159736538915711712205940927537737117728250026499268712529252095892397779290833048316853331238304207080097612764559992771480929565386743303320146648151276081289422287393951603312972806906501889844042529525298796481869190800414065270441593786583937866606805164357879879774987004796455055668616848049068689698226800689102440602491787463154811043603065825783923301205529224756106330820655231593768598145109100331478296045321197931192237716629466747561338413611465119575847357316395512483323768688412629841360532306538549984695279576385113895315385084241370159713999544414657016521754648605360627607398102796443131122189708602700934421338816327536068245621869627833488939681866045555080616167277061450102941755254030177676037257075210232980024806303474977198631478119704266375981913980816189176989206891865250556909315513975929301219370054129353807567538458156490891086480679248774613545145598234256043863172917458144923090338472401537516783821863390898626639355183647948164946209014217766364144555925409062005652268424664878493649823976053349329245457044273944403446999597534736896747193666006805838183102443382595808432963300384583829011122035750828676237466028968099941742691115903579762401115144213654084854131033285525276898950922975397714940788597378985799319202095906926211780810344863147746394662349840846374235343078157031222181841914112569792379365020808979738697495329679851896927499541285332716743871679171294662586706532320754094430877107719512787553038979851919810524080451557419785660147879929002384104687920167213964776453262061065500247807487055297361401705677747296635652632895231475489339842703488536251878542407897256665582277165578285059608772540094521830150058381760542374325230661940709370558445603336245575107066920546714207380907060361542321786791920666795515874435849188916890645916185124393644781465083826135589537185471211103462593723079741422906209063132252733708572293972979851838280252960438057505161916060915414088772401182172436227445865949864989265036348164169353470175764630563403662677674870952446727072047452352731657185749366700901964761160489120203908386883756271633542706422063492107606823121205740191603860823957284941201923556057715974679621818901902841161258883435144416184732135006737759874904893756280390236914084029161213329074090891110539596770250445130134294680413128965440277554399355905868854780570848019680891920739801548355222883869545261020323300109001299338948713609931168732651743469631051154499106379023814456618577276614744860309899211179159983243893554495119360767271115470103593959611580011924964798432821924856490453902964118028077033949886956367129196518575212355586540336688469218437370347259509582949668674415157574339462831263794100352564498240335451474878679550988905588712340600098641004598317633032662128024380798748540914141237908254162809541964714824890671960801290432266522286)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547390256751192918234253798419021160367089396309,11419370061867717826491010558649317305131379384,84415795418963151149918903067333929731,93547390017165154916862149014646794956198909487950,93547390278505335863301607368614192242248576838535,766340219020616949078934724727995695109345476569639850,766340219020616949078934724727990086866702546711882724,96247576869432407258586653746955382573844062590993399172739800875259085136096249454337907293617171444,21431963583853049525277468922534752661188721172988473143919092081353078445270635162623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 335234156332736804842360182205054766085355629158623104717769735157440167502052190337478723489240842247893229056132761754776661110798434564859192485010174508094157160817034062260532826242280872664400136939714243894978297296310572971886412170796790961703661688052212180444080416425227381148866027233122377426266640105721520461322154469711675306419699877006081017387212800250887133058206955317305618975860940124453000858637150088436483090043969351217909130521662346117624587423692923755888300532813073097172760576013114980047948415120707384764124200267521977954682846399581172471812862180270960653806854058009122583740582784161519656229814065983460958469402338216814052558055994863152110080437899583746574993649336075701349131104824010475562725261258653568171344725123551586142337366159577476100334690080945738418770023116225289690778902396478837529374830810888823422815643277140436320524129152117738988454046583881520814681669264377831010207533323852622050702287259940870844442148849745858818370875606410468616053114492068707242289436432562042720856313839074303662632210532195815095365613102128720715073041861235952571266418060373814988576102610644748859115913674214994797113455860890153557510701640818055527245907435986274226335604951464079720923009564683491042254952981051405112768480616091814971346920074857405807441938190569320417938940938418101526136982310189391651346677232796581295133109112976585287987331531840150757082202082095190259841895458795380058161394803525949047338601228847991483775243320227029730900523739482657292722078923742532947713840027408736806938300504658197446349153360666451600279995488888167246871800356534772112286769910176752623757288444815609422483782026328845815649425726692246787656972516647085285723501450710718333017831589938797772057409899634484470029393641660284961547988011253044632465397841241523535554779313479840636631476421484326509144345575360997358842628972147010938107016628899757952336426966016618075162639701082164592709403487613429011637387956977416757723640185627380668020022761073977860690174586723927514191283873645747259966934892516578334956406289101021510733206835750675215292724657244705452819077564024294839988698349316887767799206656984048527928831003648089758658282084781013129124550562876500787974504298112059907356815215442509725269921537186173119076420774997924137069307468426281885893394275991982455064170219740269288071973816337683434771717948152592964087316651497431472800632050864983602706644722143281340090351789115007789758825546150177096412601258343006678201629092719960138162020475235490006725252644971823713253110023150061917748095334002129950440445454247608037666794970797103220963189015428024099016603860062965378767164897069955473244798252753701113701060076530111843950292720864341373387211399433317791724053537273195639470959290703044614109660932)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419359132954730824812274049639637676868414583,766339124856941644646624642740946502911785357660531856,1393964737909513040138217047075122360790243,766325604004243640049752569030170911321560482932239588,85080734004733910303086432145050840294,36602375933722696133864,299838398282800382275398890,93544713900518076949873819986398165773321200119020,18499657307960841639601579058703598,309521760077517965122776304,309521760077478384851758322,11419233923001571490287479021538656624789859573,309520579377813059704204535,680636519050262843252024010415422900317433,430394269459054414750067962,93546319581395625446951356509096752635283970108668,3723869935610197326985517903101,11419337390773377386031483790332132376951827711,11419326465847668683904967387168291267020467458,1393960750793482673103932692203643929537796,24339961197672090489566136931364106,24015472386006087626070777938881805,309521760077504773130824975,298633162604781393517915410,2476113428853572333897469734164,11419255703731834940472630850047929534536658197,93547390294870793949261540103801171879190429347098,766338759793944191861378742187632392140252448185298208,170161873905246702608190705195219037480,766335836166161566169350864182601809388913217095773481,93547390294870791353063592025299556737791521369391,93547211872570334287662199347647895653653329390897,766333278136844711224685524452690997870013649100647730,6277847120231991032089202819406156108169648254098605518132,11419032458559335565154426677307431448562380085,1393964737909513040138216830867155874229558,766338759793895212468595717706767905652261822458670393,93547211812670003804481112036504052593390876273980,340167534289597024009490662538750694349113404758541599706297543707652095651134,276875449727126210991500608,696981374102783342633197795423546388786497,93546319581395625446961262449181190357792090139970,93547211829011532865790506192590138288266437635396,93547211812670002181838824933282617792663937002824,277154422952948692408208216586257214795,217631441774236927832272204,19554471391804572695708851207875922,2535592584787124941607737535827,51427927425562708362517578242565686137716766608670488601734498,93546855038866428183278856941180477573271528058212,5397422868256576222942592220829287417857191270,25680461931753281727848,270825949229275392853552489,1219691643706588128099833916945840206687599,93546542763094115365461071616410277370193954385265,11419337378812353664927606101240263559557328244,28558900526093807769041019041918325,766338759883081851733738030517169299338856181926374801,33507709397909322960942432741174675,85080734143383199721572292067683249556,297423793991242603572080023,93547211812675321040982805358422394604788018228632,6277742343715968042094693163605108619646840488612349783449,1393938153349597341820758988948315263380896,93545605957549272467010811649190713015813405060522,28042438110187193478571,302259940063625287484911022,163514029698824999404512468774992391644,10973240783144736665870225714674087766984666589,6277802204265271435188250897073814536285787714274041703903,22068024277871707647563658317737442,16876995245251129326350618820095459,1393956097927540438185042956033303122456038,41524357213085574219908528141937340618788500805729403202050512256815640040,646759626862015759673768287506398728784892995488861551086279765483,6277790234201620101121516861949707066808828552219685465580,1393924860907380215832816353276988021681645,93547211872565015671907134166328398149062235696628,93546854799280390181906753366335170117160779820534,93547434618655551978108433295009682285107333770743,6277679483799572597506532065042309375309004884151496519167]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16274575996612478678648823413984364138711585956089695031005234451086123031057713348300106100976407988961669492169328406118394757880145176098174541753253419838036661734656565497236633042072868103189200615751349549002339920349933475374156153810313986989157223126682345291300863215176312375343651259913423950248515420370577305624170368704944521470851543535120717770535668132337007234208752260913931323396930018545432688112702041393644034936136852193621635651085276143173619211238532724597973640408347111060019889204570384764993206315385093004865513710443279240434514743942760519908740595117798700551541598241384883958163782066542030578308775116815249488067345439277251670046992647335279575876643583004912635117873003424054648948027558944222165120364786316265391393531573730563662943669858749117255190539738282932927363456388328537785151211829448203555314945735076008444282279695407155287952804556209431585943075601326429225562789997763755901530340660378816709261386573362457879287559453171303018996280252082405535527851120690967808970374700330223395518739882633910833871044350405997975339420709388236648130862713600445074710921651322539241322152522484323163982022471091239033930771473132249962006142931137743811626537082474592214372108605493817062853469793441606295105976552910095283520078954369519639115202817648555004025134968341725761306900815539820590230160873990992164587524555649875260924317976199582228582854780673018947185762315143302723623991047330011057912303162156579671552336176729095181820906190865362566651426237425723295756785197348433032622110855962568449556024879172908034064413283015836386407933767980683919344282434109705649942864835397206469326476002520351384576031336085119497953718960653868188129334092013528732842634414013149481062581160667826578004616693663488735460425960307440156073590257524873955188494907629230014366589646693571528877235470197747205471593075039886323603959494593656489961677167518937521836031383091892263780905350624979483617330528966424218274538357365082506078740213446374309833279319116680833733557574328859608799991570581588217181114143994234286486081597876109595729030410721227395121956496092554781402877907232803448180213084608914751515141318454906840205715660816508128842699064976571092937693105284751300239536791572068663286358828933210579621760467235270217980430174236923505671462890384070271992828394760503948388141823262133566175672354478259300399401498997164301649288976721343748029666114572709420040593248797230274236827799207423373585019109864765518658717225072308011963253519209996240264500645406319794503966052901715688263106450540636779877838964755820912554859992380080002311692580059419392688714205249273647706495574314963303713073621522523433856998787371320255987584687855274882434004367921607921030737317226405549712587146578797860631042883445578800387440945701270783083054153868972537171778510614616084795443442687747488771547602001725882176329646621709763798361662401202517439756457774371671745697680637209279507869995688590312672428728824579024420659379573478563316225902946775213264334009728893247740431119183488073823250415264432541896542909743050932322752029041892159424522909582361612)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [625343158532383595441346653060958836144532765813699344868515425801,217631885703307914542231051,11419364577472601559827687691989246004853911081,93546319581395625446961262449181190348995997117998,2347400308421443559316492267056,20771653682734361564889142489165361,20771574454571847300551546797731378,13471261718412845546559947063283918494025330233,6277856098601523113627374901850317020072533701624937754176,51427927425562708184117049208733815856173494209219181122334303,25680894486225792446093,11419337386787721639637101338663105921239395984,3763492480381408793662777601682,93546542741310726970537870291262687266319667474072,1393924860663981392230764849094892597292697,84416120086082918526285916394553650857,1393938153349597341820758988948315263381338,11419032458559335565154425642488308072689971036,2109704938332592719011907383133,766335835898378381933370969682466012997542904755302268,93547301048325878896716193063877093566134538088319,766331815698439952420875998755462451557834031365533569,85080896432379053391773967959612075908,766335834515704956370179994822790851837027082082627462,2535534550886916610473971429286,93544713900518077031023281158554638368811580305327,1222348914999561565826784731876748959685855506023178313177655516377721228124236151459692031970,85080896432389933723465926091082084329,51428123567031909344762421383069088868185932382712411362602990,6277700436983260809756250538091527116341162849118167937014,1393962079453521470306471023165074384007159,51428123608936450870088881833210017393998627084020299093946360,20284826335856732030056890752544761,11419032458559335565154426529247090099130150906,93545605957549272467010811649190785073407442989051,1911606726310340850996059353084,1911609144309518004045992210429,93546141262557622058517997999874239641715895349246,37192905966452840247295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 249017995991404772761107784169255699380610285468571680948615677872853562304030124381235245984691915852195098415908935949587069514216439532688894491942678702310147533851728671241242856518045580957429423252088311255883231726917230790884795037123338680170749666687685048159948600743690849469046871781620288468666120543529062701189118541674964119086173390208621775007781133870320934109088599851424909238140688798422735367803931019031498148959639245131555334083739516226790659924479958419553534568939836989842034486349565128917259843484217475293207738383785222696313166216097996133460488439165088164094184613956232156492890633271404481402012904352356676977253020818074866258241468384758926420333733710267387679811306811118366724201587678128275299461733519304137326124607831817948591256516862978575646509016650929367473367748341912560573036960942063334719403805346398262494146214085131814773555346243939882388245491122768927923680005618660387249234560684762725336325431133129121603280742355744135641441661758743770779912269254755609164102500064970016131894585489692482998154278348333762990658091915914509124058627280448711609621965534331004049861678041627576768926178519274110050906845358483046727799424085576426481131989996236504477967160884977235117189550048323437362523912926757294869259944286485311321201771689626607442765608318752223540883161553171534677950921026738075584557090757523287555097840378636612711883712877301417069581239676095750606263080131331532788128219463271894494212524856725268106520951888705966495523850736276400942685083662816120159644006388243799979511037489812226628298028514368062485594861331840913583542896180730840004367055087565352343666183314264036316811379332905520596250656267518079420039346847753691629546448931920814377648925985230316155414949020036968326952861278043270682829490554826064474683337096142058824450763816834876651960372887686550624825640833253694233425247132081763623045921523533058414704186489471800562877857673364037586019094730214379473282186370012788114636529812696682084666167569110053907805985222721707998556573037390142621755546255132551356160366635160997109942987482561562781574557506729992676907300085943354173945282833623628064541183748694232306480705317627119572459472777087289260630150662075218800874974544197571522423286917510988196590683567572409869157566313603151214300273326870269473282345725892586263355992210855575974501168027265769818323976522981043454322904915840302573551921037972183393547145620918042563491119363739473692854338378924634475427738052277005810697879503936446617103545412453814192014309973818785286811146914533041290566546107856043530807491771069605927951866810627284765204107795731547262173544703822415595509765290424512530878947461986547565277443257580556701045590369204538219088012676468908924603226238064641270509181386326603713217715267772966500463749720509218254937531557653712259988036753475337052125291909217030204929050042411753994397126916032136442414568183592642664887462570062356671470301699400056395789830210994497165338934022478638616245185823692)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419032458559335565165309371155566865384124418,93546141262554963602526428168128432027595334660102,275661653210269060995624970,6277856101158258774905332241492250870339807663302857109515,249913362864823781420832196868780634126,93546141175434037201966216969795437513067969556495,6277796231109640868402409731359767260386051534991700439058,766329989802773082833236666526129656734184732215390227,93547390294838889475506653613085087842499078565909,93546141175434037201966216969795509570662007484439,6277856095312832170184116542943278943875748906730610143256,766329623133746300032777629156206587879993482298175514,304682366351142075584098332,93546498183377137489169603001074543525437080252446,11419223020007962449426888847370540606331432997,29856974740725743968921741038104614,33832327020623619624602995055177776,1393962079453521470306471257475400309583926,93547211905237442729016868059232083403938154852407,6277856092753776904711842005801589382342819289591151243328,1241469718678251212529507054290117365936200,170156843342771166043794480049096667210,6277847114749218791864916160700723194620638323258212921422,6277796231109105623295055642729293327848841142015935033424,93544713900518076949863916459884965957874438549586,430395450176852902573912149,1393924860663981392230764272475808740946007,766320854123933204315948552013126901981842903181733976,24340525677776051972138759445065875,93546096573943640140719925428793866564113005981844,170156843342771166043794552616864100504,1393948122559565728689805533210750098223257,1393924860663981392232536024756344866648220,388112696239423261177063023515255929569509390439424614677110759837829864042662,1023691663359517561615447238642568658596007,15542781571782375456490917122604417886865030643948874899555521820412485701464889012411,766339855072482532313457276098826828899203946007408830,7493834480366323919150116568642600785157206211,93544713900518077031023265440305031726055529296068,11419032458559335575076083240356296839625355461,421299790813837182331438954085517057270792543263348863692373930190,1393924860663981392231650581082588250026195,6277742341158206361404721274143066475857274831212956266708,6277787246893165486456913007777551256766935797311334691029,11419032458559335565170144926860169549429780694,6277736354847410645598397619152777629127094356261303922903,766325604807097691780456507265466858544063297967534296,301051014280030657893314778,170156843342771166044028759615003570398,1911606726310358863195545317599,11419032458559335565154426234009112927229849827,332930528712264761795517475975707164819620533824776884171471752830178911760612,11419228464525833184442304261364332069505118437,93547167009713169610630733657464645067477913874663,11419228464525833184442304261364323273412096232,287751944694438015379026153,766318296273044086372311222118564151636503185892880618,93544713900518076949745065757322415186186805358827,766320854123933204315948552013125868693958797804613868,459410260233473153438724333,766329989713466656199570208667093917907047216731042030,4090296557361977900505666105583,10304662526728900088688150854545648,618761140303098771272726776328735267543040104318732600880038981873,1644441127735943058672994666559974536589555,5068891261362985134266177751684999311712634052184908598318364093624564,9367379064068585746372589341184626218932898181507758600439,93546052108583470298621602717155159683201104261368,93546988701756226190034597261494297461787714826491,11419032458559335565170144041344389820263608572,1257898212319074416781253980414,80427868042678651420735398251969392896,11419032458559335565154421953337667112110829825,11419032458559335565154421953914213627663397122,11419032458559335565154421953337682506615795971,11419032458559335565154421953950251220775383300,11419032458559335565154417525920915641292730629,11419032458559335565154410884966921925860831494,11419032458559335565154410884966921926934573319,11419032458559335565154410885002977109011312904,11419032458559335565154417525920915641292599561,11419032458559335565154421953914204831570374924,11419032458559335565154416640477200102160445709,11419032458559335565154416050181389742380921102,421287938664852868778915336197781378248212357721169851020108378383,51426750325299422458363688501030302712232336813196181647569168,1143478889656809783492747722312575114142814466158801169,51426750325299422458363688501030302712235731050152135289647378,9367379064068585746372589341194535782252965818366384582931,51426750325299422458363688500056509312365638077626811738173716,3451190793542474701036874478733716777872064183368205838881295985848597,6277679483068777155561973693973425626412801996252658315542,421287938664852868778915341644958191920987938159020981348624937239,6277679483068777155561973693854567665278395585304563462424,421287938664852868778915341646287663305707435056624982093555085593,9367379064068585746372589341194535784023673105457406718234,421287938664852868778915341644958191683299822510099148215115624731,54642171184288738145582273109236296945406417784890420330180892,421287938664852868778915336200439834279396270724109633937440813341,70711551626878640901001894036786277386891922519965748136161566,54642171184288738145582273107208006463812311410483272893083936,5069049242455247671223659843875639919828096978956573170256440852492580,22828256795855903299057643581582915076980220000519915138454585430420143131586445717797,17971584565291580621758988814156262003671831268495486851755355983792566373444460785960,343786037509678250151162603267939492250479055020535040981947878576188606558509,51426750325299422458429049964896484842491997011394255116874229,51427534977982488113624611167180029755290295417798697625760248,421295170572690862700345821727090647611367697288162460163892490748,122779518592772749909342025541176453482017853452799]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26758331649881213049740180942740062926662981301344624404160184689289480020453625150603451956789432375058582490829861132976531217918688611423154502972022767572763205436762070429831847102127514523472626874109625274512939647367091900644235891789423108575520730542404477050691443460202676784468214710933242656879019436234632383420218166603970460021851203732123198837614584655168822026064751865209293817854279455934155790998448033520300891697291030907904784731415855514802927860297322889810841334770254552726002797040491496526039986617954376478887584734204823792591982469642932113464016059107945278122578949754003349080934867583938954501825740193951843528466326587160874658832708426145704415414263475861293248410185128006866878004139499034166187409383516828058368398009034023669083943039799496114935858871012710078999991535664158459046856704502542464500596657690747245998921929649086208795823712519134176391521454011869705505682809553593494090212792298785560954461012257697626608494695391546640089754678495848121358907404741915492354980784743002888139919332835664099427657730118183759442024635254025229541148352551649431735917943543993349650035784910161615813408056886450299912416207273432006607107945309505137878348102646635040552387938234456940448623774899240933229011776512151332109559366112533914358133752955613542211793458708867670961230173116416467115194255006924584798678034812510002877726419313409674854687854413313462028584612878808176079082129232195445262397710555163821564918096888717963114160707716322530492871458148215124896663332834349891929272606313555207606783374274563389280160589030353709381745185825168880987592710635630181851903086754166871121233305617258717424631491556485162550234591975241247434599181378020775034096062042363695953400242079710170146763802567134937192942360279055960374164122582528119065080872625050490959357136370535488657136652124281176505744365208124357743762467243925416520689392924631976628960128378577416281860382345241554822556950104158416616279036973463983462309107001155225468038315407170929266448147309779752027756135959692966602493539911632492685780845684779282281588951603947889433095260158432056431934338683047217150915533166737419449525281320618834864176739805298271791329640859099945988652114665163452785463321106935212887609226671947925097850892596704072773303431444915122047752468463264936778094566176881270004307479722106245451127813865370843027538641305969236984578900137187381201557467298422234835059307597203760684694705372760112612557730122534971100304580396729809763819281134839100499378680338828212990024909894563536917042952479836999214844799134473499692593215597169977197429947118501454537013074610884193571536807641861165602717313411309078531876025860419255571150890444593994723828007339562201125309493761168975428291580089341616265536519077478039779628871774064158763682924122388781473290900584881857785699233370959135748225168148508467149232667060258428925315054057080112911989266866657206371446304279494526547550473159651694035265499380829919047500492829896917584877699244996032258390802158356833161383398891102397529434025287126723505144027340327839752258791465400510696344085446492906654345227244777574662171769320199526832422394996569398279779999918553386785711608311555055396217933102659847663761565477977206396466858832906159477393832116974871271610668383042906314498495137234102944082537101081883303393178)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [284126052769405849864483402,93544713900518076949863916461064620733110722933465,51426750325299422458429049966843606086105761104599978503222051,6277679483068777166460982945708539138503884339149943517989,9244779420799314637703922552974314046849977875847332672353,340169412413902555932033072675477197975881859062332612156446463713008583750520,6277679483068777155569952388293027936202676938233777402849,41524357213085574219908528141937351510483671773435959094853834419729642472,142547248609256223630335808594728316659487617139207245574687665518415316821810418259618989991301481005696403071601352601865108443743233258495]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 729019081709529629550827593288468402244557586129930411413207869949259002769593540552335302507842938187473186034696862672706169590383185604951108582552565281854730482550402188647003632282734843458712716014239399711937385871127259169532922218561387095451554323473796262224124874875994467862302137678568059334874743932617710065822395032906987485339524355464088193461985254802664311473610722040044680311255918663872504040787606521548471110336865844022956710992049351724855373233466823168776026227189870840438162735233149552125075149554555249936046931915673702493840594832974339093783140246938640284292675403259208010913542956740623512902235794337755744680572215604609984627436477668291955776520245355747347692982087821707683565925282135439284017092934427906695882503678314362292735895458454284089936012670241696139588015295090434701654769371970464200024327799299960775746122249481285394229469225007161056207334638032239005404289385767495635371726783434876358521677757409102184778532357216577361216484440145632039494145447848919267823626841717566884809186390309830465947472178893090016486356130807743516695149960065838259854260274240278388564751824489939725531760887315945805253505910736150612945434877474368575424597749723311879432810511287060412108019660741209154114010716135725550401687249947318135167964833375187179167819602071358306112651692775675582184504518590291752843570780777436154987782269544373878780261945479598520452328709334033486032838860624278764782142611771857261514250695643808547049714251833671491979490265685596850409976305946638466680579078925007057069670304835896540422471558771591997837485565069978721430405536758741041846924006454164071800158532736133368070095756927879148476459468935368378171575047031130033087925812987235242634812289199519565973939500274825118328743838076427593635165858934396737804015491241911760003603231414450436118056720695901958849365449253688499454134477040146661520321922207167593299920978525523395170447663933805114995506577531778717622203738354544633859510492351581164490382120106689845206158230545983226465386406927061693646074641717126542418260274959568097290536399543205302583533102242790705149709015403739722665747721554624008080268799299174519055316848771141163024931045866786171463799520050370570343948031251281650348615643943959721170122038272070070272168150562947019463730865990652292614444713795220386611383142604274532885344413668812870196398792923257341532823238918743362646845540366377065492565056998422469424004953105399006964281407460336824781910278331044556130748391496615421865530122404576617450544063011251728034156011943992336135285735858060709790964604909381964969364400222571873235536509618584953344121684863544673875973007608944166805640715333052777741792255310204175541879252)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419032458559335565168935114876052335584785523,1644370688875798335698769659944874592285860,170156843342771166043794317319496185133,51426750325299422458363688499488582065437720280190334789629232,231608917191611255092916761741338027934785109022510927690225231392801734047050,11419032458559335565154426381655123110944617862,421299188236557586597426191673444582300862867313418816353373435272,51427535058808644716635478348321288163586155921802822721910157,51426750325299422458363688501030253207934114952446708015740328,2535534550886916608267968624042,264782796933714012697179563,11419032458559335565154426381583162275809113522,1393924860663981392231650382820850552747464,3451241805188112467992807887596984278017747528656884163976607353320909,28272950364954449188585661502261311074050609310659759400733490638946088412,421296175227760514470170669872768179773269548453090941867719439871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 33015720271484617727339839462740453220062782174310832818580298493681949226078822368274313535268293399621858650144768738371126308642352824357085179598417500715619669868093797440149876722772183832256329984114824866187219557193043517881542571915730224081217360953107606124960292583411227397459740788713385068484054295568942116324670877595746688643866342071654684928084774173227250280535989059490069873832387092533253866455243524169014016589506668886967154307260639280559142628275966653063132841202450505291091983368591826890620607139699316296604056645145774149658942777370671333149085674348387913908325033092156996118675413718877172766307632014678409436459307007890953514962355842876066549843870934914056713837055427021656147865924741491819743057120441647233462978049418224119471434474858319746015765939970091045553066999610698733520937171554368888545854737786196682598321252457559530218941493042418241237257288348853233179867717846084958356057910685340340624244789145269047061379729754917419980201290184840637616461763827531981956775342736224486438238089595003058244688411844985746502126281329373264592810457584681558662299511195552706661150390120099559306910603032085707289391328357332348371261729732125270515691978435981086685455863513903410746577325116961216105777353786069465747594014407090323080049585063270608514065502986367209242459867869891452844597067717115962584231720874369020600383688845364841727706936294046383450959863053223742943219143254909943688042775112590949181111363802317649756352415614745577930296911162894714900697741378047802164085122999765913192780268466070035831137905287908079758105852271736117667807342754943132998440063980475789445723781191336907665294803248747157857582550136127536502059962052596678903175080005723316755319019125489657057838865469313795180674159418830169236686670565364262620996099647873866856980827505683036640129352677483422798790379029712357738059635432248491085633590276785736395582894310491372904050635349608752471366185690948879207275291482018846273872137375115607964865704694766035078753282889068551789022788819502431330397123961162225623614482440413486890149117909040441907204757509972236865885921732230340757351530579469490522468356445016007959397178660009433359250618175105042370507935902229628291457441959930147231899335265219626032708930743389889764746140224048237451122949971884427099241421742514311483919165946072029530110615445891998430198983665013163041702195854241446849785210999727011248683459573455099778746620914022812676219554108104532482061947941170503697571028087724920390476568026163872292993605381893988999933827386655424832421996883349572715913307011339916563684545829940644667836319806636510719663758308905018636577411841597340836803216837528506779520788983985894601696855306767527660406537675178269118865441264586054654438696764868896141458899129544986190861051816264278178757496349)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771099040865620854955361000929161]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 394 s19 13824 (Replay.Compact.unpack 394 13824 2695122793295435841749921342183687361018711083554678581929967040034872500048881345532684065241215313488093002405311071620030293600967358418497031165708013311849420626708243833238198450329955258593892566985444876229177351824587096656415844111822941838949818263539665156321303272772612766241202318315608149170036400425886516062918935230675188279457744269282227396636600332234747359868056588138184704004415299755630926125727935616443881848661705221557531005460910713370272309247071703776112334597714420346384551560967685185611335624938861768786118117483556691296984375155412322234872059133789763505918091697385124408139474303346465686115859772882992508312587069167020469769407660001081770220419726912925264836119718302854129046205809522998019892436978144559577702004494732576544358323073770848804064802559004121156117835886882070757150805859778406966647715370958681372735925997637958755534677183842405267642544840913939179743282382567079745905931417012033591343133052641169804403844607233372260635689725086156994729938247656277036496011262187769693398642224613948316826273411693013611797376728764391756650273189054323679068158954407215740396941902045935051845051300949328772608088005055452068969165648257598179545851746715785379685478032699147527583137394832127312031804283973468997246111492918322110300920467024181125186806579201137705542696710482125410931556980989827572582796501757002843868708596292606569655070654306405731899391626672485189968425836386505483377874932822115783214447607611046669670182804660162788787598101034758080572472383639920441086277377358739550574972845663103836396798818627783394451193999787139763456762051701934602111508368665584302626594122522328792807552191744973525456956485736644356500240637966656275900911800801481773490154244931160942445732670412799914673992152060695679988859532486384531056951498585614913071680176077412293057093001847970479411436560661700929581371098422251267031727115765192985356473510635459755056045651512680188221989061617344105113017317779741169795656918534823974670368238839362099724385701724919728899442180966841801833285464373398362934866991056012625141039562133783507123832145088472272519374798428752168)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436725927105625116970129182606842135247009298203439901179904 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14217
  rw [show get s20 14217 = 115792089237316195436725927105625116970129182606842135247009298203439901179904 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436725927105625116970129182606842135247009298203439901179904 : Nat).testBit i → i=45 ∨ i=52 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436725927105625116970129182606842135247009298203439901179904 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436725927105625116970129182606842135247009298203439901179904 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436725927105625116970129182606842135247009298203439901179904 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
