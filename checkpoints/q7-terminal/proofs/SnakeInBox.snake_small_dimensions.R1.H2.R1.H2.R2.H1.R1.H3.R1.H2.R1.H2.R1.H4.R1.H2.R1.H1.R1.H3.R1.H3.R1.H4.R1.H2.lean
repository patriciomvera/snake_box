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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 92919001325701) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 7527046280383705464964))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46731190542357)) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 7822230218758660702340) (leaf 1237015))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31338296188949) (leaf 48932092911641)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307817394325))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 1269787) (leaf 50029725442067)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120409073901723))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073868947) (.fork (leaf 8043492070650799079562) (leaf 1286173))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (.fork (leaf 121506572230805) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))))) (.fork (.fork (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 88521357582479) (.fork (leaf 122606352326807) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177)))) (.fork (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465))) (.fork (.fork (leaf 88521357631641) (leaf 106113677910173)) (.fork (leaf 106113677910169) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 23641983311875) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417767637123))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528357404707) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229436549) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 1384489) (leaf 97318121824421)) (.fork (leaf 128104447402149) (leaf 128104984289447))) (.fork (.fork (leaf 128105521160359) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 102816082649251)))) (.fork (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 59926403964941) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577771) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 34637770743823) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 97318524510351) (leaf 131403519221931))) (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715618958))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 62125695688721) (leaf 62125695672337)) (.fork (leaf 91882494649641645491159056) (leaf 106114751783081)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 101716973625493) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 100617327796375) (leaf 135801968320663)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94300641436780481776877608))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (leaf 105015911211163) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 1564735) (leaf 69823216607263))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (leaf 105015911309471))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (leaf 1581121) (.fork (leaf 106115691323553) (leaf 106115288670369))) (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))) (.fork (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 57729796874311) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 114912724082885)))) (.fork (.fork (leaf 130306155323595) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 1712209) (leaf 53331750395921))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 132505178579145) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 8855446076609906966672) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361344659) (leaf 102762089264516544363790356))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 135804653068487))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348761))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187708924056) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766813) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (leaf 9371954918370892693662) (.fork (leaf 1843297) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212065))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100089443)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 138004481532075) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662957))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 132507057856689) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 7718330451) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315699)))) (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 69827109511283) (leaf 69826975260775))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621024313) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3457297) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (leaf 3359007) (.fork (leaf 3522847) (leaf 3457315))) (.fork (.fork (leaf 3326245) (leaf 3457325)) (.fork (leaf 3506477) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3326257) (.fork (leaf 3277113) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3342661)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3178833) (leaf 3211601))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359067))) (.fork (.fork (leaf 3162463) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3408231))))) (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3506545) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (leaf 3539327))))) (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 10200743943) (leaf 10469212167)))) (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 1105999))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 10200743947) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 85772107743256) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 95667980976156))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98966515908636) (.fork (leaf 10469629980) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 131951865233436) (leaf 136349911810076)))) (.fork (.fork (leaf 139648446742556) (.fork (leaf 98966650126366) (leaf 10603847710))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 139648580960286) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677589550) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16643981391) (leaf 16912449615)))) (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 31 (by decide)),⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 3 (by decide))⟩⟩,⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 23 5 (by decide)),⟨(m.bitC 27 3 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 0 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 25 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151742536912909,327691245096974,362875617185807,362876690927633,362878838411282,433247582588947,433251877556244,332092513292310,340888606314519,340889143185432,94567933251609,367281180872730,376077273894939,376077810765852,393671070552093,19596021790,23354118175,27649085472,57720213538,62015180835,53959954468,62015639589,57718050854,62013018151,230919187501097,459649822396458,442056560644141,477244156055598,459649820430383,512430675628080,477242006474801,512426378563634,398961164933269543421546548,58794086453,63089053750,55033827383,58794151992,63089119289,63089512506,63086891067,34536232497912903700541,178141555494974,459650896138303,521224621297728,521223547293761,521227842523202,486039173369923,521223545458756,21745864774,25503961160,29798928458,477245766996043,490440443531340,477245765029965,472846644777038,543218612277327,490439904563280,543216462696529,490441517404242,486042931925075,490440978436180,552013629591637,244119770468438,525629111111767,543221297156184,512434432610393,525628572143706,244120305373275,525630184984668,552018464051293,521231599505502,552019000922207,525629646016608,552017925083233,31947657314,33021399139,31409672292,33021464677,31946543207,33020809320,33020285033,26577834090,22281818219,66311589996,67385331821,65774129262,65773604975,65772556400,67385397361,66311000178,66310475891,66309427316,67384742005,67383169142,60940718199,56645750904,302267762492004626020765817,274910391472250,266113224183931,266113223659644,274909317206141,274909316681854,257312835670143,556419732115584,547622564827265,547622564302978,547622563254403,556418657849476,556418657325189,556418656276614,538822176313479,538822175264904,538817880297609,279308438048906,279307900653707,560817778692236,547623101763725,547623101239438,547623100190863,560817241297040,560817240772753,560817239724178,543220758712467,543216463745172,279309511921813,274910928015510,274910927491223,279308974526616,560818852565145,556420268658842,556420268134555,556420267085980,560818315169949,560818314645662,560818313597087,552017925607584,552013630640289,3723878398533908715133967536294,290175846307156131593326760,295012731564574974149791914,218841106616742743149580462,2476109802223759500190707257519,2476109802223759511185823535281,309522645737434884140306610,295005647204103767823323317,30506011840789485172599468301488310,311907879299243541086212280,23909610725211147210937,2416152763,4026765501,6174249150,36780085440,38390698178,40538181828,44833149126,3490025672,4026896586,7248122060,11543089358,37853958352,38390829266,41612054740,45907022038,402469848453335,411265941475544,398071264547033,398071264022746,411266478346459,402469311058140,402469310533853,411265404080350,411265403556063,391706724319651455163306208,31289353326164871090401,394124871286943072905269474,33945864629959086248163,191337842970852,200133935993061,186939257491686,481643276636391,468448598135016,481642737668329,226526510551274,235322603573483,222127925072108,235323140444397,508035851194606,516831944216815,503637265715440,2525699939344351588937154498801,2525699939344351588937154597106,37635807919851809476853,257527913381994995692802295,2079965361398734984301899256057,276870726549865660946780411,110876397820,114094936317,473913975381508598435877118,494455678061052546466844928,2535534551182010454857556201729,22068380863841420033864592079065346,295012731600610359648588036,2139382855178826834701491671301,116241895686,1911609144309427916660282003720,102822875401,1911609144309572045046792851722,1911609144309409902263651832075,301056917940763964056211725,2416744296976998214624686018831,36750364204313750999313,20771653705709708026163038458679570,278084965896596592349352212,302267613945190947773813013,31288614639056880046359,102286266649,113023684890,2436495720376259463441191375131,297423793991242605182685468,28042366043830084112670,229723062631056051436032287,2535609505025548435034754519330,2535534551181992440463342178595,102285480229,696981374102783342633197795423551758405927,3819501137640591657,2535592580064181918814509732138,37783490022612003590448,301050571450086497807700273,308304126367774272855937330,2525627403204806843238224007475,113022505268,27747218134252147839286,2535609513438380717716632736055,37783417958417406103865,2535592580064073812629827588414,2535592586410618504699201425728,470287788290532664729211202,20771653705709708188292620749050183,67797605706495997883648211980384342347,309522645683378482929439053,299846663739403247293075790,2535602259293131225968621687119,680645826161727554313344698854611398824274,2416744297419774144189433155923,309522645683402684265075028,2535534551181848309879687385429,233350725533615477018628439,696981374102704108421036125896660724355417,27009186215327559356762,105505788254,3723877189608053071708579172704,309521760077484981921517922,309521760077451992008266083,170161387157184808187556202357419348328,309522645521242299274334570,461828407236833154376339821,3763492480381354750471275680112,309522645521242297663721843,10304702164991478401066422056653172,111948763509,301056475002715806500065656,309522645611327497235796346,309522645665357482517565819,2535602251470738833650763174268,10304702166201142054406405964435840,37783526058004213338498,102286004612,3773395998924588214412358717829,37192671763905632932231,111950074248,2535602259293131203978389131659,2535534548968130914852006564236,284130628156466261864092045,159526589476767630189809071028414845326,3525797111177821447951515521423,2535534550886916610467797373329,114095002002,305886717522469175008498068,295012731672674566863458709,3723878399419406515654096589206,101211345303,308304126367774272855413144,309522645665377284733538713,2079960525695456527984223687066,302259054529800367040696733,2535609513438380752900200042911,297430878405763610013012384,2436495720376259463441191571873,2466273982050450724810612576674,302259202175839138057359780,308303240906033336071000485,3733781915305984538622387294630,691534197451538212190534726467527252087209,2535609513438380717717438042538,309522645593277903078920620,101212262829,3654553756333927461526159757742,5397422868257550026249611619783533401472405938,29856974740725743986936139547644339,3793203039553154298817187156404,308312391481982579375968693,111946928566,2535602259293131199580342620599,115170382264,2436495720376259463445487063481,297423351269384840449135035,461828554846790351815905725,24339961177118580614623374885818814,30992789678531565930422283925426623,30992789678531565876414272769593792,30830520495764186554687255288385986,297423793991242607867564484,70457359891139638563532955323616924103,115168022984,23204007592447390939370031166296521,1911609144309554032844085170635,696982703574227489305465605738508566008268,1911609144309572047243131654605,302259497341767518455140814,2535602251470738844647759024591,3783299521304960605267365433809,114097164754,115168154067,201914964208226052352381396,2047375332365407694500056957029573159162325,253228318989209752806616308309103350235,2416686262338794028548527788508,2416716485631858346873209000413,1911609144309409902262846525918,1257898213499594034883698889185,195868859424670205243167202,20771237696194797561662497657328125,1187025204098447972789418821347887372505599]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 601477098131165783861158127579921107837800589587899234950034191638703781348839752985293961953345454556112524394780410177000008178593815691510191608750344884636812741965296031990680648467519935746054770498051634322066527550252644931616833474920662789026340441839412108360474005131045286635903658846606651322131654358775085121549171348058614052756499118014181074621013910705178413929300699281794586133639330168627506214515257546504044123975579856070984695726189320411271592817407186405886760293965503754704226562796886884625376881736662488872206418430352235800311263010711155656750048425498286696975101893823216261044711957466981693293621170667418533281049645922806235230646829802246763262581912883661828232005397162750561311253297660419952499491328313056599460792185232337134417860189803114287130972672763586397383223827230222543483810877286397585007732932827884804541897368515906490831281650418543294453930906229625386774102842760367751598863681783419030006268077531063169246320908411179363419958134826392656032630745499524334384497366554112652541316369105214603761573195222849034986202284238340846703053178877475011620921407351287075641764464174917495050367465078361676102929041778699443071463045558173004856255557877327304500671671163911366341646155549293997989144804407373026019992318894587984348843624865519660592070887623756533921544617442879007966669507392614262635508494728937132282954736635513651559960728837175357074781587712573070629596342319692840413979288974230640470215933444130022185415616520513796322659709395841045924492137532613315761807290045691110118140554983665961911249130496903514112715405843217129220865869993279565568539062688526275516415573219857335063353560111223270533399950219997473837805525048155922752511936384148092446045518881008059933314089737131684028171779242908245360273637987830658612134234632106667651869646870967698975378687944200484483694659354852077396368855377893041682527960288914053243333059367162982522724797930412821653539255573255191820533608910760732657346420943641834346636839932420210857912258947306126298651396684274736076799289863477371334010096766995670860685629765553890175928504061889176302976682733183667555423089745392899399334983352911432329522371844233714145089132605622824525461646353626054023120622066086397963875035333119414629487931375995223636323481074378220169739081055063849995097099970384371755245901123821371703690279942350036501269721826380882653177163855867706237373445330010338911665108098491214086629065657337603122125193641607856647289208200655585808087599389285512659009221769666089380672626092493643923025963448937323976181029645963265206142260144178852257075569516950318622992205304398591880619324754075640921148969759048832786861997289945243136755994550837864409919522293574976896247273047878257666192369972748927816250440894278774957336920786918333162075618958914594605914940557044847929397892615753697521269043707186675566611219846983546526583134815204053372578697882148228235136166020302855138411656861694005174258291137093108781341137041274541552035671850279535213011758371370939055086389288296508950479807126380926875600134251704359589540555716501079616556611581747272968971370862864096875392798882703186872405203583127583277689460008960179182288377648010042554350815089911245232600919018773542642685514280200331655441895628806404633994654545101178382837056445590009137038146995300570554964191953396835377843034238749069835660993477102187197389804222023021934132543844191952787532536122170751140732901188881148358456780683589162856903704038231084188759384122997472592246639630599279303310812277688869505563280652922184680298677551853547727971779446095425755848406131292785569035899391355023270345837736722664758900988050507455460231421159714735530545315227599981768602654412522151433991454212587921840948701160819663795816537644440564266944759499180356684402747754926298295252721607849419237934494492519656006955195825622600877403774144250929403653625421032879428453945684105514719341347781433803598877496163712513370724940377672731803688533389157409937541385172932233353393957782441644729955230831977437425075148417225824936243350778735018462766762302739396240016660879311865165381870422873705280279307620789045284230118186904202785839462219778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [227305210955793596409877005,3723877189608053071699988222502,27585315141253940271372237661835816,276871759909884336914338347,2535573237251068093547833954861,20771237696194797561662496046715438,3723878398533908688737902826033,1911606725867618993227567108658,309522350535497500080345653,309522350517419321306485302,309522055369566930322854455,3763492480676610742045980365368,13470989573612521290281505942024016437256327740,3773352469772257303686535320126,2436495720376259463445486867007,1911609144309572047242594390592,2535607095586705459660727423553,3763492480381408725488492253763,309521760167611944681116229,36749337333016075899464,114094019145,113020539466,110873252427,302259497341767517918794316,305885979634683029876970063,1822468994867658184605565194833,305886274800611405442912850,309522645737434884140307028,29856974740725743914863152077509206,30506011840787714231125196656087639,36749283289818937463386,309522350535497500080345692,34831632655246777520734,696981373615926283982748220930853237166688,285340734711801393967174242,23204334447303388507430738125689447,454574999821002989960434282,37192743583977506771565,275668146031837441188991599,3783299521304906568672933286512,696981374102783361978372380764608531010162,116241961588,29938104371886057809117016161915515,301051014244010657772606083,696981374021574484519590694426090201551494,19959772940113096557003625862894216,23909826915584906826378,29856974733472189105270564448539275,33649779844097590301325,35420667275173707649679,36601258895891119215249,166172485690399667443894345174160052884,34684040540910610682518,33059484033738884518552,2476113429001218344082526769822,23909772878986988360354,32321614270791040504484,3763491271455481050852513190566,696982703574187872805471228394173193687724,304684727102000548824912558,15416493386690639906371913330037426,297431911243254763545629363,2436488466673677744489534001844,37191554706249824998070,34240472037204135482040,3793203037191682791817545257659,3763492480676610709047746138812,37486702611429177889470,470287197922664710911759040,459410703171527897864082114,10304702164986902995967419068748484,276871759909884331276473031,1911609144309572045044376441544,128285755817447095922408494180034876107,93547211812670002181838824933282635807084458414796,93547434787458869651419428063428209882753511592654,93547434874581791030105158625574190433037526373071,93547434874581790705220168670742246985390567854800,93547434869133949764495690965645993748831575610065,93546810448268390907047727965534359594709408158418,11419337390773377386031483790332134597987013331,11419370057880601796123976274294448047735313108,11419233923001571490287479021538658845825045205,93546096737299116873306458215235597744504160522966,93547211829011532865790506192590138290487472820951,93547434787458869976145961693231624666211451278040,766338759793895206487637693662359664313686189437227737,93546810366584005386704586506139432121315572191962,93546364313571067242612676343860549209418882487003,766338759793895212468595717706767905652264043493855964,11419293825326951350351553861599474955765551839,93547211812670003804481112036504052595611911459553,30108185147923100734178,32173968282603196322531,34535439789602838221540,31583672463447323906789,29517529023204852634342,30108185121534821667559,309522645737445879256584936,31436639013189729227497,302259202175839138057458410,423138205676134613663027947,285340291935918021595534060,233350725623694065024930541,308303831273901288814711534,253902021312832249476518639,406213243949297436000260848,297422908529495076428681969,308303240906033340366492402,279289906697023172663087859,1257898213499540007081870234356,35049271596843900279592537636475637,84415795567524424396280674722102874870,10385831787687244639828752843969277,493256788495342665231176446,4120007120223468589941995541247,4090301392622498481251604566785,4209114615680069486109910995715,4209143638755366494641562391301,113023030022,104432898823,475112864947218479671546633,475123491568991181428036363,484794307758040261008233229,109799707406,109800100623,11419255703731834940472630850047931761208988432,11419255703731834940472630850047931759061504785,11419255703731834940472630850047931755303408402,11419255703731834940472630850047931763356472083,11419255703731834940472630850047931733558792980,11419255703731834940472630850047931757450892053,11419255703731834940472630850047931757987762966,11419255703731834940472630850047936163013595927,11419255703731834940472630850047931733558661912,11419255703731834940472630850047931740807893785,11419255703731834940472630850047955954222895900,93547345638919930354991169638945980002840522396445,30255578934535570723615,34682797512225863111456,1393924860663981392230912531177878224245539,1393924860663981392231650599099210210612006,37783417951811477476136,93546364221000970754501464691976432453075596874537,93544713900518076949804496553123805896789024248621,11419233923001571490287479021538658854683415346,35569448322215824233268,93545561356058875405764529786679861195555196244791,2060145022143449308805405610808,30506962616218127946426125511299898,3819512132756706108,231612340943165523400136926136480313770469893279383462079120502998312309887811,11419255694426346494436847978439769106979361605,34240327906621554660167,3486308759976618438091416277832,37192960029468036305738,167502525477800362327216208234809529165,6277802214862407234684688871521412311449029689618049143631,302267467019816075650634577,99064255314,696973397598874853089400212283006481109844,3723878398533872701730917552981,2416739461273719753907621892952,27156778182317086839642,229723062631075843718976347,4288330689821401220373610632028,308312391481982578569745245,2436525944407211570107343934302,3733781919438559667073521161055,264782796933714012697236321,308303831273901288814613346,34978161647371867460451,2416739461273719729718365950820,2436488466673677744489534296935,93547211812675321040982805358422394607009053414249,411048357058066173695497068,160190797717480926928280161294508757872,2535534550886916608267968615283,217629671319171209031488372,304675872664733015638184821,309522645611320888891642743,2535609505025620492623691944826,2535573237251068093547833758587,2535573237251068093547565323132,2047364697973484414159784232609026472022910,28485214011174031922048,31583672470044662272898,304682365432396758633714563,299846662153940440689709960,299849025048558531348534153,93546096737301110715300135589044953455094581040010,93544713900518076949863917675009504154403703755661,1393924860663981392232536223013705992508304,1393924860663981392232536223013705992508307,549962108708018707482251286044621739856788,17769470778161000238398614088029078,32173968282603196486551,34535493832798366831512,1393960089181281404404442694273572690826140,36306615475246240863134,11419272047920650315651252388848373381413344160,37783490024808610927522,2535573237251068082550569997219,309522350535433726526886820,37783526057994817868709,2535591377779136125314677609382,11419250266525529478658398803842109568873796520,2436553755900015493231129433001,766331816813607888752159598282775439917721709530715050,85080896432399607344587011642351162284,11419146801410475802558707952757794407139906477,696982703249649489134464017534816590238638,37045314008291889779632,295012731672674566862410673,29856974723800044570495395249558450,32911838036754411623347,309522645467177112707240884,309522645467177110828192693,766338028686248269018980849894449910040402968847193015,6277754313779530167733455532357484325522268979462480466873,6277754317798882683292601326259887921411399574884401681338,93544713900518076949754970488629093659625913979837,1393960750793482673103932692205864964723649,34831632655242214118339,2436495720228595419067758449604,766338028686248269018980849894449910040402962941613005,766337663177034465102229829309213390290553716524848078,93546364297224220944791680507771948163640803857359,20447154954256206821151155791467474,28042438110221288936404,168822178809387606603971444087015478230,51427804813946086927580933264518556921285215170368297441563608,3763492480381156550297638573017,37192905966481298559963,11419370051901022926413805406588015219039671266,264782796933714014039348196,2535592580064181927614361146343,259947093583189105867265001,2535573237251068093547833889770,362693684952231313743909868,1034583358044311649148153289762184828097524,30992789678531565876414268742538229,29856974740725743986936139279143926,93546720994810528307332943982647106958832648721403,3783299521304960611864435201020,304684728399065841694839806,180784176036588915131298280519193990143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7634991594257677014558908844157560898213829380232717824766235983646824059769839507583288095263499684043538339473511300772265108139859213300382350876262076207905152311220331365451280322364925917262169097452604208064518162613504681606382844263358804356972747462549737437715832074420419536600289574905029589153247200347949545184317109096795194905474195772811726250860851345975489495125266152236705522102848431835871491449636336501091947243401031293392082714356288834981699780713253024085396903825162679200378604370389293467719137651034138093671714752091483183812386172977073662309573675372953174360738528931217519881267385267873751452749304355153585609602334870012798930201036845105228069063416647144159789541832300120841587810033433626656251444860583358764709899806774374171830504369450645197809166731956890448134419038212656277246579668554988999765234637629173936695785045926721767333549034969258562604098703337244385394617739550566868945641504867243242870237176275059013787899093790953331847533450641235462690443758129978931917312402578626700671984885221377290459024201673821984613716315552781658851997147266882451532959254109974682652998098440136496946275354174106822201768605251275032627408444023356327673210328067007836229510490337594676478732389291676675554214815474363845649676818034519597641081967295826398518528748927828070225323966555975422421252242562768292814212640958781277860370424555146637190799425369359307516391870660896609817608599099758377794203302800355733409733320401085567031240158794056635231509657108330371358384028858321154058226027754095615864517960007925385839401363852251706229063287265518399135439205347703283246757404688650355169237522422158389080052458176719681119015566659539053958993818874047767030967213199315074268724041159116209118063915486931903348529358994859004391707778456346673436492225195365770666402382270805348727151369281292756473504510655679592675571562004646106604832845388917600894957635141898071510845299319957615118032054909377910592669509261295254953491029222004616722094244126776393953502335995327358529756875956108682182432510544110190264713550564640994310990897795228549922650429759572968942185623609930827470606735273020429229531801021010119724688869490447233040732890395319603081767940265331170329710962683641257337967857989108341368804300898671220839335957012978463341193091081247000652466505124797650431015482576161558355475319236474866985405858926678588977460172387434813601407199440084438023849544997873077809896208155545958679375859018208207149147746466319830554936693950156141412040119556367665993679182458313660591970611950354714862818986801377674505872276466875370275846152968967092458556372383005141645069653971630490785165473251156613772174452018437285448601760439814010130046868078507302914451307265354762092166000734996057749600129262730408931513029158163725539013443787006842666758699793203946346339043704125466939905846847883367933209785340139951489323468685824397936399622886944664088793981705311462041133767674923003082080822125153258873163276167422776861220699834907553579316127486843680615118679668569096433309755618025993119810992501575999677254258688778138660391756568751772544813380438316020950462359407154434428847321429493283771658695583450391124555146191453129598604092208958789242578845520793917319922879017328776070368724309225292554548156767888873888313863087030883898840420318912080719048123761763011241107489208730200554671034503800104461178706294379501328890560452159456855241047798961004015903867133680935664045014684478711104866932635105912550692732142566374952481865164957666653267404180536391585152337866147153446885513191792104703063164770828944905417840277846099286440898517590059143856276949498742760697835450827680002710641216238178329404953553126137625941343800537135367093433081462451950889243734969146200959105219773490693299364559440479915070306326511784992205763449832485837986924752641209795433)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2693894148418124077380078539777,11419277465186669799581042101882103330714031106,6277796225627582328268329439088928270503325227518877373445,2287990063768852693607158780935,35421784130496021435401,34481304692310739782954165007094795,29856964820279730287453196325000205,229723062631075845329589262,36602375944750834127891,11419032458559335565168935263062683612058620948,2535602259293131190786664993814,309522645232919560387007512,2535573237251068093545686471705,766338759793944191861378742187632392158266868706710556,461828407020607583086941214,3423140386208715811,309521759915285021760066597,2535592580064145890017490768934,93546364357129868664484369498918306574805774242862,93547211872570334287662199347647895655874364576816,15659902110184457077041474588218428,309521759573011450078991421,261155133526676654541411391,222466703393909317098968129,233349840089919731243095107,766340952135597739113921416998903652862020768795071562,11419353726985770101201220204847688596758074444,658865096222845462188230499495441822291021,6277865081356229162188629636006496281750176908559311836239,696982703330798934589699265315005591983184,309522350535433719815771217,10142413177601617588666006243120213,11419337390109818073438415740742276324913714266,80808416347,2822633862414487352197232596060,20284568800803837126079475362960479,309521760167585557207356533,93547211905232122896317226658959970446119714559096,766340951867983337591931861735741345345649666395083901,766340951823305623944518056051667848693497636278899847,309513494747086293048267912,24352620850743750104201,19797493857452180447155474391045260,28485195987994196284557,276872497851704879334331534,309522645683402684265075855,37634781048553328579728,36749337333015270102161,1911605516794009237832364954771,309522350535497504375313556,93547434787458869651419428063428209882752706286741,93547390327539892419467361891592928831443146773656,93544713900518076949754970488038635719680622990490,308303093296051953671115931,10304702164991035805212681543062690,93544713900518076949754970488186209667850777269411,2535609513438380704522493203620,2416735833167915194939288622245,2535609513438380717724418380966,297423351251352848142472359,309521760131583148199023786,20771713134087214659384079620969646,23041728506159402168703226862933168,3819512132757787825,297423794045288006176937138,93547390240414981093426552964251277476888938419380,93547211888877301230521522538478551822045430813884,2228552017806835285576793920702,766338759883163527477167030457895746667484389014377665,11419337388781563633314475148018818732695098563,2228552017807249618943145874628,2476144861367676229619079419077,2003805897119490486601946643012169627079880,11419337381469917230474877173549226222096618698,11419337390776054664099165810828095635156767947,170161387176995477069626962895728022735,296215310965552135168496850,296215310875440560202355925,295005647204103770776638678,766327430881290303678400333539730497500757210720507096,766338759793895204493227742997272668229421681811789019,309521760131528181208061148,309522350427347328759076061,3367337155682124784364033807583,1393958760278230075301446400603344334886113,6277832151531686238422332107362227095735485898062286165218,2436545286334863663240038782179,34978125583382422361316,51428246235522137985293853311637023262653218656899727133119719,6277832148973924503275883072546246141440467897128238847208,2525695103493445145635467236585,256315298033368850871620843,33060384775652712027376,1260165177169609706096111527340017896493736958324053234,93547479481506733425386940137011109941706588034291,2436499348039234091454317663476,10385851600772502340019491095221496,93546810448268387905201587813999390030754605569274,2268149173217337386396398687484,243021246520722781740602622,2535534551182082530049686541567,40640933777791596181496250636238187967702826652052348721500222246676600086,1344924199989635438679631536294783751492895,4090301392622498481252409873696,3451287888757066968032008441030660308038291249003418265747489672664367,34481304688683962324103680413308208,1154366074351640713954467893003408643659063,6277865077700467805770257473783245996321634714801552364858,231610683782548312415587845640956184071281563569836581303242321774353381725510,3208861485036234814373688153416,2535534550296548724922867750217,19473024826231028414037421443913034,10385831803404314033131170755810647,28272950384694076001660460526268215730114673013062469929195771914773501283,3451287888757066968032008441036112136906520747300186108278976365237607,421299791108040401371094764063702828167158365499510411222257014152,1897365582245438555722157278134099999720206841380703213804076359518493041402615295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7252385611223896332946662098918283465065133608234251106920575400857960149853601508299031480034222890452891646247865611238024194537502680950225128110619738425241332821997102708430243813688083830178750545540841215749724630099024313905693737022965418533792422963061712981723617768799527840012066825226947538988992702380112465765802251352143841234546879631656226878359774714009215980256094603818252114925421921232892203588058256870942586333680531346319667922577813634782850373321786618657683793758394416824156460142975397581891757805902305270004753982773414144627342801272773595172607475292064213252260674550459787540576586392912368332628439470950547719322225681321870809038663334300872096580498672732516047214488742538863385420532698788264053194501587754619924315723322010815179549834435317669744629802224276974866140073762301613604331840853870325863913938735283565077511993176573915747603756389884328282250803425210163747143524614638289184721802112861492461124682291156049695234848581749746758854484628228949714363221477012780397193033890093383765780872794616988869289369671575337543027563980624171502193921989796878122349678972280495479486072938003550983338394739310836309246685726198165845689465462699071894383829948661766825521447185581109212359439493795388685092293221193169247170421722412871968703494861028576334974240139703339401401175771933033726580852543156796183973364847505287371195969306638354389863820240098191300048765455846291476778427049682356194389230839512880786659643973787443091209061620308161992787086882916470546404142269070847996030538685980468861652459017696135210724317936647312093864122001121831124384915996647722938477639170652408431513544654533449645721985988019106560723120617633497103554042069011018211625838096247139633214296234838558704980360759627565233507219314910065786691175146895150417869248076449365073230393743246659673167347767831544684671728906038771863489299329907645380642341399710406971328108920406432423164010054965775971469015965338626528217672519507150222988153755078153287839961247583147766786609465902556532752059014054918441143492057227458743658902516791211994838719772702766201380116631461154073500934009982450861406779085886350698031599132731615295740452639721625511050964993432314490872095398356301155516974202505484522587666058818209330075848002621890889762231057683831984736714396735746505872755964394184428867829299807713919783639795626482879873447650412478978965940643554876718972552641936098626025066936103714073044874601746193560106986909980208022118845717391458149993255303924242226613371056434563758694448352002551663804562974194843387295194446053493680641499762191602903430928662107215893673793942870791452619122937528888081425104636606095198019655964656999055968052551902329457100595111293872006992082972425937505132349006039921231749096190702412898736701510802354945085799276441583589897543329126879220343414811586670292848316776260832456977140464269353152385698467518749583941179950879807189058774508772864737750810274454380131779363448350142464641104973981142099559507468095937228768780950123927308616626332236337523919502759621670037376080586906137168148214507494433569217809792892781823441963618927048811083312643797866822422100397782040562912201818757103158821384)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1911609144309572031850236909221,421299791304283645894175447787011804343119730756269525881247405863,411053226980487224038823735,51428197180698686395485798042732014248290195469323963309266759,84370525167705429593731418594307670148740900555940475693733720,124233214974728020690721626303670756335737672767367,2601944245803477600225641142946872314026400518403544016613841075312542,15543189181648170176576028932052848205570900271829909362678569600757125988060722796483,2401419667822536006437932809176281663292422515962786065728225902057917470039229876733267575564957627138087991386546372738096707311615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 43755208762477965764440987023481315239943075199945800733462970794142046150714536426838706361474089884466409251279002029682930457029997873787249613371847549910221461557943406497967754916157055490454232114204664233966673742831862960883553094467187955815016566492848904659238208003435840053156737987691453492118380514334271662539579936283084235510825996069928355254279971357918901346382602717326375972475149461367651715059601260866456771763959912001558243158124475458325086192908423918331516445465396160747332465228910706664478898006758337734999599981752332586598560303740747506430395850064356715939544359346872209164809033795180271013688560407252254421305359447556472094386542186959456902846120000215286706177555187410952813699772427114281881007841067548744980634415335823115998796755576467294001828676643742956206898013851394712165917864250322296836982219096930442685033242927350707606099122258451385954062249334585498850186782125235371644906793514269555917574406005854849341799002796139830702775992112455462778075834124938532898931303735245318607758322163689117472943706487297080507739203705092261965164252382391451685595378580959181215502755997407584763699269975860660786916256054101192988518709970598234259583605740222084426631235024676883006620180216619578882643368070568343411960786648899224510678984972191094090729770269376851339062228964380089497520155668665774265647585844886040977789466653382761418781442586953487370549436090231797865163009550675303694193943367988351549513961366551100473074402404188494344810384376835789579946249969486282703715777300154926413103019086036716042390856648071051810951543879996384964578161209906451255572014170905298283521788301430732798069926587831421409217030773778970350504913582731185630814170502630311289061191913729812246622665785863791564195869184002506955577075149377487468492303947865039993945383962229019159880646553549142386421035239150847984387954097545982072715726024927475381985285527910785898832565946013482570682122511383694716462930002199771668925835203080654642808347422479516837340396328352492342446774749768455904304267144425553342110324283630948848025305960077724006138094313294077889757647680281122364065789910094530247576137810196191346601580743533000862315583637477800961528101432284050070742397887037728425149991564759875529693737912115956149576964542828990052016799588819383806547679467900471065447982417110433020117586922302091529402013858298898593168361437432450181748741004426633701032302372423007543850846352427011287793717281014531123389651408193784483189057300679995226999889406773267164821924646014428504263540321130495159718900018195132681584873033856611060868123316619798687265623742672614807869027220794485690537324298304759608233270022021467401498374013939109094615727471016333909043327859929526550832921859261)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [276872497851718074279172176,2535534551182010439466004027495,51428197180698687242941338841187964397353482758333681016150181,33797822254624552360118,276871759909884331276015800,20284826335851861729320266833139897,93547479476041612115059158096220881215742734375101,227305210955804592599898304,1911606725867474862646596966594,247857539806734889492551876,6277766286401032390918133042096581093565074876195506100421,3981529557882280136,5709682301696517132684382637595283649372756174,37192960029470452226256,35422018535405181606098,11419288384795060830765368238254756902106437845,37634745028553745438936,1393966070950651349351691593310860522166519,20771713065169883147688057310419218,93546498188823650905670221308126009543832725231891,170156843342771166043992733012176017684,170156843342771166043992733012176017685,1393963409573992796594105226603138861635862,35421856179289668884761,37783417916627104864538,37783417958408547637531,309522349994931395518699804,309522645467177113512548637,93544713900518076949754970486710380074380987865374,37634745028553745963295,93547122642364290651731060778130930393639120673056,297430878387744801109088545,1911609144309626105837728667938,2535609513881102575493447620899,272040041236183747312163108,309522645611327484350404901,297424236767143568129857830,308312390563164690628417831,93547211823556379467317285932512641820133661743400,279289021235282238562310441,93547211872557040303932424671238585290308284193070,264782796915679820830972207,251485055405562098671163696,1881896165367509754192568359217,2436495720228649453464509323570,2486073775323033812326495164723,93547122642364290651731060778130930393633215093044,2169124850849731419436969728309,1393954768699544653269170178452403846256950,93547479476056234028670892600169031076628794054967,10883814573794600619679226887436725460417747256,93545026138175439979974187268501107530127006898491,1881896164777159887445000067392,766335836344594756327177381690641258915827674074716481,10304702164991478743359784409110850,309522645521136743473453379,20608176124192823071773857920719172,766332547073679483431192558482535189270425442809682245,164175317381547294760697209019552700742,766340951867907114341579302335949096502137720932014407,80427868161551126159978609706995718480,83086567492511346599498405828904491345,85080896432395979681468193672747456850,1328590646215161207247715620122427906005331,28272990837785546157436768617157239270985224585859677013488426462964488532,233350430457805281005214046,305886274800611405442390368,1377625202771346770020691752386626510428515,19797493857452180447151076344535399,93547390256751192918234253798419021136174343919977,168163001368902042379408634600052005226,766340221563206798700438897801116274961666028907141483,93547390327539892419487170141737826533406494300524,2535609513881102575485661976941,461847149182795861154797935,297424236695074984881854834,1350389322679107626046644106750268573063546,296213834703536110908840316,309522349994986371368720765,309522350085058363916130687,309521760131528175302449537,11419364608045251120981184034166821618185804164,2416716486369800167415628994949,31288920899224704031111,11419250258548457732023385738320813681622522248,308304569071606643158718857,2535609505025620492624228817292,15659882301934459951446084327217549,268410017024282097609382288,1911606725719918924455430035858,2505823989943959364494886541716,93547390240412320365755588712430635547717797550486,1393962081076163757409692458058182311942553,36602663981590121453979,309522645611292308568742300,309522350535400734466939295,3763492480381246611295070230944,2387025266911683102404143880609,24502408684908899866776931010025891,309522350283243135798516132,295005647258153567937763751,37634727007558166059432,309522645737434879845341609,309522350535468904187795882,20771713137710154799146068446353837,32322569069099636365743,31288920806856328878512,93544713900518076949774785992181154979174059481521,421300393955108068756500193831981802454085927926529785559648967090,2003751407858846420722367051300829188856245,2505823989944067481676832610744,93547211899800232691542167944338562894288649853371,309521760077484977357625788,309521760077484977357625789,766338759793895212470380619270700192606254795775941071,11419337378145143469087069663191107696504478161,93547211828987604652436351757932585814786439780818,2693923155406400904821354142163,1822452069906255648387078724053,6277847120962340426444069617846710555533471815462234495447,6277865082452846093697449655608815524801799707554962086371,85080896283817784868445319669868370405,8544979008233592897555438779569786681085308549078357101673177853381525601882406008510309173467647]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 496295398694840454367955705141054505582425758790977208015234731655481361828784713009378905348991346785602393629165977993304605876387934048608861575304671161096195912585551628623038359605301773485463455901033450736409883362269852213113184794494688511707707686483239448904128767813961628157375935505051498314632709373023103931802324606131440738043361529848694078823000419749411483816979124342542053581815376302998337133000372509016719924634958187954674909796089342497206639459473641081881837058360684581196978684813000379670907125537493746531877370874153571305761285018962743584638051555140581620637875177425304303066688583346585209920290512115310364275201791966140271878023653427517578742337467126830904158702518813388383547975699718413969124964860696813274638309949673232720128230653310715587629283817972120434398280003824411712854729653857172635095131525705996927756589033681993259314113498015563974223890916902794278159080633387671182044508615486056266001371843338609768048345346776538284888890139474265307549567924165297047294571083520893124131172180312776802189205688060527356961084967147342493269831530251342259875983512075302364576255027801229214253538081384200711772295252818375376392879714937811407693778233142280457006442330087119627707105895547331106678499787100657441454674479301809965115243112178555763176360161504959948587498607396960072564510459668297311131555727664108643089879760629833025503096784647288537279732304760295642621136195470178022056941268009073234726921906497271732433577862064537407819167203364366946475269402086829703433115432767618782759010349504077148896917463345116960726776405500049529437915579669143064383407543418526635968598291573353311275997988419765946191534026784383168556163770036751687599674867534731558273705512760203272627971279770286130548907558222448910758168984671177365349831761245594463894552219236874280504073149041633753922176419082830599096261841158998518727835769368353668721108559523447400954865781149700849331049293880084294353050453812867664217492456858744636773110816599369010868808376967134796920026595267977105794294609250496718080131996633511655317893328878846148697387497293241114862658418352249367963796338994188314981177148658817454487176830642086019649616326405332231916742320413979001035571866877095533913037163119898353089454440931428451400674812236870607845621438893610809732648000628864812275711841865421347468699377705306710977256089128256294258350972409327998622790765780463832125864887096677599384068423662988441656607765990774734266851481208947064626000753007711880512823884355831710574282060020591339632278781001693729678982866645896416271061952499346580404606503432381559187396812671282496273850156104590595193084059240999491912227404856641776069820070082725900152405346010893343081893759211092822407583040219891635591223189144755796650260162231067175382695209840851433417770378708610610386170280829524722875440574485959349662731457087227144431220583586754937078643966108055538035763160330796665076670786898528015853620107280918940219437952678973827647403296933198161892702382676463181289069075641560002885617705284847060433011285391250450153963259546988511506360879356659578478523861139498247585718965318006283281707153607374301189998787271944393842199905621634618769418662290833469561659589997)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [279289021235262444668557914,11419337378145143469087069663191107684693088873,2535534550886916610472092867179,93547479476072184764640119840788738445512529287807,2525699947904541684425098730112,766340951867901686439464172731202218956352305067858567,2525699947904559663630645041800,19960099764746243782605984515332745,766338759303262479232020462694175443648214298638555786,309521760077504764539869836,309522350535468915193944725,2535573237251032062551523105436,2535534551181866324276317559453,2535602259293131190792571591343,1257898213499792219662293146369,2535609505025620501427033479938,2535609513881156653861535980365,309522350427345129734839119,162184639830051325739460424228714715984,1393966071680818095083151728572961568463697,766338759303197129064969661887853107242242532164901717,6277766286401032390918133042096581093712738900777729923926,6277865077701850479197149892644945818531239408641343363927,6277847120962875638892291850041801492595444499591768710025,93547390240412321988397875815652016296456336579467,2535607095586795531653274835852,301050571432061099081243533,34683914569881133915022,295010370147117773816503184,19797969284462789789188843414657937,421291755265310621767614999059574239549324062914681122158301813652,4120007120223468589942800849813,297424236767143569740569494,233349692191672781339007897,2060165574029938664904874793882,380875690662090998963089839949022711730726160349957399213264763223882470726559,421287938664852868778959823340673378550329887288397883731435789216,28558900526089675608294316799990690,3451190793542474701037239809487095316207089519905448858233688316648356,56377825827973983312805,3723877189607782855722345995174,295006385145924310243318695,227304768017763045266856872,32911838045551578389417,217629671805639133624310699,2109703727635435256167126375341,1536052452622838550266147636133713244183019158799795244990702367657689882182812975134157249466,5709682301696517112872505862614483629014391740,297423351251339651318586301,164842446616102005132628977885848902592,2228553225847157128277437029314,3451190793542474701037239809552437506348482198625037492162281420823491,19960198792695831695346800077249476,2466271563903627561578576092101,32616690140372225727430,31732093114755835894727,2386991416988733892787251747785,51427657577626488180175216414618901532983222488674205320223693,233954513050315172841965647566342200270,766335835452363477962758506861424972779110750603582416,2129479336930903436314551294930,27156904261108635737044,29856974723800339790458168908749781,309522645611279106643565526,37192960000856573123544,37193104151254522698714,28558900518838481963915570269690849,304684727534383512554183651,6277748327468823660355768319996097743930445259342580685797,93547479525076168671244720869196923388143622298602,6277847120961492796664077709362134865446283878156660775918,3451278014926670857454106690655999284663360676342468267863485802224625,766340951867907114341579302335949096664271705563864052,128285755787735325610927781378582780917,2525695111019770718121760627702,766334009244453521781151656498017192417051441681275895,766338759258666438668119292279079839121265550767561720,270825949715664147240852474,51426750331286098718768056852818251488595791334124054782811135]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6353563805804245934995092035563480445932085087671513709656207272853494896968888005929886157152705907005351593589870635181049421365935317514917488566561074839378715594663183342265341459115868870083894119154578661018895817257200364803727452049695148383144903291729318485795000809030052722185682380386645566790537957256676465339176373503605270613487003614111434791309807925983982914102988948173482892477592988216521650903511459406124246350941859991722875309005170088066350175671115943902571311581991569999518593190463629925540008860079222686416748950467314017915825228275085619599707262981839442841388144757678723610706944843012487015425559940235402962449552149129808191377498922978613902082138677751026338797757781179736283271713423904216630759856948190033647184229811718351633894906832478479693727259875875320977800973817759493793982587279212798088114911472022986551165140873627363768776571876046949527577434896967487092668115107350523989085264594758066358053429510565688904325030264922159246955965874160041900827430890097329924606994524905170201495131911701112318672834098931346778033463004833975161033248504108872679292254034563779983600513998527786061525351809867722261828757012707515525391154408713989710786829522869381786378386684252692382047874519362636861593582048110487310311667363991683259554326262437007702893427553987074155178698438384530816273675290699109281661087323569268736725736237245000778328566501745238556586033369590838884854625025980272301916467954619208554491721198135389293757391985486158973320128206734986574333296354475807967516907587814088822837010273600062410384374232508227211546414462610769370611111073842205270552502582862319184065311806715540241514094810379599803295679888791048022403057832304681715660245761941760838933197286937108085883381364248441248733119995277458977546186447043710621835343020153680868031295444839445793707957309682130844268856388543689369455541471005512123082050883508568184919045989760460726333450935757178927284515127423749172052260484640354662284566080129252622108463532342987808289784134865114742934888617238591155067585465334053211800846438943723641891744837271684957759166189505172086900512062029307110356472508349354704130179395117335430611720803856507162588839870337584826983753243356726448172230152571995410150378268803483152000943221138639479789632501522973190983372871580158040616056552966634629678542020236549177595742610370216328681003409355229240028464706044403575177626257312721316377903106898697190526228168840282498098496537164182368546846317473091346651260284886683465561415093029348195373660026852386104275055430303415982045875892911048008617480946429015134976475123354028540034078580813612314912658766119547024990870441895386919765124905846428522568755274390197100510662838511715140345484250068559622200191638029790059659031936940566934667482622259893761698583175076916961317297941661686069206278619051978780403800230378431671076823828075700221799985916595239237410160502038648999400944183077309483928139662055525045414207973103386496424953719147933109544699341494955559767972404938241185771890509307083753241450797358380399952510509583606074386511370646796710945432921523550437821443244814964251432883647959792)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11419370053227735853889057532402569426260073477,93547479476062880168649817179681286194106457529360,502931884887518183662230547,28272154980699952750897068519095342719909753215547610686381632504572615701,93544713900518076949754974115849112247089581661212,270831410996936424983108637,1862084288445315304944275397672,257528356446190115055901739,302259054529800367040470062,297422760919513692418055221,1393962079453541278556615975042202304388156,3451251682232924114501099561785965346360835802352893013138537998588993,233350430385732287898360900,2535602251470738844647759027269,35126762546024131370054,233350430457805281004985415,309521760077484979773545544,27747164064665387048009,28485069849815329578058,264782354121709476276444235,93547211888903224178513259188317894605255709695052,2535609513881066546688106077261,309513495017302269079624782,259946060457416992473521231,11419370059213399495999134841192869824241998928,1257883702847082958498436783185,20040932295134160737736278786907218,11419370053231467866774940379735304302185028691,3644649025912980940604503006292,22798626846204369433636498041347158,84415795567515961472821514555293178967,6277790231643858420431544972487658878537991026449485274200,187506402908061346468035600113978667502804474875602945966641617572345745244044787502488665,305886717522455977111166042,11419206691771667885620735443140588341399526492,93547211720097247400005228636950013978330793647198,162181475368061670806605910659476069471,766338759793944213129432332845506631595734218116308067,6277823156352744211012486265099570310961857835297813437544,6277820180006622279430747558358795491495473066952284052585,2314088926490742299400964693278601797704813,252573928345897506019594799045074885748,37488107906035926080633,93547479459729328584735250109546304115500880895103,29856974740725743986920746115439745,4468072241212071043,309522645611318701143825541,308312391463996776758844550,37488252056408374025352,3773394791179468282695953194121,11419370051236490058159762076817807478173080716,36602375751213432478861,309522350427358332196887695,22717170368644487167647482842389648,1393962079453521470306471257477628055657618,11419370049240944342075681527146485318644538520,2052752068695461559461092994771003811306649,2535592580064181916615486479516,6277838122129510479458368670832262161403239516575576497311,421296577035843337800804443749169026487757535671247945782267616418,1911609144309572031849968475301,3451281297297537219789744883984508854249500138245148652642388454022315,6277787246161522567200799995649316061660452419687623040175,766338759793878878914983512660521663671107318619708598,295005647204103772118817977,3451291177757656237553290598156948291364026812418026524253852102433986,10884026937243897532080031589239174628882160837,164843095772086630362388716330688978118,259947093583189105867463883,222469359995307095705197774,93546319581395625446961262449033742532408981986516,3451292824668554003840859869821387562360461702507709640889103780814046,295005647258153567938288863,309521760131525973862292705,166168915966501173867060172761350675682,2416686262338794028548527594725,147559724025512351499067132704340122879,93547211872543747618316476292236696801301206015252,766336932247728172288550099695897705300728542140177781,696981374102595161235098221051679571746170,166172485660683059953377648982088293755,6277823172429396026123609549078957520853759275191261109643,28272802091830400691124198799911909115394784161757014469563325558715489770,93546676393318801936921606572150393288557432577519,252573928227026243896456886648697658867,20771574454571847336573745136377332,15416493386689754300513593473179127,1852179558909848570153367346685,85080734054267234994841383487504129534,421295371660628738806172683492994167523444956335234937666074713599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 335580957958384836757390128210030157901780940430389385918037192205568034738082119374682124846864139457212353228652728143696240013960232909623249593171487370193096672634891924349810752820972443459702185689939021464323438416784166841782647787284735562821945229689275458095136518177198146662081290309960756387554736721325756853004657226236123642158478708071020709744164781454327796138937426833094870541392210702582218016703578590353857072892432242195165597855278833813642802278739753923384071125566122394969956184876522962044470302344071767529596785689607981022515410250430391751206576661341834150807569599088714571133988378500956927246438504663060629434970739032056568290305036847119132099380416087599867634412965161918749855809322454024113200912649090758566886543546241209315586713727288649038857705285130354482940663634715348690677760757158812033190963743661268994729036029808065073127522357010314115551124401646430054111211980466534785732271096312552267981941506916351451573578783491053591843270278371276015968768328995287385056426776033987591771482495562957849488504087757333386920863353789114380026076350071221793760982361342806271670200783322697011269719176708298012334234764013534984147385891104377546983303044680004898348578739976956773187950331665827367232360761264131071167868972217797709123505766355957380926121599734601926003685315212117959230664689659845595763388651960965699491577346119637941928622180196693717942958392789023089890188455597894150276188902750469378783435962040326175376705311530628782755838977192146677704425256433941355408798120247125530225839004816372017974745112717839803176678138864587383834230561716532535501991067056206982627377412807468124624118986215459174411535017386549356121091992126834409503529632542673618510428745998757834323994449060520727663717869646256236209309446520510489976937524201661077675440706339977050185681368853735674722097428054895837462923893853301755051655997640957435674651145259994388107221739907162051713243289130802585225825569982401209090358327371801457983861745906504768589630807504418239641849389815029597833201852861731918184152332143644979106097450269204276390043086645178608930505153910539872051247365458685790620000703653672824731061696680340783561907472411743452213623712103770113708088498644589850879447849105837282428921012782958055599866347070830850569960136711849971637039826862150037503621206050330275096066689777198585077073802191263708540558832223089586488813724397609247553922496252078907917979418475202063371682098792676562155483290343514296252737592799178883484285736663060291087151773152271576826860846440885488008623521425345673405033056356130998607720002669493030032784947958194743877959585772266803980219636264426050407755639752280300443806199002493056544299532495053866027266055262042654866854319101788789906426787206854307089658859432202948043426630011991933600720815056515702971543533541870592369092504726831205213748036038191308010175787308463252400473975975899429775644432702565142608613539116968278010792922914827590300670855541239509973451753776054057622658827348762614518017803399192314313888504568684969788029802114941756117179126100165697841438473983432525606040054672266535343878943508203010092091914051380383016901991009184976260002491074832026553334788058)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15254075620891415865506705872920083,83085918475215905487503445102160289303,257528946796050267701943834,257528356446190116398079561,11419370053892349841874368229376504693421153910,93547211785431461686556229645612761269971524919096,93547211888898569284112180412717989289394840411961,10883814575123909774814327530892924509213728574,421299791304283638951819657566725924004646358324082415702975618885,8609111340290265987451865893296910747498356562,93546542648740630644695843826675746942122915929939,126291913823764885671508126578389163862,19797929666752245684287226529292121,2416739461273719729719708131162,295005647258153567938289499,168163001349093792382283059003684527964,3149776432748602409534066141021620253407345523803637160341777455205586803961831261,93547390327539892419467361891593054932233786892126,168163001349093792382283059003684527986,309522645683363088960823156,766340220983333002288310949489939246912360893434699643,6277832148973924503279206142535708431122727348807973609341,93547434945329947373368076634387221789034352877447,93547167009713169610640640804704501434893727309709,11419206686454350244381851826374995068535316371,691534197289249229637114900060025834217420,11419288354222411269611872044245459495682482174,308312390509119289634168831]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2371117516610082259101300288442935772280084722774175000145905042539508691337191271285198461433101773809344268402875783601943447258354856491984039622537605634338093137126021617902406890197554972504371598866791382657147771870641263057070844146787039777935701823488721169484262658954815449048334714403964968683796706087780780466676631623658752711921421977984236060970487080319357821239674465678505581923045698210952503498915766679730858151887859025518977866511647820763895276083784992669734794057928691001053579972623043832361959394686796814266875453426167991604909798101338442050426030524540340020682700509205619254149176430595510292481651568136716445249885196958008067254126811775722076804716756165251409361549149858925070785282713726883832775118017731772323066118171011762983394779064322208025419203948778951205951211874744020905265538298591262666826242036934346907175733836283560735754159559910111993990680444111195013046007457077231446911368303403418019642170623461140128949272210452665742018027887116471647029374024040429697521069930213555531639231607151222245816247762039454211162359470525284697350030249722119578211444398479987908497792076587745198879480942465917701461267417096070667949712836799633452511375376127371967156407627714752015927037982984123664755910972992459802558592743658688342566572532232035125370915408770131857139644096295875410052892886171740455601747751164293628633198137926556800102439657737660668538281775513497892838243723793649058990122067754768960416746253306567219630964691656505225856515205410589029209156765693263790979308398230514631387595161943503894076099721824337948652957558608525843158752320918359303242952308452047396231770015939346051389934353049613932136769170050717691117598297406824794816125087774334232314215743651635210179661938161536157425683063425226864303048857977212632905340409819437202939655571638836407439033643710559241287831383863275877734583186618865033497266165522186181862327526623720710961001739093065178403271599781805090760935097804763561117974695210279128955172083017591188197380522316702782686284207734120617100760758526358766665833076932416895748716337350930414733695374390787653731716058685929898116652739910067623012318693821954065780035266372441968258733494058728259710554419338453010869668318541320699357397240394005868624618421763765198442151471097563411534015699014524600152100719356145680806712004002411143613611523166460978627251579414533491151311716118863813348190158997588087777718297708358448724631266338466511871369605711741186349866012605008510464158855979845697993103862427009633560500957606785933124545534201654106317750643492507242173748506085568647711682850352141632490700249618643808667858429905888918775250437335342013847396939899581636722982971239743397317142319455230350914367955069947332277963809290370199314354257415654839259742436097995176305563124523473607288906130471221632043490728103227266407762109861422005539487783476073169047508381470332670054109074)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37634672962157171810304,3451291182378167121052161819820317436733367185021011424434001377107972,1393924860663981392230912549000937282641928,309522350535479910310223885,309522350427382513131167758,305885979634685230510120978,93547390278534581313157455123566611264241644740628,309522349724715409822097430,3486185447329408450459689590809,11419370061870638542992747486775047116436414494,11419370061870314024439089060048263960415838240,297423793991242609478180922,11419370059209261834921178812859719804115361851,2476164204180808097878546817084,22717259500327315715027275579334717,11151701189911689001160292525915354206762737727,766340951867901669823870836504509987613674485524865089,85080896313541645766305691673683796035,1393966072005336648741578437310929801191520,309513494981273472060661859,279289906697023172663287909,279290349526967332749221990,2287946543324916370087401496684,15416493386690197022371360354738290,301050276248127125394169971,2495990595001978371718526410869,11419359170842515412778423768987693142599409783,11419370061872342711063913146571671767826964601,1393964739451144531069569602507021226877050,259947536305046874896703611,20771415959560454656424284305399932,93547211807224819697105917060080016373999208112255,2535534550886862565077272535169,305885979634683025581580424,20771574454571847336582541229400201,1393964737909513040138217065104945440235658,144231623394260517935754957749320917131,309522645665315703492354188,16772011610451488073078474793501454906436493454,2535534550886916603874754470032,170161711675680434337676440215056162971,6277865071854461256446645800968495784681350179360631038113,226096285172231957805473954,128620753207340805412839218417745091397708449587367,20284727257128865654763462301917354,766340952447862636349189794709647967363782205425459372,2535609505025620501427032957101,305892915628477941418533038,1911609144309554017451727429807,766340221295516188549848125686269148499592326040428720,309522645737366701533470897,93547479476062215554651924721597008112216641773746,93547479476041612115059159305441848737750285164731,128285755817447095922408463384044511425,766340952447797288839134671789944453602430757140832455,766338759793900635718412862064309080370680381654573257,11419288354222411269611873815313155503173312876,170161873746790377579661999218856075630,93546319766517208906743945473537892545246854259059,1393929513367624739867585060161455658770807,6277856101159507616636449956388192589255368454270369571198,93547167009713169610630720357952301603663319048588,93547167009713169610630727612983661378877001212327,51426750325299422458369154286711229582480828033368343392461229,766334009244448063970595305533013555693424507350557111,421300191690042981466561654298114551138789069686224904870123971048,6277832148973344569560528592098746271821527607035953816052,3451274724118546177976373988984561540603327722689929526926222174888447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 76583470762351593352047771195507516453479536908841781005183727584658832997843278225309128278934977641093484956334538638874887064584809558438226387330572043865690226734633953497186451255541984488243728857456497305164279090114816210829209472712681875179002022721914094219963612536838445462364008375229424174654903715887046109040265301987444182171372552656279940259192435876905141151263524810971718689139021183911208001587111303206872927792177343644283264809870376979256260977751795799149681872672489455951617105758386961032632281824004692534601409597084310989016551218247173337521163714850097718879731622298888425954380294497333687023589666367605703510870726678664104487545227137949891663590849055324631001538535514660454999448923409731003808067575650043220978788650878032707963780272014414336745477222296550402472140144935467347124105230761852985496603492581169783913128712009765592387565387434722484176852474122270962030300218506413382034374937868504168542139577335250060286376652287176857866926369123990264056222515940210013954440747862175013986031768832094196401254440549050643378599682385634816553816188251032854290416533319807811330683190275093810773398894230039039829130384138575879140474448587248518828200123902362614460899937378310463218367005422815732070878350796501580958929705520990357278322517153315758586642586811644939151297488090860779219912153085984417579158798940614727455191186092724110336837762531842212067378203157272404196511466826226834127068118733926467635690326906605358920430531263112444776969528651562922430108805312703124637405565928648782099733479666348613557863839981827475742674088967971942485175774661731778205255843095130960703358257741907295604821593954819496939668024135989092581717022220063070629515637653705233308270812658504174788780060280048535178469409380658117945250284532000664138862251874363262694890498295311461064316785475800606464519236997198721388241132842126973049286577940413820706072002283748328529127287958317360586637800844846059443683422091608197892458983945107625671916895128152906014301949602109786610775986059373504928491065149449503008364330645183030062238192847410889219897888645377597514499660106295893904583911960148265261409668695923783376282991016227453350718595336450163074293974586640335304157834391114171785310180841972883963965573906471157723904879923717581837347015575823249959491915582102218239981059747584329162526778324424071098993806632057495996389245494605699242455324043317910668034564546225470755408169049863389906310742184895247207494141037533955038837879897532423151696328127426235684223363012295495379599346882239693606091062489631306606230595664833354977889704745656143107968842147183702347257688265597481969985428360755064004522400194966241106350433101246540106672774243623196203499367371294859622571533271173606031427614338968466546908261578127269564002089188091389476077095385465504185909071696562506647359730481496096134486481455368219307963586296749594333794667907265281002235808246480342708615910634849073312082388418652556803175906320497589860055617960908978347908367385956572495135654472)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11419032458559335565168935263008585419473724304,93547479546840284233784701888876986564194044126102,11419032458559335565155636045740993379448365978,257528208872237526721667995,93544713900518076949754959602687249424549503280094,170161873429871682745878610703145378806,93544713900518076949754966856242167112324551517177,11419370021990472294844314246186560117985125371,231605493601894013136559445573483379150501839517340173962789720857534651311103]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19667020552656211132998164664817269691016015457931592052829231175616260123277936498336916835720058324325171424190902218863556492187599086398089959674730393865722147189125633462229752966347886208966721458373444265800925887888970988746278599157965612362494587457058747728250625105282121752072227116047423356856594441768531996340750668019627838400903368406178907594054437271416739555608624689110125723739196097479316487524326202466149515237237177407802468840055877372612149671317306965669059343164383661707201322603486544487717156136891709858614962319582119065010021565327329241938800956338052382092018980144832865265963535176276422553849755357140308757785864334677380111773075376340839473063579655160432003948183178831352671034322833272064236772362038413863355260431872467296095575210748039253231852633250341260136636885780429006466183221483373477783446597080357449748085486695628037108899136956111493241226747192641460980521092685670419945209496940552682493726402910910173677660368280489007277793561687006597528694750192956578158182503169452588071494508139936127504921556822209471027562701897237442519302359160911141853868353842739731468100548453344790237849758330974557103063371484158528621689674446949755057167620022976930458482401035110116168169085507627800222454978956226317878359145199738340863785739633723586932385799508003324590781266393713151893936871767659285437395111450329988271049711685523438494411602538383061577861345946952459080986217424926957881325267883097162685027312656788381242474366839591152600920291116065197930411558956935914711386228834365323573414861564390592014318189869322325436209571702073764298971321149491278668052358849954332622315198303770560970590453975652071407084012136807556250958778255530300067224538680724766454122701130072856811503690068611712178718496269579342420781209541483954927430236790903673034448812440276469125340428844127741142027076863799773106969007260941127969754889429626311000870551246331497254008605672363677412579065176422050370200273652549918607536825439034552779888757164345663709266053352483076584766630694629252792451520602155489006934075061051476094477431638125682651942697653807079334941452805285874650926957604559679117029498014359822959041512326906117272059710680192646120624858459637284341546621776195428425276112870759761774192066342912471731104348338463906371399245339975785529624978459457250488582523978241966927292245517911754843616686244606606298111786538815924297867285391137613412168457040779991709833569096832902794394108539496533316471023014378699235583911270659054292495092771497764579214028061426303813870916715571542478818689250574678022160157068000736812501075772534129907043017678192333966645792211391028829312834538790586926550826115274458157330896243489727814349577825357518593975656479964512449619881479135778962899788022517828168307967332)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [126291913823769722112944677404126487566,309522350517454505678578982,275661653156333624854226217,166172485690399667443894345171471869226,34535493830598265840939,37192905966481294402860,6277856101159507720085612651512202684780857759500565128493,35422018535405177447726,15659882301934459951417496484357423,34978161645170424456496,15416493386689754300491601089570097,20284727257128865654763457466508594,2794063134611567057192856075077931098681754989558502226551524465031384989205931316,34535439787402737394997,170156843342771166044028761816442512709,309522350283243140362937670,696982702843813119293798148591810379392327,15659882301934312233371709236585801,2535609513880724259922824275275,51428270755444945208447394559143971010417918619888593818756434,51428270755451887608730202921213324431609648243064517269300567,51428221688648873677598993586452162964068423866451104909141340,140913827435503016839928734731982218590,10304583307029900516083011270190432,170161874024156652128461731210282313062,93547211823564356620193559360037018653254336783725,1050916911656516703857171282227282841085303,295012731564574978445976952,279812878904908067903166835543838958972,37783454024602115384701,309521760167592153471821183,11419233923001571490287479021538658849314710912,11419233923001571490287479021538658845556614529,11419233923001571490287479021538658853609678210,309522645737445873887749510,170161711725198035909091651211021133191,309522645737445874961622408,309522350283216747520435593,309513494981304264292607370,1393966072005782313200497918324012352152971,284125610047548080298370444,3644649025913052998198540936589,11419337376151301475409695853925620848147441038,93547390213171121414481422382022810158014005683599,1393966067137508825054089752701835648050576,93547211888903886196095320076061940493062059468177,1377618556631348037191182443735751471834514,11419032458559335565155636045740993379449611769,766331815698439953750185163812220100928814281641305596,28272990846017086706073053728624063062065385142548853693502814049344595455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14919420531506820100137249083480001668195594827826346479839079435538090430114930134652162782095510190602898402140234569065409163569897634016163502137366308351756428065893273701872949925574306767162279893839220006460393691728761928172070756216569794633876122869984671130220194099546835303873693120712068441507889596527564616718670362580629618003105869956809919499266647225097814254937212220938829966737787695627121175317328358904394944406686876068770660011466774956826628445850858953335059671318268665020116484161966395527597962586324832436077065078548421526599209869467085818863396765538191750775976621572506717743345473688180710191494059297425817981603375822256810521815342711380891612618375016032327768909399450045420862697391255720447823743260663286386655062059090282413689993521756236239615569892369895292417477627666297758190994277183676343684826124814427173684300530807920889595821386189138089198399275198268449230572401223673620027959121026571962563569582475524997069666325923504658457700032930405720661342337289454303743175695825774022301316761565712933797290534172368041662506730572582268512065445891129493344156804108076994210097325325919555899742711630675243360548749466445148595163720607753644469649664501193469653441337415745556571127365122474704080900182465015339675358192320824452354492928866330999461557025373971137611981140449233755609860431308527367645837605103852412325971077125867383244187680973403552046806683893192859006681299751622417198732554589854401581398844341964336584949652330053758663127834090729305496197741197666823935295175185247516354580954795500159509369282843126015871994557927037136006422110118806502404317976898574942257264307159227720187245808762368144281986564684894491161795389157688302664458029678946113372084559651090081796985690526342541523456773223933875488030275940480350215635162212647533921631248681549281281093281008083043605627298458479620748043821170490960744006682807207811178776223068641698559685229129995456430399332450229562149232701168035943956634680136677079340644746862980571190623890922096069511741306205613494956192947769670471414503082087928199925931811749662091724208156471190957107999914657277079853468879158211214454292070972966754306238824434770015152811562797213594598167386399332231475065688403511491020987743159694087828108137395665631974661585088597479646669616443203249015938622161153517407759978585982203942989969931969317162381909774240082463133348784218817920526663987605759258413752564123562415646468769029507808229156189137072641624567459816781175492769841026577158140403561177623106165498736538300506775253652498513678910356424657955540578678871464225029241537760597153809965942231520478844539144737850268858425547238328069485143396959682805609078167738728682531844296064950394663794015060103046229018455590958668205260798700004133694266385626644830506863440026347337821105792039954728867489084797779032118182831791341570127358000922475170973533464031329268661361152408054294821931994970132495194518607003625374196022386964128683387552888394941892470690590271112924446625902185992660522796453576)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1257883702847082989287178282766,11419359132954730824812274049657652075377895358,309521760131561158234908612,2535592580064145896618318931926,1393964737909513040138217047077321384044526,93544713900518076949873821195766509049952404416495,11419141352239901424196866858666562914272847859,93544713900518076949873821195323985387950374823925,11419337386788614451940479583725704714811877367,309521760077478384851757049,11419233923001571490287479021538658823813113852,11419337390773377386031483790332134575975081982,11151717557360858507445387344114253929752340479]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14799358506468079733215298127561282983058784185312931302482075912944666883814491645148775452029181652229140024586420081048920976583086377839572069460935205078786980207103866291248888529036229864613828068622635152592187834398748025252237327563358190346918692089755935831344613732989584436886969761296061017892036631445769841770330758601189721018606210287457342187546069685538419375139678808379304587919323320412651196853854420329550480033761816040285339457695876426675186628901817849674288333811718676149027169405404765758042858824223417638648034285405368776565071964748486573899361840889448738058177857703061049729640126066839816998550363872282143701682018063048116386662215757599208274230589254001141262247424840062405578456586585749238424500939338711849514460347691061465832823587536211056601782691222053665931183289356707566995727707167946408910219681000711127067563798282521304470458585055570852479050504656092507324641846696981092301970636527623573937484369804127738838439659194842718887822429148967637436765155451733090968840902045470961330255944779232349308629283448153021108194829858630628923048871269092267022082661200093137824192829743853776202254996926125478186740879680395192714842693954144103454212273575146335647533333671807718111981829517106783948105697735833531946280631940143576589938289266812227277558619647023084373238518676614316961076961427463551131181868788442649090256287579766989507834684408676020141452000050906233915614388073594564795964118979870756046842440268180502981600839336367634821884694403943367630842250623670834772070207737020854400078370181098130501198897039277092555906263400593833889088668244465662839803633739290737536750038278279427812743568256406305669171955087507440009336959673558478767558366734334623083821741683458022108373539519552861060138416548722775839546049798838048191516911220585226294365810708498624002896290920641694165444607586380263652704595588400218589950807110557575449862253308014793948833682315549296798653142551223464708769284862124103978436003985229497122221763425256264826389043831486953032804784558960206622291384659915727569791362137147841527372775830687212008705178650175514219824117714303128276730189475631316432832116693235168872299124396102237599541454013785441975393779905790141864766481281490213395223617855795088763014219414601561278500069755894435932868506933378556651774630160839213798739235695074779950316590090601877963060014421146488784867047609633401878017866236125782466214987675716418876572777180714198113585166790275609421332618025735144726975164271491959371939093792118123419168729522971975741922590624519073846374760746372391218859095394455025933941046603580439641085952456132942478209597499243761776693859421052529828002645577569940202407052894971629921012738300642410938170418452753632791961367352828417989230882745909996466930958675889373927956016227969137064347411954368551489716758305077613516)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1393938153349597341820758988950514286635029,20771653682734361564889142489163882,170161386652041195105770417172558522526,1911606726310340835602896300196,1393924860663981392232093320886586067822771,1393924860826250577418209689494418028406966,6277856101158258774905332241492252079265627277932031813815,34979134528229899413688,170156843342771166043812463661280569530,93547390294867470879272077814118912363738751740103,170156843342771166043812494447606147277,25680462072491843954909,1393924860663981392232536042770743376128279,1393924860663981392230912278974075640391962,11419032458559335565170144926878183947939260700,1393924860663981392231798173069367645219101,93545828965001257773242228214413851431714646567198,93545962769472448956981077428723487321883682449697,93546721212617165192081392406788140026512329320739,93546765797750080427768474798063201544982727633197,11419032458559335565155630879157281741285533999,11419032458559335565155630879769865849950087472,11419032458559335565155619810822591738186017074,766318296273044086372392371564019386884287775625488693,28272869427514355994837822189504724414618810914980846893480485598049904950,11419032458559335565170145074452127741522651447,10617895425415151054793000596142028211268414187286888393113,2535534551182082527849051892123,6277838122129510479458368670832254907848267807573757307298,93544713911407777629890025629452601004975004756390,11419353725655649629874932570662132987515021740,93544713911407777629880112437731382688414508394931,93547345415676087164780906981873008933915149117947,6277856101158303376395729302738535146421825253870259841535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 32347504799049774646729223510733205983986273922207149833410801434571439811569067222183387929089487175747367729874440918732082137351865237567740544779504427047728741062316008697176269342668727171142957220322799778473942160790324924997028831076534470358441591845300036903278268942313431964762918618488904219404683833834997076914951980999115679397485307468669427439381109563075795572460029755873482966782055585205327091065889280535057090047162595201857948394163930742676112791896787816301041414017384709731474840529597879846709648114914432164679960182842528357168590790923219821560092432068524800544013561209354002880121838596950487141041692712145114265000654984686895812909265320831106377408082017282699839460795499536604339247067307189371065244869046628773306658259549621472268611934379933820417666380062065745923467796725558685006766630551880980845292358740571897418312237271987556085570594244728436440540350131790793756283647721967378749448504755689654167502283186902097553138207210770670041949433432010929384390791248841943169065156571553143587005102722290841718422696431483489813900810319217400698674309294751870047685603281337610529184850629238531594395736012049125325596591673683358214068837675972095251815599497683066152537487199974727336237745886193870079553795805396860743952582229343417165442116598831708153604523021071743038734872518053492502267501732742792682601532541151735112099290839194659928708409807070999080338591210047555955386336174619841007996889471572315375529600641220107122440494711305145594966822962030339762412212042678918900929381682340398214408781562637927039262699010391149514559730582030068288127968260214653790720260742610849431203917061195815073817694926414757715700290107235652410726764991242007674391618271325343612636858202140542183747016885886399660353065183729885081690682971560575244977234990960750448135674804651979082006094101410943925961096263696224553642658865714700283575068722801253844653745345369259690553140121911674661407066080295538706274800986598468945273151106089227493953596989349581879642356859438925110036602464786789455878252337480011402669058118464471420728601485216148852963499416308552042447903420158360880190836089064498292531685202363642037110199522409561959407484800413667435801229252749636126422378580476857796216488247210986574626832618428574889435576695423489915935114022481536756423423207642363300749131103818717243180039290824021562895297299467620915044049362766369065534983535207030490745348087471206764302189775569468316584082277098481145005027907589292764162210529784033291762333849073895288890002722218827511414439521425676520701271597821092372136934253408013553748137758559897648289594076047121873000117123613926265041383030174293941726591288735334563515602152255460672692061590272747389394087893154638168603278658466686178005034585798071580148233537050535005447224627106970157009026699909133564413343591702552772501712294570216918938188511235752012841313161661793205207410230998741209152422878268111892154250179292176051556942021023472197147032174801652920443138236079807280541191363155609941501259275380266442324497969785187979328349106453297557198538832508308418588338935242762701171363964153079203133397968774182332361337725245191973530210625875687865510482446260403838393286785864786368584372564103635150698329896770195528106436)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20771099040865620854957560024181391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 144 s13 10752 (Replay.Compact.unpack 144 10752 56500100168012832411269340383350361266247296998361031376738264093110737327497970851788877883873935755252971903444170417706221903927678529262495636293467657345322867967606153967929330130314202517818688078367332880494254912388161506314917239021218520375502958266950731992792621979815080350422458783142002794872206576976410687856627440932818083225380968663336892464524129754258396804896615562483835037509291859687069532515749445168223588307001737470391354779167414577455560341286684295133724982522677654465919903653413601819038958814284013880971070330153703828004827131438778645975457097128325674294843872039279531213605604602401418089621899293041595016828488776567675361084315273957422498620767940423146963999018479230942893020033671545363248514594364087689014997121964417175126712448567855376752926241552429159698285712929497821)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436725927479769536126840329666985452422377751235358632181760 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 10895
  rw [show get s14 10895 = 115792089237316195436725927479769536126840329666985452422377751235358632181760 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436725927479769536126840329666985452422377751235358632181760 : Nat).testBit i → i=45 ∨ i=52 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436725927479769536126840329666985452422377751235358632181760 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436725927479769536126840329666985452422377751235358632181760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436725927479769536126840329666985452422377751235358632181760 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
