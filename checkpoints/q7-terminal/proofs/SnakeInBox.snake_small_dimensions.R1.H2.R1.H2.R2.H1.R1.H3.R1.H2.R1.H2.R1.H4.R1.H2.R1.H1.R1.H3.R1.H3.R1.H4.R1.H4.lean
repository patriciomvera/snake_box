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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112710479126669)) (.fork (leaf 7527046280383705464964) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44533509398537) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (leaf 88520417976457))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 45631141994499) (leaf 28039358603267)))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 116008477155459)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)))) (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490))))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 102814874558611) (.fork (leaf 120409073885339) (leaf 102815008776339)))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51129505521677)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 52229017165839) (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (.fork (leaf 122606352326811) (leaf 88521357582479)) (.fork (leaf 122606352326807) (.fork (leaf 122606218076311) (leaf 122608365592719))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793625)))))) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (leaf 88521357631641) (leaf 106113677910173)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123705863938201)))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (.fork (leaf 1351717) (leaf 29140078338083))))) (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100616656707747)) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (.fork (leaf 1384489) (leaf 97318121824421)))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716705222823) (.fork (leaf 97318121824393) (leaf 128104984289447)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (.fork (leaf 102816082665643) (leaf 102816082649251)))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 26941055131661)))))) (.fork (.fork (.fork (.fork (leaf 59926403964941) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577771) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060971) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 131403519221927)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 97318524526737)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (.fork (leaf 106114751766697) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (.fork (leaf 132504104607889) (leaf 1466419)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339638579221) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 135802102669479) (.fork (leaf 100617327796375) (leaf 105015642742935)))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 66524279119897) (leaf 94300641436780481776779288))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 105015911211163) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 7181295691)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132727140427) (leaf 51132458688581)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 62128917192721)) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8855446076609906966672)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 51133264076869) (leaf 48933972254741))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583)))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 51133398294557)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179345) (leaf 123709890961569)))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443)))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 1876069)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681061)) (.fork (leaf 130307766132901) (.fork (leaf 134706081079461) (leaf 130307497435301))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642313) (leaf 66527500509225)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 9150666052579048063176) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979)))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485231) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 70926084186217)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 132507057856689))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))) (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621139049) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 136904835801273)))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))))) (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3358995) (leaf 3490067)))) (.fork (.fork (leaf 3277077) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3490073)))))) (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3391773) (leaf 3440925)))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159))))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3326247) (leaf 3375405)))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3506477) (leaf 3522861)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3178809) (leaf 3350935)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))) (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))) (.fork (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3375445))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3359063)))) (.fork (.fork (leaf 3408215) (leaf 3178841)) (.fork (leaf 3359067) (.fork (leaf 3342685) (leaf 3244383)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3309923))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3408231) (leaf 3178857)))) (.fork (.fork (leaf 3309929) (leaf 3359083)) (.fork (leaf 3457387) (.fork (leaf 3285391) (leaf 3375473)))))) (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))) (.fork (.fork (leaf 3424627) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (leaf 9663807495) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10469212167) (leaf 10470088732)))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336))))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816)))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))) (.fork (.fork (leaf 95667980976156) (leaf 10469629980)) (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156)))))) (.fork (.fork (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556)))) (.fork (.fork (leaf 95668115193886) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [3, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 6, 46] (by decide)),⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [20, 30, 6] (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 18, 58] (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [58, 63, 51] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 0 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 1 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 45 5 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 50 1 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,46182978195470,81369497767951,151742536912912,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,362878838411286,433247582588951,433251877556248,59379265671195,182524567982108,112157434417181,332092513292318,340888606314527,393665164447776,464033908625441,340889143185442,393666775060515,464035519238180,94567933251621,94568470122534,367281180872743,376077273894952,376077810765865,393671070552106,19596021803,23354118188,27649085485,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,178140481753145,195732667797562,230917039886395,160547220000828,230919187501117,230921334984766,230917037920319,459649822396480,477242008440897,512426380529730,442056560644163,477244156055620,512428528144453,459649820430406,512430675628103,477242006474824,512426378563657,24430153802,28725186635,398961164933269543421546573,55572861006,58794086479,63089053776,55033827409,58794152018,63089119315,63089512532,63086891093,34536232497912903700567,204530908565592,204529834561625,169343313154138,239718501879899,459650896138332,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,56109797484,59867893870,64162861168,55570829426,32174977212080062009459,208931102888052,477245766996085,490440443531382,543217001664631,477245765030008,472846644777081,543218612277370,490439904563323,543216462696572,204533591281789,490441517404286,486042931925119,490440978436224,481642737930369,552013629591682,427975384820241810414702723,244119770468484,525629111111813,543221297156230,512434432610439,525628574109832,543222907768969,525628572143754,525630184984715,521231601340556,552018464051341,521231599505550,552019000922255,525629646016656,516831405510801,552017925083282,31947657363,33021399188,31410196629,31409672342,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26577834143,26576785568,22281818273,3664450022650534889795930886306,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,274910391472307,266113224183988,266113223659701,266113222611126,274909317206199,274909316681912,274909315633337,257312835670202,257312834621627,257308539654332,556419732115645,547622564827326,547622564303039,547622563254464,556418657849537,556418657325250,556418656276675,538822176313540,538822175264965,538817880297670,279308438048967,266113761120456,266113760596169,279307900653770,279307900129483,560817778692300,547623101763789,547623101239502,547623100190927,560817240772817,560817239724242,543220758712531,543216463745236,279309511921877,274910928015574,274910927491287,279308974526680,279308974002393,560818852565210,556420268658907,556420268134620,556420267086045,560818315170014,560818314645727,560818313597152,552017925607649,552013630640354,2317670402008554928474522783977,3723878398533908715133967536363,290175846307156131593326829,33946116849130403926256,35421892403824187412723,295012731564574974149791989,2476109802223759500190707257590,2476109802223759511185823535352,309522645737434884140306681,295005647204103767823323388,3367337155829698736959615799549,1851340786573205404646491160354512563736830,251482546378130106297258240,30506011840789485172599468301488385,311907879299243541086212355,23909610725211147211012,2416152838,4026765576,6174249225,10469216522,36780085516,38390698254,40538181904,44833149202,3490025748,4026896662,7248122136,11543089434,37853958428,38390829342,41612054816,45907022114,129756600832291,116561923903780,116561923379493,402469848453414,411265941475623,398071264547112,398071264022825,411266478346538,402469311058219,402469310533932,411265404080429,411265403556142,391704363136410020340699439,391706724319651455163306288,31289353326164871090481,33650536567599693697330,394124871286943072905269555,33945864629959086248244,191337842970933,200133935993142,186939257491767,472847183614264,481643276636473,468448598135098,481642737668411,226526510551356,235322603573565,222127925072190,235323140444479,508035851194688,516831944216897,503637265715522,2525699939344351588937154498883,2525699939344351588937154597188,101210296646,3050428136091370625695794991431,37635807919851809476937,305892768649057683332469067,257527913381994995692802381,2079965361398734984301899256143,111947714896,110876397905,114094936402,4209126706414113260082641113427,473913975381508598435877204,494455678061052546466845014,2297839181240535331792960917847,24339961177119318538449310005236057,3644784427818549221701916823898,2535534551182010454857556201819,3723878398829110705291095970140,22068380863841420033864592079065437,2535592586705838546643873730911,295012731600610359648588129,2060145022143449308805405741410,2476152119350389026210031047012,2139382855178826834701491671397,113021456742,82956423527,116241895784,1911609144309427916660282003818,102822875499,696982703006230876627884922821027457634671,1911609144309409902263651832177,301056917940763964056211827,24989077512599129068293972283920756,2416744296976998214624686018934,251485055297462513474867577,85080409585215455019622469322819801472,291385511383846930658562434,36750364204313750999428,20771653705709708026163038458679685,85080409585223917500413821525277938054,278084965896596592349352328,302267613945190947773813129,2387025268239992790898769662347,3268312835528038054057002471821,102823137679,2416750342639168027681126224273,102286266770,113023685011,2436495720376259463441191375252,297423793991242605182685589,309521760167592166357209494,28042366043830084112792,229723062631056051436032409,30551231273664879989151,2535609505025548435034754519456,478750269027835068952154529,484784271504135513069195683,2535534550296548724926894313892,2535534551181992440463342178725,102285480359,696981374102783342633197795423551758406057,3819501137640591787,2535592580064181918814509732268,101211738542,3773396000105323967912179667375,37783490022612003590578,2535609512110016986025940718006,2535602251470738818255721337271,301050571450086497807700408,308304126367774272855937465,2525627403204806843238224007610,2198811231504886504404969623995,113022505404,102285087165,27747218134252147839423,2535609513438380717716632736192,37783417958417406104002,3783299521305122794240196153795,2535592580064073812629827588551,470287788290532664729211339,2535534551182010452662828405196,105505984973,20771653705709708188292620749050320,470277161668759962972721618,67797605706495997883648211980384342486,309522645683378482124132823,309522645683378482929439192,299846663739403247293075929,309522645683343298557350363,2535602259293131225968621687260,2139382857244862184151906390493,102283776478,233348806820012627285971423,28484961770008722477537,2416744297419774144189433156066,20771653687573164220604610439746020,309521760131563359674536421,2535534551181848309879687385574,233350725533615477018628584,696981374102704108421036125896660724355562,27009186215327559356907,105505788396,3723877189608053071708579172846,309521760077484981921518064,309521760077451992008266225,170161387157184808187556202357419348470,309522645521242299274334712,461828407236833154376339963,85080896432399607344244718279998706173,3763492480381354750471275680254,2525699939196705578756392948223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 29435142006494429676037295744310410842516006927366773223312500059548241195892530568789880300292693903299567159728452352637576698719927537743850406608745668166302764711698992744953973880096473943559772497932714892514634867819405852293838889372744534677630949538423793045505687129393407748338003865459591270148039480503376449556325728587177649266697884333436885652717023123535380176942059893272220618505326722205330163518575127640770926423178756199113689117599859941000787583918903634227500054745715070162354803178364504012549061441180256273475183159929755454051815521190658549617910002535095894961419728040206718165099659501278737906957763994583395192240801866211380745627979946259160028245679182817484109229232054476185185361402871779407480622896753693587007718180377983121118960295872982477515399873756452111637400231718875020573556817279235606382628347492136059104017772928884119895939878999621581643250490543348942247469878461151077926992978202223962455619586838984883986279940802176219168634625400693706740743731024323718278423433074903050172424021141301418154830452136852657730667330146298983622470347968264127491685047388831091608753583966299554133217879260859716531299760773077668357734573726125257296576731289925282708081695284453952206537702752556686983800850455282314043226748911389947980451557336779229931497872056523875209601192850260769959125267510036527053406009748581349488524254416951973133299588477371210242122929208463487125298730523870001292903977524514597354645671019551802920279042111114906790652733061487087163963028737682897749644604577187199148642467531450406744018180674079701107760446974021238344942368386226943025037559448584060663854237566466387955310389457620330257061855903254473094149317535753910052808477623615183469005881964930626247108419878604834252325030396067828150696635562665792378119159010000750463262033446791604000768775333640220868238753769406316184734080206932270136991356212655553012001970128310710830149053487540390607028281341069749566450654571913370128770251233520027651509104485263789748295875861596633005597438076803813300144914828906510617994483967413021891446655620991033700929945769738951132128976083665121490667061762029456127292259514711924475589051200983383313305426392026354585089666642679749132405533056350233636311823074018570361509798206541341892531838463075847521589237598543148446629255848713437922549093251349691942100980200648648417845011548710719145698278241587595600919143642256262254165278444687807413687231233784561627793543214438478375221521619189791036210620250451347777130575914922023030700058032582006802947942148405432106148465989394764266171999694049256773272350821893233086507409525987505429790443612212596178411011293417104371748099041695501712368886395060057950353329827925879242295558088224324170123486231782456246296434239149936712594764308109901983963349355362649309511225090046275893551972971585228521043605738307619857906615829613268168438836654445653873943972125485319029287835112849841876040152381223008795919486909992823881757321895982947548392302078068197229531219408646660845450072535801317273415309041780363889285886364294369403556085188339221069851007597945987244068337069340309106514414076504252530437653528525825568728769877955575454416760731672466909926611686148638407896189759619034570353408918297256254376149421839785681592694680471382509559750456871317806984527517971000814478241861238677960201854718039397132833025678795361740582159994368497006359230380017320022101986198901635462488603720571303745491877488850886835662226183968395221822504028644951755767416307272390182855705915543964189425315691120661868158816213572257602494173816429156251884580019373766700045795085723726137055281429159633813024673151366949839516897796361453808225411259243431433035828687494729501604454065853353999772531769768825885533914223742474942327842356393804585220571719216086750594320593089787338220695568147562465121075107037437536058589875770844049483268988450930450061412837100760519623330871756764325568797227791424788943924298405064193578978071493316179483508665703211965140732879016454084119765522515961805891093456310975685719296477608227910204003721459620070483357918939540846776308098883215051473604886060222829082782975400053454398759371306559009308778054986162174922882025258025929400403912230610015106809613033408988458644841722838078132338308474612642197462248021340279840887543361652272868098050)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309522645521242297663721987,10304702164991478401066422056653316,111948763653,94768894470,301056475002715806500065801,2386991415808016151483427197452,2535602251470738833650763174413,10304702166201142054406405964435985,37783526058004213338644,102286004758,3773395998924588214412358717975,37192671763905632932377,111950074394,4129922732009881355041239863835,102284038685,309522645737421677652578846,2416724951802412891149093212703,2535534550296548722723844035104,2535602259293131203978389131809,284130628156466261864092194,159526589476767630189809071028414845475,3525797111177821447951515521572,37634727005355653272101,4169529558678970041954773570089,114095002154,305886717522469175008498220,295012731672674566863458862,3723878399419406515654096589359,2357267556681259363553881133616,1881880445346907620353327534641,101211345458,308304126367774272855413299,309522645665377284733538868,2218609808767145331504047919670,302259054529800367040696889,2535609513438380752900200043067,297430878405763610013012540,3050428136091370625695795515965,3773381483992360453135567819326,309522645611285703714247231,309522645665335495506235970,2535609513438380695726400180803,2535609513438380695724521132612,24339961177118580650671964993720901,2436495720376259463441191572038,2466273982050450724810612576839,36749283289814641971786,302259202175839138057359948,309522645611292299977790030,308303240906033336071000655,309522645683349892941976144,3763492480381408740881655829073,3733781915305984538622387294802,2535609513438380717717438042707,309522645593277903078920789,101212262999,3654553756333927461526159757912,29856974740725743986936139547644505,696982703330798953933988280747377105998430,2060145021258005580073207796319,30551285336651353068131,309521759789234812412007015,5397395638355251557166957296275062692178432616,305891440483471141030761069,4159629665732441675994727584366,308312391481982579375968879,309521759915355386745229936,99062551153,4120019211105230444888229417586,301058836456195225305223795,301058836456188620449813108,4594126867935236728,24989077542822864908519858592584313,70456386216624323759461067773664432765,250276129730064859008012927,23041728506159402222755218484400770,111946928771,372358007887384040822149765,2535602259293131199580342620806,115170382475,2436495720376259463445487063692,297423351269384840449135246,461828554846790351815905936,3367340786149004507199608328849,3050356800613450082208637424275,24339961177118580614623374885819028,30992789678531565930422283925426837,3783298311641415349487571767958,23041411585044945912668983036088983,30992789678531565876414272769594008,30992789678531565930457468298039961,30830520495764186554687255288386203,1938453072505124126963317885601132298506915,8730016586168116809915605981135080653625256818790825366194,138854074883808606596056660555745711186356514755257,30506011840789780536677421177148091,479948568225676996370371261,301058541254246842370396864,297423793991242607867564738,24989077512599129068293976579412679,479958604479581744309408457,400169500385016218778800842,70457359891139638563532955323616924365,110873776846,115168023247,30830520495764186410572067213316819,116242682580,3773381483992360453135567295191,3060338910847023991884305273560,23204007592447390939370031166296793,1911609144309554032844085170909,30551285376200750273248,2832560357779561272978568680163,504130922225378620865123045,2535602258554594675168554423019,1938453072505124126963317885607733932200684,2535592580064145896618318926578,696982703574227489305465605738508566008588,30830530399284500837764636974945062,2069054381149924479160080175715860891472679,28558900509164714169720504127623976,308312981777792938081489746,1911609144309572047243131654997,2535602251470738844647758500694,302259497341767518455141207,2535607095586705433272448357212,93547256288920537236841419215902434805600738513757,2535534551182082527850931721054,24502240263406274219370601326875495,93547256288920537236841419215902434735231994336115,30911660023188307938907181638259574,2535602251470738844647759025015,3783299521304960605267365434233,93547390327543219627583390562551147162532045951908,6277850113385827622745420363929131422087374370551195145181,114097165278,2535573239317157325638770267107,3733780710070000138491606799332,115168154597,2047375332365407694500056957029573159162854,4129908222390964493305439720424,4129879201086446822857483097066,1911609144309409902262846526443,250276129802173036222518252,1257898213499594034883698889711,195868859424670205243167728,227305210955793596409877489,3723877189608053071699988222962,27585315141253940271372237661836276,101209379829,276871759909884336914338807,2773151319101256880726643184632,15659902110184014156994529186321401,1393944136092711124296975681362685714207743]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 28631752834421550071058460254775019465308245221541666947464130492748273988404503997134072001526352180341206788475466928067375093094944189893682410245774925145237240568730257611159742689589869793706340104563471881024834029337124292606068910255288414484612318955433914191775914000267498208435085307154322270105124713945862913910358382022883574873483121897369861732810217081687657844726029587012994675248914540219989782968220688073784259356719748957016411231407775119877315184041809993951144732106159043200422783339468738850341916853013733572473741499909208830518618265159903478703202781878108466125227609656576900852928052868325432521781070151841052479155413262124516245778557756891931685881097182898261756110437076976171147706158903359910294169120320867330512308038251207955411410759496144278646277828836385095350633734037135671719131109869789878642358884870622658415108673504860343569033997192496866094768338119844737751099561945976072574581849018823517156722600228215008459662673016102056785428381044101318099463129844008801063371365502574191216723509161651362573821228947269639497439677203764040710643483261264662148635514964919064447708538872336456686624244993141538518934120748955050704969270736249741057041294528374770442543440004611784890937330087814790343944504145114263714751379160135328987188354885663695156191198178343402421906272778086707833379646883387428548165252301761911219874531695846039329673351033746978984197352167322563791695226938405454625149433297153942604756921605939335420836431409433057719930645105795297866093813739432907385191649132437003308493939665009510859794589256528556910320874901943445370278603407947846023246541311735887170277257603612608077322598966307017887850239077595412442579221640116797952641480826454092395807349483636513590888907069872564570828584201829453755773128932926736821731042532728336646851900009671007813906701481602403335505806955622967687163633412863603002106884832306729429727196306823292751658550246517953210383301238133446214758159487898498261247921605068377371169617510333708888915088527522761215258361572368914737588864341746391120098480249192474503768619226354475585678081348142846930285952670604440410492848168860771281853622866581834245925640713121822165557812293095706053201650427372819138339906902606422418896319609871416754215957308166684870706730445840111794981518179327741781532451758066627567388394085023572201987087865560287783281784345010048689804980785913117221029927119040674017798451255791440579852480746721856158048688051002311616285056981124490431621431061334720155998192617999328838563862361073214414526901337994733856903212522003299178507182207821533938786181281259549466594772080864827671227295899465900225396380639185652779361519383561815720707531899414204518087255133251323175242079551432055498107073833956072719895359074658212390386428546720828630492671619405590214339028094802433597325887195967648757228127363148910406251272438836749357486538742851379304617697500070782538541389425605307868077354745839260210460545818051075646627151662442541417580995503114501803349764408128577927886194585380613848029881216951814481429854444134405717056574393419182806599919683154968318424774660781737301205631443885774511008965930998254608960918032618032969047849726535844632751123717591347955747648136480101037588330441544238552715844599421215452963455391861135804789659596743865350602802872519205183090428810912277383994366643422376)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535573237251068093547833955445,11419108685132677014103163381876415507520198056,30830530399284500837703066202314153,3723878398533908688737902826923,1911606725867618993227567109548,309522350517419321306486191,28558900489821458297999871284516275,2535602251470738844641315821005,459410555597551108461860302,309522055369566930322855375,3763492480676610742045980366288,139950200883119087095016925895965993575155710203346,6277721389070778187070882886095235948534131735500405773783,11419108685132677014105583300307598952877168089,11419359142259732453407114653676068558811338217,28558900509164714133691705498047979,2535573241531253194586615420396,46773628245191492450114830591204771768166328309234,102283253235,3773352469772257303686535321076,3773352469772257303688145933813,85080734143396498347589266646191609338,2050262055486975452093052622335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 53310252319590430236357099727533089831657313203666995157434163958469948599023047236998133115997711119542695549152032201649714479370617339190899040362894117185827611145303332908444699442117602599654024327935353994742380073730795738442982401783084234449632131237296017980486719003487113444588708895960002784562481669167190759497060605812889516378939702179425430294244593705406988446223823315497959074670944301159070921156914011769611153207961036179939786490372407460710017256013241132969359510693873471055903209475520649036817494812803312705575148202295235575673969181339070257665977076280824390245379705395046042300551194312174894873657887805467038772201965016378161497249619930047742108457626102216919388979804790411531155980596627459718079477843429150440347247883460035284881368369462472882505227496242887366765427693660935489806759321850169306102924520520436785440942332786550941889481960593425884165004378420589732457965763583297446779187083629604968274589151892842209800256202776369540018990616721993929676710050023719503995637995299547175167259051820000727998659841553629549557888704831941383694058120068545840695472192820242752259026940720358918342068199991519617310759400090410401826536190247424078643565594893324072549852479675186231643391641097260579396111216284602575992985132040075372306604059630271052617086499261281043265136877178306948665705927733927906440478461318764351701225864772193681338535440035538451162004668685513292420121387523262584549271076351127278713752847698613190678591325591669857242538015518653478479887447475017173691547836916892381027114979980534908220444170642389608294910389392372047748231460512106094597242614855353691354973992100015776590174678199449831936924448803080580375956103520925970123797529161192576048846251440172125633788727575196069167129786308082102993611924062603350138948592464184497397905487717235190402565159906987149556849125975054309462518498438011709110570804527174913834680332821658807488354932331213651316061579298802066217454012322579932395799740436486889818075241701168603537737826392798329767670440789424402303843571286022804383033579582392699501503777888136618357354282768226868098632179980542132041727148221049214556344792218376045351296189326740518805624642201243798180407069642175602230122478607654667185094213475059089729497518737259850219200802273914066492736134463260093929483457262205671921603441570701059211934082359669906537494066427074901056110884227608398694239040741814796088665461364105401349082410291494211328247339601812741470484329527743490831042646840147511024343967831719403446850262968735322227960269649094379938561386892065301417211821824928952356802384344772474935692276611571612703826536413883641877675933010895529747712441462251409935871862964711183320405378500858544767782874381616613721135999747608615515197518561654342420311309170867347338989068539060026085068042665967268429472902099926417150026582739521)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2436495720376259463445486868107,115169990323,3773381488715303467134850045621,5709671416650001142840271284790201343992960755,170157979207227781625139167614924658421,30506011840789780536692826153064182,1911609144309572047242594391799,3367345621852282965716307154680,301050571432061101766022905,3763492480381408725488492254971,111947454205,309521760167611944681117439,3763492480381408776077034002176,301050571450086497807177473,2476177510334501825987165656834,114094020355,113020540676,110873253637,302259497341767517918795526,305885979634683029876971273,24339961177119318538449306784012043,2535602258997712979467032631052,461828554846790343225612045,249922448552422044946299815446302037777,1822468994867658184605565196050,305886274800611405442914067,372366714822651027402135317,309522645737434884140308246,116241766167,30506011840787714231125196656088856,5397335743342004957008384139956039195459458841,36749283289818937464604,23041728506159402222755220095014685,67797605706496000835523644320311875361,309522350535497500080346914,305893801864919384413312804,2535534550886718419098844043045,34831632655246777521959,3050424501049698372594478257961,766338759124834723619528287694914220079271687679809324,696981373615926283982748220930853237167918,111949289263,2416744296976998214634350712624,2535573241236033231813224601400,3733767407458171298338078070585,285340734711801393967175483,287123632921345234632269049637967238974,189424401348636873194902144500269455172,680645824944624516937202231289189549872973,301057360662648111433389902,2436545287220325404174139561807,23204334447303388507430738125690704,3733733552221550857218802980689,489630011036498777707059028,3723878399124258614864468776791,32470161148251430590297,454574999821002989960435549,29856974723800339718409370964760414,37192743583977506772832,275668146031837441188992866,3783299521304906568672933287779,696981374102783361978372380764608531011429,116241962855,101209577320,29938104371886057809117016161916783,114096772978,2436495720376259463439580764019,19959772940113096557003625862895477,23909826915584906827639,302267467254038449236809593,29856974733472189105270564448540538,33649779844097590302588,85080409535713575534448343484636206973,35420667275173707650943,36601258895891119216513,23909718829193849739139,2476109802223759500190170060676,2505820363166608626787749042053,166172485690399667443894345174160054152,34684040540910610683786,33059484033738884519820,288967363785980987213879182,3773371812585659403318149388180,2476113429001218344082526771093,3654553752791684163433583875992,4540129834176255898,23909772878986988361627,32321614270791040505757,3763491271455481050852513191839,696982703574187872805471228394173193688993,304684727102000548824913827,15416493386690639906371913330038695,297431911243254763545630632,2436488466673677744489534003113,37191554706249824999339,34240472037204135483309,3793203037191682791817545258928,3773395996563116707419159271345,3763492480676610709047746140082,32026394321216353146804,37486702611429177890742,470287197922664710911760312,459410703171527897864083386,10304702164986902995967419068749756,680637185043761743939122031412482794526653,304684728561435151883966398,33060384698677232179136,252571493783271832245303238704474363843,1911609144309572045044376442820,1911606726310358863196350617541,128285755817447095922408494180034877384,304684728561435138729613257,766338759169392657873623653853451352531635883564505034,28558900523671824005096054224492491,93546542724971191832351791923592656950440867829708,766340585734234347198013033335455388845625502728624077,766340585778863060184427954695603895359516767197501390,766340586492574032118621459460703768027443416278669263,766340586492574032115619613320552233111933652657674192,766340586492574029457163621750720487304319532096985041,766340586447945316470748700390571980790428267628107730,766335471192214658310534987493657473799859471864207315,93547211905215507546369915210400846626709843646420,93547479514157889913847613639020118407047915411413,93546364297228873648435028144444693264999000741846,766335470523056172128451929646007562492580229222406103,766329624471954365426126505699210016722978083234551768,766335836299987815430719419360032980309634065714550745,766338759303262477236555826729698412875673377579636698,766340585778863062844587718190953469265604209100101595,6277847120231589531546727986482050370057717263870000011228,766335470523056172127883972658294227937817167626934237,766331816456774182851483044608905619123559485563901918,6277847114750155439496808059087623505087737853214530639839,6277847120231589580542736119453842683103347044301898422240,93546855017078385462079929234222898837631631005667,766338759169392671166309269803041198863252778906982373,3763492480381408751883483224039,30108185147923100735464,32173968282603196323817,34535439789602838222826,31583672463447323908075,29517529023204852635628,30108185121534821668845,30108185147923906336750,309522645737445879256586223,36750039967126250625008,36750112020318482077681,31436639013189729228786,766340221607639509043345089421122580200936898012026867,302259202175839138057459700,406215605132538870822868981,340930363831959589640280054,423142632912737698654918647,423138205676134613663029240,285340291935918021595535353,233350725623694065024931834,272040779628476411782600699,308303831273901288814712828,253902021312832249476519933,297422908529495076428683262,308303240906033340366493695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 586394133790762026378369409123482035353528790872938997743375129347092758463574183002797094674207993535298078347948071930436102348181768664026187149150872705301970383853635374192729321141628613905744525742653323941269071168563500963684402289322256018162946962111475880599886195160444524367371563030677054054007092546232714640685819198674774887147819708918075878516979137102352237169160445292252000465150127089801056881228489020012526580600336006041494403903328214668331793689808066092325403307854843151203682166285696660745335869395795143603561018060323012493715658301050787247430951614554016256650225625145986973773248907821421768323081098120875673427243417892619401369941344780009797104387950772438840630084240825824386494647811078721782836199884645140862370755220551585961560374749636314459984587438169461451505275130091521294760592021631582699184480333345098271771311289507633586100886790311675091438003456985371853615274854215781494887394877034997300227526755379492736613008335785162378659961438215118550398249259963914168295867204401563870592326583462983003718881854349680915295250253980245584397261185180633113469536352590900573479243781651299643390764021103203114889130888517661749355827423417524506150600288828094029375761780805792843062323468445874431039532365099990500111420227178757474058252058444446901266869037958145274786382664245029960660781290023269294931956823949063213668577281929595351574961805680078418030271508084346564231932422065810490079169005322860722787127115956737418121438452651280443927706681112253166114424948292568524963127412295672977755723091916807223450549564832315698176400553439465757563045445399344724070835973123750792643875341010197435974268893802493870100602881008257502268324823464891380116999472195218832003361272886399574927883000143074650435494235335062546385923576166820947759779814490699079182891808351005210563631048873933276919795194857630545113052427377417047588883549442288607452244667756021879190898886253914757308710856323374810368965694922089200739552342972703173921346318988942373964857456490514109918351357873697044541193468437377857770924309090934393443383814022953695353358917190098005615176742626216806140908965290713009749960845210975628326625894462242312605707129792165019521987392475798067134466190511098263071471166037422938383322103762727990964130947212310618113825846579337193333344820680800034266499236191263455374735027708210521550173239828545367182328662339224942559781689743822491035771041822777724732759040682851357662764503853507796507871632908689846897715836272723194924238493496214654044992131661040704350381167644096413355325791130538339567151863432974298687721161376950326603110478597025048022439895142748168694312003692196147727627268059321288145535899488866642482311467463224445121772459191251522049362667208879106113119867857267215039314902729130759894795727343042951504635804583540621256222535448416544135658373353988807432839372694042162808985573463579968006765028374498811080347674708422522840377565535479008375411043515526217331000889203214459578015844814690476463059293924513791528578728778074849426047424134516304360395163809851328920810691647606504861492816802078109724750602316558415918034890018707361582443126893405285497742434697421950531855833456780629298033305522994551258052827890008060800535996129240611569743083232748732611622328498895155694388941239722144980201428925028975862882348799773622175902614193645578622129746969521559525273149343458937730)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [279289906697023172663089152,1257898213499540007081870235649,1257898213499503969488221247490,3763491271455336935668464654339,3723878398533908715125376587780,3763492480381408787059264886789,3763491271455481050856539723782,3723878398533908730530352502791,35049271596843900279592537636476936,696981374102595161235098419262847787505673,10385831787687244639828752843970576,493256788495342665231177745,493257378863210619048630290,4120007117861997082942353643539,488421675800973269150013460,4120007120223468589941995542549,4090253029095270880087980480535,4090296556919147956344774662169,4090301392622498481251604568091,4090301394983969988251246467101,4209143638755366494641562392607,115167762464,115168221217,4248709354123799555275068381219,113023031332,475112864947218479671547942,475123491568991181428037672,106579531817,484794898125908214825687083,93546542724971191832351791923592656987824263174188,93546542724971191832351791923592656970232077129773,93546542724971191832351791923592656939445751552046,93546542724971191832351791923592657005416449218607,93546542724971191832351791923592656763521742510128,93546542724971191832351791923592656957037937596465,93546542724971191832351791923592656961435984107570,93546542724971191832351791923592693047407607715891,93546542724971191832351791923592656763521742379060,93546542724971191832351791923592656820698495752245,766340586224850734919546763524661826324783785714292792,766335470969120076759333050627747319334184203624814649,766338393972394738565169457997412751900241107675945018,766333278002964003490625879438071045990213168344602683,30255578934535570724925,34682797512225863112766,11419032458559335565161681708072931624696059969,11419032458559335565155635455409178413249239108,11419032458559335565161681707820730045563312199,37783417951811477477449,305886274800611398999709770,2505892906980683546669371758667,2505885652097600298778958633036,19797969280834683930489893802907727,766331815698439952420875998756670934655595289825941584,766318296273044086372798435763190217906497885629225044,166173459780896683451945461498086234198,305893801810869576514279511,93546364297228873648435028144444693337566768175195,766325238628834307324023028012481422913988167866947678,2060145022143449308805405612127,30506962616218127946426125511301217,3819512132756707427,3451284598552009933804589778761074722211080518010943662740804099020903,1897368297006411967693921698910046730407689365744709321352155160562174442830469226,2416739461273719756116578146411,34240472021809630517357,93546542648740630482426658639378588524375159773294,20447046011897116604632826269276272,308312981777792936201656433,34240327906621554661491,85080734133505068915752721102109677686,37192960029468036307064,249913038346299138246847887147439757435,167502525477800362327216208234809530494,51427755744152840066536971235503409655390451217351058814048384,295011698492852656843921538,302267467019820483630143620,2347406355559875410397355841669,302267467019816075650635911,99064256648,696973397598874853089400212283006481111178,2416735833167915194939288754315,3723878398533872701730917554316,2416739461273719753907621894287,27156778182317086840977,268409573888093161519683731,3733809719270985422684650346646,222467293797830252358310039,162184639830051325739460439622682810520,2476109802223759500195002423449,308312391481982578569746586,2436525944407211570107343935644,264782796933714012697237662,308303831273901288814614687,34978161647371867461792,2416739461273719729718365952161,2416735834053088597730331367586,2436488466673677744489534298275,6277865081722050640861200089380099697179377351618641434788,766338759169436229967731141496196256620618165798738086,411048357058066173695498409,160190797717480926928280161294508759213,297428516934256593191147698,10385831803403871311258012858882242,277154422952952319775224271699651991750,250569863037254002317148130494045100231,2535534550886916608267968616650,37191446432920582396109,2535592580064181918812093323470,309522645611320888891644112,277153854956322717085961296525457660119,91546622168,85080409565402373451361176314947868897,2535573237251068093545686407394,2535573237251068093547833759971,2535573237251068093547565324516,2047375331797450698324241863148879224117478,279811905220486822755186768686405523688,253227345304788505297110627480798632169,4129908214716200112151453112554,229723652998950395410487531,6277862082354111073932779107148017634288766739799734655214,277153449228916991009379161167478528240,31583672470044662274292,2387020430027524740010880538869,1248192556024252897748193200871352530198125431272708356,2535534551182082510253644617989,10304702164988674459872449950357766,10304702164988673919436088834693383,304682365432396758633715976,460609592719251970575702281,24989077562165678022353925388540171,2535534550296548722721964988684,279289906678997778231400719,299846662153940440689711376,299849025048558531348535569,766329624471970698979738710745456258704134808108701970,36601637270827585771796,37191933081186291554582,309522349868830605951539480,23041728506159402222755218484009241,549962108708018707482251286044621739858202,17769470778161000238398614088030492,32173968282603196487965,5174273840196140618334971227265175119138003231,82955901216,61149356139072222536005628373580257570,277153449228916991009307096971806906662,34535493832798366832935,1393960089181281404404442694273572690827563,36306615475246240864557,82955770158,93546676616565967385815059569445874740538344118576,37783490024808610928946,2535573237251068082550569998643,10304672454427731070294098092792116,2535534551181992440460926032181,658865095573719212305854200108931993082169,309522350535433726526888250,305890702469599640033040699,95841589564,84415876746691321939933853713387919678,2228553227175809090344280791359,307100218566825491315857729,256315296808249004001761602,270822406859797336212019523,37783526057994817870148,3050424501049698372588841572678,22717170333585195676965467746670919,4040787420632753455921579235668,1125473186273193690495435806302118689965776031868655960,380168002392596665094567311982422365111180523290696032,2069121502376488532258625379062502541662563,93546498183377137489169603001074561588214369786213,2436553755900015493231129434470,6277790243337075824657691429132496403805976244475846367591,6277790243337075895441076452331044440860351461287154588008,295011108088942715088804203,2297837972314715717163786213740,45677323562231731524274072920384882694458347559279,22717170368644487545956448611277168,93545650597154617774560935548991851783290342513009,2228535091960079097015898347891,166172485690398457189837095243128576372,696982703249649489134464017534816590240117,37045314008291889781111,19960198792695831695346796050291064,696982703006230876627884922818824138955129,295012731672674566862412154,29856974723800044570495395249559931,32911838036754411624829,696981374102783328122250460749541778823557,295010370201160965587343750,696981374102783328121069797064632454519176,75529227005228871135702049142757231277619619600500240580483466,421298183924799855209369078038944545342186998484185361175440431499,85080409585200949090504828480282990996,265995560126495510560414101,2297893588806168727225953851798,309522645467177112707242391,309522645467177110828194200,37487080986365644446106,51427363338481911134072467721072511594678427479758843530844572,51427363371408446941532990064721001852202185317453018802067869,766318296273044086372392718242849535259655487551347104,23762270992758984939938,36455018197933184129444,256315593253331624262572454,285340734711792596531976615,421296577035846344110742896409255452440128463149824530328076065192,6277823169873195550059322279383874022513995269169047050665,11419326470500210058067416614550445791244622251,34831632655242214119853,2436495720228595419067758451118,51428000985347573665155742629263712590460174025827749136341423,277154422952952319775224271699652516276,27009258248725089687990,6277838136746266338117466761701076093260216045771783838138,766331816322860817979733446719667799356545465427859901,297428959638095568348846526,2357267556533577324573147830719,309522645611320887280114112,2179001774795568621825156585921,24989077512599129068293971209984450,20447154954256206821151155791468997,34978918342278345529799,28042438110221288937929,507767735956113064852330954,2535609511666448367955760552396,227305653569578170133060045,168822178809387606603971444087015479759,696981373615926269470915442552304879704532,10142403264407387126731452154550741,421296577035846344110743005302936018299168482675657092641517378006,696982703574168047623575859793126546119128,295009779833293012843764185,33208084954392925542875,3763492480381156550297638574556,37192905966481298561502,2535534551182082527850126416352,10385811996363685016678019982039522,270825064307981805053516260,85080734113695610434880810926968805869,85080734133492979066594167933251492339,93547479465173179813181893890769020674373215230452,264782796933714014039349750,85080896402689043596751803175309974007,34682725476627695344122,2535592580064181927614361147900,51428246187625805702128514401024414089189565987474216230230527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 789581009091272941426766698685845927041508784803616382236849977248600477629898029112420264176331582390392447326837047251941825813752457700425971973529009428522822450504844582706518810158106863223397036194683987440097642887271150382885294156004805627685371789535769866206785937200006853828816333474837223026667291655840447197310243361825243965906131869099722521679065426970910008704136377844133700765354753711372607766710461186422118016311600837764873844429438862530367869546871683669846786313804169065728590065398196955256455472368063916692495813512407597844400921419973193907870413332167045167959898577491733770769748607524681981022614467168911278672717425469220239129796720135385645943621318079565827952226340648076977955016874726044809032331703684083857054259451600388091740728335543762100094622537689911108596641659586453572358218661413099731094422635631552352398035926714659802718414118734558463035425685491094110051886338487744496533077814262643690280736905900182233300687184424101167063758282505069876283953256807192952074427410123110268271273119498866305185414825471759449249220038220806203592777217932030216095974540736672156980965277478177770567984566052732164099621218984494530644361908101751026143368385635379375477216485001077928845179516005749191704170896691974417196623348931168758005578725368497544171372127945179565900892816497046997335425837698358254638144601022460344572323225907452229281729864476894189970174891238217559882726112546062231626043609849655670034766904773434470799765579198865168923718279319821020641368760825545773420508967969816753758456364194898604968293354231857105314497010941261665536421076622750615759239864039195559946180459789719745284921104686512391094777966675967999134162798066436461422617952168795832023486402433336325447860686703510111580570196453611046979007033426328411007609656613109640729885973241451810478063471827934706738336517434995669995682611446180105080534940783570838954924964878575939260950423731126904891462711844202108025570237894205828289788653421373253979838479990912506689023157187430635530822239647236885734216845656402900833789870023855995661114158594307802889888101414765791618626389422733763517271773461463790643785335230822876383298416278914455330274085330390188799680430448047103576095761456279121167832328722003721691439150061983026611136296659102763614169941644866973263011134812681134102328594813250865673499132726033017513602432507747514827354921541017438686114945548354318336496623340056027413024703306187107311398657322815298723904807283884912599055871739162383375903283657456894629168919671995000727480980345940704535451328395445661385042977066080794249550936632834108233144310704042363818728395150221787806851932957790789330827124608373966227095404788763713813712006073600564485171934914108554465967682249081192314761913972406963425879500276258025725929584596179332738097976323386419746652047003530052266368503878780187036071996581007894982362862362346819642969769898824737427438772042338396086434816612904774197080701532296375794719918601649271403695635279440360024955253218461477975008211118516529980941439775722153220857665391560884483987648891406019338953191339808569021989431076313775809706549265488173610837079004924889202146085995181121077959317054329498556956473017658762309873699524978808181238435926849873334285001259568271870469858089526419993094761607058241627970004742305397066383876170161833174827284278537146315908601319332396323070692870191096620435015102649860096967941583778666789912439524114130315550600951520949629961242802558324980830389341799056343379754612152143562824272187207410208912435935525867628110520999995136784747775806229347034546801662368555755137748283461154301702362437054435406440607089002967529554751396895839649916711567755442142359341891664398862691638033813833298754519540387334072571481764623726282169662)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2416720116099134423836301367808,285340734711810198651148801,85080734113695610434880810926969330180,285340291485461300493064709,259947093583189105867266567,2436561009897618968197820127753,276876482852898333780482570,2535573237251068093547833891339,362693684952231313743911437,309518217906306064357267983,30992789678531565876414268742539792,2079965348098392102719729728656996691614227,29856974740725743986936139279145492,24339961226686310250395827815455254,2357324384901914691888170342935,31288488311733822855705,304684728399065841694841371,93544713900518076949754969279555736140974084495900,2228552018249989541686609058334,766335836522913595660280638189411334418912875562572320,2693894148418124077380078541347,51427706680341154433174154765016500391963240263834643671194150,2287990063768852693607158782504,35421784130496021436970,34481304692310739782954165007096364,29856964820279730287453196325001774,301058541308287839143500336,309522350427382521721100849,229723062631075845329590834,36602375944750834129463,34093618750726335109689,305895130084535885419649595,37783489989615648610877,309522645232919560387009087,3892234614885201898028365322817,2535573237251068093545686473282,6277847120231990819728414656001084556560522188445600619077,102820190790,3793161928547610526922280999495,85080734143402544010713867017989528140,461828407020607583086942797,3763492480676610735434146159182,3050356800613450082206221507151,3050424501049698372593137064529,766338759793857079575446981940985768258722532859222614,4050661917871631396599383661144,3050424501049698372587767831129,18243686561005654557808087485114705637470837342,766331450010792963661425393676648720567324897132288617,3423140386208717419,37193104124837518547565,304682365954746121257392751,23041728536384761700718761183353456,3763488853161210035830299433586,85080571794990405781694210867874372215,10304672454430092956116870290119288,2535592580064145890017490770553,766331816813607884099455954935138767460808902825122433,766338759660096178484528737055931561212922794840857219,15659902110184457077041474588220047,455773889440793453876877968,17525824341162468728607610947967635,261155133526676654541413013,222466703393909317098969751,766338759303197129064807392702665662167526052600388248,31288920883831541242522,20365421138231644363140675460995741,23204334450932379557535878146890399,6277865079894816678821244248055018724245674137969453603493,2416716488878863553430177356455,34241282748907394603689,51428270746470229296649253978165217540097449234917882789796523,766338759883081838441052414567579305181010351252478641,67798741600669224645452894423341996723,11419348251230148989698910016332950938133633717,24339485792427016597706669793254071,2227012519653604516969650643044061765900984,93547211899779629657607501748160727653693374503613,302267613945190947774339774,20284568800803837126079475362962113,80808483522,2822654423304230979103673424579,309521760167585557207358148,766338759927661550766630720790200077894612701895105223,4288337944261762636880856685256,85080409446566169586263853060223277771,295009779797257610433043149,2386991415807583766335438625487,24989127097901136677734560738089680,301058836456188616423283409,3773352469772257303688146197202,24352620850743750105811,19797493857452180447155474391046870,28485195987994196286167,85080896432393560500852723380489984728,276872497851704879334333145,309522645683402684265077466,37634781048553328581339,3050435381382074904257051630300,36749337333015270103773,308309291618259886177229537,696981374102783336583550101968689448753890,1911605516794009237832364956388,309522350535497504375315174,20771713137714582828477245588118248,766340585778863060184427954695603895359510170127735529,766340221563206798700276628615929272987182258596518636,305895129976429699126926061,309522350427382521722149614,766318296273044086372392718238012503815623663764806384,766318296273044086372392718239221429599035770935319281,309522350373323924439931636,44214974365898902536844484252674918008472383724278,2387032521352242679496432884472,2416735833167915194939288623865,297423351251352848142473978,309521760131583148199025406,3050406367162404153156858977023,51428123614927877367637348616079851752422268801959219181296385,421299188604407405527768119977656462491636753219868423089240316674,671437375683057604647930438034640251926948766224063353494144981768,3050387024349290319090063022857,20771713134087214659384079620971277,3050387024349290319090063153935,37635789863667294771987,301058097577522590191426324,23041778062448813709110373809429269,23041728506159402168703226862934807,3819512132757789464,51427755732176564899428885942974149247822652557775682984647451,297423794045288006176938780,483583610546485832255609629,766338759793682851680432312635216296526196169453771557,93547211888877301230521521327486408598981449259814,2466271568626570575564973415207,391706724553847431879596840,10225109599637741990550980380364518357369782053277582629686,238184952586128548187151159,2228552017806835285576793922361,6277862089296957562229822635921708258828254410218273151803,3377203194720630711663431949116,479174071467806077403963278084087413873470,6277847120962875617092952313511081956700032114806008224577,93547211888898569284112180412570163058238473804611,2535607094700991528149591104324,2228552017807249618943145876293,2476144861367676229619079420742,272040631477986096472169290,31288416254140858669899,29856974740725743968868964479966029,93547211829001561952050193805715261211415726693199,93547211905237439808300366322303759443204469332816,2436525943521749829172438276945,6277847117308452327181844084628397587875785178501571058517,302267762492004611255802710,301057360662648111432375127,35049241881443712377145271124761432,4413800345921788765,2228552016921805903403476589407,256318840042486368486103904,93546051972455237002636590368887805425915740461921,170161387176995477069626962895728024421,421295371660562887561390223961737316630930524441737007993267329895,36158464879360094444393,36158356792969037355883,296215310965552135168498542,296215310875440560202357617,295005647204103770776640370,295010370201167567222086515,166172485720110228386743467371007908726,6277754313779530167733455532357472235526203070222620334968,6277847120231589515208521670633657698135422417402401823611,309521760131528181208062844,3723878398533872664338930375550,309522350427347328759077759,34805427028982903952681496392342400,37783490022612004641667,67797524626382444011397843746247809925,3367337155682124784364033809287,766340221161755290117385872372257679278460791801944969,51428246235519579866746785679792011028125031112476452197931914,51428000985347573665155744623511364368265100476926248491588491,2436545286334863663240038783884,34978125583382422363021,19959713518990767974763075358464910,421297581470188749336747930112136529174048874078838627661145086867,27585225986602111447124855753579413,8239079197257603154806738514160247323532513443498181532566,307088411101201899805121431,51428000964394389530836034130298848390680313013274532862401432,162184964348604985494857252019271506841,3723878398533602450560311925658,2069166696128345225447508863867476994956187,205376111180557190199366586613709806500,2525695103493445145635467238309,33832128924828120125821589575048102,33832327020619486815331351280917417,256315298033368850871622571,33059375901157869919149,270830671523630291931274158,33060384775652712029104,421299188604425367748846167260480194470893634848602712822649363377,1260165177169609706096111527340017896493736958324054963,766340951912503160220769813602395012642460369402895284,2436499348039234091454317665205,19797899940475415060339222150618042,10385851600772502340019491095223230,421296175129671830620320553118312062447745581020202395050379221952,231611346983840281161867653305600674816657831744857511714276980084783176915908,766335471192214633719411407372283003131941729049418694,2060175245436675758910058470343,696981374021653717515889109242017319885769,696981374021623979145520266242244528085965,7552880395151945573555582557327187674296180458838144195538,2525669721363427097910100859859,18214625733242197050511083976720870279881165093592538775094826057638476114327602076654,298630948382921632235756527,3451254969224620080493070404477592589507352744659619568637140060085240,2268149173217337386396398394361,2268149173217337386396398689274,308312391193681833672285179,15543189183457421570909094686462446221227588084256645887270871766727502826669469211647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1279701291535002423516886376139779699399738063870392824810744161425845865630303294451417117156950368708715879986374813018348537514393443047443693609886558861925994365590909344716344217209578904969630662523087345062605432307109395093517486806810329964276444134204702294188917321943201767612310105167773138477279961741943213725673737373191199230523872528205563551924911381016141025256548445981410473499120616590557787596326940759438301657670030337597953730848540267645258939988961407579886521509969888295493558380179582244496458510045703260334733154012161119423262380038825992174257381138631475166716498953568804525484166832816630723626153950649831292468020497417528273498085343354198644368850422150385533228197413746695575696442658890558769937652730500484179448475743765094766228970518094425634705142023782505392592318306984515396441422329389178353128851402240419332213109794652731071912420416229027029169517765349941412449438086706939580885899002260798655971324618234314011391643321549376216066242147880109505158272823732763493685367691869250713768525736480465270344035691197482127317922174880594653039317980156299304918705588901184305712812444911769070192545062301951950640846467673198337858913458632991023436956059331492720730695594843161250427787467521536011287096388842640935721556943339370759868778077459134202604492707963368010766026991986291253846495237095698785553675537230142656882537312647166034021121560795733503837896554584701037420280466331110663395108110881906966409958193281962793891642353284195744721087506914852359604479949683470353314005235772861948530975444640072813870755971817501110972182639498829425862398176588905617134782153567554910368417976970120385929369329269643874117046747565867958769867038116093501426584117578645037138268771995775450516287815638291459466033187179550836475820217838619689911513843336352771941380043781438900022542576262919150454631339072973862967616586986292497909017975011507642017434839042611371822859820586199934905700711204981301622443903934715788017664831354792996785400939965692819152189530800223780687048920745809817989458007659248829141096022415980288324024496060041363652810864618302314852789512985493432447403282875063714657421981474355912028488189822002458960646597125861479209680604844388556680010058609153290609201292216924142613502201464094943758409759498752566540413006803796628641722491523651486491894951874837396507580087931676333351154058133159501382949250053012899247933365441422712055235331812044076747371889772566394215089511806692507064065954452828880021130394456022161167035078211191168464465039627434845155402828448141315888543855044681000520469660262773547333529138819248361175678052258252295436914646572505462361377299617886190462266888949643121370525211269947770074222321242060712321937068492515026009801442470575452510344351152602615359286737276814000833462008161986439507317425818067796261933336081279416455507054541353033989246564047412473196805326109478552315865145670285712490144745170672226462194971473865019480150058209950444112868275754918303432698433716990324034651926079358378715805201139258523895242868927053049511833357645817443527785058204143447068622722254614307754205257091492610916452288439806232928709741706694972132691351315864489279320518369686468555522107610973464694597677360193134575187437914804326931565283593518862309513558864741344712859789930767052073199361441432321584027807852056952028518453808613623174783142861641137818686572583358498226769293791410577444150422023796067974744038610374055838146203050886447104497192819187259351071372832461705234618943628154787471990854042987348230736890094712669457191175468444828793725100419343195450)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421299791304283645894175447787011804343119730756269525881515842753,243021246520722781740604611,2047364698541441415172483304642159219186885,1344924199989635438679631536294783751494857,34481304688683962324103680413310155,2297850062753755709945628728526,3208861485036234814373688155344,10385831803404314033131170755812573,1911609144309572031850236910814,411053226980487224038825236,3763488852275532122114085494049,2060165573882382757501375749410,3451287890364691570293306634781168933689610828722752902394049754602957,24339961177119318538453712347700686,3112722970266265412029235933030607349140070918914455880797434778353481975796997631]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 45424683251207120488707219274449375665487228737177758353119924698362033510661430152945696886718886493600154738847573566807716402901835835761761638789780194369460450642787618996671477375668492336656042677699464151296627165283733802531447345374966775365416481800891247722275923199901913120917740237138937340521656472435785041093638023156295521081313668852635706339429808397901022343490946188797884781173312626933933319943321590425432560350766858600099132250856610092275851393811472297834521754611369831483038584702092586837854799029171893925998801841793195341103346287964204438399244739049657502757105056091881788412123259715846228648048905629007405003754520402808628453728677853146222603949896284809648936935532686649614603016376239368129615795279009463869165889738085226275694861219724925245710174510499443215486393306158558138042417291892915208304705655139552442134998424074180710280102664577168883694025486397286149246316082045440943638230285372574662350370124835304013478461820689387691685440303520817308573401096522006120211867097454923336628490320506844237826742936955707004762486160267376202368707823148819042662896272188218736079527056402930600442316291762991170489557760204991428246334507311400895495849557265598485805720346231002277706430674853899459434160610741869852287211547155342310561642302692562206620766871500204679567676755334180542688389541087990367041714784246908392272702692274168539091896296426475202096592374262531712665973371418726008115981922329666952301416125038360992727240326527938929651255550255924773549495965182366308232871784041023876590880077901369075034271849308600819520679877797301878902245846690126241943976897442757276500536278138659294674457244001436785858388045488839012847034066706098068600404357433057362396834899588060140267111263692622233661050509537535984088790772541095330372497837645422631839889055589835243825514606952151429017072214836159023008595975024428236845867917114934683851615736870971665817295102925624639369019688189831348812278420675172433205734931953608409726876869165483834857520130452562563964852847536477632831852057709233443570322449801157081853871924494794695583926600102222742282875192621793226892132124437596771098614827743630204302316265469315654829258335592955078529500136669144071619692639759978967037888384805889948626488821219240441300798356754739107361867331020650635051588967151570453229554881585258967510110678189737497078724080499100270907179306301322104293314677966688996904763783891057983828602228149127750502990605287349170540385869660723806034008798130919636291611470237727644681034980317671900574487641668882720616274505039853293436728905968066494067551750795497158316553836145565838103437618406692362668112531169242195420210411422362637754018354375765541976620099026165576016433319097445876984120166842688)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [124233214974728020690721626303670756335737672769049,31560548568029630741587867428134426,421299791304283645894175447787011804343119730756269664419980942917,279812878904870586479869875017007013522,4209140012420629508509377404608,85080734133492976262689068722957360854,28272950397867553809736378517677676144057031347039118205540980164511834111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8238343197053536382106442399711253237121396976017609102963053779176665116211408744847935107062571399803820097832485409641310211009816475839216851507582853701319775614920606697352429511970750481303302956041805666679262130764500002223276863494593979380930509140366582013575023595863439683556927412972095604083851255870337809201882676395112020804815844436424086451808339402183006596763502606318520294090281166458838844438959580500420606312644009087746757163565561364084659151477063469810216844290181822032434680968731972944230250218489695691427665362701637295494773487309905159614289593486006133356921413632954699510245724071552893672291156163156275104595738853502290765992759754302455562943288479566101266169489150130511940518940486483188609787130658099919607830855408930748834043048560012525608835224998037352077423320054707464403202774909314426893606655708248471149190030157775366945998832554544805937170022398540067878206393315913918957738660216628081013876328569827587301334661089580517358712267755209202706821937242593409381325121012259004707473879297005840250331493242001800173567071873971550183208668557423456648766786700837851622876520261138610709337506497836771161749875666014121012961699332844413205149887190156321288988258856859054127006725890916007300472740297624372996238417926080185371830100365996294144422566652679313323219142207787674837142675410159637601489731310887591938245895664542062278742169133392751874573329295416984306993910251992433950305856246236841828742025581929719036442648153696592352036003777109281493918278265546185965810947062701027370705774079897628758777865435589468295118101778754209659760596349070699720994051654505167890626732976339285119170083450751124215026401596717554052586504555140868979559665386418695011034716918332099458053647534116306975623098753151654154650630498271601298651788197617845311509637939662713147474757592278440075299870217474197107272959708078162110573151731192409793167031960315415947085547825156047910017281986627337187390148165509356649605905452219983450559088002322657099755992084273535025024987466494825458830203343614880041966692053232814871291468388705108442049156015240884517287448050066649819613902074323452763926199469624479750275491545571451698483699479884116088178063454568936801541681846771178186511165272579255577220160706685772057435867898207861112101968258036641835299538741455983849766946619320268735833057049034867867876866064268886266971520629249583884455734800421432820316744862987044814856617780828740592420228827174190955138120517761766371731080573868638945669466592041360736874237072236971175452979780665135958816481778073441416620243991108557877708913553524158750348362816750681164484029399515667479555980682511362067150063819991440870820016366126587703709503295802852064)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533818590357076353027,276872497851718074279174148,2535534551182010439466004029448,170161630040958856334480626059168981001,37192869922289237237771,251485055405562098671296525,51428197180698687242941338841187964397353482758333681284587647,17850382539125298149991684312834191,20284826335851861729320266833141904,924931777783629687219590047155542843048823326352023716,362693684952237913229598886,766340586492574029457163621750720487250276336568541351,227305210955804592599900329,1911606725867474862646596968619,247857539806734889492553901,27585225980556892053241351174398126,3050430544645670673623737475248,3882326258719940343936451813554,51427461418197257346401345880855192318485093385793586192621747,3981529557882282166,37192960029470452228280,35422018535405181608122,3050406367162404153155515982011,61149356139072222536005628373580423364,93546810448241138325629896607782968542056156668101,39881383658228796870685496806610444487,309522350157142350796529864,37634745028553745440971,11419370053227735853889057532402569397805687018,170161873429871682745860565487171576069,766332913162843348219250452956168270183077685316985094,680645826161727554313344410589044968661255,2535592580064181927614629716232,4594082886394814729,93546498188823649201898295790297911055096477032715,35421856179289668886796,37340443892473248227597,37635411574486292734222,309522645467177113512550671,766318296273044086372392718227131433569329052810387728,37634745028553745965329,2535592580064145857028920484115,297430878387744801109090580,459410555597586292834476309,1911609144309626105837728669974,2535607091896852204378498441495,272040041290279719398940952,372357417537512892522471705,291385954105702490733388060,272040041236183747312165149,309522645611327484350406942,297424236767143568129859871,308312390563164690628419872,766338759258573860596263206359143561790534957219094817,259946208121428378947199268,513811036672437910421020965,279289021235282238562312486,291384329711228145885454633,766338759659987274169814422906786490698205464326742318,264782796915679820830974255,454574999820965605759787312,411053227052551430178742580,2971186666095715317053902725429,1881896165367509754192568361270,2337507670653596717376547758391,2486073775323033812326495166776,2169124850849731419436969730361,1238086335987229865071686885690,6277862083450415664336401574905790221260264553731673465147,3050430545678742395942117089596,10883814573794600619679226887436725460417749309,766320854123933204315948542103561072886800440729444672,4129922732009214690340228735297,3783298311641415384663353434434,2268167311384726566704895467843,51428123584990842936264411297025884615194863524957523824517444,1238086335986941628096317268295,6277823171334920243832237110809733193038460306020294369608,10385792154261403704605976006795593,10142403270453049909069244167627082,33832327020622881016240913838645579,10385792185693475230774514389131596,33832128924828120053757393903427917,20608176124192823071773857920721230,6277796225627582328268329439088928270503325227497133875535,10385831800987052239343518724268368,10385831800987052239343518724792657,10385792168770284373316627180757331,164175317381547294760697209019552702804,6277865077701895080686217644736094998545512209875278930261,25070296340730316931745904729923926,10385831803401509677656611004129623,15254224202714187119042071851082079,10304672454427730908151317367923040,10142205168611741242949953351459169,85080896432395979681468193672747458914,80427868112026271033429461185101341027,85080734004719403193737504735049458020,249922448552422045979533735536020300133,249923746557302365637018589203313107305,500954137036049498684588010755249750548842,1328590646215161207247715620122427906007403,231612340943139194121722008511752104107910959807362474094497189584605306855788,15165187374844729088185377777553111263779955053,152367255374054305724008349510814931680996633026926,1248182324174529051580930222212465619796093981994131823,233350430457805281005216121,23041728506159402204740819974922618,37045548195469024043389,7552485264294540967122804483835803805975708950843969642883,19797493857452180447151076344537484,84416119897857997621231704807844487566,696981374102595161235098419262841076457876,696982703573979861394791368157268372234645,9317956058758073430759218042018397655946250032988809208220,84416119897857997621231704809455362462,2416744297419774144188359549343,51427633159473520327838160315700080392719052531604032333455778,766340220983305772386175007116648621147540225609081252,30992789678531565876407685096513957,168163001368902042379408634600052007334,1677068371670753600593998911891938563760557,2139417916241367092773257388463,3783299521305122785448399151536,2416735833167915199338140574129,101210038706,372373504827760416759914932,6277859095045790094953995450786744524485968108807519642037,766340221563206798700438897801116274961666001526497718,93547390322061478991450915877599969045892876902840,2535607095586705494857716998585,231612230205097368301772932056241418221727017922139087472987729519858853257696,51427534977983218909066547081593644990871138453006273077486061,1897345678050713162561030319004318667298408800520870866684649565592680234599850480,3451243450692718832050775275048264160342654578301107558769014908658175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2828086709612544688014941201738785823432413115388342195452332760406889131915599546585876146829094244697843033501287685343533751968108609573067820824950550237893923772107103128393572995457945609568079017880163299268388321565670003735477026220016774537818966602349940959596238044847593820839134815607479274840004146100205038473802697730062117019141507056340186316922358369226597781310419525681847050694643410586078009384120682608528787297707348917554027541752466525534161988372368458789238286054459886734838860050950872968774268012598744283378433541599454406130107614392109794692505006224019881188729500653172371962207277939505170133465225620497080298519791451796932879871172262351151605868765989563916473832756701480086700091794454530164460633884143660862226805893705278774026698195430078060318564184537408836938395742425210980902684391951237704733382643585636447727771367723991369590454927431833742906052564840966444905571878950835237199564701094479277872834003064345906148105322499571546295025547744012152969511814470606097779265836531805038244738486155981022299179534316866156235900859032541940224467881301662885895702028671838976754456212724842148711925418078926038760443253372690116603482656296229451982179243945849217101289435116382211477000542810498266509022119966022353585743779837154146099679890375834872966630610649175186836231034868409768817945693116561147078962370469567283466620768873657821235324150901630267018690467710082128571096969437151247163925496561106454716268108840981202217724090678402569178225508767604303363718026444493670590639361421274846351938582042317573885452970065845339497973498125622424749792284864872297581503566223257989381435327172574056088560129682962126120997137534184016387089370970341219563344704744282073734132480565792154096006284054177924803358368038369947540067327937715757596004830014606178300794945508945818618523555799595144152797904720492901290827251635040651222126530330434286400621290119678598857887056572183034672579399870478602817985803651743718989563673194560692655069161679313513992089555274262500892091012299866579218776749306644646041175692473990337123208553525353246646912107564362842655692787485849462442290935001178403972393549810237895300864557535455127112405864458873365957598017600664500350282840996270580658725667687592202758625880834892996937930357002707819727185269198938901293037281918368324380907492126873839616855288195733023186375313280880174291272194403720153778917794036053724710921044799774609834353056581467837005022697088036318018012798284006779523408284973795636827543495979985587165474287879730286963395575966659628300172497873501363667927921225493886309207234661154320823104271521940569909491191864247715138976717018598749666118549245287019248816849569424201083822027161140015247044884882518773248016831389344926078805714326808482634588528617819343593480195825012066317539840619344696784087790873472070897962969501045062697168788041953642078224570141988799245712870137028439481771112914815308504192213265764202453604284497778901729706736941741634536985063281813855546895036553890759962940918414184649492096916036532753765094904182801678660593029874871614125441500102399682469308472305192085033175999029098119579609696788305541810901322946209176825858419396381748988913856225342151372685297585523235472593697459304877093600771277343950774884146390659844)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28485195987986680095259,229723652998932800272769564,461847149182795861154800158,696982703574088819461061451322748981092895,307104350925728376260305441,2228535090779487476296339366434,766329988509155632758507249417774035964860323576160803,6277859094680280881148749228341840209246372984414908359204,430393531643407235837731366,297424236695074984881857065,265991427046897935565857323,1267796893830737750308275659308,16308968923225959535192349040288304,1350389322679107626046644106750268573065784,2535534550886844535283989357114,309522350085058363916132926,309521760131528175302451776,93547434869106697183077859607894602696178324120131,421298183924802849461472980591857072589451026080403831611249304134,31288920899224704033352,93546498118028965740735575968324105679851918631497,6277751320624176914044944801162442188096895349842016379467,308304569071606643158721100,15659882301934459951446084327219789,268410017024282097609384531,3783299521305050719057461846624,2505823989943959364494886543970,307102578669209612637184612,766340220849457728436269782732231766406904197749842534,11419337368175933500700200616412629499649630825,2179007819572727036320462545514,36602663981590121456236,421297380308631209181187890202963650535456809937346707433847169647,1101550599175946048341196394358428996023211274939146866,3763488851832612035582506214004,61151628056158386069895997406646706805,64474698045620675752155515057347568246,2228535090779487476296339300984,696981374102545613409348063619647491842682,309522350535486500937540220,3763492480381246611295070233213,3763488851832612105955277447806,10304702164988674333771660383986303,2387025266911683102404143882880,2505885649293406934004113482369,24502408684908899866776931010028163,2535609513880958484486842884740,309522350283243135798518405,309522645737445878182716039,51428123584991573820887547939668725306825531302357520826671752,3367308141019678070733075489419,295005647258153567937766028,37634727007558166061709,309522645737434879845343886,309522350535468904187798159,37488252056408373109396,307102579966246305322246806,20771713137710154799146068446356121,696978715322273227605948756215245447373467,32322569069099636368028,2535607093519661176342916735645,28558900518836120726630953609339550,3733775873480106931761139294880,766318296273044086372555046847948021589393895488660129,307088411101351451642340002,307103760629918017554522788,163512407106055497606972960848680133286,290175847388020042164216488,24502408684908899884795727566807721,308312981777786339131892394,3451291179766721159623052625112034470226429962441325732551559078126251,309522645665377289028510380,2535609513290770771524779254445,766338759883163506209113439800021507230012619814773424,31073909377149227682027411645866673,309521760077484977357628082,30993898929631296775510596485259956,309521760077484977357628085,2535609513438380717723344642752,2535592584787088904016773522119,6277847120231589580557358033065575977830439286996725048009,766338759303066457312758593600983742994730514900230860,1822452069906255648387078726351,51428123614923492773429818309400252870930201112266625202430673,225993748123297664182642430146966758098,696973397761173743999870707913754303013638,2297839181240535336186712073007,19797771191084109182061381291385650,279289021235262444668560290,93547479525074174829231235245390460120734868349867,11419337378145143469087069663191107684961526703,2535534550886916610472092869552,3773352469772203253893937111989,51428270746474249318045606961642565088080685615142657852875708,766340951867983337591931861735741345345638640140067775,77050192832,85080734143383198392956350007671038913,279811905220486822755186775288039220163,696982703574088823093889658419789171925958,2525699947904541684425098732487,272041074794409176534131656,6277865077701850615312090503014008577690438083116111668175,10304702164988673757277914946905040,2535573237251068093545686475729,2535534550886916608272264111058,2525699947904559663630645044179,151133585647605209121989588,6277859089198757771242941789386341492615198853744417940437,2535534551182082512453205140438,6277847116212326229868711630390685234366171534447263261655,309521760077504764539872217,4248721444857789279455200814044,2812750897528702763806730068958,3763488853161210035821708485599,168166896056856636431974375341049619429,305895130102515090966094823,1257883702847082989287178085364,766340219020616949078934675211603050162170697217319926,2535607095438789152135241966584,6277859091757099336648936226108452377067523377956613628921,309522350535468915193947130,109624042158988556592723140570396150581849164719103]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25430525525381257508903425750267878686688551025307362174528851898038066699169346807984004420692884686373508221330305955078015785986295527395252670447841176442842294722341258621078369735912711909618429589124922311055488453839837673141198921042044913636957581837904327734417315813184529842687913814044138206034573692593255484600996209926047572875322571574788724519750550612493934334421158519083495853085791617456212449156696605598338466222873212412191603270271234063580946921798183874851860351549841238160386864702885595767925436130707709277935569000399624841187737328138098409307465467977288861503247458748517986514699332784749958956290549979433201297807514244036460955867082042583226471529944555236266215117611272398058871068149280158543395467123148526284514815836076186674734165486775438526966218560422786117389821052333562957242300784354763145215481528858855817030875320971707038093290290907019614864612261925523237567621093900796050915308878459957435755664845145400156655252306486865763923810059970448480914425077891905830703346752980337517625990586861846433438346617045167313232352057673105704795778743607866458055631479835353081107740762606416237734033648940232997851102139655127075537893822634101684647475744244109179049871085592600169736512666467620766314918498338405224956537958042825830837360993065125450635864696134130143209099452950980026769831652375932223381958306850201755341526778525516639287291348925360862630759523633356967866616422928545105373069467621981956767122502872976976322952014317557039415021707012763910930819835705478896805907504204233384186997132339015566066203008070275107133223905101946412564330976051174470439865670202270668576018940682237373652315222030372809624693606537065524150171514410031137555337882436040189169506602306576121205112070576699210799005807475282093547215259156381209728917937047279240374795065552006360772805864144788274816831080878549439615798039771433042971602176143368878782255441005042133105409258825230242737097974689881972853075633236955316417514921862190286806547840501341935081369872424087476089574021341272915856298060376170775144094476303906922440283235114618109291256008604232962928496870454325777759461845783429457415852400447163257005938105988020578310055207280924751869632367572594999548302070916213973540427093558707604359296355901083785422450261083753177992330417043413462889452436003099153874835825470833004206466155738821474864058033419425059927296364914972176454248905329563817442809052738441353338030057950760870848137187408991122526723317220599773935627693097279647846347238825537146980193806541208112761773498410629992356438084457437157559410362555781000816073376686971617274168238505557776076766218913926414066146954445983703974924734629127680857953681502750298596111313578227465691894906030036088530079836337222827930779467394620172986881358919512965538153826069913939510249557401367603838741437317797684470794230347389336997807794478280273774005535056244310240620981184557012174660786637393962718071486565715768190181646854350075923842876797738463924558551557539612311806260442531152039869834991692759538671912605913090000920694943504093951718645014315475564526001304823162392126762780489003625905872740158648879221947314307616414063198722771994851013471179962806590246493915866265785001987797454423836)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1633525522932239720116900512134971477304321,2386991415807799945715159049227,2535534551181848309877808079998,766340221518588974749603177286611297276972297265456321,1393966070950651349351691575265644548367674,24503062411564304662878278071461221,93547390017165154916862135710559082503550527710624,93547390017165154916862135708345473214705381516743,93547390017165154916862135700671627680042208044514,93547390017165154916862135699933703865102204511728,2535573237251032062551523108337,93546096573943640140719926639048013787075973588468,7381264865030568633718838469582910258663230136463567201791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1996362238692908034921922261217021208511963613286696148725731201452724706597980406259113663067035012995996700437847128428341707922450452993037882159664833936380534255655829680818763895107508758560306974699691093754550565168806388204785327513424729629647461606139354288673813249333189973755570259375762223080614771748390801266354083217497829072213596603685777211777495862613692104636998238140657719989436125755238658121021030170972136411758412074690596751650627094872229572451708673062870161430707743693010679256119206483165737728201160673927792921873364115108495731679531024743678780852339961642573441141535599948244579192839599526061466268147938068340938271055994471872996022674059353605807150695255939484460943711363427954272288398257840339800806663847539626857109864205238064263891156275413696184610429494636634434061942032761022426695594273279853375926133392340106413748439752281875775439248032111227884797560953052209201922027983442007360764274429198852198999217559965791237617174425859328257683149981297978818178845825697986680299371997484049923448974816416168227898605088102480752876882446579113996200157424971931238931662901494571965338847087937416658218960873681534599381096813690636123192741837321229566864032533246390973129658498319270821031512002440563088368161848757457198172206568774199247815355189118970340081578748255538685602554446596472623388625117811111597778348601324328573087234346582437897786280488219608223523953930411909931402124717449699271513882473958041673201577690931704097985882207854815763671847365621605689943103555166177355493831700523441432404200736425487386991735348758169835789911665648315513770106260384700398672081439850803336652914680042852270084942641156056268481447817128840050127503418992118984057014812040215857240233438937386335182069742707970429375304433389420894836090551140553543648598797108309447208936661595574929648134792279729353511374598686270781153347373464298883949687573040475527707574060094865064874218030563831862658359643057084775315575755660319285674024865940953219737506281149306118640315373773489173641909631200520169383763737870332536164817470664292331402752881990178358823092577611102494729472764178824088608633525468580879549836937837901782731685348120082777418427024239614958124540701250610952001073702016869280195840517262322078488954054004477249355828544741223981057245883022888804482757618148863634565070708310508873086788602924601189505486245612275186793654383298824255699012895214743800683955508158347214212439376480674836834751142012006846261296978195047839506681709549204732040217250300070226146311477298092180768896208557577916279729601318533510641584046861176521810399240849410007203854259785452589575620020234677020700954458490918400559590966561371631598717238616594647627954017138414722790382795851640489718682561090584320162431667255866782765392403440664848980484572240)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2535534550886916590675782313482,2535573237251068067155528164926,2535534551181866324276317562431,170161873905246702903356607178482755145,2535602259293131190792571594314,2535609505025620501427033482827,309522350427345129734841933,51428270755453715377806674491086004700289528487908707396920910,162184639830051325739460424228714718799,11419370059209261834921178960469701169067238992,51428050016221029336946295003100614211055812724951629027518033,51427461418197257346401345880855192319694757075171163749394002,51428270716533559125583051920547396145407913235589885049874015,297424236767145775206180448,170156843342771166043812333917028329105,309522350283199155333408402,51428123614927877233805654835542437827341881340655769484699285,766340221563206798700276628615929272987186656643032728,469075615591746287521900185,3367314186239072009213235209882,309521759915375181712631452,291386249379697466413459101,19797969280835569518415182232168094,301050571432061099081246367,3723878398533872686337485448872,3050387024349236269293706847914,2773169452988929417928004314799,34683914569881133917872,2466271568626570575566047323825,295010370147117773816506035,2786652440900378820685747532037372880237503070267272043271026609726801977180038836,19797969284462789789188843414660789,421291755265310621767614999059574239549324063062255074747978229432,6277862089296823714199165416313273431524409251132205344442,2535609505025620477231066162876,30505942506474107692912768907486909,297424236767143569740572350,233349692191672781339010753,6277859091391590139171261765388810732401794882307368593090,2436499347153718307328715695811,261155133526676650779649732,6277838136745731120232702026745680445685524014250014975685,421287938664852868778959801551967097949648411248082093429307352776,5621570168039573250056851605586729680177470682323473795757738899482313,1176403598542600364434040344038057305477424972860368586,1164430977129585607728115757888445514980403573468309195,1200348841368629877845889516337280886471467771644487372,1221300928841405702081257542163181229901458192662439629,1185383064602361431963483783714345858410393994486261454,1200348841368629877845889516401360596531670743726335695,1224294084194659391257738688636504467465510570428606161,1188376219955615121139964930187669095974446372252427986,28272154980699952750897068518916898641377634793628146474717839247844517588,380875690662090998963089839949022711730726160349957399213412337176472147142361,673073237336756725435767916769148906199624188073914073528804779738,9637098279260982185443658499072892662282385078460187846363,421287938664852868778959823332697036920893985906996751979805550300,1224294084194659391257738688694534087596833656493254365,673073237336756725435767916769148906605673357105663254960730744543,377257187873424867856103246657269632587972465737856240135248559881641145804512,421287938664852868778959823340673378550329887288397885930459047651,421287938664852868778959801551302889659392119002099414279057975012,421287938664852868778959926791166194096154713948459210376560715493,28558900526089675608294316799993575,3451190793542474701037239809487095316207089519905448876248086826133225,421300192867143244751529002618418900019926737665730540955940333290,56377825827973983315691,295006385145924310243321580,227304768017763045266859757,6277679483068777155569287855761499618152347234339763529457,33102090922442304257551995165157106,6277865060527600554232986065015445863717862056343364871923,308312980876996044913452808,2109703727635435256167126378250,421287938664852868778959905008441358436019180182651591456433841931,10029417137722649733183395337310251852655891950585260484372,297423351251339651318589205,164842446616102005132628977885848905496,2228553225847157128277437032218,766318296273044086372392747950992331555839226097870626,37488107906035925952292,3723877189608089100496201885477,5709649635920062369688077963029934654043498278,10304583293723303614053386203899689,23041728536384761700718761182897962,297429254335577019732666155,766338759793682853009741467769109047414671080999528241,2466273990020326920764349261618,3451190793542474701037239809552437506348482198625037492164480444081971,2466271563903627561578576095028,24502804842653959204874356727818040,32616690140372225730361,31732093114755835897658,2386991416988733892787251750716,411052931922660649335400253,2416724952245188803124070229830,5709649632595450639765904421608069172983703367,4040782583748739252703300101961,10385792160306032874743317551556427,3367314185206000234111855011660,28558900518836120564490359022724942,309522645683327902709425999,421295370875916191171995372868558041358198558627219089983484110673,1188376219955615121139964930187669095974470565534836563,23041778053986333115929757148325716,6277823164025761611470917688208793377006475268944758744918,309522645737393088470427479,2129479336930903436314551297881,29856974723800339790458168908752732,766340221518588974749603177286612332330487361045964638,37192960000856573126496,37193104151254522701666,31436620943808122169189,3451190793542474701037239720338574988780147729960721398081663061403494,766331816813607897392141570884728613792425798167603048,1208826539343171935518875293334841816459114,51427314298624603425634454077408032718278207564534421189470059,51426750325299422503046879235808600974765835023837874919745389,51428123584990842400932188333854335162902685155115625948292975,10142324030199653918863712181593975,421287938664852868778959703528710485134488141685253214685737658233,28558900509164714133685108428285818,10004897209068795511449661785588987421041853469605273970556,766340952269423973754836753360461196395672554081527681,297428959638095574791595906,51428123614916548990272124595094608817735957529859365287667590,37635645818847963883407,6277808203730563250431194370031756840280485410253223405457,3763492480381408787072150284178,6277847115846995465569233242350222042081407391888076875668,377257187873424867856103246667501393087049798185473488759319244902974206715815,278652986882272795190718579746040596555749576868638945944468646021235682256821,231605493601894012935348788308527381058944819977976513250168358313796745504709,5298254863253633103247509811257862904076647750642543539490100895197130,78947109103705966063154450424405166409651862028455894097766347,696981374021653717518250292483452143019981,421287938713895720704147921738287116194576722609144256781000026066,766340952269320527915130518883592025409790607399233495,93547479476041612115059159305441848739922733082589,766340952269146300020115849577823586983162747880384491,766340951867907114341579302335949096502120100291586028,680645826161727560357973508662190842193901,233350430457776687796889582,766338757518979618176016412097185967371715970898241529,502931884887518183662233596,2535573237251068084749593454589,30830530399284500387288126004832254,84416119897857998064331880341151819775]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1854907694990909173118847322600454914593576322666156142254232930568123967017455552155640741761732668285947343064029870710506174033175220944888601038308634824106474003557566888368680196480208893994843098546570464831851061401463186409621925262338278209321498466888488684333830578283171796037081106455673774641245363402610013241362653913792352292358885042097622814441602993702429725412768503046966291613932904588585903898638846399451792434016057997092218801184267944167680107553586675934981942466087890338142865789870566582964641236684950549535095398380246700412302291319214100232049642704618501963698294972844127860837241148487816910068503047925751525036671183607060565532233096493111233224551107107747660053390418858220674173756312385003190972170566265254680939986744754258703527169459110073325083187489573462645025271339690164493933246137962999914033648401207554928738593670168227095425541694126393931949012339125651883480164545036685890229564161419535951867897951383371965757233209658728673100696740649572742623554738087677179193045391662991377021181464263402580044320775916151064665103137274987816640068755399230795941001025598638438519093967154644134602248035414733878254839082512013487215481178330790682625118791093921913729105418166899090183249506536240852963091506083961238980566175351097955336057294708777190430297157013312678657941964613877515399657959226597942237478048469614377285571661444940608495618560523058437482388747327190390783673540838281095822892321482838887892099206537356562912561907149881643172953512177981563457346548499868235212628474792339590007843262849408500478490118020002614461180934496682825483697890437988276785865811875918651381344370518346483257909710509654059050065845295337377092188082626287030355902698054403531214957618913654294030756996438616018587372827266364059240903978484348050857647139858102118327628355227012920447921656488485249429136892782532299214596948433954077840809527437390620782499487191268215204150357881718604807714264003506026874830633567927405259087048661997995660790496279771972112311674924757242863360342288021382032988755666985554719956334402985944632917208470372643925151483194580301641414261696119383596093296161520332994698558377825628387563973823115603953582392477820057389240828927037893887030203411643324929998446621039788092185598696762642654218890025769933126080059868721597004278410158553940308648728448829871059119496464581573117547128312005687279612436108084136146934573991874325666387516619548886752209252074515843861392356338199296244880432825418254830999275144941320220655663319363514363623017342463099689193124911252383704266209294116979319683559085909090075249259099201600181879525087960668079860618047279025629783010092965548147836278659076211825879935486166431894696839355845800308348555263740508111728940817919522135329952707446247014671031191951255935840828640279194677205049602323229249227576731211806740754393045948003378854377488622251808270861482470128812913010460966355972515826026899716878524603565398305988392717060082529271798533148727247871811969071569168656457873792018356869520440227202289667281920877224717268886684580474090705224331778521793841302275558086697560632813653688104543548241780090805274859243478313177235659541279752196392859263943678965491796377970689499186911892507591303817473491611112162898391545726352663308796315879102701393989831060949964578346734077946064834051531781768145762663399502160485295569251426821987952313091307187245061)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10304702135968403554446448228345857,766338759437066934470439951736864939926243286179031044,23041619587989897652028568477509637,2307781390870665064049204209670,85080734143368687593267697174912051208,766318296273044086372392747957035927528157853179619343,270831410996936424983111696,309521760167611957566515217,252573928385564780013276437668684376084,31436548886215157983255,252573928583635186298450881912705525786,3783299521305122723869572933660,3451190793542474701037239541845483167509925426346613761997748371073066,1897312203586715753966377200224754940019607754948326321801819964335889393922549814,3763492480381156550302202996794,257528356446190115055904828,20122586818915908034979266218960957,302259054529800367040473155,10304702164988674387810456792115273,297422760919513692418058315,162183666145628870042725544627421128783,2456294297195670428757219092560,93547479525042272951674296834208954927340445935698,2535573237251068084749593454680,28272653780852114345993007610150628117387966892874899563630903284651698267,233350430385732287898363998,2535602251470738844647759030367,28272154980699952750897068519318284825051402876837752934419503878001272941,2387020434898185766802401929326,231605493601894012935348788308527425752992022383359456462972988278196532357233,34015257187777440819179514129021454662476486637129947245039778281631721586,35126762546024131373171,233350430457805281004988532,31731696813386354174069,309521760077484979773548662,309522645665370691153438839,27747164064665387051128,28485069849815329581177,33208012896797813876858,264782354121709476276447355,11419370059213156107083891021147782435483068540,305890112173789270858410109,766338759793895212470380619270700192606254774032443518,301054999191141112865400959,309513495017302269079627904,454574852247034997724981377,259946060457416992473524354,93547479525076168671224912619051989600190665762947,6277847117308452441520042521222453022815269181753577089156,309513494891216874286917765,766332547073679483431192548570551361142316503011862662,1257883702847082958498436786311,20040932295134160737736278786910344,51428000967383160334652463451154427806329470957078325352638601,1990840932863155208015122638986,1267801733813660833923711412363,93547479476072184764620311590791612843499965556876,6277865082452845837782510907963999521764844699262293289101,3723869934872273547237672102030,20771713123199060376950009720842383,766318296273044086373204083918981750799691247210211472,93544713900518076949754974115111368598103162005649,51427657637490691371476998121430415700679337601379674321496210,10385851615280202633383372511422612,10385831787685473950608843332298901,82162260417084561210420888277483848786016597775108473205500054,10385831774387289934847916773255320,85080896432375420562882314982115387545,85080734143377149040987331453011142810,84415795567515961472821514555293182107,508512334962577966448343846543904821075270983419256746091426818207,658861771611115532760543810088627452717216,3451190793542474701037239854164830233946323705340157753820965656275105,41525058275366711608588738766741929277766084155872255292673287147869120674,305886717522455977111169187,93546141218993503319005064750207699692745131468965,766338758411036650700842832993894514510485861768276135,162181475368061670806605910659476072616,10304702135972683325216325318256810,3451190793542474701037239854164829567953121959833907713089022428653740,5675490061373874529646185635744431398281629441706916162759479106152622,4152253074679863381247499283306033559914115502121867794591176227760304,6277847120231990993956309670670390326032254714809006074036,37487819466751491221687,51427927296841680576614287483695679987399539386759687890708665,34156786144698122583623128519911610,51427902914614249713096683998075252666330915364473111169116347,2268149173217337386396398954689,2069085621009909281962577903452367049599173,37488107697127642147017,307090182457185464495024331,37488107906035926083788,31288488529444641351886,29856974723800339790458168640317647,29856974740725743986920746115442896,766338759258639194810712026542918570877945070503766229,4468072241212074200,308312391463996776758847706,37488252056408374028508,37488252021224001939679,301051014171944261736048866,4159633292952478238265358330083,421300192867137258441803809699892497329033983349154865766555101413,766338758411036650700842832993893186164535472583780582,110348280337824833009084591246181799307020939503849,36602375751213432482026,286548627387671304760994027,766333277378483246241348352628128899541491644913592557,309522350535431527503636718,309522350427358332196890864,270821817014423907131369713,295011108070930515604154610,93547390322082746882772389775386312839671978567924,93547211807209533169496290096276502815357078513911,22717259503954093552173531802118393,51428270746467305222802707702086261128771083242648609907714298,2297893588806168727227296033019,2535592580064181916615486482684,421297581323069179606767112737285027860684185274747176768677259520,3723878398533872721526152505602,276868955662447781113243910,1911609144309572031849968478471,28272896387461424904517590089601096534011905132504257762446446215560603919,93546676529442383016090641137902328937576643602704,51427633120555192870508953564359197177122426222081008154880276,51428099044096946488735659454989069161401657023400626647116058,1101550599175946048341196533011340173444645951165180194,766338759659878380489248573786001986998434172916640039,309522645665344290794285352,10142205174656370341023099225155882,180784176036588914836150370941794527532,6277847120231455776071544935714993468793711154132862544181,154206675261193696308501428277889607990,766340586492574034109461606997926042467644243078195511,2535573241235889101223127460152,34978125583383227967801,1990845768713845480738013849914,20447016290455841378974566117943612,295005647204103772118821181,20771713123199060304879221811947838,252573441568038000027763231499122256194,36602375751213969746243,680645826161727560357973454610199220726084,1990830050464581201713596868933,2367221859996695764190116358471,28272977328190719898036556580101720402854107647328473286687556423348824400,10884026937243897532080031589239174628882164051,164843095772086630362388716330688981332,259947093583189105867467093,742384378657265610703207999819185396471163507987589466,11419370059878176228596635327217068052824435039,2535592580064181918811824892257,251482546468226288100485475,1383072381612755373228086261663630472587624,1897367390834427033734629278650143634481201624525683994575666788623927814772926826,222469359995307095705201003,51428197156752348825901712016885094734989380608458506584369516,2297839181240535336194228267373,28272990819684794399464324053576806910856902266943157378163538172638046583,295005647258153567938292088,309521760131525973862295930,166168915966501173867060172761350678907,34481165978944268252644410852419965,2416686262338794028548527597951,5709682307680071572579706540964966712135362944,93546676393318801936921621080736580679553884006807,298640689669089370341255577,34978215690567396075931,51427706725247253964816376326843079633206227050806788633307572,766338759659878380489248573786003020196259479885883829,766338759481472418901003578733269488707373720910866876,2297893584083135722607916263870,167502768866715606147261295601824967103,6277856098236370537503452936251879646941038876119663028695,2456349906897856935171211405784,6277844121593865527286038999488469799273735391232566667744,849445820846277791846181289285338543172065,6277832148973389187387802416708794001823568217212544526821,28272977364396239802722071789008180649369967918721018310964707176452893166,315254232103630138382387177984883391549364842326379228595030739678689006004983606203588613536302089042263474047461887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 255828002969939155259362879320244607608993658499816272941017504445578813490431535569895341061128504754270505063981474346224868605197104284309648608695065771023160414860472923081610527293466270741221166303505707719525277654495708687940658520086164787575513197913896662201475303948986041016115175205314874119929790983978225327435812063176228658827810554439340562724958426948607045332145318904672105925844988356869530112172496382783682353491437134866906236712238487611830113472074983966194849739805848465006003587227040028194343991891011754904316253782056511411260698472668579807566548941815524707731310723041023110237765550041475778862546984188453703429652982597002479046766725249417882102262081015448040711555830355233383007921656585614079782433862384418102471498305504617258643167180814983522513105505713822109186953432028828649283057494021956953366158353248987623717536843549783651233348818020968708873263778089628094127238951804705766974066908810705778726449857704884930686461647056410441837887033764181006820664510855387644119841004258748208933060333956882796982501139515263414801104221150497247681421693626550001248604921317992513038827221156475017979967801388532895330484911905506478043652418286917677023991774981919526454297542830462710733136587310231299465722985127646621519331653843937355378576027960392204394412788001701887920830470032775404938356175636536808267549441067260155961871135153178165323114863640141685516032760750949678390029279138718021895249718499159388766406938608895761987229606020049787793964304381926407226968124526654408618105243337758802116947106178567372196030473446593532647396334961921682629446958065143279123163868034645158331102900305601114879944558908867467239857112400189997098915183953839013748984024410699500322588583538734082885487624459020777228050566929254047234377722491196395933301422750602680043798592755756805624537173716030010424921532023831568312049532146447921119609380773054938498220750475461396679276191448103319864275385894934210306026485404641007428017213835402799189393660285470675712882386642825515600723432974678760010883914034023242062878047657641695397105692158114456762266948338112760316220935672458755803327066763336916582314218392512577372349984139801049504941628555793343147845768962728097077798591667051330002196318584741448949569630338642229292416335832568267906981200565130952379911322780199119190371699618202977503831012647717498323760822873326827207682795755227537872008148421628969894581961717611012091369095996994995194093863646610189072718795834605177507766550309135744792153094777792796695092935458863631287369587758202388111045520951411618038840883186298135293366231500668888143609330366010397437374612041968160126377361532305509320400371016275163701766454989246178393984265585382985126928341205652625161634663204379963910439093378718307985131563156710895412568693369216983564801025587546989872645864964385413257948760698678403109645286787534226475698036658108527362229320469312483881602601031308981349284974060209649272074915959308485545092643957291774179265878904051580545170068774162879262878329836225325767959224171316154390089534244951173615263664494848280268397324214620407372460344082443463945649948507479367740436602000030786984247967004118795338280720386654082501930291436490564418645398326062095535043337268685429862823473894567521330329716893696297849038628764866143893194094647570177874467170507119188881330482703072745352840284925497038660469284256603267605503785765756698382956893002405475765537265809493713239596323029150742798496345694935410932492144998360056273239017548255721408145559114906823452395015527118381165956122484409644700671648)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696982703573979861394791169946106867526180,166172485660683059953377648982088296997,6277844123421857698325868199914805263567351623631836195387,28272802091830400691124198799911909115394784161757014469563325558983928398,93546676393318801936921606572150393288557701016254,28272977318316888570135762565288017395049834531309753519677465601596893888,307098446670588099741788866,252573928227026243896456886648697662148,20771574454571847336573745136380613,15416493386689754300513593473182408,210376116743724018434484938,275658111003032741124418252,307090182313070274271423181,85080734054267234994841383487504132817,2109692848188682590625582426835,24340010752750362258767647353645781,1852180768130816098759598713561,81756933848534357692519516704634186461,6277865080991121192999622683528899331865835195991300942558,25802968537076550938903069827249155022280217200026973475256833472258500273092031621858,11419032458559335565155635603145071473511017200,1851340784626054464984206805778353072548593,2139382855178826843498389613300,15254075620891415865506705872923382,3451251684643502829370358809848602217065545008094176111971160196295417,83085918475215905487503445102160292602,696981373615975810048128034555024592481020,89160075184054177092653566779575716357328873925373,1911606725867474862646328470270,1633514881237727916396617031826245684046593,62534056977470593939046882359245795128367848656708459289385764152382168856741249467689060896649581870387890531096,1238062155109366094078000540485,51428123584990841464284556441955968092602289800497636580961123,766338758901653043739207377053340813618516321755376484,766340952269146300020115849577823439409210158203972461,1911609144309572045044108012398,257528356446190116398082927,188614861694848129923722097,36602664190497867606901,11419370053892349841874368229376504693421157308,2386991415807944093889389046717,6277823172064020616790883819528029059119770814910312131538,210375526033606685415123923,299847252864026972618664916,51428099041115117906975755967226521253314103729520437970250751]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 55119847013301969178283680320181248406378345190836019653241534612566166509406739298870463162667134059007934967472129855530104987826778678206722271304307433829197111669078340409351077564839441986872452715121058891708351480057345626574846398104324869784345686946244717875826447584632364103722954194879172428770882553704367861441742236066591478805234778117994678639531625804450503695202896424263583104022343317587133127369738319325115942746022098409676167704491990102337041423324329353273555167180102626452020657549394738060321335787463206929190562413677447040645806621614210001002318108103767825646091370330733393127484538960138421896618502608535740511188848645965135954088895669236307981356291692699121580961521183222259091956863907382619917634448357197310591891908341559779711589086516167090309613809027521874157372498703847305921264235352040315848463771499935295973020307726460354865556570621256444578558621327496473686114329433697712833531577081430094153036884610502953688849389974521061282774821352800337481312911181962389061939944303684693037970551771894141846896887144336554803400406951850601778855790227756493126107672828256790115070933748056294038232721885739172942856189507811277456895048163407339417023454009486251512404794174810634536002637337165508835835863458867590566099921291989401725350335679461952214430553853497921000990125214951403004952635554960078546471863032065052065148062018615218052327006974870888280464245706472425089609495837585596859611051919129363898130394269527263758856082114350050253601512561031714144493497894398503978879938254791979117335915439223777787198752223929947607200742420312447075253544072456290792894849246165333762872259757620904382920997214701277571680980488665053411274703679926155241002311169749791485403645174565813475272879214006312760557122512346789696814251199657370033971682745112615759800671356872150043235812516285912510980851843024672221591048860252600132532497154735655558767159312212452961699108023180700416770487887278400559634907968868145092375551456026442805886082099379606916507679645536040923292087713443133609596950930201371604060669801982093770907021002559243733385218991938761152400282243443100038666016174983495359672479594345382782891543850431385150864611144952903741273125162080514895603961004228447737532789442157635865938403612670684494368675137257657673681480932921563410620706905784787931717760872833529688408880345829284228972487636987521921514950577037716755113865016765861040744085769311049713528350533564837291989292966909180366969079353017946216071428188023238615488368336526621268763181293704625459148467352333912876148800794801661532165650617147697351495848569456585671633826461649311457421051071835946393415398972154148840083989566643033019907992583254491458269806722742209567308580981201126367490019578473460671492713937364382936917325547933157984912615987794756515079951540602403532022064136195513232407847134815793959128504080208352993619231504)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2535592580064181918811824892929,421296576962238661816941803482457627775901961001334229098825165836,766338758946254534136268633256859740323606732341685387,766338759793857079575446981940985768258722532859227276,307103759260823715799805071,299849023751484437014686865,299839283870492571018407058,2416730996874286876269943762067,199393368086580535796344335724540636308,272040779574323240392764569,2535592584786602444881293978778,19797929666752245684287226529295517,3451190793542474701037238872741454126455963534969592795312663329647774,2416739461273719729719708134559,295005647258153567938292896,3149776432748602409534066141021620253407345523803637160341777455223601202471316647,93547390327539892419467361891592892780628514614524,3783299521305122776650426035456,5709682303027043301730011855023843929941486851,2268149173217211279009762258180,309522350157131355680288005,188755243744327666796628100949362486536,51428000964394389530863256719652523467757382441434920011607329,766340587072142928882631283788900120895769418975849771,766338392143570285450368129472139275754649414324890930,93546141175434037201976130161663959601441515416888,304671740017731695132978554,691534197289249229637114900060025834220966,421296174957978443015445111756964097253038308566848938553986428333,37634672962157171813807,2387028896198043255503705386417,1393924860663981392230912549000937551080885,20447154954256502023191889649479095,2297893587181972508024955383225,20447115340175244891023092877503930,2069085620035798989999774815437126276394427,304683104022825814059789757,6277832148973344569560528592098732971275788115529113710023,170161873905240657831284439499534675407,309522350535479910310227408,4558181610442862034,309522350427382513131171283,93547390322061478829181730690302558380414954024404,290168910637725959495101910,22828256795855903299057643782450170609354450496284760397253362183854939812322968022488,2786652440900378820685747532037374341962175079069137374719118605781557446126546394,10421538441719040612388050029858603770456521618486660836832,37488324114027913457122,6277865078066155452760346152285073312233241005997170273766,309522350157098365767036391,23041728506160583048569716004269544,302259497341767516307959273,280497946928776286155484650,276877220794718876200480237,297423793991242609478184430,766340951600260067645276314445870005395600272348589551,766340949771435614530393717624433122992583819277020659,85080734143383199721626390246577942005,2476164204180808097878546820598,11240904201946239534567874542024647284098215417,168167626293144642125332160143993220602,19229834001948184766542715505782269,11151701189911689001160292525915354206762741247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 260859681802910153746499718932771970723659974102774957875721654048357243879580667979265756453144993974086882631761149003052980643295033323352735659688561267405710025341347663053377181256636175887719666972451194409474406329253422855499940312806663869050433004919223927891331337654834157224524359959502028161177897310766391418029302852108250614139571750629621733690196684600031782442135171594325047847831697573133922250599045294253007940143578729487092982950607715619151925699127458674515357694151869241061224974543685589268977766273033082746339537354241808726035107077323117172320859300218993239530291836045439638720034369654137773328572396503887790762584873237894000398567305566798154051228996745354360212829538106582822000226745921694015097785041945096454752653286334996582201971513326352328307581370754110823389999869111319884804822016718074475573296402821650125572366029361908983085072174816986883638484817128964892003916046568213052230779795212708689277102447288892285722387792154760043358760671189534750541636052050087988776842432534267250999869599184256792584592121475682551401911923134453495235982781697964367596197133993318175820415889803984023583029625802619593282924249075962475266285234720691109725411448312547312931053905201295978121217357241054129436167709857484058843634747675931590959354162793232958269410983448948071626684277378881919514620860786571044396098942109506408092864484855758959000219076926322483610562425366615268165266688846415813625229654870939646245490954517850948735680665581263629933316962709439750543220229371737725976154874927684234616068578909638016921067652897985853399264494650100038015712236311757440353143355606985848881042940931031381555930012860620476257236619247485231731853568087252425508914247547190242851077077069460026595406839462391756503174705816936215591409899331217579070439231091798651680844241766243696693224675966973184952126663908171117369027123994516256511250366797532636782945821834207132261766637600787955199714323871136940012718171579274890710805492183640797262873423132460586167658207087861717838816048922596020076456523323764069320162736957266223145224780350353814238034526250363114031711102221682207295979520787925881731124251413479733775839723083034834527169977543713139915604925186110842722726340330002544067779521028863592677401474098331706883900325505538990135959536412644306327446095008108607121713258791364154960566570424547558020716467773998331555286475377376107618629789758852013974450582688813339846826663474457406042795047263349114467999470092936966115500021430733627881009306862601352113567767037044990803710908760841235907125023341061715174277212869943267202547631684101490580954327168364654593453737449213762617560179383816770502143353368975792186784887734379540512546052095571945295848897804958200413843359160366876062000039704733972418614156100892188023555645627243703442700699681336620986499160048509070221566479948676181706543077050488274394727909250846541021353903957442666220269809030286473645517309865937038520039572091484679852508104968839134346049992371561146209339142614416)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277865077701850479197149892644945818531221385419897089537,11419370053895270568283252249352204726299962993,2476177509301538271429878001267,19229834001948184766542717921701492,309522645521136743473458805,33832327020621847998572786104053367,2816342263238412145496437073991035959588054554057435122706555171941320241816219265,20447125224341233850590400831041160,85080896313541645766305691673683799690,421287938664852868778959736212435574698872794049045486737549307531,2971186667128732985183248461453,2297850062605929531583268171406,2466271569954772120498770587279,1911606726310196720415626014352,6277859095045121219618631639537003921125148169522776551058,308304569089632041884659347,11419370061867717826491010558451136931562958510,309522645737386494085803695,309513494981273472060665522,2139393737577238715814478753459,2535592584787088871020418608820,279289906697023172663291574,279290349526967332749225655,2287946543324916370087401500349,295009337021345648611602110,3723878399419406447471489756863,2495990595001978371718526414536,11419370053894946000210782734932662625107717833,2535592580064145857029725793994,93547390327541886261480847515547182224174566780620,93547479546858231489035576496715135122038695833294,51428270746467306337878081247716826176026001327182168133643984,297431910666723633908625105,766338758544955458761154000844204998916325036522909394,259947536305046874896707283,20771415959560454656424284305403604,766338759124785722958691672556175494135801513057365719,3060294170850177880286506004184,231610794790201125448033986542259182466969014404158806246561850729136718786268,28272950399513259896482905136195728303641899057709902809554281204574236398,18824057038719933631408865756589807,2535534550886862565077272538865,3451291179766843759266321896220703137988601987176015231681333766303474,421300192842605342915111440722921613526425923346360205640751034099,231612009551486281042393270260953505515326448720899520469773984319386267594487,305885979634683025581584120,1897312203586715753966377273829444078601158898979735818765124029079023191714901772,20771574454571847300551545187184398,2535573241531253205581731507984,309522350283232149005578001,51427902869707785341284794540660200682380146696873279558692626,766340952269423973754674484176484891290394889354129171,6277865077701850479195820583489811927108804770371542101788,1393964742047174118094245398241740288601888,51428270668631746612810922401533917468109620669322289665716006,2535592580064181927608186351399,11419370059209261834921178960469701169067241256,226096285172231957805477673,20284727257128865654763462301921068,6277865082452890716972562798261436148644103826845564579630,309522645665328900048006961,305892915628477941418536755,658865096222845454934085231954108244078389,1911609144309554017451727433526,28272154980699952750897067789013600858251538329702154844689026620841996106,170161873905246702608190652415707885388,84415795567515961472821444180106325837,309521760077513567076331343,2060165572996939028769177808722,2816295215745131766714181704199598446015734926452947412297424279633257899384516438,33832327020622881016240913838124887,421300193063326622514281113842583714566283135199191281408134262628,19960000754931576289883107172822888,22717259500327316093336241348226921,766340951867901669823708567319322690455278729611882346,766340951867732886446564633030179624859650336270757747,20609146729635817703698870047780725,2292222449743672630152914331697530260074360,304684728399063645894782842,6277865082452355390170191231303224963911112762497900654470,11419359164191994383858226556805156822738022289,766335470522969049207641418776975788277320429426094031,766339855741504888269375970360616921833112566905614301,421300394004153913105710532152585865920354536072782434307707154400,766338758946254534136268633256860773341219884495187940,6277856101159507616636449956388192588517192343193501741036,95279745233209984663586806963789458455413862266315451036391327993132604549377697238995180881340684661779191301099555805396792522587379019775]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 10347371479545222074093059673004922692692996594767177904358850019481146338489452117262882043022939166425044356878454167215421473101974702753310025020521791452856763129693979111659103873083523567927090052464315621280116661206764341771242571320455983418608009639844450857907105763512472012608601254467807030694060302817792818551651294517012068023546834734126978228405428317617762807623179371433872067421272732494946066885649578546475857798246602312918944505228877474230835729138330904324753465572890163475573375847477056907540529863861487278713612563295927399454841864975985760214915817626632602110422142171769135603055457296494574707047422052771672864689597986025989444162222422274811013988764770892305252699219663725929159111191596652343003227584899004609134283015889163336738498010270104881333787787503315578061025957743472589711035581547476230040020811113260344312207441827753358049707890842600867593631920455947357564221967459361949666030694113293551707685454714332482985322775515965851589864842946384640359210348608172976228854238369177649836933192436003332915655013384014768251619535233906950212451367623495571354969511171440366268425462000144083528178158212518721545342471380527827808977355691261014824111843798698136102810180707962335974049877318779571768005496225837083504384224163922911368092802086423501432573482253920870197844923289152696240961369362481641079542280628641490529992242426459534884130082933302926396315293433024521409757692227025340805165953054474415923816772124363950368598198384963318685955203129262552388566706462119218905710872656193935757945491410177028800341099025019410046014250090094219471504035639601318055974336708630270990373852812436013669520116593293524248854221647482943554897293197192147525491076487231860574118970129475092518841027266962512496229045273944151342993803123646791068872124046579066466354293784603801493671999684856920627592616997030785624700890927091564366739888714708996169212901125758229404725931184098422866752155912471725361774625121089083322095797924110939132500302575319842866486909854040339400367309163265993638280471253833209017883186925897591704587958161308206999427290295106957378787729430156163090744483832882485984403636608245202581278593403640429199388510098627906175330984806961318929428320279190674505716605885978634315811136780598325741322951509940453350857674150176657379120475582161839314472732833415270081920457750728691021023955126391053575625336798856980596594793405958795876642631953260943481446154878978118013603587764412136273112224550759753999925214215473283928291229443806718931167414386004936900227778173619785589429356656578318635931194075835885221158686379080247806851817118788639712617340284728574307336989695668835701555947869272067784917151149504265978082118446187336051386958610415895438886587334586870126715013172518644530128320676860237202365539280198384112982069904424587984670681544841938605177544178584464502488686552828771194703553419341810401556184179525820261038334699793596786824942978960264281401026085666819978862371732702581813371000672442692102576128581853879927103391970501881925464658223065095719323926234183490202924905518336517705603454)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419288354222411269611873815313155503441752105,2525623776427347999349089087531,20771713103856247263142337915564076,170161873746790377579661999218856079405,2228553227175538874366638174255,11419070573507581868995256812842644756850192439,34156647478486546852604745595629627,93547167009713169610630720357952301603663587487935,51426750325299422458369154286711229582480828033370542415720645,151547651352256277704899360948865118410,766340951867928892413062242396399760441817300834103592,37488324114002411827502,3451291179766475849587939001629828230714946681108731806014338883825972,6277820176351574742880646177542329670686938827017478910415,281709381649680333206663632,33502710378242754949591,421298183900244002479537008785148464367723048009888781146439201253,236623192436021264718125644604373086696,2773053395667128232392851173869,93544713900518076949754970486710217766650163474926,766340951867901669823708567320533682508398992976949743,37634745028553745445360,200723731946773708741708341159437513206,257528208872237526721671671,2535534550886844533084965876216,315253930976312652623460124820967172311150956926629906821906398940496148066064232548532922088441216590247317244883455]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 408644190194731976023542532698883386471616078282344150750378480931633480105357527662256209185081622846514701407157141107671428895678652020609281530392741683770905284844214753348485625085806288309938269949707335252332196191872169658811095067340719552141685785924911413324575709752250414487309819818799393719568139601821191043697114493604370528522453391677390025946724632098263725197299168806406263575246147831543087589714698429596576129896104752569487822151292849022371291322461059041214963823672157801517354985720046270548542155420613302673440410144628223869103362600487256405532768132122324203787942492371039665745305344726015088938446878294041919120276907659594580351827760356676049173872901440317678626218576213488324444203602704463677173052619027849526567840165092957269874654582809507558568433751573736904161210398970910161797500624977531094835816812889182237352279387716296951258653213516574009455246981625201192555433911299046325947983979828282400044574557094952230258971732838786793539652399211961745656509177462383520388124816959912056051855895507296122936419667607830050309412566251594798366580612534677934533141445596287854058073215862410454829639766201999441633077765786241544208724434082302412715141413770997068752394157204052583531986612228230186644247367877116680653561658984118794340940657666138606125236823688659255840490888142332482258048233722098170456655150184300903835011002870604747814967490339361957795764800782725032684553833553230445285393439431929539098752079997025351072953918318472261901155112663326340167265371011540131102781994157870056009285532230017391086286207455135168554822304223727739171747189074755450749509100115480421313868974210085747359519123440405547900684064666050851643791225624254822092191547287907910756076009952321055506338948307064263288076938551552325274320602846180246872034259513523749484468200668398949286242916012641233931216002056368462481516637119018106293428536922308194799026483415623126859833982074230897353911238470414800854988614649879831916255292938922800328787252833694183822883029756782376605879653880021060539879448204163792383979246059081244997602903954366422879314084197748945102543044852004588802236026070798848529535457453747937867901195162477797202278397856683942020127690071987327432278466708299458947063185033877985264026444551453827715691694142484927332511696095475155507855629961247680212140487815339974063403918085922226090817231583393926042698468884488072286734180471540768286460643785870332046495690898963647151400468035351092057009496064901942015181289943307788768512561068616958784906522173122361664167365225008473533405294660909172616822762104881228120374723919103876292373642424629971684971213592816444838182539712233278439773231940587882684744715288245572134825329324438650374032434130999699342020046279803366251084855992921643409096583811825694618843171359822555811547327365288)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93547479220147278348519756196182717103781719749164,1393966067137508825054237578880167137686093,6277865072219836676669072129386172343647858089324526875220,126291913823769722112944677404126491241,2426592200504716304403579646576,10304662521887146422262257219285729,2535609505025548417440689435416,1393924860663981392230911864444995949015833,11419032458559335565155635306988351179385451491,1393966071680818095083151710527745594668012,93544713900518076949754925749222345193398361895934,1393964742452822310167278806720685314323455]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9824658721571994259240348033660623210975112778844534004325566739636197559146330491322360544178189214140136391565049260039879998200462959075484268743667605470207888132504123522730217150793415498309462024521715856843073815894762489234310436839392333184390486448023388225304897121647638703924178535265779413846959746618067060084084368041781834915761113702321782210483845886704412338563388637686879368260491839046993061548490547876012846046299359989276331383025569664027174988312404601172429470876845883571571401034372851147657051901511668935301579907635229524847694371135950740691946713046873622920388671625385285495669608241910581707212563254996921257526553289550608027712872045149888330871466404323666392937812729042322189172811490843663651913376157969512863160047618511340250243899267665734128368253605201128263548313569861846072412138158783490815684546184933585183352692090576031141088569097241598651580565139747206986076857834708121661695002201407595733677570096267692323847959485146426718622014642201305113342382582712053673957585723902352573645055786289623372778510821691179692402113289677097309987632901796023985663169942054747677139260799310061955694919695817960202334387433992675083373494311625169958705445130246850613695408256257791190259993416675290362516322220138684853417411625762149258550704848757783473226216854291027624793976840702672663873427164633175410279487924306668515841649789404445730330666831187049639625499552338630289053411291725599920502706193754903225955869205107472754883006797111154700326466656210768557539299819828912581313139236221266173663913211946780195669319093150389222717011437703042552752332738301251912905242337584221115657944483772122356375011637685082851639271267993304331896815864260154091038030627655635438363267500025387581689614009403508907103684598933093896013673333133360451054906839595475895744914643828362083108333420792357671213463168925711838732801718931442301102106807965540400791165693412090734058640095880461929027944308086892557717676834042101052012599163842049270952071747103706501299023587442332460612203936516727144803259671100946560651426067052896218344170855006411562240111242611078486724041107666591633842911852147296616044015731281222516722508253140439736187571066388969967237482790568525837021406673743826761214877329024688427731985216111677132094244516299824682850424108748009165345909524259885069142359502946402221881974286428060577605901202529835790970469065651963080307177442813872050003844076154232400644809932825981383308717718073201494468647211230260461367284490832295080137060167468883679863985449871333886701586299249042608374064855624247419296526468541605091319742550952465367121728377059021342694917008536470340946874399131230139774584729120178889435588390018892983126875986139455536999373711810550467633103086150069592734203563659900721375379104829846700)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [459410260233473144847774745,170156843342771166043812333917028201670,2535592584786602453675776193735,93547390213192389468072081467106438340559871849676,85080409535713575534448354480558093529,1393924860663981392230911864502172702389522,93544713900518076949754929373343599017855462847996,1393964737909513040138216848721025955182079]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 25160631868741857192230929660655656307144094911388125936877227669126329937403130196497512890013708656702879356860291336923298589822268545596380462636576425234961744466649375853216883704309926730733556571270737429570621575656301133424089992821039730368859688507367145599914000931723333930945842828349111085045572662463932483878791498341545924895755952887857553229690041207265675276575602594019868316358013259546244921210342646599445877570062855087561138704678782205603698201596725584609374745482612591705537061882962217105900980867552051071806874424145956305324132038474224058374449067247621009603068672008377095807446742873595032501717993630331802793322732535322119113118959538105515982830978339169316934755155661590418946923593845956725962655876226813863437319541578539229775501372878592409011033980902781523052931239159857343749197585033276824718592131660488175243039618955133483824870377802575641989659453220994961545690766943147694808625258827558354840454944206113502673251009020576686498070170047903300279108433948227834558050089372391285283221506621620144615541409994488409812262530456815690005274052370845851022608891660168098067727854453138158404225308709158138392378995430962134717674414067438272849354103897632464952541826208347016786613788907280048703606501965027665890427248574965438442881432937079731065475033197763940613347387801506992935094438318024888769373000865653535192983494280205130881018732697606012494254270863045973835566793472941426061196145669941990481446639879907356119733615986470282686714942002351913652145497140181890871980752895122132358244993134626936367497270833387139124160473440290332789741715281259946949485602950798653176328490611187868389191006892630837293597708835270105274040918328657953813095764511220318601439007591391197643916102214314108945269313264397074272653456683346517648869442879215851547169774815940578040232407663876061342011561273050853754214513938233472229809123832331020742120944855452125696353663207323640783845116218518515308204253014258812191295078924165506186834356137629419500007723546371827505008890287865697421113708037637304186381821061935874078761408065132797286465965981002183112400713666527970923600063289668769098150532040769487393332570563802063633633217438115056025958037198182973291577995251667332554991311789113958232427416626798600578346126291350122645353057927057769778645456592924765170709680374631711435460992325659554681640370360674061946848249188886863928957124195877241742636522286071616667506882072682461065744587691952754822166655781001136390706653227246159719279680708690205791297659638081328064630424825049607220031462720303575622307314232282270477531833132913734898942566473431932176175124376673202866355987843140292044827877320795212377976794830932480476882949784260146377160904523453943605475227331145694748191755165)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170156843342771166043812391093781575282,30107896884559181428340,304684728561435147316409973,34535439787401395222134,275661653156333624854230647,166172485690399667443894345171471873657,146526958174881576885484560099765733211849093166719,149449961449543382721891929765198299251160958252672,145065456537550673967280875267049450192193160623745,37192960029468032153218,34535493830598265845379,2486073775323033812324343789188,3451190793542474701037239809438097978683793309769060848964579986323077,37192905966481294407304,10029572804819892725881456088560040135011791720594296059530,46051902816580184064465728351717484446773982634015654313384833969926846091,6277856101159507720085612651512202684780857759500833568396,4583612221354273617962171524720131039574000910949926255625475507795598,35422018535405177452176,15659882301934459951417496484361873,145065456537550673967280875267049450192196113970834,34978161645170424460948,34977837320018503054997,15416493386689754300491601089574550,2535573237251068093547833898649,5068976840254725538157805025237051913789785402272449779743350619682466,6277790238951500411557250747244923791586779135886352627363,3763492480381300654498920674980,15659694097567212688447393966241450,2466273990020272877568820819627,51426750325299422458369123048068288409230918466525593962034862,3451291179766622969160592922402173858008481164053383111056119322556080,6277679483068777155562636279344061180705448457694880085681,83767923236482936889780336701672221424836707133778949919651507,143238579490887045319526269233385958768428558235317,145065456537550673967280875274281312542998473914038,142142453262888868130873505608848746503686608828087,147988459812212479803688244939713878582310338999992,149084586040210656992341008564841458723801125009081,144700081128217948237729954066692609664833327380154,51426750325299422458369131689348444175424392967830910499468988,1176403598542600364434040344125108967563712732043589309,6277679483068777155562636603902233756092585868164371461822,6277679483068777155562637820965667939722373423820308133568,6277679483068777155562636604021092929695955944748529137345,6277679483068777155562636279334170961379230415002087339715,7577424272337227559810040094612610654164418276097830729413,6277679483068777155562638145553561957123200790027874776774,76335834781785106865398762024513194908865917224546577579914955,51426750325299422458369129030243257012929904012734743930517199,51426750325299422458369133683515035628573923254155834657912528,646759626862015759673768287507063342782793914873033091091931248337,84571392258612432027551317747599354360723933802695650834298579,51426750325299422458369133683515045552645976470646729820911317,51426750325299422458369129029594110928201753392550287706830551,61873392383454194385521103192955755590112738018634466524444377,618771586945156926044653933744757313695044579444087946336841545435,340167534289597024009490665531906047602809227947663670737346335171741021026013,41524357213085574219908528507312749951514230356650611381409506345191126751,6277679483068777155562635305689342031806421312533719824097,41966770041561307690984563141927658909381248862407132155274649988145919715,6277859095045611885010337079871794155970794231858485180136,2525685431496448285460685862634,34535439787402737399531,170156843342771166044028761816442517243,51426750325299422458369131688374660693579657573931143527544572,421287938664852868778959937678207687973821606557066278071559141117,309522350283243140362942206,11419206686454350244380640834339886977812707071,15659882301934312233371709236590337,51426750325299422458369119059654064972020381514458220014286595,93546141175434037201966209714912354300364613662472,144700081128217948237729954067725969637319068006154,51428246187625805702063176863424435174911942154089530159183655,51428270755451887608730202921213324431609648243064517537740592,30586943388243852857990029369292593,11419135907722030689180240451790885489588221815,309513494891214673652791160,10304583307029900516083011270195066,290177175950145443086120827,20122527442520292859427885663565695,692808845382553043169700395010931354956956322085894300118043899776,51426750325299422458369116401116884320886608074908188339746689,41524357213085574219908528507312728170120001896117981920308023924606777222,3451281306739131922351686071814732886612194083262338235884542895241134,421293362203354880757890541059555014911429620902681556647376697272,340167534289597024009490665531906047602810556932270531945885510978496366032825,51427510458053834259402870122143699373165930969030718567921618,10280480696139997334890996456392314396761375329633443847049689568221986774480532539326554757150719]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 240861962438232227761800652714668248283707521967971777591448263390725356807843104124479520191304549381505710627865753565027899036926293792984500199313153525626011800058920799843891981931390019899119268329759633472701770142916103623857885674831364381919472196209104712048814362544747759409059740310997599340098362951407602506842172575179499019437734941664633007454057163890470421823802262796117187158156942787788933472194908086843931687614156737849183941236570740157588906698616251217009987479211247859641440888274248839875628091849879675525949156253299050242641482650205973367912497914551687965238973578860656875665902868346814328655182253961139804587232214006537588838713589356780399891129495656974527785048252889727998928094827947607217365147833519587275786988443431518658783817946641919094445028515083758366526246051752827415584289562247439503946162565584770338239415227991051863475768066906432406631668009112736244654886416415076796741594848305593241534725117088339640074072486944661455819897593901062951100663219336862605190023330747214964493695356364035722653427550776903471942270831374542729132511864859682076673514021930448444054278013952561239444973500794576384439781328292238357619852273989366501604539922164383880502866182555648748661757458213387376298534440354738725234718690036373583650835702403819503555907337335418862435126763024140271180120759577879757514588871332209447392063629781578529900988402333583244555406832598347363790413662467192059227244800517935701209516237931276608401333273162815811629621732858682873431628533106118387317244931213050010245376848434770424134809866151565189334177735139722294595029472860394824817559715036894888327020260409963220595675263542626172378254746696910539783522084707562295209471237595483750067544651348959918469476905115850902326479289801279497707718132753096844306162497839295238807004632092777376541966439926699003140802604462140242229526704073655260549214966744171280186693829699983752552060325508152017054352180577156710148462643971564706447462042932842625918386808776449745006687048990027204202502847284857035403933355597327681235024144333025517133950038033096235893017654080187982180466547814607929789127188428887612810307648998741896547075274492379685764079350999952557077347401184614579435866976502300557759909536752622921956122013821553094618023289835126490017675952471684192618691502439147908032839997389994835774612225115854307820266142828778556858333403965818439252607965476390094402951138207402877338470319464141852247154057765010141207747970833766293290461033300224007064276685711068048402833872896434389664044532545279676445618311828889988766415638644723289672878771441329568277485432900770120579595938716120832328066943785728099869260888925854577961160927196051223053963278449609210030797028390516900096227387347903466166078325153105150151193052817587154084251026821717951439360028070755657247382242649432449049900412046539479023528209962800661594911337183284461778395442707283641180827962280102062366746341228657767214178293366197221156234176216891124018194721382781368275582251171602938643787886412030577894395280045147621160827949979341085251279761679456344310870399844667983966873606494066661957905068353110911847199803532003638322863942045456150371532440710)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11419206686454350244380640834339886977812707382,766318296273044086372392688525030610040034462566627383,1221300928841405702081257542186153624649400748793051194,766338759258639209432625638277423256807459527123712063,10884026937243816481697589070641883358520162374,93547211872543747618316475081244535570429073864775,766340951912508618031326164567399387235852457849829455,421297581494720652074185853512689054154419115898595900708682643538,766338392143570285450286861172346583119107733530785881,93547167009713169610630720357952463759638451894366,1050916911656516703857171282227282841090152,24340129586531653062113214096357481,10495295802607125881656136458337370949040467725545355786366,3050356800613450082207563692160,295012731564574978445981910,1361285003019142990944940462579026597689612,93547434945353873882950304340224640608556530710953,33832178442429691468968392284322239,51428246235504598002946174120184484008283158675746526621120972,309522350427393520863951309,93547434618655551978108418781701704977549073234383,2535602258554342601146195556817,421300193063173952224718171457619598574169795764326532423892777469,37783454024602115389950,24339961197672090489566135589976575]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5082834943316460974530773708476846798029939344765541494620874000907477257725921646425549232341104496943346528620144229439842689196827753431096009794737180600241801046447589104319510661929347405087901146188965326362267230499583797140433566338723950997204652453913227063660261238666688209980325413755766766384676357348956015118595370040651570266271000512577063719799622166322889849523720707568842100664815852178437140653786590092373500005074468400793809513176256689370131885054549378948549851602204877756894734945078076879401782426716799429788606009286957710235492284130633518719106609566614799301342323224764155764535382020710569444368967965447514870624588282505995796455890523903857817615361583227000526734935449868636603295554896717060708310542716342857463112807152331881289421391700641486319243014688169699981326974062363007151219351633296353903365793284986260217364075176185188754364300732427920576004242484665028674742010263274527321739819355940172200302535377960380837918168926124712747358862419682078871732428122632932893353060826494781838052214114760564389838821299112141943783068648135802116191895545536247221449433955115388946630583763813456593087635972303328127067587860054083005718415564122591248095400585222303527910570692088911501020926673608823684487523204832005744736803198011363645502930453430770218087484444955782662787408777784453438226480895118276906613350014124123739755438408366435166565955081938933065288994939454310239914478163984773855464631643991007759891835105233579228114531656261284436544692572206475909773735806811002151532604258012724219947219567214932128339706236544952700517422842514828497345362362269171180546161668098572585421426781889968877776095132424365763035724658990314925197305955571162606584462781377620021308951323717271383481446817867462511845225715959353458729982048860910564563719454720879023023861953837809678151969237002155241785823849946970651456827933215714565013476549199094447295220602302315512975657612382768297774367704799254587907841227448975759887545967767915729219927613162825789302853544009599944170359737743634250805879593596267381315552664809822416361955304210974664529731107296818471230636147216307545027215608258309460822728591218053792763542142580481457042585044438461255502958829293383025830656551856934659789609867831695615894054432071246465946014233938996531156318571951282696699493566779739054528545756738204524850546917016091178869202492711531976360994427809001224870133569885252084893895676167665828177235679559028025160003996819524516652162254894534492491428997080913029563962882345572866232217040851855059538125389297335936909408071735765812004156095035640392263194302474768934957138355951223419609399000417935448085720565569177759037197006592583127758627589039500709023117518238093215514116584772568887655065206775660206419256863893012957087193953027154202712166933372539347458658224622023149262310187166446494999747732204843044385988294847384221975848694084275684)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [24339891873029890508270741239020032,51426750325299422458369154286548980194662162047908659631634948,93546364297228873648435028144444693293586303072773,93546364297228873648435028144444693262799977495046,93546364297228873648435028144444693328770675161607,93546364297228873648435028144444693302382396094985,766331816322898932927979750559290927551130987198691850,34093528557769791257103,32322316867520503626256,34978215688367295085073,37783489987423336544786,1393964742452822310167278806720685314325011,31436548934596890376724,93547479525042272951674296834061380974750769527317,309522350283216747520440854,170161873429871682745860565487171582487,309513494981304264292612632,276876482852898336198146585,11419370061871368709738478946910309189028330010,301058836402119036642310683,308303683645916501410691612,284125610047548080298375709,280504588657459513487669790,3644649025913052998198540941855,11419359166850450375428058302396569542741899808,93547211785431461686556228435358685988024028150305,2812710998254018736017188764194,1257893374253747957525649832483,93547479476041612115059159305441848724529570298404,766340952447829962592499040998766157150037728380238373,2971207224918288568648252930598,34156647478486546852598143961938471,93547434945329947373368075423395186680943630268969,20528215268028023045654385540905515,51426750325299422458369131689348434262231490995746435297491503,28884667045412752040769228589120048,421287938664852868778959926799807717640838563633796024381199006259,85080734054259980406329507454762236468,421300192842605342915111440722921613516515149034311523704983960117,279812310759717196690323006113727822390,1377618556631348037191182443735751471839799,1372178029771351357195844559624349263772217,3451190793542474701037239854175721263529628937877986616283022375041596,618771586945156926044653933744757313695042163363336148154609089085,421287938664852868778959943135355171839517452839457279266314304074,93547211562161028175344414271512174780365220526675,2416744296976998214633277143638,2268149173217211279009762818647,291380788206617160766241368,6277679483068777155562638389100946825188213447099750595194,93544713900518076949754970488628931525620075510434,51428050007240467463183996958818605996860152872817055705250474,2694010198065413158121932995248,421287938664852868778960111917403493634261430191156130470867810996,6277865082452622999112573436511738205971294077234982599356,11419359170842272489374579214503609229007829703,6277823164025761611470917688208793377006475306328154094284,6277805197420624688877427378220337429761996974299379317513,766338392143570285450286861175975869461105697631943494,93547211562161029392378130639611159832523335940935,93544713900518076949754970486710217775448405228393,6277757314607990030309035102915643451811847116228436343661,301058541290275639657806703,3763488853161065929439658785648,309521759789248006552533874,309521759915375184396991364,165506330457177641579229992759609932685,10142274488417794773575698454854549,93547211611203566671877003429832037174298317077416,6277823170604124834580710859541265499727412222780503407533,5709671416650001093292444353842937426285738926,231611457330887172032078312512192418453536906739903863216510690428040900950960,93547479220145949039354701858451308954636388842427,20690266514104481376711972817025984,93544713900518076949754970486710416098758753696706,93545873566491654834488511286735678272607958252489,41525058275366711608588738766741923835906912811267200260545203377504959449,76536702037317480649841507286055840263196740633294006259792880,5123008627898924659758005593315527673875726291930180435903189414755324,150911463348243048314819041146428957611436151880703]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 6611070324995765897135951689817481730443543085803906587204672715393656135734762457760276537092195953784293902288995016377680494818956950864587486863207166861123700372255615282928022545362618811987532122654334951547664255161985896952398600231245209201493423386209876673793986480661033845709551287903995017197437187884955104549523736175726787922352767623542765115062027774644632200519513057713105480572199348104623591773144615377345052205799135739514471552965433748239952397002897395664105355680366615393957255166207602298920422624092072075817019083137895075713630471015724354140185434547248986090605952649642490637101028762130859420098315102361171567577021268768209670290114357564202707479714842159772183082109554784898140677660162561876616994573194086932194736510575323105506687611245814970265199068052028801001369454866454357732208192698525251233434004797669024158007609309028061919189217976618733273186148259294233752941285656936287639018839876376261025042776957741413492358417543258591986974241692991208761827206796565900307662557761867863488764343270512785372103928611089388428055067133478193876085305967995990191104608817648313894250466815455204117874861647746899917649513112151293129576615234805534095887173248794673178646797413990345591455273981538904546617087243466208912982863992511831618467985639420128313806761569240814292619776446023558516730891953937265046001004185030122645823061699904888541196237833456915928125090591917304827146510457390549583324035609436039853412769552514867439706886419323853083366841928370113615179931432369969914787121491130516067670524288181695739691606689982243682568643182812605519530916664880520538793944302945814627522791078103617509820175708440594620872952590895919384470593216882250888403318619711147467502702924512332312449465425466848822613745649340802436601689173087127319966317900231905479243727605831450977014812789127792131711820566597470413659662805611140160318519418443115495384176753837272971543770569030552709243027570168871872797072387417955941151907148886697471443026022476202224624179852709577014818788902756035355918902216038021314833259407040605415762264237570094727687762493276935324184473544995538908440270093454291035319204948084402165513517895790370720377028745450700036197147958485842495651133593202480530523143475175238624147168917986395067265372144942319370367507474065816229135967115840419628172247463832038268372958328957308836896892633783619344797328179942145867744630957539779558108333463729504958099082295185216043606682747868892830620152497186662728588289125277539380418101411502199235262776592491738461036980362410944208571235839398214082799784968388207242053120017025110230347218637825370424386258558942121963212513415867140464106357543499369869217129787749620713414288496418201824710294982733370893810399921549904669131296080543887216056080898860418215472565954462293303657449438684721857654997189723943653624204815017857045779339380147126785312013612834302966174142308330015434053101520072641090789366551496075941884867566548517915741517218862968304844628492141837463309168528870100123155395151048643994319517906764308254513566539457688738219079909116829036490258594519937953539585197179134341028768210944039362302761745564106460235748)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277790234201620101121516861949707066808846595205765708919,11419032458559335565155636045740993379718053032,309522350427382513131175081,83767923236482936889780336700049371086436223865821693928586417,3783299521305122719464814525619,20771099040865620854922400616987830,1257883702847082989287178288320,20284737160649179937807856760143042,309521760131561158234913987,2535592580064145896618318937284,28272680767132278467264449120297167231802453615332683021388439969993243850,421300191690042981466561594388476226425295886563284899418600291532,93544713900518076949873821195323985387950643264718,307104351286267039396543695,6277862088932072742052259470799411879852730283158047997139,33059375942923203689688,11419337386788614451940479583725704714811882714,309521760077478384851762396,11419233923001571490287479021538658824081554655,36454819997761696742626,309520579377813059704208612,11419337390773377386031483790332134576243522791,164175317381547294760697213419210980586,1393960750793482673103932692205843221232877,93547390278534581313157455123566611240021250194674,93547122517116453115243477306779620847550891212028,41966068979280170302304352882498479581135714912765757921076743779119152382,421287938664852868778960111917403331335366891172314295132444474638,20609146734475357922947931190246671,309521760077504773130829072,23041778044314926414897535674629393,6277862087102742417410161018224842752005356046610714082659,16308968923225959355039567047179622,766340586804533986500263796170024749514106722704964993,309521759915375186545491330,272037975254912675455843742,6277841128439939657411820653994022153115259334554157497774,11419255703731834940472630850047931733828353455,766338759169392671830923267695499135315198090489019824,93545650597154617774560935548991851847062016933297,766338759793944191861378742187632392158266846963219894,93546988603751581365655508520729387803244838174137,309522350283216752083877306,28883300214535773545715048137539003,766331816813607898058378211064289771661159637202681276,766340221295554321445025151932438384909237430145957312,766340221295543418450361435680814636606566804233829825,93547211872570334287662199347647895655852621086147,51428123456270911410388156687095439805711138591611388636609988,93547390256751192918234253798419021136146963283397,421295772610421269243348531729634924339418697251466486665228074438,6277847115845345008973392669297681602103638259186694634956,3451250032710899074023018707082517031991503632637487172740145931369958,28272626787994351639076671914912436016923837236806466275473310716315581940,1897365583129320466450287499129309433535464604610065210977293392018848423994998271]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 43898670960491725083442781084764961533757928676081430392908044525674465655566483571291748469948938971286802105936495235257752151190763880990305206049269424229745550837339515883215728863708567321191686087861454150420313075116561022414851303951025906600658364748413726143919509091040595584914063905439120105328874972580297149164347030572334458250492534108492816683253752363880558783989640485073944728056219443997478670150461259568293852601481368431389386611919103975332717974938472701701064920768293412876945903932464439621146978009212614482883948063848915151267783003355384980700362500121432401621823080304970015962104727893044664748024962432665193884743782606306134778587397749365584832389693147436727594934328115707237499643925644615529005789745758667671522062055922348289934359004162426651268559854361754454035809596558312580996495430367186411458385183751399075601606198394403037384524214062826026066381456056493700129425521843356977390933626547112214431719664470912060511334571413743072267090943264686785939783586180019976515649789282150959414249754258425060759632409899922176804693880114602896030668075199921683788496174756086202877270590191967415773629361831061819417205303318645028439641886541676161045988017977491390937949497204532940123791935693045763985519765271378716383240687824643292951950889024077622777044047556952162914550240334893035957255124920010850034728892002008802687621009229057775100559655062229049450060359152999292925021812383586985647029896768847385819570538512989570493420679274551796691054198578647329885716296094937918840356121486851991833909357652282057113784950180673968068028023989974222803597055732002155492996323813251093658911804060974008186850677567608339135198027609396219133969374759008379733153329171678278141422041077436920629318224530018736365556619990173259084750731831048965805242924274033236305045684240521230399947952142175018569996757463087227974125188171881752285303833028001654597817047042325827284795858163941518795124387804397226431456209090292513729394380718050128941288065225844113503538023249969044529047094447781132442152072855650648088810415026244318846295819295847937586406644678404666532161837438824626717198880506858728680504544867726273465354460555208202770266968811323409277947833991567892670468888764246149859590072549147311973810278305230821856278935672644943254987562528371959301536422140197336652300394536628875311650108252830872497720780879344933257371777165146774657987943998592579899164291377420042708540117558960591044829390943146760923650009130932764083237908377293991524482743037312030188358364178199529660643461969810534925227317001912028705849353372240534164972930318346469944655784522415083628254836034809610402645180177450972109713588710044420378218092382424101908086838251326060544287612698091077291101021919701286916977452056476610101258648931321044893950020677197421299946233862868971543271894943831619402620417970522458428679257763831458588925699158387063100597142370341194642897897197)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [9367714309161590663776013419285736226524251146836870970959,5709682305021128723940343274615998144524205876,11419032458559335565155635603127048276760346525,93547390017165154916862135714840456510908054388728,170156843342771166043812551638316236793,11419359156883836604989267757215141392014557181,5068891270803868746925632415755650697617170324627404970551825857789951]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2121381108960215082934409570661049546080150036948240367686904133805774204471975627540192977010016913962006497523730184373384253909933057591914740303759582548465163703834920084186043865011238781935999923205525385609517652573022544238996521985898487459951279880796278712228966555097610698419735948847787352073153299173920004780920377309360348459829408983438457868229705080894941729827185245161260106487718295725169314345740369071929052726703109288971230354627705383331611238721102734327253671941651740062238413986614796816005966866498599894398292528120778024845954097369116165802063441489518333089854817630788776912166200486578619486843831309003744223758058819990183903190722566056581265586744326599342476767328691422179207592008228181289682028870399814306960544691627977690621494296933211736460121157415679662163710395099373008882054213759376671782694777018623739479595795499689870572770368486465163704800303439898206542532079063077727982569997078961546643939752170333351872909621518659169706334795916322026782812026151532175734161654964278037142595208497756770161308135036026324415119108841042459663844427842540934326084657491045310791697063943887849831328092416182037322283046211931137664527898236899798140121721311369119449329839423039874176108073169426643992525457677278090026751476774548181904155142875226106964101276486121707771057270229292374505023989700212253445901251522247176029234508708828381734046197587620080039366293332671322491515111583270280730258301457985812427655020832591142923529194814370220531500475391360749143502603925059350597803934312267901404796583536769769109507453085574633630668146665176345919073384498672807061529044282152806426489586505445504894464077914081691651783657871309201334357620172305047489744545382090790711835077886204264758496717026915545295078663788261211624595030510740604993042330037471901002394181664355344298414092660448992763893292818207140326332138375242917018365326918703758140540517454095253399791723459335960684309139658553645520398165260842405828954746390241543556289664202476955311267248972598032176194315088580191574966803082183719214716054168656215648334526062324770858191380774716609978736305044868058918377985540275966277521292090656035917853928111078192594427844085675640041489286258292308937572932593301806756721207784322170340524513125325197522402230707724061632737129138802399760306659814736272944908636940411744897077279514160330928724733826443302971891163763514762464809611238268760410565211327148313124161578695325691862940180653571290128486917961521264296859808528633545231145889717212973163652748851486348463397709810312347230127817714524615609599949423356686303170961486161888985013709371853796687289956676739817026907533696441915432406776267804012166121687577311802641868559169347747188546980659780781446359869673400639555024242984172483224376276819712721117)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080896392775852466333774888106901528,83767923236482936889780336699400294395261258770445713923817558,11419359132954730824812272426037695715931340887,766338759793895212468595717706767905652264021750366300,93547390213187737170086834261551275187372704579679,93547211812670003804481112036504052595590167969890,766335834515704956370180074060625953394074789384470627,696981374102783342633197795423546388791398,84571392258612432027551317750357831420480523434097234138284137,11419223020007962449426887075618365612584517738,93547211829011532865790506192590138290465729331308,93547211812670002181838824933282635807062714925167,1238070616261937829774353154160,51428246199600985278242818505403017130363123774391310645379185,11419337381469917230474877173549226200353128563,32174923050122514120823,307104351141971531410653306,11419293825326951350351553861599474934022062203,37488324131624394473596,93546855038866428183278856941180477575470819754116,170160737931874334488795169431334731909,217630704895485827718135942,766335836299993269919503894687835269180432024008573063,302259497341767511475601544,11419310132293894209673535471288130092653789321,898050375268757043622198522721922829771041854223433866,11419331941602640708781149486404084745591505035,6277847104518707319658895053149777743326112934331422261396,309522350517443509487976597,11419337378812353664927606101240265758849024155,421300193063314645506980513667605925672419031900691631752516911265,11419337368175933500700200764238860634272743611,33507709397909322960942432741179581,11419337386120511443796564900613976434922668282,421300192842494594340030181307841472762075587938042416623626141951,297423793991242603572084992,51428123525121888392650559600061355846233283739678170871677192,11419359170175386396092695026117949893771706634,93547211812675321040982805358422394606987309924619,6277742343715968042094693163605108619646858503011127705868,1897312203586715753966377273829444078601305912924810779077153120296891175129628992,6277808204827358528021209516669793203281979244864244990275,93546810197789993120660455786459794982747872608658,766338028374016071460754801800876716324432843678073238,93546364357129870287126656602139723363311483797911,85080734143406167983456963770077594085,766325604004243640049752578933690635308761537362444774,93545605957549272467010812858116532630442848207335,20041249238009428816297507058794984,15416493386689754228425211498807785,93546810372017888135339680791690881500754884870634,10304702164988673919420695671914987,766335469140295623644450453745851010409392772177904121,231612120033352661146619413786276308922528129718637780271865353778752768098815]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 114433537571649377995688571251239324839455514993167030050431197316406924099786885183282023543401204448311742101335805167424925562776653402714830948071794763531556817031298961398784912936786354260849262528244155820921682875487556939659669785137985872682923634297412756048859867246447170289820208123723065972493313757507169749368318870238404608319110014716247723347772216869789751321528807753353494229197180060511931054074868956472123866265292410180065588949302882452335054425570423654139347076176411896130209587674405587447753582228340562309745108734767835407001185297419624843600800579761115572951136400513589599071591399421211272001646890972242431588635081096870753075114717630373854247786815837705059705506819764576472696702752521846263640797366774496539869407072259468315484043232664725052429301561845697896173329608341637741140211642837050103248038505914811792836497412572217242190974474830414231320679433774153013957287418984212859391457213123601265584241341402877996643665487427536354832059326768872556691644434599078115939171554645191934545281328274946558379962200654539906333349707041874432221606124958923927800091366803705249873629594191185014183634961934828042883189498813217504672201654977127515181747534902593513051053531389082662785045119792466257311765185355808954825579092679008465418487424054808966772119843208376763674809336054220939229431020647642411919266256082313596746821797301918618586656768589195205404216092436687697314454732793838495803168108555578673780277070159225704838066658237944178790598927161077555904805419972094340946611798129164598724825761468217098423826792727791017101657559274079698755982511966559315558257970427334340432794242951196596129041471371845567736477045141605213998164060736363295206385506257623379079284290985882520069806851383484833414580357300279712409007224324351234082006091979011780019146453894666844704520008895527389307443264083497943398338782996371506751100064573803885859140708517453082137755955068103353812052641861226362219784218924601471637383529895754927290707804217374984400666610183610349066911422020312558128372847060062679261817780659244543989228103781608576959678120149172462979585318867465507052709481770630716419451293064408084673069535803403592498771163884228027960553916997592709506398255403299076616561110879035704466035679864445372478355183458892399205633491249404013240195173200068828502986309285391760214147801904892467983850190285588683261527275490939399952627737524789305665231553966579707561371466849562486626288218109027132101869829883811459234125992096923380256859529020819183966980453543581123737311710163695541661404257954357416834717418304684249540793287954880481152986072134501753040410519341683849177747925746657638655842995371292818364878510839837887388259329050134284093584751827237291061251458438001840863528951995537240487155142027136810101432273894881119718665137946774370474881374605022158308613950675819037240715548380185630687308231194605635670217856034572726045190797222406417375101076068)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [5709682305021290874227668095783899157750399617,302259940063625287484916355,41966770041561307690984563141927658909381816918428839116292153499076608694,2337507670653596717378963686085,85080896432375420562972393574148489931,280499275220463577755435724,1393956097927540438185042974047701900378927,51428123552052978974544126879678163701017166683085118903862071,30586745259802043801457001245655865,276876482798848541182444346,93546319581395625446951349255689390901093520032574,93546498183377138057126590714409116373266197824319,766338759793682851680432312635216296526147790942159684,93547434618655551978108418781701650971736940135238,6277808204827358500785327477378766536365877031282352243527,51428123573018220051258910035432515192475119888818893047120764,93547390322061478829181731901294701603457192084388,421300192572775379147633736782946683607234557760567499425363805174,6277847108903212231651603889029134448624837837029689967607,51428246160675714171603944708155800750450442160643609675449336,11419032458559335565155634717413125559300834303]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 56817986179832615067413965110784572349568060566002518774739463347344909686602791957264925476176804892360190202535653925434226786834360860634498087898962342855155309370780643389304764911898054132954048255211804981498993704061011105962863231450977862625965429958675094739613274514491138395646895673536558874757467738261588698253495328981865723223558755294463229096867794642791562199366637505797629020237279276317763918117761293372635776592048085875559171274774396819053980147061076483508554530394861702450428481550220162267506468331188344240850950171156652465771718658899177389202709779760243236966261623265568308883958837330759676635205432228016670213601435823602376823336655299972173186593618883075664420538616945826379365631189208921209828634538966811014087654574473835377221710239862516328509477316910706855281905522745292790411389581716970581333182352779010983106531991090328734804353052828480570235099111765365032440587863402383821429942384254207937757338392693760885620596952003535721949660685753235279221493125072156030245371303339479125691657967336799404447769798807171077407182151394232183145420026408321028785769286573067243312310974771372352976788520034003478574068059567541584755364007914310160908342637233676570665084501159833736903954476234629372856226820241503782750384748895423345025702350990078605350839618992176929453916299191323286858419844012987991718803187724308205675878446749982872492382067852217350168554256725492507543577272891586325891873398453171358599539003808734259687972101431472069621561837737570973796804182945111074306573996166485730908910604338158029113836475492139199944074995335182731599681266519407305877504666391810089420780548136768709760466692632623903108825774843645215166146195498337225008464971498895416577291917726110573426320180398917814217658927383821622998374747685553423977885323656124632337571753622786487763273548682914443151727044280662889683472548796275000681971508232908512023501161045896899049168124603707650338600099670253841663329568957434887915814179602277937816027348825392790906712785837369661528476875659642006842362531564301827165835733882602802426411386421028781151881212025155547096274465668756130671138751124175639281964805226871428497067166279251673820582434927801719251946837454417737968069823501483342671670884046175248918509908613600336130768567533728933524032584184048049394868312235341410908694443896599900755238227864092477053003775558884253886428469645077555935471224846644927195174706469415804670341260639947198143888327712231131636437131045970395826637916554866974513637816577946422278532031376525332178449175702032323150058849661583871446010383778491786212555310880622483038685534699571595424614374444991235101718134189062812426238229048145396065981951468392648816242558024483651308379441858151439341116056673167349633285609317796288751351415401905341856324907398034420141581)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [34075567362503164062262327970939917,51428246055913449886054882126039176140813776001537650281169982,766340584396026281804664166659698743952675513922503795,766340584396026281804664166699599199318349833933964415,51428000967388641501064797573225613125053381830801674848355586,93547211872565015671907134166328398151261527393541,11419364577472601559827689611225251003698693394,625343158532383595441346658505476706879548181227693065975830070552,766325604004243640049752697784398215608143638989030681,1546411904444940400874232026308502719186204,1248239327020688904669587861026409291243251474921080115,51428246148703092758589188002231214615346942018543287272228154,51428246223543668826042963800455974659758375597224752566945093,6277862087833493236075612477326647687826166735602677892478,297424236767143572424836533,766340586180243792693455147308706557034892071550764538,766338759660096179813756732840847434116784830702601727]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 461372208847989004411134285878589478447031532017083091583163009190284512202325892863289174718191101952739807850511829253259644330051048382054420896107221004633076653456809190203828845442982923214362846652393475788250522695797795326547111888093309192088559251272155479602133480805340118393058049785424012131295733338501751020639206173516679583517235387723228866350069511692870015212636463247243771066008362131364802270332956708669448064607075812601154044752362390232329056276011408128065910385458096494837545349963771451051353872597343266817480427246904389090757445941523443404126298758016348575854121162534810307142650882470467799546006255291276535164906952617882535748001320248414181327164630937468385563354288267213446670782989015344379725815778640126301684841936019196329147744421594802753886385428666072540097810442419443376136292514485185848012545689448059924030145183307167154883713363872559348657105858399550944789319123345790634515438196943352037295059476124731186137083578716980127384223767601250823708805060576000810600704980782307186524591065194901369726272678760561832414700135756548096489368218529604313487354073432013001757107486245983451064498840539593055815955834459190774709827443784309198891907429124860295639870429005279954168112300961738007573405430878317355218187378959759476972657412396847725197293566205479798349620784687917522211555662191136449576409206914951859836777808294443445725497324824478286592049942792860750226403703140112140966061768637445788740566388122127107230449072124642906878552604865058418514257163066423578090921350280186105579530953320096557253568932061277290141935911932305516533688888699520167137805233020419079188200964295036419042319884462787213429192019859404437856839124612712181798788372696571114269709986710626841873161368788163163012896163816668815937553667603763417463100164950463703463819276088834414002121861195668707964415252521929007265491392634811290492369309248002688456983302503400078624412652989809710427567017835028278466831131037199819813814771924266432495920336078746410966861491528315148202855706915875664189990456061818121277298382078284572368977070398349516382135757510727228533362360135919924469943870827111109039222330439255675298940044781124720164791715366994639522176062318907317308904653336632115948304047071502373932676138021361296457043096863571596599856454132669044398807493201229409349788574315057417310112920722234652798154133316678041609633305490338453489585952683638928063695579585220488964480725245061635809006789343442136568691955672213392619917725623457319102161697929101986419147040331954812506476099051902895777829477956554102447758508773936017240302746033717395111473325152320569053780091915982479283361475448063545812191444715617052187308716645239366529984124452585994314190754689783956554137482440967658964141249591609540274851990045996562798013188380540116143865196247922010059107678752729)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [696981374021653712682104292167166415259176,11419364577472601559827689611225251005846701618,691163340825231837127545425807770727078857615853036260509774431796,6277862087468117826742886747775726479647095980688694789809,766340584396026281804664166662118514413576408255121102,51428246148703092758589188002231511753599582563920115421071096,421300191690042981466561594377842240189802352307300721950523705131,3451291181573521016624891305258540045073423163037932111383951517206338,297424236821186767953708869,766338027704928367997701671420230353690500655218083668,6277862086738259065108630805939687987433588706780323956624,93547211888903224178295375696626923562726411650962,20771653682734361564889142489171886,103777946183396440812427941161136436479304009697199,6277823170604124796467091922402480218020100521613485066160,1911606726310340835603701614513,1393962081076163757409692458058160568453042,93547390294870792975705879128520991531921659316155,11419032458559335565155634569604976990759962556,77103986350752824675209187641657509832,151550166658241963561844463319507191756,2416744297419774144188091254751,1393962083347793633018679545540252712486880,1393938153349597341820758988950514555078629,11419032458559335565155634568325937100374165478,2109704938332592719011907389415,26566248156187234846696,2387028893689268060276178307052,10973017554588723102339431151721031502489110509,93545695160530066589503379000989587157708457822190,766331815698439952420875998756671377377448660808681455,51426750325299422458369108422746756430675807934876900145645552,93547390322082746882772389775534139070806601680882,85080734083962077393206224299293132789,6277862087834385293106807994582531164923597433890584053751,9244779420799314637703921660152147042399309161324581013496,249915310332807878777754334330743441404,37548951348601407488905489069885641817856912751169706621788913288173733887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 53316087719156896645591263335650423352634849797703957773675797602920347826056844892924928412768605772838121799071162525837634534906660261978917912668547190499989517436161815428310278344098034058257895287721513907919407811521292170749591605850981184501897024767534186518648060507458010061028048122642958072511724599681133505971284530480399635898086382569794149489866142026265341244635252628242974290543305379826634761325300638589531435321709887923526508374063234164199404571742220602759612351138844569561163309628926185912418629736320104722900668380787530132933720287470217367124750729005070001973430371052863192932377192917900698880205945025993061753839282802804085548668882801179887242424879248256589101674238279320133132744188785074090718465537817408552186205044163729969656463501558006535062198809649721007504218161906197423729828958482273575758819981380765284217392781082046868428945019409871300893048856133657121486906853594984735806674662671558111970540601577797888344131078718278739202263234505380347465596271852359299047070555469420188219247986647765056962595322583755184573126877917482421220342031939094948301009644041366349276448976258128335247798814036638259850530848325561863456205363323722762267580699915440187983408595027176797290344433485081826253560116296294413852690691823833605592324553675665688858863776539537127055395658334972242514548336254018275424913674450137139108686222932585770692068169941242594454218958433896728249230781557506207929585465998663504750212143635886527823554448755321887670770678824661243226254436857444709657373305693181919508961990037561567139969313225589155027105751164030408156297153640057185500795008100435158101835561290642884488079124991419901541085183612757414535865813309225377017352106580490001440234009594654075247048071568538939608798769247233691418654020620993574440941295838255079492518171597582735019516831061600192528383891119831835592105530052058912171414399463681093034947319236845713887845880583174122176190803396700980369452676339589696218829611101083562906447250788832405647724609998856191058072513864001200015030004244334274715931234289622556325028702263704080444569973408301595611367472097472421265899517293343707167167028471395708626382088138961659833511829241069607376053864449583337575945645473574778584589070991192805656865844244854785721309162223870557738185453326921266401873280498862653390902266054531459034881048170655496029949782292400860964899423831450063631142166978217345939946469324013228707437998171219110442437529577292388007910487484336558139234052807602965981384519612005665159460685232419967706228603004951755386932011551103659548996425872087446689557739017921672595386692131365285150409237754758707660202821528754041114051920555282753502672054083938311689579780568754561154614846945341699562810734544984624113601790123961012130823839154169426770781529191528804255125367267608381622003198188852755976080473655849379281257894807341571211522515524702191130238573344276917574214)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [766339856142918301842927186893751264445281497517574204,2535592584786602458077848979517,6277700436983260809756250538091528325266982463747611084865,1393962079453521470306471041179473161930818,1911606726310340835602896308300,11419337378812353664927606101240265758849026231,3451243452299730436095727113282649377350620935867777141060353440270558,51426750325299422458369131689348444130686905851789825643694371,51427314358489537412372725851696334042304015227960255587993893,6277847114749218780975215561843882243298998892154297174310,6277679483068777155562638389100956499694616019647251401001,766335834515704956370180093874920874747576925851928978,11419032458559335565155635455066706927328119289,6277850107904572034664391961722110179932542228114904664575]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 57293857973677578204404636829141202349428455097699872876693929244199333282491311498822058828835339351925857289957267341399274412503169876276865618552169794507431477841374187090337477275543827493849115570512558927383655938897748628957990391033172019229205371080647185115795103730313533211953191653109400087897593680171361673008260556557684550891096513348335931968491924805165371015791776717840344245133780550522526865847293196032526874674772610976153517725380989857459758201055974905447223931996847043432644825766318069661175607689652202726904129578008161965205532901347140708576790582841553058716287449661191006465335015372417412415040469473210281323657772293909464164075270146333222158816805297563715356595942150899846926945626301658637815024590578227464714879719440997130227297091803963089850975569943868954466696668758700814048562175501979534793022316052220827658755785241064457147963982423799590340737524626869383013935256232425709687864504830163261148480658186983207004043056360763411024635258851191485228234668762174573044752598268153974838454244947773910376473927820093142903576665909949306449563074269135690098172574011946220034261876471681139946281616564531160108934687306878745126702091476611986225728231214670082492331735503122477400498897660448178960950049187255970304787240072708679776980219473837016445936671104329186510376207282534527393180111053865717292148907075878568516779723088236866395968250045446961022571706199822838482990949808376338743231215533801457636048102097428256110733965076967548824742444259430852108147400154801895328617904011139830605470333102319804580569979322767485077186683699115466032430244044195967589136045522295141108642440229627658243887336248268990037131587369635454625387379035219882588413793209757553929038096577648442017942489124815732530569279971233818508873868141463802110892862707432061512254691789151840502606681499938517896491505067339395247012775116805196614014090936412161270813257004222966373774315809933746995900973977566304515999464182659128949337808117639214378285508475431980329560630529333333397335170408064980293964248512155378310757971894183639112311028103139115085364657762092110307408658731490225854876235897836209814045581505250315484824544706007572648985790971333980542049717582689213802277142511589040915753267584593578901129421524851638469072472700620813408585638010511115863734362984252295499410262803629378407691892577943251306615986242078961932547691028972199708662785838622028273229768716432888284125445677704496885981482807989581598670518410411100653018761873222609625556417244418208300015591656213180203198851829944014520342850555938635714929764120824991341254366163489633695587591730112591809863193502387720435611876575658324077692481917355793628840978878319005843324524405639690157401448273124686631137035271418478758758241613373549055741)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766339124500069828450243159389906026688871958274066944,766340586447945316470748700390571980700233129778399745,304684285785468187633437186,766340586447923513808142180207536296869373913421236739,6277814192599700422743185187939298313250183643565330450948,1393924860663981392232093320886586336266757,11419250247914633765744058755090236226793818630,299847992139194518105278985,37192905946661630953994,2486064103472998382193293576715,1393924860826250577418209689494418296850956,6277856101158258774905332241492252079265627277932300257805,34979134528229899422222,30993245275525609444835444854245903,6277787238488415958315062574920891023763768453623610526224,37487819466750417226257,11419032459888644730209973777203095560623933970,766329988509166522459187325043330493144826647919643155,766321219499331647341079236175355597082668463432321557,6277775275732718847586879149400834585454106804499936365078,11419206686454350244380640834339796817859234327,1372174041925074999341590952521887437474328,37488323869908682721817,421300192597295308532283400459907999782134689473231021524070615578,170156843342771166043812463661549013533,421300191690042981466606272123394939413250188836705811040809962014,6277703430138524855018121102817843741230091145444261808671,93546676589341384190146305118566550340848466709024,11419250256554615738346011928964982118616058401,11419359170842272370527497968508797301361658406,249915310332793356762895686434809465383,6277796231109328641636076690430739514236169527367367576105,51428000964394389709356335911146910086784361773126270573791792,93546498188831626273644930803363432386172663810611,1101550599577359461250133751666523394742754878183459385,85080896392741996492780444898810448443,297423794045288006177475132,6277700436983260809756250538091539208846400283548782611008,93547390294867470879272077814118912363739020184129,11419353688436860089796857012152063198697048643,11419032458559335565162890633802406091602446919,6277838124687272160148340560294305512642380802353303833320,11419359170176116562838426486253211994818005737,11419359146247416440761862272387456754303552236,1393965402523510932596153300727910188370849,33502422119275002514338,6277790244798934382815420937622703706140827663763370331043,170156843342771166043812494447874591652,5709682301697815305945095982120036869661150121,766339853645207616353205064857178561298027725802884050,3451287879315766504613913503861243736923150107838478579162058170223615]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 4187843468016961577946027749310575959465454273409227935957199189191479314944679563956453865379138863684607733568024835226819395389712803175549659107080333224096700121182164656920697869684476611474522207351810826228890920933130356229429571569773149686302308987320231798501450448351188238007407363824713312872630875798205430025989207139806262590094574355551505692799846308681966255225132637804754412681253157504424639299741080411516941992799103923366911608366134969602757174121070238368112601384725873412943170726354571776588842305956261852857879100809312281917494877773151203937736606562193406233982364419274867395531970094932720022391588801209132220828573186908209292034934993574929922959790504047618871061093899181134600153877988276653389214417321267174066693459465783472853372075419205618581777908560328602421543201766684648816018306839464387076405080187280356498107749030882002946500480793542701330950515694703989914480747003493125701553390457006395225862150731161839480334608735177297701290033571593147812359816546166089403732552020197622552576640175191889896002867411443848257340339667639741732458472186931686512386924031588364314515027009377605703872327816681182803617005524212003711397972371528994313579345271703011776380412869283844760596732694920417947066152388464498716496425910510023456644349147981630468170319823116538855351131382980304690429675380362382370118357090823507964946374156915521640768360465001510889463616881757445898189838125817604142585871474957988485411077510624082492704391478200131847894785341821474010866682091432010862284776643613301920135614978591515950175422735171740832248540984181066417509489807259129512219236313170856923093707095049861562337331400871644390125365247878940763656366619829073494246947114599758389003955445235895134058494608202181554987971075954969612330987394821905855351588555009812146771808085649946280968312549753465030577870442656130823118627259788568646787096585791144404486857737959992285680759063237050055061206475590054178802534677810436153520689207129173059065703550500091289447401823939464930801856149022862565544863059698223363792075702541767526286472062763887787176607982537385609248822197943723142896601471717412328337478347910002246359305352087403521898900604203312311539680721492637642824916026173815658710539683035887172916033637620614531454316164274191313976036695711220552603443543678930988883960946983658220631880219925459072740584361255772219661317867249551197165802266876194786214548324038112154304383096989348178608557009265704515786657596800934852473363717452373133987375827418757233182949163707223959240852959559208763204874064992970220274656030995580344169281373838018778211849206845528383978797038700412588593729375125483444792491966420692919487430210697993756109711393319336232625735825641413246965289138661862693446234908453268356058558411327961092457718310068439352404860075905305283908020775232024531927402398527202177981882058244100063483001463786928612160936840254036291529723398296128659966516930997422086251679165465806002863198304975200443854748229959903011567398300975704036)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11419353688436860089796857011539573650448895030,25680462072491843963960,1050916911656516689347699957336906430041149,36602375751213969361983,2535534550886916608271186447426,6277859089929865450839541734708504687609838863761712532550,6277679483068777155562638145672417494060504134759230524490,3451274724319462482354657042005869031159335588404536585509270724201705,1393924860663981392230912548992139310025962,1393924860663981392230912549148272109211058,1393924860663981392230912548992139309895093,766318296273044086373122954313222752401979909801299455]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 45142323613287738922943610714534323699522558417712421357418007394705303429455238386702461944662004836773366229654084540402320387592078733676667890635130311259028467583827687765188042155396819666182238283158075996894016117697769557026910189731035691747200595301025206169032081120328756594301782275907069954154491897575559203484936930751960778718424714055980804776395254951373809834743079122251164707383267391635107527855878017617424408087953860032718445102804141503847185378095979194056507357677865462148915626200609038736850220563522758455539912353955937872165901923641116559526084446815998805484709410049715893940907800013416122928342604749419906351689086911968937869257715819474361009099681635332447870053151668741782023599207566177783682529268466575889859634176314964709209084635848407547213093842904009655881953691861216955444863402800774509401073763531792517780119849546566850948819639388109912751261704429507727908924123710981968699927022496977474443693848493652969910084457397110457488887906239472887338525306667964198755924169491764352298364862242952018504475855558311803241472526822261687718698086828667343454430667357442463591800971375998971346129550384201917562706227988921208808363977661593333971027104454333011073576283287602458657985333169090870142476769188179477195642077097577412741480318862305147059509237466911331357683638851206445316122698239137069409584120773889990215791918567442150478150925532839459150761023531425283071700701770964841464726192596351885152227266076544561413969666427400032656330430999066265912652639878907055856579993934361020022990805614483161367793080783952086810870611644907461276502949890831847663759634121491334336045021212138620894079232732202251720940988241078960899090480248380040523717807694201721620144448802656373286285106209460173569300515491129070018101802924448316542911940992901066905503799557002272840919681527352936912190468043322873129268203781433420582733052511095644550169765421808722485094454040164797935033819663622218098617335102111529173056194246499385513349718980731680870632111245151489831930665130163312113391190642537069647707389589701835137119155014457827952957366493037081751030251139498546715879041581478986070452674860275055073497180918355963141136326921270322244718212310358988683837904143610975823502428562371611096770985511694751862899541160071713154460092156845865474640851125958784928694776732172822558063646864420420971262539244975605931185381047688722067499103273254592310727422769816759074682684717960554048854616674798512324281905522677411631247504093901357261454232489276202692700141305771223476361021409474738731061863957670542709728434265687340446899591109103976194184401892691458939003614452265399756053438343364209575514366258891847019809295991000960369618675476743680362656993601834128933746647999748170503664221452723958428429291734394997256)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170156843342771166043812567015642025513,93545828965001257773242228214413851420719798734391,93545650559039669528257095928077302365875007311417,1393924860663981392230912278974075908836923,766329623133746300032777688593040819361896806170938940,6277787246893165486456913007777551256914509749901279546941,93545784363510860711995945142386938256044043193918,11419239353561736923658320615442570763004464703,1393924860663981392231798173069367913664066,766325604807097691780456507265466858562077696745459269,93545828965001257773242228214413851431714915012168,93545962769472448956981077428723487321883950894667,301051014280030657893322316,93546721212617165192081392406788140026512597765769,766320854123933204315948552013126016267911387749469836,11419032458559335575076083240374399199333502605,766318296273044086372392351766653264738785920908316302,766318296273044086372392351766652526076371841628032655,10385831793732907764429124641902224,168166327713787602196189254352018787985,10304662541236600490123030164852370,421287938664852868778959937690837300946048130838869929190331567763,9367379064068585746372589422314264633539579877297032187547,93546096737296456713542962865661691588864351063709,766335105415168658864279345545733747056498504954728095,11419032458559335565155630879157283940308799137,11419032458559335565155630879769865850218532515,11419032458559335565155619958360489145785700005,11419032458559335565155619958396544327862439590,11419032458559335565155619958360489145785962151,1143478889656809783492747732216095428425858864375058092,76737569292849854434284252547679635035184442243077409386974893,51426750325299422458369133018901037727651145043871043849473712,76737569292849854434284255874076226880606003600426006697889457,70711551626878640901001894701400136596215093338213302676278962,9342859135414731524638855869879863313378508378087647268531,766318296273044086372392371564019386902302174134980277,60668188850259951678864631622807031706252850717923745838190262,766338758946254534136268633256860330619298343791546042,51426750325299422458369133683190467536755545350846451263786693,421287938664852868778959943135355252880024184174725587118689144521,9391898992722439968106322974758571890684684957566368534221,37193103907136902581973,10617895425415151054793000596142028211415988139876564815574,304682365432403356508802775,51428197108845785050145720535532419871869204370865045359218398,10323656281568900393988197967265959874324878343853998657247,766326334755073195201891815831248702491364684081843938,2535534551182082527849051901668,6277838122129510479458368670832254907848267807574025752299,93544713911407777629890025629452601004975273201391,93547345720571081930204632806163261364494433963833,11240925916206177895280203102412425631089217343,766318296362252514343977881089895486983491652953755552,766339853645218506053885189995503690285528807046565848,70000434648420490417307492406124931071700385090641474591621565751695864245777440116577623823587659775]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 21769686092356690882484398982585349832739099698692866290563091494552157770694708353656335301748356908832632408185251721181949631320399559812921494572733370183518378204000714055547557175638330390998938788271445319577605676239160805312385209319629264249411686198251911927649907300598284918706304049732884288224479656637737191656688795190034588560680263294163512324259325447301579957200340285190101966582765393969459657700574048093058301455192258099079595034597194131918619189605352283488613783908355493369844779936197269514573255772781508808931290857201834743436230833110283817285128908632143055297089293498834722871496621911001816932397400341531560221285018512062279063029068879868006564525424111725957459706943863548547907197096878499367460707635723218391472629478944384586002608221380879602244385295975029231196100682435461496313983892535318175272128378100831033949985995350788618423547656568074115968026345953205774819730255076239222962834333002855506242201050888992566781779925697129467494644588064234882048196988511382866946802278671515354759077741212922556278324511675981396490800599785600065558996197646589834089761184179140306859795922563252247282140037082366464374308383162214061003209018100737475173552909334641325951352025363419304094065330351632230287637035215107516494401570670663170060761782066348891826499769139647363457289205305931539444156805670281950692921012279740390731061710393845802991635110892035028992131332443316331143421666481566532836963784086672661391876304974283423873289302909749599227028944183505323305128638338234703432349285549464869361235296456950053969781240885780998031707262051703249573494792241487049644026304063554053010991614469200427448456858509220389167086539737115460587656127260112732802824378320856831687225256361861640211338227114821921648963775419839347199734129517392319113879871917699642693011994471233409007260230708000837648521806552291125468478565592092470962264711095128100538286188478301591891112304927597492364871320568135465933944830515223085024118499751754934052362383343353744033761465831987709647939660691640170121132667182984431614154997393843448805533955141732567143184555534207141445776429488188152106912469899358271739049347927520027414949677095194332707038158690828994698375780201434634825923103136862839094851556655598839651732384060495027294285573865909306017297497875863896251891826605267338853736322507295201337224574193751458871450712478927280613689994117102141815997820538913074913976446958694688192069138023632515220860225942799120094318292680796146905882149321043154026422670054065692214819772992558077283145515377715824149674533336269180809166793425145254503464285680274784152905962585747129659986417494272877034304829365534372058417174995362805091695506398218839866970495118113120047714133889110886508132399666761403735196995655925719772031550060366926495474047498111361773646626175821347584284458913780611174294648911949688541848035147792298901560677550325775009090346213085736072498593687602090475386989968527883984496721150991659777007754669585234328952925654880307171042386015302991424335105623373521785140340852960697674815503178636144069107036199815927395466015912417160749023579836375819323689275104)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [84415795488296262472185969732957819183,11419201241936479509365225420291999529667318067,11419135907722030689180240452367346241891651892,11419223020007962449426887076266883958925873461,11419032458559335565155635160405190507731112246,11419331910365377149735195356141306105218650423,11419353688436860089796857012116190534477205816,6277679483068777155565964785672988835998597441076991938966,170156843342771166043812562617595515373,766318296273044086372392371578530039593416981174079982,421299187353765319597639407901373135681512273969256401487627997684,170156843342771166043812553821502493183]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1425360195768480445325651771933737914497878973853769022067629961618649286083170153215986986230137892895443162978464002470706527960905612216989717183717922876950451501441930993136533994651726966795885484592437515490749664703603389853247280369954766273513557124224949063410463301801135894551730061803899904674463413349477153705181172057499257797798465097979978976341947002407484980885881601181666502918985696835322658149727405732928659272887570683698309845167244195388283369842832709280236030917033339270933216393923567991517425632496995394237712607532641070652513933782143553990170710358620343138318656044176302976978707797828865907587321883005012906963434391360811185905973381121852648965376249857972143128207903115620725988161561194916861758671396545671704463943910827730178146360374077243832179252747971127790420920690912592668067740639952949190622635335825078491690801166143813800979063135740209712322561611168061143540649148910692262226741931481544923159941840500157945961966290387515366733712823634665711381979993355859646178405386020068608251965053941085563001080921955266694677048083276653497288529349999744165659572265855180864295012996499589543721737935247283700910984486867570960799324838649336811770141153228828169583980738896847510549253179263037487334469424480514763551100298848646456718525878833427327395226084720306897656588624613483543989188574654377156540799976618861915756226837961908002022725644021053167653417601942114986258647507882037443773899536157972748098623320906154139508190250336269134712515069908051161296345132633841957968094253683235740992814236106855300610992999216561615433664117341155418765338166054128381330706931443918638131081575980806785460695138785147330703165634155554292508117588663528628794452218742743275812124578979842920885490630489496693993092947182228742060257147955886312631392958014654654835481793472266728579343861654254189803961192836033878755343466708885628367658088338214140623542083108683913103819942251995172958136787067409986860466434234175768625627812678109267422871481908685371137985267070927733381735492942690467950143717483148942689634569683205836279570402669478901957603876408365702356245728420746408531003310068897012941145961321763618039537765258128465487103090482057836426137612355287485027289885464349827865809162659975446882346628186114906130340363862809070414844032013882789959245554021196522507069305085099900609804094742301490139342546076025935784052566814904252876229294227016770040235498534123958835036894419710155954814864190927980320170084648963647685636325557824512834974449134658978311734399216646488696135149060509033575019739191049718069699603171153964108144345818117957017081797032791559220767923218597623275114675329877696163806121361235256114002640499885186893394353345794630459675190933298411847089682156510735129636500513778708932045851406645534997108)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20771099040865620854957560292626995]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 52 s33 20992 (Replay.Compact.unpack 52 20992 2821378172982449130524303318089973362758914882489304630651793928348598838258865236175770000875366556128017974115081433566887910382566042382493365283201330676251231502596603589391108043481182785542698711138101690569598218995471715308752553236300755917756733748343598349513158306257270686938)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436725927479769536126840329666985452422377755738958259552256 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21043
  rw [show get s34 21043 = 115792089237316195436725927479769536126840329666985452422377755738958259552256 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436725927479769536126840329666985452422377755738958259552256 : Nat).testBit i → i=45 ∨ i=53 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436725927479769536126840329666985452422377755738958259552256 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436725927479769536126840329666985452422377755738958259552256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436725927479769536126840329666985452422377755738958259552256 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
