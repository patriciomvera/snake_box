import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271621) (leaf 40133852209157))) (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 86321394720901)) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 14844950634499) (leaf 83023128322179))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (leaf 1253401))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48930482233367) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))))) (.fork (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 51129237069845))) (.fork (.fork (leaf 88521223397525) (leaf 86322065875085)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 1318945) (leaf 35736342749213))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 8265006124671624741008) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 54428443107331)) (.fork (leaf 94019318472835) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 88253503491431971867082756) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 1368103) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 127005338427555)))) (.fork (.fork (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (leaf 1400875))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 8633913991695749628042) (leaf 97318390292645)))) (.fork (.fork (.fork (leaf 97318390292621) (leaf 103915460059301)) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 97318390243469) (leaf 130304007577765))))) (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967))) (.fork (.fork (leaf 61026049810471) (leaf 105015240155303)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721)))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030833297))) (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878470707))))) (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 101716973740197) (leaf 101716973740181))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 136901614280857) (leaf 9150449853405433495704))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 1548349) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 68723570860061)) (.fork (leaf 68723839311901) (leaf 103916399665325))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021021) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 7084410014100092207262))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588483047582) (leaf 35738221944865))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 42336097181701) (leaf 55530505150469))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 48933703852103) (leaf 57730333745223))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 59928551710789)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 53331750363153))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63228026200147) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 51133264076883)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018337)) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416)) (.fork (leaf 123710025179345) (leaf 9445746397716005191888))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229092)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904))))) (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076801099))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 130307900350637)))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 140203907735727) (leaf 140203773485231))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (.fork (leaf 62129856716849) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775325369) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 9445881521099734106334))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3359007))) (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3309861) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3162439))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3457353) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601))) (.fork (.fork (leaf 3227987) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3178841))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178845) (.fork (leaf 3277149) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3309933) (leaf 3211631))))) (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3391859)))) (.fork (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 11274616839)))) (.fork (.fork (.fork (leaf 11275395112) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12483354682)) (.fork (leaf 12886007872) (leaf 14228185172))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301927012))) (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12214951990) (leaf 12483387450))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 15301959780))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 17046790270)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 105562780467216) (leaf 116557896908816))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123154966773776) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 105563317338136) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 123155906297886)))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 105564391079976) (leaf 11274936360))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 105564793733166))) (.fork (.fork (leaf 11677589550) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 105565330604086) (leaf 12214460470))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 105565599039546))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650460008506) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 16643981391)) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 35 3 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,46182978195468,151742536912909,327692318838798,362876690927631,433245435105296,362878838411281,433247582588946,59379802542102,332092513292311,340888606314520,340889143185433,393666775060506,464035519238171,94567933251612,94568470122525,217713772433438,376077273894943,499222576205856,499223113076769,499224186818594,57720213540,62015180837,53959954470,62015639591,57718050856,62013018153,195732667797547,160547220000812,195734815412269,230921334984750,477242008440879,512426380529712,477244156055601,512428528144434,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,178141555494972,239714206650429,239718501879870,459650896138303,486040249208896,521224621297729,521223547293762,521227842523203,486039173369924,521223545458757,21745864775,25503961161,29798928459,21206896717,408630210234900743977504846,32174977212080062009423,208931102888016,195736424386641,208930563919954,477245766996051,490440443531348,543217001664597,477245765029974,490439906529367,472846644777048,490439904563289,208932176760922,204533591281755,208931637792860,490441517404253,486042933760094,486042931925087,490440980271200,490440978436193,34536448719079703908450,244119770468451,230925091967076,244119231500389,512434434576486,525629111111783,512434432610408,525628574109801,543222907768938,244120844341356,239722258862189,244120307208302,244120305373295,525630184984688,521231601340529,552018464051314,521231599505523,525629647851636,525629646016629,516831405510774,31947657335,33021399160,31410196601,31408623738,33021464699,31947067516,31946543229,31945494654,33019236479,26576785536,22281818241,3664450022650534889795930886274,66311590019,67385331844,65774129285,65773604998,65772556423,66311000201,66310475914,66309427339,67384742028,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,274909317206166,274909316681879,257312835670168,556419732115609,547622564827290,547622564303003,547622563254428,556418657325213,556418656276638,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,266113759547556,279307900653733,279307900129446,279307899080871,261711418069160,261707123101865,560817778692266,547623101763755,547623101239468,560817241297069,560817240772782,279309511921839,274910926442672,279308974526641,279308972953778,270504289996979,560818852565172,556420268658869,556420268134582,556420267086007,560818315169976,560818314645689,560818313597114,552017925607611,552013630640316,4107749085576597694,30507002302834934255472677865918655,25962752060549764190518612958613697,3723878398533908715133967536323,275659881476161254932615364,290175846595386507745562821,290175846307156131593326791,374793864665728548109258955,295012731564574974149791949,2525699939344351588941450088655,25962752021863400147132925538177232,25962752079892577304352679485509842,275661800586142430563799251,309522645737434884140306644,295005647204103767823323351,30506011840789485172599468301488344,25962752021863695240977312612389081,311907879299243541086212315,23909610725211147210972,4026765534,6174249183,10469216480,36780085474,38390698212,40538181862,44833149160,4026896618,7248122092,11543089390,37853958384,38390829298,41612054772,45907022070,120960507810039,129757137703160,120959970414841,120959969890554,129756063437051,129756062912764,411265941475581,398071264547070,398071264022783,411265404080384,411265403556097,391706724319651455163306242,31289353326164871090435,33650536567599693697284,33650680682787769553157,394124871286943072905269510,33945864629959086248199,200133935993096,472847183614217,481643276636426,468448598135051,481643813507340,472846644646157,481642737668366,235322603573519,222127925072144,508035851194641,503637265715475,516832481087764,508035312226581,516831405248790,2525699939344351588937154498839,25962752060549764262585005237047577,2337514919485463383937099796764,2476167837747515523381427867934,2525699946428766109927489311007,110874169632,86178107681,220047817025446136090661154,37635807919851809476900,257527913381994995692802342,111947911464,110876397865,20203726429766389912307142815322415,461828554846805744978694449,473913975381508598435877170,494455678061052546466844980,2525699944067294602927847412022,116243075385,301056917940763964056211771,36750364204313750999357,20771653705709708026163038458679614,461828554846805749273661760,33650536567599694778689,126291426936989628764777006963582243140,84567363910,116242747720,102286266697,113023684938,110874038603,101210362188,308311653576219430940381519,102284431696,3773395991840173693419877044561,696981374102783336584288512231770890441042,113021522259,696979375635865440794415236090395668844886,478750269027835068952154455,3723878398533872666537954611546,3070237586602510439716137668955,267200943162201960253231453,2535609512110016986025940717921,113022505314,27747218134252147839332,2535609513438380717716632736101,3783299521305122794240196153704,170161387127468202615645079795671437678,470287788290532664729211248,20771653705709708188292620749050228,470277161668759962972721525,67797605706495997883648211980384342393,3070244840157428127491185906042,309522645683402684265075067,302266581756288517379789180,3723877189608053071708579172734,309521760077484981921517952,309521760077451992008266113,170161387157184808187556202357419348358,102823268743,461828407236833154376339848,111948763529,301056475002715806500065675,309522645665370692764242318,2535609513290716715134036709778,37783526058004213338516,111950074261,25151356591633120091278263918104985,3783299521305122734857978089882,25151445801896717317554086385226139,4169529558678970041954773569950,284125610047548079492993440,3723878399419406515654096589217,32616672055589132177829,309522645665377284733538726,2466266734841771506305476989352,2535609513438380752900200042922,34536232493505190302124,2535592586705838537843216519597,309522645665335495506235825,309522645611292299977789875,696981374102783336584288512231770889916853,37192671561568915329463,302266581756288516842918328,37192960000856571285947,37488324078818037895616,309522645611314291016176065,37193104116044647141830,2476152119350389026202514788807,36602664210315653419465,101212262858,25151356598886822673028004585443787,3070237586602492414317411733965,3793203039553154298817187156430,86177976783,115170382288,24177890131257704209623073411109331,30992789678531565876414272769593812,4288379048182891887777912721877,70452816175774495827795735522111001048,101210690009,479958604479581744309408219,70457359891139638563532955323616924126,268405146651481279625531871,3733781919438559667073520112098,696982703574227489305465605738508566008291,2416735828444972180940004954596,114097164773,253228318989209752806616308309103350252,2535602259293131190784249074157,195868859424670205243167214,27585315141253940271372237661835760,101209379313,3723878398533908688737902825971,116242878964,3763492480676610742045980365301,3783299521305122734856098255351,3783299521305122776637540635130,3783299521305122741453168022011,3733773447659456241663342318076,25475914764209097614608468057952766,30506011840789780536657630504718847]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 257566204723420186549949704816242831049345440770609229001784115818133724204991389680834162490299668983956704222042068562801867508983944936979107774369704159621076953297312180331951729387487479767094063264883802356697274568226477828369389460670846073185451073214716106086726033771766446615536083772398495780069320458035482309434206704110110798244975160621323724173566545973676481102383109809500942278607824667375942510611655798838166242608663774950716464226283845889905119274819129621013132238358991770909132520541544723835642484012107938418691372748856784154651525866152755248568612193805061104487466307508689637888027398943794857303432545334092288269804066036444453316684209778396883208920723484585799041624788410883120520118003360645744072792826551893159032525186416112380181639578412282168521164360221280348340133674014460917045334777029670397501588736336979293316139927007134287440480428373767729716819187823186959249247572892072109200378262071450686762275353583547939200226694690090299074507356382782643361483779613505603796937305429905051858141959673496261652382036174891508033474156371475166137602534051097320869151317731948625418309304290966731903401653546124212270729677519498603327420403006987842262542447979549677664244840348093308323005299779231475413324992909754304075518019797042780169005117319715225824565683249284635899209916821330666178588140758858413372022515064190056143917301353721713343584627082686012296293980625740140274875882218703357251140905741343373796926792339832027585597575833379224663169407719944627535781952083882352948795380901404674789486633526724334991361251715195958889002812428957245965113141799369188350374327278614421274177239399930472071731148599895039035026963188096398347862902352023836889324331477366889717199705685967221278335175314515620958805859167463425153034834175189805348691082275622591440785847261722686572409151077901836697266360495626258772131848106111074029294765554113591834303672535450261721211462505122611583323138018838476874510633946910073125120554409334438843808219574189300594064526019318669962506073958973194693451646350141154769571205217827708567694605447365000110791596038228598536152760327846998382218410362873211696395335976166108331800820004647955327003511894254905000279204132950470355727138432018655457081279002566611573134305902857711762453486655008133840837677527401836662876026653998486009226657357169506092648191603741701609295031363733194982583680135582567387215581095985346752427718687321240792348099263460523634151402717680719046338436152112297713923812513369100580471048011935055111472695705133583233117121692244845509487036035385129414832294726150717137325017460600264124961931427105950104059631114202405502683055501077051364776713629065674272613431063734192174005543007491145750021982510374191454560274913359339094249640166533444493816535029196931816518875592217951482553333594633595339151766865997370158187105094353455217078329579552877439478996784766025974698714218675716546063119574074782903043842395657957243692986114214647082201847411111122143574067560906095727263499994153907702930213523083208230328914446438573277339243369472120500712091864945863117725906181492064789933287264606033395073080417935993312199020616522285255727762319687258288206491902208150233204709468046207620431799911902586430364091465225472066406857654060846149589334354158998756957565145106109974079237728203467053212167796636963842557564241242838151210495508238855786597940241047742311976337983319738021604647647460952496774463653761159958472113843602403340665510819603665445763872309429977088926462445815610772238263101458170059397242560236893711716828726267109894898331383465656816424817393179372369100193546788130009883737754796637020827043057502106972625960595240970584831379044448017632335039840418301590536194347041451518096647075647722378564365473518188726477811277772717630502874647457285757880800829854688225829452487575447393460021767368762179682310646494614086213193343353633241187000740993030464919960605973690837241365506745036306606769164453061907491130262642731257009413165711897389017393866826757935523690511338189280748156355229342156825257699742314838079177627457376343318187111192555349417351945837333810584828501044177497188774676955050871404298644001928551222607233895936520431194106424535691290211246801489399695359427516206788689618885139125765122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752021863695313052498836361729,2535607095586705459660727423490,253892933046530587658666959617190629891,22717170333585490824875045145940486,3763492480381300654491941310984,30506011840789780536712618435154441,3723985993964926174641589588490,3763492480381408776077034000907,374776154674522877107835405,67798417171261757632956485501488140818,127895220370994013727906730510039206600894300590613,257527913670278155382723096,2476177510334501825987165655578,3723878398533818651929728487965,114094019102,113020539423,110873252384,3179184781248251330974113829411,302259497341767517918794276,302259202175810550217937446,109799772711,37339633152170875228713,1350402613336522240233946066489203586142764,25151356598887265412911167240442413,4080405121582948001594859328046,3733781910583041515824864039471,4288379048182891878979671691825,116241764914,30506011840787714231125196656087603,309522350535497500080345652,111949287989,374784861591768861665694263,3624823851101936661010415194680,696981374102783355927101626065837685215802,83086648750900355681845256572353122876,374784271350003903954096702,489630011036498777707057730,3723878399124258614864468775495,3783299521305122770042350178888,70456386216624325530816945786311742028,9317956058027188911068416241286539404453251273538647954000,454574999821002989960434259,379620269776376397172642388,26043881735241000870702729293337179,232140618113349487755760221,28337117550869238256223,4576057476125528675,33649779844097590301285,35420667275173707649639,36601258895891119215209,26861378024972473799275,20284846164662158320711406885868142,23909718829193849737840,2476109802223759500190170059377,696981373615926245292694270235690526577266,37487062721259958669940,220050178208687569570337397,33059484033738884518519,3793203041324257920268679123581,23909772878986988360318,32321614270791040504448,83086648750900355681845256565642007170,37191554706249824998020,3793203037191682791817545257607,37486702611429177889417,470287197922664710911758987,459410703171527897864082061,10385851581424081578169382155883154,25962752021863695313052498836492947,85080896402675740690495679971961868949,1792733046039803231030173504150,374785156793719442012574362,3783299521305122770040470344347,2466254643221563339705142219420,2515763782460643896209788113566,2377097571032919162774279688863,2515783127635229215284381618848,2377133843235266624495679705761,301058983453581488350827170,308312538371269263399064227,278084522940468074709783204,2218658173032152630233998299813,2466258271770738309985568297638,170161387157173928150219454293667484327,2218641246004390487587191788200,1393962083348219515827363953236592911717033,20203657091823791495107324100743850,170161387157173929478096797224603488939,3763492480381408751883483222701,32174472690159508329134,34535655966782998516399,33945288098829449794224,26861594246142497985201,31584104822205959606962,31584104809011551474355,309522645737445879256584884,33945288085635041661621,36159672105764133966520,31436639013189729227449,360275537912893099765469882,340930363327552033328272059,442483380261475680100225724,336094069753274360757031613,355439244338615427194229438,423142632912737698656752319,423138205676134613663027904,20203726411630140624105970412556994,308303831273901293110203075,406213243949297436000260805,253902021276796855387787974,3070244848864345375677988147911,3723878398533872686328894493384,3783298311641415378067088446153,30911660032861337989466484223644362,493256788495342665231176395,493257378863210619048628940,4278468282136083506145896501965,4209121874843481996410426233551,115168219856,4129915477421837873158001595090,113023029971,105504936660,475112864947218479671546582,475123491568991181428036312,479956833592163865285169883,484794898125908214825685725,489619974782594029768020703,489630601404366731524510433,109799379682,109799248611,109798986468,282920816586794549789332198,282920816586794547641848551,282920816586794543883752168,282920816586794551936815849,282920816586794546031235818,282920816586801150348759788,282920816586794544420623085,2317687329479273182044364215022,2317687329479020958471240487663,2317699420803900981371137692401,2515777080644479513137025127155,2317687329479345239639475884788,2317694585100622522853365125877,2377127796244516922344565117686,2456355958758781259940256551671,2495970040015913428738102268664,2317687329479453326032143389433,2317687329479020945277100757754,30255578934535570723579,34682797512225863111420,4863988756925354751,25680894517037350785794,24795270626727871910661,25680894486251025208072,423138205676125801732084489,37487134778853997384460,37487135036140255417103,24795342688717003559700,443690829170483356947780377,2416697142818690463010056737562,3723878398533530386369204687643,3070237586602510439716138193692,26861197825993812513566,28337477852030614410017,2099749430075310915933848212259,302264220284781501363098404,2317670402008789161868189242151,5709671416650001251793502589716905819424723752,220051213280179667255104297,30831778316589461103425851427263276,270825064199759061132022574,286545674791597047582167856,249913038346299138246847887147439756083,155537688445777277236064237862169875253,460619628919076135833965366,34683139858365310702392,2347406355559875410397355840315,696978715322273227600782983254887592301373,287752387290192760381084478,94230647615,156867889997223168094090578797234754369,63810651965122397204138449283530167109,1049896470536797712518548263753,2476164203885642158507327034186,25962752089563983969364895201006411,2525624985795799388758018593614,2179039251643550627919248626511,155536227646776834082517557187716584272,2129510768264001333967905723217,308309292086678227889591122,2476109802223759500195002422099,383169562539996314090547665756871221550233069853807469,10385831803404903968651367227888505,252563705030938630862968020451947221882,32764300128355721909116,19797969280835569356268003460780926,3723878398533314149815147074431,3070273862641348312204681220992,26714110365535969743746,2337456890013122228009368130436,3733781919438559667073521161093,264782796933714012697236359,308303831273901288814613384,2456291877425353621063954338697,2179001772729533281170834887562,2466254644403037698934866973580,290175256731989884867220370,166173297343346817027320409715485774739,696981374102783355927101626065837685740436,10081102089497421340724027717861088962437976982,218840368692951995351569304,1274163412085754137366683136715713838060444,2535592586705838537851002164125,2387033735443474937917381448608,34388838702500582396833,443691420259010822885675939,1743228743095269751715900167076,11419293828651806588043301300315205621182108582,2416745504574418062178744144807,2377107243177417900350097331112,3842681951956134581177951196073,2476148492572930182322506863530,3109856503120181183861853426603,29856974723800044570495395517993900,2387020430027524740010880668589,28337567983399742739375,286549955535124646797251505,37783490024808610927539,309522350535433726526886836,2337458098201018016701543388085,2387020434897609319245845631926,3109858921414632362678089487287,4040787420632753455921579234233,2287984024895895360799943955386,9612937585880030404177053209725538007038655396531092526018,155537525879453838332747405843781391299,309522645611320897482625989,2337458097758242115736985703366,18662045389796671148174191923303367,295011108088942715088802760,2535609513438380746313332134857,2535609509748491449034037269450,309522645611320900167078859,5397357526731373475494443725714463767805498316,25475914766627096899847911732515789,144902403650779691568502618205111718883,15172906370813698856760166757700582,2387033729982698209565729756135,36455018197933184127977,27451889966313866499051,34831632655242214118381,35126023839124121129971,696982703574217583366856150860193460917239,18174940705654873904148093716173816,19230042004891512724051643958825978,92085353406985361346214201302360088844048541160447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6030652156062909608701340236708854058743460911921073310255629067139160916644798766804437786298761214484088832854964525324110863675515773426661849833884730879418444577921847039064972014525199820643689563988648678986004965645226682738105045184637389335256785932591120852428975275573552502575889185371224048673892934080596788604222443599807098486826802909779300031250545773905027851121630406205650428907050483754524561073024790463421172015347087894607742817787928558267064635529252295694760082950745290330795113195115412740845770043011268837093054520895917955127581657184192363082652082850156560935696916446761732928572850360846665317580460985888850314099816352304166685145987904944734333026539204083952104037892651536086275959091046238957978128957884578653976178685555581508791934620211946902877764052263192403090195676063903842486582250335352689812208434949231434684323391815767784466113640882961742412305461541153842430910691472311446386897385695571374849414211732066195762403504089295749775934606060580147396430063598365621022617694812676723888628009668363124247929529436696956118356716803860901854201351702434338247485066719099732722005289750761003838228362569462128616035203114755564435919665772147428989438685041623623144279246697587172816556166232741625711401934267103508127504359222636083424306711487667369973348651179588950541613806694308573558164569430244694095110905389428773200587756197962150952449998040790731407267796196047877344381973938208969213968518992898688300624433110003153613828656526113218434818357297148372922542733210412777473938981965924270055054759962669818962734916496885772076943753956155983796555670591061445933360510683012175125442354632288911842910755964453502177204028919643532398524782187727208235588027292684703837412874337936701526994742015860671860544057228036614137053994407503918406044948668558976062282841064166183788439443333865216200401737492070439390013176353266314250043117217362359423972770709372908453518068956094242264606335258322784116153146196518562985646070332935412495118468518001188051967158780032717612193221440909125641149845594497642606487555999471499859578000078757835672562673906059192099548543853258235781332857572054818312611928182944063295488666184706063900360921545264171130279817020630361399360670345167234707016092878203505412896384198109952268516138125406445753193449554470596931841429551886701252541149089865552686375752325822482562146440160709772036087386803353739741886896107872152171152362884517405536353745962976520065211314043842884671887554874919260972275149389052797913115019300779087430780337272260335271006070904174760418013866810980281181113739509153035727688950339164405903591889213745262824611283490490990727325810106477612475888035973559380870958810558828079876201176097924693926978733478910767981875653699446211994812323638997383597781354453875835459961767682521668639811510964030324673401804858550983881863568764241136942366533767409218439205952392057584091341238559592606425700753723136235111167753533890923235446514602857029180623589301692216251142896665046076779215763907978639983467401945092076493920310304063860244990492518690323061863449828911468181699172797062708408878553370820837925347688510973986051669001764589336736733396187609598210032191443896754328751840849504641204014772175588666286259351382716664101719023200863998110008902497104219054193507000993231172519406738295865022708914201921743741443956580816952667410194755657732552898927858002131566304120747081865889528460237923070256991608181335861519713703705867625834421136420257260996018775260679343797957381285534372721885866971355345006921902608662479813004783413658072170994056154565114366333055231048623136944497527026819933061278734592334573570688182905003873342702420875949679339392240877045219993722500681070243941256246346506455145561730472148208557091026702612464392591493036402648043870135647432341569813846515934618527095280787111800670686281944)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309518217906306051203830787,19554590255807385621907232716493833,628608254103506612568437919512816461300472569293975172124856488974,309522645467170511610942479,309522645467163914541175824,25151356650877569018342764038394900,309522645683378491520422933,3109856503562993133419739550742,3783299521305176813237878625304,28042438110221288936474,214004663324583528757728285,27156489905753658496032,290166990302589735440487459,25680714168521618854949,2347411190672011276247318664232,25714074064434744971474952225306577451899612429104711260410926,2535609509748473419229479867439,25962752079892577412441265270199347,1862070986719092325309359887413,67797605706495997293460516603259196474,3783299521305176784648696468539,1393965405119976311994013911272175321748545,309518217906306064357266499,461828554846816746537980997,309522645467199112336872519,291386101481408735602807881,2466275195846841256856436085835,34093618750726335108177,19554610078569363063721411845821524,2228556853214911784722152952919,3892234614885201898028365321305,170161387157184803759653009348942369884,4143813095423579229,2218658173032098587038469854302,37634727000958949561442,20528116214689959416857079166800998,3763488853161210035830299432040,3070244848864273304883368334441,2278081712621087464774601806954,2466267943767591037377671599212,27599482034482358162542,696982703330798934589699265315005591983215,83086648750881012868731422505289913458,257528946742000473762337908,303470489178662211870266486,135596509794256877749766121605765010551,1023693656958577940088492220387077054010488,1023693656958577937670197859300049675359353,1383073708244919693518825412260563230987388,3723877189608053051911195858048,309520579431856254428025986,10142413177601617588666006243120262,2377133843235320667691208152199,299849025120701881922098312,85080895838114635599865756829499790474,25962752096817538851015077942563980,2337456890013122232409830593678,3466348180898894686956422927504,270826097397773511752160402,369472147035285,291376655703572692219434136,309522350535497504375313561,170161711735163211439886776132865103004,1663987281658921707677504771230,305885979526585640750290079,10304702164991035805212681543062694,2535609513438380704522493203623,1393954107331098769964994128287784670336174,2535592584787124941598610724019,302264220284781517201020084,297429992944022646649230518,37488107906052837643457,302267762492004611255801035,2387033729982914386746694341839,285334093019179959473771728,2515783127635283258479910065361,218841106670827709916255442,1393966071762413254568725784150024700302549,3070166259093691409269766526170,295005647204103770776638683,74445774203715786664649797383481398495,36749301299813494133985,284125314881608709078586594,1187040492330027617438443118701383926420707,2337449635720280714297320445158,3723878398533872664338930373864,20609315192253432851092488552977642,264782501767774641478079724,2505882025615091074130676815086,3070196483124643542324197758192,1238086335248711590374569448689,34388009943404070900978,2535602259293131190783443768564,2535602256193681843239114413303,2317695794468569520117130728699,475123491568997776618755325,10304702158946406833337084407158014,85080734133492976262689068722957358343,33797822254624552359178,295005647150023189973275916,10142403264407387631154403240318224,37634727000954654070037,36602663981589582615831,25962752021863400093087526690985240,299840317068524611945895193,307093871986212386994328859,37191897052389272589597,247857539806734889492550943,37487243005998113789217,2386996253282290156061313078563,227305210955813386277000484,30698553024673011176743,37192671700111676970282,36602375751210209678636,304682366134969280585012526,37193104116061560673586,37488324131611509560634,168832077932698467794864947035156780348,307104349556640688754136382,26861720371111921390911,51652612997558112589120,37783526058003408852289,31436639006588096058692,37783489989615380239685,1663987280330666062377869645126,27156868263103848158535,442483380261466868974720328,291384330359841057743476041,308303831273890294772241738,454574999820961199659193675,379621155166037737070302540,272041074776381591135360333,20771693307695065503735886782928210,272040630973543352835118419,309522645611327484350403924,309522645521233511772427605,301055737187024657055356246,302264662988605082016060759,2951402603913293970901254083928,149555918768783302297998578283514697049,124297260395039572367040145290895299930,170161711675679223197905205966264341851,155537931874327154052174940522367161692,8600633083084024112648552952436062,7789386226204146541703005213365599,1312287004208619690570958978662070807172448,9087618921352024811390322480584033,1393962082617983458752625578078982649419106,1197918894166263069152842245457553657173347,85080409565416877166995646704291878244,253907698650631607918955630976775787878,10527225900441528598110771164048089913075438951,85080733846238899944036504130804290928,15612209517943605191394862202922440310777484657,46773628239745643809881306854939173011306607482226,1137445807864647083870656279453923267145172274601891187,37339633152170874705270,226095842306254599969641847,2268132247813176961412035646840,220049293881869139562468729,1034579369467819038841053241083052052125050,2228535088418015971499210839420,309522350283243140362933629,2535607095586705494857716995454,1393962082455684564216410641334051984905599,51428270743477439764857932396927039975068030562337140388402561,299840464750361257841005955,1743228743095197694121862141317,37488324114002409985422,3109858921414614328486222697871,307103760846235939496826257,3070244840157428127491186431378,2047298245255517294055790867933772645668244,10304702164991035156725125017769365,10385851542738602978499239236572592,430393531643407235837728178,19797890041790804217986280237176245,290170534257403017484080568,265991427046897935565854138,34536502762275232355771,35421207768704862426564,156867889997223168094144632988953220550,155537363630074483623923312809081050568,374785747035486605189780938,295010370147117765495494091,461828554846755158048347597,2535607095586795531661597349326,3080149569840360739476366955983,3783299521305050719057461843409,2505855422014891020492617422290,1842265156787323341012868404691,37783489987422799664598,2505855422014873001692840203735,2505873560772323853564369966553,36602663981590121453019,83085918465290621703733542857626162653,309522645611292308568741342,309522350535486500937536992,379621450331966117467985377,165508034357877941549331317120837096930,295005647258153567937762787,302259054493771569484633572,25962752096817538851017276697384421,270826097595949486737200615,2387033729982698209564119111144,2387033728949644492846276318697,2505877187107096868479346939371,155536227815159650196889953791322101229,203123447468130090729346542,670544266209352282795980644680839685217867098177410546,33059411971728812840439,37488252021223999968764,2387033729982662174168150742526,2476171464524974367268951889407]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 35435209693973786320259792899613492957692958986645569588647789006753657071853959744486307351180551860613536622282761929116782582068295405904679205350986121007573922770865559960369659470373296807446271821148786550697268424021214950008218562069907256216731743559018396988533109354528300535865555108947170862278330342498194757909497197337971360077973823839025283106137724088755983738619120043334978146610665655620522830722028753990362979460822259440549393601422898531631231476269814922613040769801039629608115660492159638517072478433218976357891630025820897634068041838580460771509320539268316811404774403617586498516720352032307945225206016243532075244183883445365082574609770390055730757766046596200704590092195999925675505108857845799004600403974333723809152429248526979566365418613734121194713964523863944329793045888405384366896171338771810554139076391289598389122156622904259057558352322281826274719632961229895051535208678824800939011157732799810380916552102308613774551585405526487966841019227244015514271128317410292425120834399797225050828672757638295139398478696075373227050791452850490271523185370514310876636941318575688386450792618570430620126641040187305898629461497974228500425505409644474601134233705549683538943265492883084329332802112806530154308382626160318614819021966117236996777861126926384312575126717720782559040226384781959425896108952036229645978755047521754688314494713208900026618601116394080976855714065938330707052200387582202179483119235971232134189436316751213186537178118379030560475025683768577901673467071001148385515217421306274439550145729230759537757552072292534758099554999154490274651701321336131557183620316140283635957756485669148613241652034216688367596357436161174928860057347465733947081161412331258744306754707862371174556802578086727331367060737481488110978904291635680376596320422102306416859563143919822294126573092822522700239836420030640525355999190978541956950933242388517708234327217997992213652649116229297249361088084922412316460420309049044647099907423556357823631592085439795884411049537616105785083096986714801774922987889658079794839885918345881690845280845871686546690451643685272328980361131464328259285537381716472619115964194658217320815272844395662103364908399044535743271865148129439540083079072312585654927519056793974398840905964737937066561324349955507311970375565450628166076126362575921589736581060765002566254935774593962494310067634189372129834806370976192595326035761677803816234148281712437976325765768885460784474825709853144848513479740246806991258743852741060565184681187405870893810121630604794198295932491430481050022034645449378959329293109443467409751661085499515569822463042785454576066060537157258889860065879196733128447629833058537591294520109260222455601200003133253893098855249536785787663047328027835489788994059652097129787615085687356783767696508046817396753148540433568057199058011190380174471801944801876609786848077539318519884761751504387164031316249540871965379344832012215835143109498302411322406031328770199668747819403300953622527408342897412891209867644551200150047025552997998057135294224726050248712573497362036809640614790011587467127151062654385377423162513467177036874106719031647957798406656527263366854434940112466316102120246018021730863345471608271179730053232844208101848436342440439050564611267219086516575703735496376595175173642269379949468187666229367154404786867391151326814613720313206734375657222179639333111194086777961842483201081317050543623102358061273508371351992877129872244219481213985945776008284672559129972721090691885883548437722724574009357029641383664288105027627529845667662970090459941508880439089424830500158533819187123901563152709159012921567584918136130985584797417756768933620785320905947069442607761757289993497153438349871228627522687450743546241500272044802213)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [232139438260495027335861766,22433835080338885350920,290169058301530614695237130,35421784130494945859084,1852161422218433069928047449614,290166990302589733560686095,20771693250874666394013188438103576,2515714209122333034088376833562,22433835009961551173148,290167877601823504884569629,23319422911065019684383,307094019776269566512961057,1230603282409353191006351039777964958160418,116070898748993955215152677,150905753736704127701821282953430936052896224908844,308310915688318925056415278,2832519253416520878227651761712,309522645665377289028507185,170161387157173929478655243578397431347,1274166735155585137285527123814519420491316,473913974660849086315435573,25962752060549764262578407898846774,5709682299035464655925693369731698959655409221,66505818245925492641811252633911912332411718866503,275666523384999464892765769,276871759909884336914470475,30587141411496276097635085271471694,2030448969196167534465169659472,2030447760270347919835995936340,85080409535702689889409533987412514389,3842681952546502449131768649302,1393966071762472687780312526587237726492249,309521760167611957567559259,309522645521213707139389020,3763488853161210035821708482141,302264220266753909519619678,309522645665370679878850143,20771653702075403430929383030003297,2535602259293131190792571590242,257528946850100063522166372,1257898213499792219662293145190,309522350427345129734837864,295005499630151179220686441,2228539928253725423486414689899,473913089847716669783807598,85075865770817532749033080858889459312,170161711735163211439886776133401974387,91354602577429544268510364347250232792319018669687,291384329783294536016402042,2179001772729515266772325406331,1862055270388235384555915581052,2179039251643928925887216883327,17850382531872038398223483368838786,2505855422015125207673240852099,2535607095586795531653274834564,23285474029140240649479316111660680,14686178065182070543226130614457995,2416697142818690463012472657548,220051213172135061398165134,682521274089962391061284904197256540263048869684713103,307093872184388361979369105,4232988097021021244839067040028023614251133893949466384533098691532439,17850679645947489401656219202360989,203120790380200595991828126,3476289180570295207458482755231,914749455099658364286264472475621459629728,139579116047406914187329197901857014482057622165155,3109815400085126236027799541412,3109815400085126236027799639717,3119687488328099291270843733670,45749042318667342386856,3783299521305122741461758973610,19148912316906225125729595191334573,2535592586705838537842411214510,11419337386788614432134642272376348019573135029,20528254874854691323609791990077115,169496773129572119229179226379345204924,1109328481019049873395005068992,30505942506474107692912768907482817,28042221911050895464131,284124281611710407660213958,299841940742315233133205191,914746799889189085788320324952079732971208,3892286588954501474704605451977,3852672507697369305907833476810,4011128832725897981094921377483,4040839403409636916887861597901,3921997159638240410497545672398,3971514761209655621493510641359,4011128842466787790290282616528,3852672517438259115103194715857,3892286598695391283899966691026,4050742913983030149891693352659,33102556415704730955210029360486100,31885611839484597423848291916748501,111664239264854285348731183386030511830,3892286598695391290495157409495,914749459643373729428114477731924622382808,75530207811355952999785152493060537860115417718559742342928092,268409573870058940658456286,1862070986719092312114951919327,1350402613336522240233946066489203585357538,302264220284781502168405731,232140471368281353145554661,2337449635572706761707644032742,20771693310112031555130017998706410,19797493857452180357076884233918192,7493741914255329007830958923515170754182452978,290168910709783553533023989,299840317266700586930935543,295005647258153567938287352,218841106670827722264286970,2505873560772269786176901355260,156867889700095795934810904442861426431,2109703727635435256167126374145,92815970170697900034617737435887515782667971073795,28558900489821163078004112812971781,2287984022829607822961583331078,2179001770811053883106263668488,2535592586410618531096072558345,11419364609377968146825804879265884638016706314,2535592584787124941610959247115,3070215825937757376390993778445,26861594019615182001935,31879288760580645820177,26861305789239030290195,6277862087835768200679873653640297428890281362417192802069,85080734143412214383964900943617300247,309522645611279106643564312,2525669716493504679048043239194,308310915688428876219193116,1372142135259809598090668176518852121990975,7493731031864753753066833037564560264401196882,1862080660191720613992047613779,2456330566888990515666221799267,696981374102753636903678039636835883292517,11374398296402021657750723041518951373701650278,766340952224800733864856676239871668297317309960427367,7700020933047165986448642239358359083032534604784422098796,309522645341069726071625581,1388479678179248472268156333444547392837487,10883787349875775530180547668575841328151336819,51428270734496877177253978704973348707919644815401400147384192,309521760167576760308504449,170161873984451891250598169956534949768,6277865082087470717009231272495398827686157540458543454095,1733325223961614385396864784272,2535609513438434760912161183633,93547479525077500495388919333643648999116437198741,11419370059207801352853938045563516394247821210,6277865080991210379641545226959783062164045836858193876891,20447085561906633660997556066195358,696981374102753636903678039636835883816864,222469064811362123680356257,3356901735496998160988791721800051985033377891071739037493244652984252,1306841153458589642932355227561362897934269,85080733578840224238141605506566133711,51428270716537943585849993435922111210504688393947417333209070,169494825800311057092860113461575227376,120309170709970313257977416943739869171,573442740387521109408245505097219125160038262177563576644018942141340338980078433582764246934737255962623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 66665448712200000440602256860674733632833772179224987458284562262835707463802656529291132554590414128026361427779738431669996594195265907684594707572323447554576674030620900581470759927971090754965284624235809309992320076361418301348877680284934580362047365670672916723532615057984604111932245942568165818336065526824144010578547511755379016115438768660398226353788949826062366223543887261089914375223509197287614026212417254721639674805293328532552842133945919473485637332533810156992227587674545818608633103023740316791205263931367928076940774737662938230262593804430239530990320835946128566095496539593620440724407406525315011136250267711451373772018930945495731052262303863886482973136002101929637764663381910416928655506278571654661081973869672249483505985693487347393936883652625987416662241336211085570016689757234711141465260271337902302046824881080887159648808847018507676395333680317960149949525448411520828629182844463352646116412569764825772801940622676177289994721258697771332433764962034954178301330126167394018728663030004658236247068967889141676593310540842299373725867416138178093409738981367890107022262404535769179938683420440732109429044310863978275486568110341194597755664507571188098424812762552171200983429262374707757775367474865125498885796774145524233793331478581051254997930727324231216375975979627918560464272425766438137725205082370870757603917627922975869571177631965590381774223972657691503266866382960577546709005125022294712262949286804710058794800965007404879769937061616213688187755354104452723001170719655200920569237688954731104442773886882067533911813915183548022542434813967252115544304386762775189730360862169721959445228348054086538115374363620924479390588083828658914503482447067078011647278768701555699322054248012450402351831794725000723366028407600528296035320988855456264828755308689204573056853818533053564867473172271974738978183234126726262438851106143141716440443668556461554961160962490419358781431868634212485440575209629871401383524139140840547284587047804877868606444887468789539500610471993187054696772683934620429300000321019384765219912363474604384650609272933281569970537764735904797778301786778676614299046591421808439727348836336176404788861906615418373954243815105594664637972437478652467330523597715154514111495057767190726177111208015990465333436167929382031102173909222105092795624573669285881529285065949758910505324634195239976316595390202102953384624086937765384941199155467714727468733889937709790772744114167048190064481418426664131628760089286922644620316902817231222872596235653158750057041125173358070623610292034013736705135313194104336560311195658571485998534248342778744663322782014813342865516456960671747615781841469840375532158269597881015404869039290345452983964133255142320888153590729843415210734973462205184330624910004278605990867946703925806783408706370705221001496234222533504561976588089103378155215743464056548350103895713070180353181498328836011972780247575564427771367229197689024102442362253933243332539794824187400779677384735213943417555258918943458149813610575846598928408192322762686299781423207406909382558500487910088930252027721490523016887404988577311314112938981134020423012795666465646838378340749580909439858592115812407784907188180448184139626590676959948959539576096764328226626292131974859550396161754825957273873632808923627495644293005187269614361808495735564296702725337763867293561874010891779920902074071802610346604020564851997453495678512318943247361052063440476229927144876228021392953876196379561)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [162180501663824903805664836127479306420,229721881895335532666099896,1388479677611202348035551848798487745665210,218841106508680543764781249,1306804598147024529865832292441156173469891,3763488853161210035821440047355,33059303885337755949310,3763492480381408787072150280447,89162127103056275792948871686193329300291007551751,29856974723799454256633254908500232,16949807849846022768095921605087410016044849420,189996541044510503991830391275003950942180790671793056045361187617675797052392464523925777,1274166735155585137285379549861929744079123,124297503803767901887615374152512575765,2248670961509874850176664857702510758205726,18499667235662476670417514005666080,730416145228269680397309258341300018076867249587886371,1274142142814951492506903841412288171219243,14767386937803673049353872276756834,19797454239742965012289706416413030,307103759260823717947414898,299840464462251830116391284,301049243086313020036258165,36562279137843780641872448648137199532945209481351987700439457,766335471058181485466334774922261699656515222972406202,10385851615274890025139938101008827,93546810431906919612589694204377648883833433758140,259945322245334287285590461,86239034538306042038014659607605573073944171518401,4107749086650341827,1663990909469398235086463441348,14273696626683622885529263371116646995229940169,270831410996936424983108042,307094609675629017053272524,33059159596418252708301,257527470606111626542815697,11419337386788614382557802155046239100772555220,51428270743476341765176752832400235344900560145738774210681305,252573441568105699873661650736127023579,3783299521305122723869572930015,86237161101480141141905753278516385028871327848934,2371653599810750889793434195099837255001717308988087664369896297679805601673386478,5149968556888162834735050337365605376572607944381432158986396024904182,22716853391916786698027702912457207,6277808190210424094601194165037953540103704676794679695867,11419370053894946336967951153873704051188963839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1291633994894436975681464126474054171074010269134628021786672320936222562985694295144904691067235663614816356354697816480702186222799494272124474099500074801308210315782169044378918465486436481147030132855786431811133613256313119614393813466220286910888620126506533184023690491699933272997888292875707948469697902759523808407590068912684678132939901264662275264230461911447960455610906506338393652577974193777508911841330515076384471197312169025018458878177608032656287315927648618401126394289224929933895117703553275634786543090716492690490116764212265198168894817394034023988380015426434941788110052741461418442119890609734475248849111327935612987788971413172397905873782688542078014213499914532121630857219259317038533563039477005098083119918898730099243999029368758238220110977337095200627274920618202597894164243386530953487542303777422524591401986357004978430111289225357302192817516376263237225683028332303747187295504375508620543929284914151160292383591876214118781281289292925806584968451165798385609212354048575494153993485745630164537268847153302162273547156022756946059658069253394612432732304496968218175483115468180110420767128408895203636875556340848530681434724086548853617595996296507110999914605256205188222548773883325583513943219292847504135590787747937813893784357671373591457972966424471110696705210502748091548445593330956468097021364552782981427403295714190594013744583093754128512477258541500177463108635425045125512627619578593434311244035904561061211537053243192978561534819723662985868310528691875117395971432059270856115553256066572569999168801762080493406386788270786002278243816872448640201813307520636145737454424323453587155636897448279365241397334839380216261533928616000025708203931830191215625734690385222763583523791927620609369497605527690067383419119868565007793646059470805876845616957708285787697745727673989772890690454609030870844321874851175194374736549677483690842029634622967111247377139897848873668409435670467007222985864162938379175819627671202924735876040582528923099820562159043139668481022248245921309036856548736977209444029438928980557804346135303496038935014506663694436015075755564648285383137885936700864124320659136847814620133222152747119957889441327169291442235582212157596883209669919511266650643958746578359957309246750628451062812392246936724132534014346403420903166580131434598974221568211617040692734821894878573346010953169599183025986294737777772302154082985779646511041594603548575580699021297459420687030892034238525713012185270568832246008748098922380106858594562685600664606414101015248463359277423719604667313788405222692395716320584059825602933448243632404765898056213354693979434080433582742535955100179079236166397114575045259514993022221314720361227636813594668682925006465737452092477152954543974614151122862050899518074200559376347849280697903333941423835969068990446521318878335568715022793659216662154505583030556525170975088211701258813412353053365504522429820085127226485154161026106091717724595588157793820729413687837576)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393966071437904593545115028827048378636801,696981373615767788967370575634326090684932,502895776268746819076542077066179230188908804988672520,502896873064084296795560364007159652676395892986550811,2456330566888990515668637719069,2337507665930563710560560650783,2179001773910124906287098075681,2387033736033464457321937738274,459410260377588336681720355,16530282385046878001707,18986563948293457484571278400821809,1715106215930280768305070483389440180623931,11419370059877770550679498521219039031412922942,2248670961509706490331322045985120718821956,1125473186451626883978036085197965059662990455236401745,13871760494860150426920839419245234446411766360,9220067925817678120273034323798981175496781030680701999712,1862055270683437321935680576256,231610242623467606715141060118351964559908488667647701417475973736390588635933,1285030514753858680028364045002065166211933,766338394061456147272171182291927132222580923116559246,8386098437804670465394261306161936521353239439,6277865080990764375626610842814155235051890354968396569488,20771693272635331147076513582816145,20771693316156660653203163872238482,20771693301649550817827613775764371,20771693308903105735515388824001428,170161711418174396842530347890752363413,93546631786379898834076086437972979224285610777494,36749967916137334840215,309522350517430324744297368,31436620998791220075417,272037974534283957713116058,247857392611126455057882011,20771653705709708188312407660305308,2535609513881066546688106077085,305890554174958949322234782,160191284693422927431077191344746404767,146230252492236415730088210694038363040,3723869934872273547237672098721,1257898205234768078945442569122,3109856503267827205044978916259,15416433952269241792575318232865700,10385831768339709429784969992772517,8276074915343749669611879468178342,914762088850677948372416124251036289538983,8118386015683550392172361992417848520610945960,83086648671663730686843616574586756009,83086648671663730686843616574586231722,83315585216059862108909127670110559182606841158572,33797804233626825137070,2466261898843615275038140537776,37635591797640520965041,2248670961509706489121953486469736703073203,302264220266747311642549175,295005499630151183516179385,170161387157184809810473328887175846845,6277847117308273915771749798044028238650360958997750881219,15612046167785894008101201097518173192289131464,139587233524107021248928040063355519183711330737097,51428246184620591354582509258462802163940975664043978600487906,691536855420246821218119108112420023606251,421300193063302671424021227418504220664268028658706054951692671999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6425943056754825113356028195342799366334396693962138671205851117629432404642991206394743170686707736239012014146484621659421961198809406490436942521982606602631928670519086811445870661849340254666229663613747920089967287755824286763477181912487997596849882891614698491644620455622479111830312181491088628079387731799023006740792959848269184155631146567960312338821038855456510113692904130501518364352089468664701900361086944839906328135974261057587428778673314208911195630517014691289274498822250803553139025831509486939946505632361937888697128556825940154003082922961618222885503820046321341462735304960759444611308474230476874488423592205513169460378895428652415743169383169965271871685033608631720394168887479974114527199079816981916726213315458133292495764111710191697729431706438899459358352250696450985761443762022622904995766856250547059502442544137317584425712386812946921429273976730838439293949807134527083679775675579167952422867891516432976696012990734671723100869613291944567645544813553520440871144288280714339472364481657220634877426325040679448059805202863940930258309074466401683612499324564920867593989791412793210277983823049533764409103646964851750664162340550211366430790805448766383336951826231353279452993085944785111056488942202331049724419554946664695153154219184397184211866420709957229449485225154168227914856246876262136345776367191379565998269552805385049686200686174580060667496378118856893700746777137211818901792907658786727311364052438206156715526249589019314486536889560449059938199215797841642725997114641589903067528086749967725570003038577302676842280145673654175966357351912303420320521201115305557066839641012741455177130258275911885322584644833134625462425946597401627972362496854935607152733215784493429746994074593378211341133323975938837756324753956990924737654205648829581568036903264240502692961618419275233675466513531745038389199507983376339617638952041099383562482034195090913567439714636599344370674424574337158035681513072431297099074799373609526215963608717620525057209734458927352847191283705109419580400615542590624968001248510505388841778299624919666573279468788712901612643815781952432605216970880935185413179289596919405810024502499190104744628720179539553554196713758777443657037501325332192256328433047037436396579747667963496145018921427490435298278086656474234138145362197974992376683447767696859510668937309329540108780230533437701077308388146123078246858228792949561400457791775858416144737413127492916456987525043205505161867865981776730666221230508655353535848251426673287530966291870670840757516627170153014769316284642216163893561789785089748005541006384213461104265144768144965488513124395566286282316070818662478744501934569663752216282039217312010452811225569567431563193460592905208510323335716361841895743579654117065922242222768814387477034573603686410253936642299156960427388867426559770144112268725801213957344078650357771344914910584584040268374685401367223385097915464170882300189660615999491338081969926582869157745295025384587538668518587441909112764253280820189962959029447159902814499816557506073942845032696)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3763488853160777663870545042522,766338759660101630312179744651632034667680124405816497,1393962083591657961967397510298750395096300,93546631786379898834076086437972979250673889844472,760308233443901561984200600576387386350048853776801019,309519988901836724865342717,37488107697127642930432,1197918893679505051751345317218886806084865,307090920453117391762627886,28272977357804578596476836281695143346098704741572140464072664293993356773,3138931044100571780500984018766552178211934074235711266285,742390593652059313444195072440289402669131034883661301,2074446389646354356883417058697445433941494,1556484487813896740028464378476330570222906735637001794106072420789787775166673954999500578303]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 405586187536231621502631575071138934064279610134695953715730454486910979562473583504859847079574136514197813702866367545534201296653100049137998556255051004139592472435968387715813191024492012783129147217880635521040742242025668084484833141939198942111435119406540039295167503531005821728835382919607401607283029437045722285929420373833094847606159681478539188003814954947385468445449388755123605236790774628346861133720108787830757022055380023091241119378072352652263332151461232021070494437362561613151202564462820593315208342284500076828461609029285088399610492407142178435378961264404626680601577390413137434449924210787066737998657090027708443870240724240910532931676832627494125571838611408677239910096078662952871129292643127043093583832329477737459849023333932738411070428590146952977415455375666148838693217510640482009076398711868407480320858554747574665891900852200206242330936814164629726364330277139193543598977978313204923352417514081658099295079069993519153455566497723959982911656021318144423658185112181819832777339762214815041232301150311129209523901982651897573735906355032106118341105955494523225280893745135378309808659263166576375750090099531055492014120044128653951730335867332900254776197289658714900448583037664606647978169225024656477506650351416123505629371795310755399218665642274773697561429605676265925077178937409449300126482860325264041424624244027382526799241678755234168069022272446372494721305748028232445416365864042807379913401127942159038084650431763355642032827377085615401548101509550327373766429515748370009456333860871190413613254462603281303986309176285318244502538268352480160411606010980695015341821326261386777199523367543921670671381621575644603732859686350498683606058714892158497844514045461811416279124902170726937143055522796840210512443322331748845298493261367995865320540850767187267492227569600398690809775965545632188573859638439581567417200770250394052707048642651505043290492661276121642938435272541027757920232392177096618767966049871903699815611088522906049780042854776803137947363876858264753919803293956900471212935437097931316223268017749191406700698815830251774453832625782557024158153567701376724328100710623542677489296300138890104155710838607819762639089221414725205281815007710088251396831693271573386379757501925398624568121620900463194691422934125300215903950227092573454687140549642272213957662825902955311124909405639216056781341079167032530878946593683488706980431463947732771324902083084506748763957556744170834298958267345435776045477481485762783832469839391704300198506147224774365960241364884973766306005852108822490078370662834347557645139772650093595144130348718466191938471923920652279491138086346171273031880787164054988636030345291021394970132137269482222282409801855814941413740626884305639057818542468680972939939443464459948817091768899362)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1274163414519811667784113693526209504484954,37192960029470453767772,1023686345798903406122145866152624929381985,93547211899800236261612730756377973348578419285608,303466651949645713753874026,10884005153190320713434165346983912170620526189,15543233672044472014993258422156087957360960908828811373524371257146313840339891527385,126335220174712044168555224169937605759060308082948191707072388698323827316904899094912748,15421779811912151701882793386815910969440718945883928304086739683269720886863062769448,718420867595856666042280543168457779468319930977623853,11106762131429894807260706306180412545797726057,220049294332229100688908138,6277862067006604249594947311105366377412412708919719501679,4468072241212071793,164839038735496214628962993873603534708,309522645665350887864442750,5709671416649352145361543536282044113032617872,83315584976474491074264728481137770530056608456598,170161873905299893425540130646214844333,51427927293845601907799269836393514099456277899436137215434674,618772793472733335576462782855112817582495567992076735196366118855,3451281306939214507239869427632267648365598305165363783946687766339549,81121816020803975778069534929643003122013058080748,1043089252426756938088567481947517972789375124905384380168823465679181644389277087439676252159]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2464107035093469943236863662078725971384785049119051393740181143084909568740555135712411129085562850250353960637998493844126135340987333698084725025577873502743197543307771702148159274294081339503594954841745952491910180624432093885035341084594860246603457082716639451134420529615225834685047792312861802220273677335980728313790185766599857599629635220281820256198484949840149900227627680484963727333754271648127489306237150699119865347172461421538404263752163949494755193002118765949691795586832571128754139304121308334858808300270506300640100303094125297792869436904458010072894010382092424917544469586621022765739764714589998066330887075247124385151378303373381056132981694786591096356085840517374917004462838138303505513354763530251847269022606516211811786651777999931814113675498883217011718562086016774790641361995214985992507743710549677666912227514036829837676676535487251569667839909249043579244286536315756884020721962598787494930454548714845780269835839008834986200779005647212572282725118564270376784543827648802567680661031681226939181735141547222328804731361954242661427530511354932048519044752118782952692895471370997922904473820849436077116348280452097138097216280174647162592450910885904405597868200958181251213697585423238571229483227219970169177490145622825208894776859384275419350039190471458483719251995785318476665216250623707027441300972168887362462469332154363252853162689140731941200277706921919438414789371824617180864635193710670099287623275421296268153212312964059502560871900531645213657435709658416499411724391341811684674975669667419362046480304476277664530257240809286619016334024312760953602822906474539110158721994742493233638904476105322837174462216266391127171859645890728100861339594429376782506284342147848768517720002562095790695497493801081096603405388971019493953534744735180936895418490653134555596889191584483404785862738602279481253127852852572806327713125737013396382241086404523662329061418352510534802644597071644136106726470076623579082195467991642247499334958080012650182347924787686462751574959585967809508382102716870778491786984307260827016825887579064446143765049166753500249677694449825931981497033872589001301121265243723466874880501656091440865392559311682376448793318666361495100939469181128018855133141455288165089522812423665720053199025915451615875903647460290446616640864253554887561052935027675271133254680233391997567458402504026531743358537808236915467324945416946757785682153829436600346492739518808422064810797847595778268137310894628946242974733836752957035116397529350601100980292415394210355183811155054453873254702411849629437074361551106516694465827764876822604994600246766031469458133381717832262144645276211040504662984701434243383251141865728151415046388625407232271229978514994924129878809888362394592716942429706563942941557668147073241851517530081138952407982213493838972496553715274020818534844)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309522645611318701143826532,290166991725762402598527213,766317930629993137510850190774767205305775155381018863,37488252056408374026483,299849024472097779045146870,766338392098936123957505911154372794870612459766686023,232140618852133339080696213,165504464227879500957793645576750113176,19797979183146072394007623774642610,6277847101230105595541282461256339024489712807399761650175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 35246139667980426868535371060559353854662801879457782375996096289506986059040721856964123921524090547544847947977057064606388179725572308937127645668425196639719272680626147815831384625560134820453913509360349313953578950470421792876209848762133340852840210135395485518416784792668285339085421434998076305393346092697622598930659632819919040694975998835379301075310340744624053571178418552578975168848436675963504073447127535479496560845607591649674456847663108172463753735814771986381253434617966372425714194492029444459567104537138103017335651656053359030517832773554471387979927371351203202657265717630410730926187623461219975176893374311982674192763071928950592510808534359955725708268073102845733435313814806312886116795293495395645313429905286920075292779502282378627192543206602687056877754367721278416650780889985955017208620554488058460151474972667693552591160386333234615291289143453861765023476566681360540203259664694328733277592366981015291391630284723464949029923486348882567946574208020897341025592729065210028511553764409577143406146342884826034889972075230064844203815241890841440022248049725359950762253854721580573064288967698301818714186505460594393975308381451106857415613418822380059686660051160324025320510833907168982700424677505675968388226979714946771076140459239606919897472341013416462801435713278188857203979276117672395282403132490773687731378387701874171704385791360811533013304927411819744885421557110481831717304790402680258292983157328866880058154361597255792766889872924038770228683402493080289314383564438387532045140094972822569619391222670769755231975789325393815187289018913544041958687592763991698644758811059563393932217586451187508786381862298098880357024337828096596108241188812088929603766786499932793676200469260788474055713453206038399626287839919410947925233529701499227340082626076166277086863895964145670049115014417761019437642656502918968923710350361485201369372685618988310364969761603320202097464028895427969836176991260803520622997071094234625884391749931458719099235199720509255894422703861182962713476044271425652931011748138847295084393408544790857807138170517021583157862959285543080827000531894227632618447120809905915747112848142897664676065475198390006974817112520745615084986656303741285634040246342868573842023573153055254772060402327064155626343457713134568785587076392659511266134853423005346869641430057969625980819870629865432205377258264938459479453359417637703194283318198021204977757604124479135687567856048224720562776818553593513028609126366918834512766887549190591571039883235464478086091372856990160624827450157637401901019640774874330537898843882979284434449293720540368244064158214440088328767016101890805376467730736105349585422705775609955580608463270946742073390454417491379766172583689023813913600041058762762364559689990247425075388327571658506765376239971678030452842739528371698293872314275799079579258264253603398336)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [18986355933256738845934364793250310,286548627387671304760992264,18499726687010459338112428028011019,309522350535431527503635201,309522350427358332196889348,11419359150901742666962177963918053701124891401,291384920349360462299767704,307103760846235939498664869,1393924195563146236074044538790496708076456,3723878398533872721526152504234,286547594045645037872882604,166173459780896683451999504693614683054,309521760131525973862294448,2535609513438434789498658202545,3783299521305122776650426033075,170156762153704373782725493025727062964,36602664120129123427254,1383075706630698069138869406955815168123832,307100218206544118195168186,37192959791947214529468,307104349844871049873990590,309522350373271147880817600,32912919032622482006978,25475944480814817207829395441787849,2535609513880724191750686417868,295011107998866315905246157,309522645467177119419147214,2476164204180808097878546817999,286549955481081447510713296,2535592584787088871020418606033,3723878399419406447471489754066,2535607095438789152135241966547,37634745028551598253013,15254224195458713541794656292774870,309522645665370679878853591,308303831273901293109584857,3109856503562993133414639051739,274495966981184685871136544758338823132,30830530399284500837738257286865886,5709671415984737790900041144030294450558182375,37635411631660360901608,383169562539985425053913739992918777233044778777977845,20771713137705284642493839025906678,11419370059878176198870362038602164987548148727,696982703330798934589404045295049274860537,84415957876310391371615899266912560124,309522645665315703492355069,10385792145795528748373012304929790,22717259503954093588206726867985407]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7991312223620225198861408364874590130870766149008393442983527273478384073334430409826218393710143072321173658474604118640489176613854002392857070900604162017623341011462362873657203237801172631103602815328883268825049249017355947652362019013230171203184893008375202893228135371982237325748585672739217529282959805959658089758146337454128500401802056453395080506021020099384213727943798099392878161076252754381104995593204806637251490843285689703460586255991162531999241965232729329871030306713962806137266158660055724984033935403280961254095338694801470543581620273853526589322891689149854034956553703346960819170292942650284802635399710685062506419781529574917275957416274078080159619887335505436156841168824378461986409948584518178911234132473733480688229536093340820433100792029443190885220656681078096226085337953184568956489702448566009625035709059823652095694190707623749807250629622424177544318938263655007268665550354075160017425153290966868434255763372457701655036655159520275609862645444776135362583765550009855940765871345423654949143498722622587358500009228668349171784274999165700304873230456757193559383249461203991244272038577553346352595929901391619595292323346311482157418511594265665534786828059633611880544332350022160943778621969173806541409161127337279062610317818340644129884639109901801507348200600220897717375916962685154955479906698031596860279209615672638964044965810731910342173495495271763289609969591236734371056278124549908391803052225873458648177459460004712199089967824966099250980452014105532223295771468195534086190465694679901446623788042530809018376678176673881845556663035951735758499547888046865380324991263475782032552327975136045117262433020428028783185172376754931971114936149666078003958354006208452814421075886225622016299813652677133260435259630827895260229884023685472353468259296432394305885488291316765578151094997002352573791780401636471748745057015924392461061629816475138432175243294614659042091892942338192406973707121996515075210984755345189508041701838172584878600560606822009080843397802882713749155736021660097706770105389841622981416410557204606511463271236016799606818416942516491018211006003593133307850107058758939235012188292623094227347936851930260471374617237999030292210292906546929239890401068389563347595391252188074529881286090770629353035582585464423879621469986044344336561095767409780586408033286990274178280958724056822226806474471986536344852030955073323090572640035796218048328287186223916579903720136293092504243867810577673561799399691997448015100041935828522231366374575048812393576138136012947323620244474534250720651146426079777575112116146518925228201318817160470420873345128034742082145653047563515793857679954822420941907946800947894805428828521363263057247622388160619960844902572550881769327839628484863147455658021400688712677000254645285562748430129101480575663218492528621775274295132706567487085942262190320713279389043228822932389454936251659806371667288343853764625785186027497457822755908489776653189412644211308920393721988612416875918278312077553906031738823505566795037)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1388518230497209830032462206716756895015936,85080409565408413800796561580231369731,20771693301649550727731401639339013,20771693250874666303916976301679622,170156762153704373782725493025727063047,2525623775984482004368192971784,228514579263063391565259785,2515763781869519401528608433162,10385792121616717280243838612186126,1862087914927247936883016475664,309522645737393087933490193,20771693243619192726581598739506195,286549217377131292467143701,276870726603950612681073686,228514579497274761444336663,218840368746951182229185560,19148456733208446805330909457556505,19148456740462296943034234454680602,19148456740462296942981457896547355,156867970829720911471744851584956507164,19067346923597937600145199618860061,15254115247063554687426646894715934,291377246143471823606785055,218840368747017152926852128,214005108244463998832223265,291386101679556090804839458,291377246269623190708036643,284125167019403718386000932,291386101247210526577271846,291386101787642481861731367,305886127100516207978357800,228513693819347853506782250,247854588273604686532322347,226094956790470441883149357,226094366440605892532773934,284123396131972642269045807,20771693316156660563106951735813168,203122709418212138513867825,20771693308903105645419176687576115,19554471397849644515650734111597621,470296936974776526600021054,489639750088610593395319871,494475453367069110094144576,10527225900441528548588333299004547027050964034,149555918768777256488254821405574833219,124297260345518342837520397881125905476,148890817993070028127959239688876991570,218840368746878614461752403,146230252442715186200460403279880528980,19067327115347054868698093550052438,160191121948836123903737240697819112535,116985694993074488074529166565475361880,146230333572347556178152107916022522969,2268132247812996762419143648346,160191121948815571131587991878788981854,136261123732725795948880496476871205983,2525681811507373230873046688864,19554471353113633391394306200446049,170160738060650326441935155256257422434,162181799886608074940310985511020012643,1361289658724949386543664060542956726396006,111663751843220015171663143612746703975,19797493857452180266971877078213736,10527225875850729556354933222874909708073051241,991022561238794961296520894014875447338091,1372180684170355853009077996305139476210796,14929646208588257314742667519992941,20203072705537691624968952854357102,17282405734701699701986784781280367,19797483953931865983953867141031025,1285030514753828967048979134728434368128114,160191121879488510489671656867382961267,164841553952396167613206405324914041972,156867484051891632757474265091821282421,19554510991376063661379645848429688,18986355933256000886086199391036537,20203548090229403161795052094891131,3169277630613869799247730156670,13630789516704225927292148277978279,111663752279013595069138603671012058280,9318075785337579123797206415869654255274204303234647827625,473923715550627485418005675,479968344648700631291536556,493266528736527943417996462,478759418901152393321522351,484804047999225539195053232,475132641442308505797403827,9612937585881814501907884798376034389366322904086359188661,4040839406213956415430910551222,13630829150130953333196330930283703,1125487801601826444265025146202155021728800568138540217,914762088201947880406532275805584085820602,13631017339982825448426382319428795,111665456209411159274407334344532436157,7493731025885743187018365816268010958565418175,111664239264854285348659116995899565248,111663427819896780467443807188530504897,111663752338455275187744868016048710850,766340221518501861798570581877761553117630571994162371,13630789516704226035391739112531141,10385851581423638838244436716856522,13630789468342470758209713135035595,111664239245047244425017193807754831053,82217853198301093413744753795328661409045832541393,111661967050591178678703856256588850387,160187146527215866759229403377570161878,6277772282576964153257551592448919914539262028874513655010,11419342831306403987942057550455776272570393836,28337477656300900820206,170161387127454899560968206313801917681,309522645665364093011076338,2535609513290716693142194070772,76740609689152123325471801466362164521054015358470594816648442,160188606930030763248899585516739241211,2535602258554126395377118881021,2317687324165944296694850266366,19797493857452180266993867310769407,85080734083975371739830841334800852224,160188606930045271096604686631822435585,309522350517430316153349382,37783489987423336539399,284125610047548080298370313,151549761019961875685216253265835205899,3109856504005696967994166813964,3070233959382329738054484141325,1862087913304042560185091040526,3763492480381408760679576806671,11419364617354309776191581478750807500654912784,10385237513598046985390305850467601,10385792179651207261888611083101458,6277862088198824043917941064620550106223070427473488651539,7493731031866863123669240031487382227835430164,696981374021574437365432512788460351759637,2773053392567967126222205527319,30505942512520507894598563736069400,691536851607124102752367858209905695302942,124962117752136710376476434688478815520,10385831735697826784416850179433763,15254214270175963456093280316826918,3783299521305122719464814519592,1361286997753582499129567998439486859257131,218840368692960791444596013,33945864616756353705264,276870726603950640061490482,20446471524295478615605792992404788,36750364191111018456374,81091264709727376477944521111415104825,162181069650521983178396067990005359937,309521760077504773130822978,34536232493505190307139,10883787350540146010399906079527353800117724490,914746799888872134452489465996376258291019,1862087911828140880508190336332,14929646208587962166822095004378446,170161711517209599247292723176574035283,218840368746979769531508053,162183584966442626439277456609173054808,20771693319792293485995137892099421,85080896392756504340593674185050203496,1225141483520017378019646659084720492782959,700480572031191917627500264163303123915611225908847992,170161711121068786676115275741255705984,10884075910652395870692887861917500216744093062,291386101481397707200537992,15254194488524252967573570205263241,20771693319792292819418409623365004,301058098604442265301820815,2317690958323325808568800912784,170161387157184810844229622547298395538,170161387176995478250362725197010445715,766339125392388233060814461576395689101772027098572182,13630888574881092229810505693504919,2535592584787124941598073857433,2535607085402733487114094388638,939912169387854602805142567680942666622063462081242529,20771693288351366711970480717571492,2466254644403037800099063539109,170161387157173930216705258273140647334,3109815400085126236027799709095,3644650234838872595242509936041,18580796865613716936897161365562796,51427927293845601907772039935312167876935499129659704321254831,31436620992189586908592,6277676489913379294946525589480033426158657485348881573302,6277676489913379294946525589499844094892884044326200681911,295005499576070600296900025,18580549281233080041559261590070714,84416120145490741490026515558602417595,93547434945363845689106735764653855334405055456704,20771653708129330769009348372997571,406213244093423620266141124,152214456147497585850486042348387313093,170161873984532899021978743213600810441,170161387176995478250344712985709389258,93547479525076172565863550316538529151427900876239,170161873994446093547750743328280323541,170161711725256067742634058575649187288,2387037363106611702114427348456,93547434716659532107320377083893652468031844263409,170161387127437975485171521808439191026,93547211872559700382744549807418320690707904603645,51428270743479997838825284383044780082703197617955508929701375]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 37308300545225496904378568360250655242278039119545107031579019141417915705873496440479190471995103188990427889195091960165577804982646666910391094628420504632973714793545317143429033295046078187249743421996450754990231664379670977355975420323151564353814303321066411138373371650459968300232898154704824750329268411801905534049851216646460234625606795310916687898421717246917460229535511457221980787070945270378553238331776737160322312373828365726826169210314910809430469655736905405667179049062791050542100185075407121660439255587171397571476832460257626533939400191920526042391944445019845954382809169778130966452074071248339761300990191253778014591739344316151165672746516159073975404030433358952120747732482181190764273106124921446754098370896356684574590769969577581810420277678024501062057633205878905116728182824268141238436160714144473434665504551142533306412184245711100734085083485760861212563338790809159078634084990436118478336618789978150090600306909814197500704416642827144811502742314790450783553562611575496743132493397196903941216547738928961448578147831280027108977515749587305195732656692240742432153435738933288810240551735317768666883867995520114182365937675900467584940686346130289053938488835471402268574475102659806550439893101645746046020740807848558478741254829002830603807372458731868813614352365321733168081301511862091735360223967030276088014121989012823715863542071506738419811563132356671573698961459169345334496904364437754029973968829003420250301107982131228217989664812549442587046892524355697619566251420536423728153077589902061145902244662400272294597488656938570841291616229831243309374681092192333766779505445557026888935139805558137599168170605173373225869190870345993087147567522414303759196972900293918424142532112507427446175393457090970298239614360548252160350442858121837217186169367661467567147993094376187097525853984347744405848719221330577387525439796134093215090766827921891984297104925691599359545318197205817389303615094835025363362579682508265342163152199081101577940121764203285155647985237810566135809547107089770516658906056446071090021067143463950504938460920302278406419060792465479999300280917881857220813120646789094737377279047770372922786865107056548479646793613869645047366580289842367671719505072533041689388731207026963710367119555316911535101255707406262182334615841308308951692845675486914822144323472053427991475592613763214212754441876552855769283038789248344035041894299088197915556760054525249562510928228570083761465521777675871330998284143087058707011755453501088702649436455742382197284653014843904095609920979257043558016953236903459348626164306565569432964945185078480825472811429169395489954795958243033303661885748136454999264432442300508416603042128018575778409239398720952357312605453293114807791674815698537073618757466871102257312549873781455919260128121085564595479227555386030320005984992734754171462966526060441895741892540087656410654348363635897098596518450179235175776508075082347798407272444686066515690806698814356034956461913652585502707389904456306925841124483621890213887650638905407764067247564303568411435805897056455340203079563353452591405132785349595951541351363525926347293587092348078458042454480094347909925232294432179311782976966015268648434184092025857591645265214254385289176394253449061865041156970940600099551227082426646565720656768983387949660009285640003026793001774666649394126354704123013500041669584882038331700359902884837279082777802274142795410312486167838523359491765266697820881001002800291235106368647891498505195618267394153055427710534816986062233826872137664096013508178448945668455663593247208345480877346838619987097333815324224333636933616308066094653007081030646453032365254686048201927084221975773814492395810842033728319728698656808139443575817011154409102531889014246006)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [150217936529108765067914929207787136541,270832296386511996796020262,1393936824040462008925040640213592348829279,282921849910707452722292322,766317930897629308465152049497074392841604382623802980,301056475146855187855189605,2466202654098657617398119802473,7493731031867512596583440722356800852923262573,5068986695604156985610293319291882385590838188529034312401874422900344,1393962083591608452834948687097203294217850,19797424513464658216476813689103995,41633598810010416130869721345511252093511876749915749023834079690203375262,766340586537153738459590749443049357617852712867866280,766340586537148293941720014427632910408280904958224049,3070162632316232565382242412211,26861594224124881774262,1393966069733934586738012669937645205595849,20690444828251368737381293741057738,1328622551500162959071196966726846528104246,766335834471098018132015844030274352517681465489893186,1257898209957602933970867890078,160190554041359968102047735176293001124,3763492480381408793662777599910,282921259470781905940785063,170155869589003512127779503584418998184,1393962083348219535171063033221355853326250,307095495659912849838286763,3070196483124643542324197959596,1388515571878800519791148287559465268488110,1393966071437934307737558459946718817494959,18580866228942576397764409462892464,2466195398625080387573673895857,18986445064940747984921650468759477,1328611913863093763481911836276466195376057,8564509849893042432369527083070680216254621630,124297503833472417758554493420435679170,1350392644126543949844584824725845723850694,1393966071032206883872723940546502976612296,302259497323739918826579913,19797483950303169991664352072312778,18580539374084069730187694526703563,8386092986639604967110000320314188750417831884,11240882415898820276508841715749089194313787344,2535609512109836820040680777682,13630294289908904930841698116970452,1938360026545419182852214529030524228610011,272039156062703967096023004,252695751986476219209361373,36602538098514862843870,2367224277700580879266473060319,232139881090491989483890656,20771544752475598581801618116978657,20771544757314843635122287049713634,20771544757311301860260134815803363,214004665108158515852355556,214005698540157809305331685,286545674935613250080090086,308311357329288577345136615,308311358338094893876127720,20771693243619192726588195809273833,301056917436259625484953578,11419337376151220286342903592712325093932673003,20690395310649797015925541368506348,20771713132876665075889200763774957,20771713111114525105717535629912046,156864157726811904642989689170526742511,37487819605291029800944,210377887072750523273979889,156864157558443595196343363675696146418,18255832624522057393555164852660211,1361285670310418936575573587340458848430068,156863589631162816617726950237575325685,170159439808130006262387355836394776566,124297503813665376834786361691121919991,20771713132869581255948918653724664,20771653653718813368201979165419513,136261123673297420212918445764219512826,286547593396996915873458171,10883787350540146030211783444533616259338872828,37193104045675904542717,20771693319784471039618985248434174,2367224278143302737035502299135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11470158378256369807133376664049104503425524732863372083499748226650262577773937727242029650186120206176144032035259708378365594110092242155639521862705076290544159618657323975955347251521566695360866479079664164689204914357365062470222207968415870051951739582453921952756900280608352577566203139309964412955854422410503105771130088385200640298885087770458714651656975661319426472383464036400090701543022354393698970925793686298586041207807905587410112503120377624567601427028253586920066140653589530625617131913104507111933133283211039670759890820500702691395842670210969215094676463819730619055514088188387862533905206064178270225358888564402876286975173448684052653744478835362382246036965517644052999827586474572989664617617799763509602004113031651212846400236017641504750676387289581996259861234808694704625069557137272823264628804599835184015327312371456136888666380339307970954863857567573810487310231087228722057455024561995787873180945160509844456013540450470504531556312529871962197675054979638499172609182584452745983734773469526492933725447317264600837822783210662094832900322104339429068527521842943201709000870664815000895522065864322627800349858484405468241956745230145627453635182510695139163396257444409613383432819957308164605530281204356448351244943550486414176949919303594485801330427644467513256016878987597103837109458118939823947635015236145887933330157270294333431572726020753652195007154120412741443787448185079103930776313617320117602973243978664081305856380040286493295035641634232564342119638043486120713019050016746569927785841972157735835577520096736868019363121376161494205802707585537102855601970159050225859325039711845470690774949720394941729642290164291063098583089196052118679908241662121476782893989987944910472986630277518107243988144039001854907793813922617201994762328063355678735588566498235567603235495012680322348118011200137886101798036392513000461010554490722701137056249043014072632675229859684404894918652617185302080776001245280070114226974328179242352455621121131432251389990082686880974620360813656822233788704246333134251592552045837921750668958712274903455151948883262424832488759827366777439960725926452240453343900254126703480304995611584652802451353324056449189398846306466501988254935339965973736136032869443751051226305491303067965888482475597589377637259082958739305812740491837636347583341919669882411884409845118609040758783238245335591779495629434569164053199902462984384827847887471588500842493398219975871568164374953148329902447402201923816076707168723822090160988409289402998510295442622352348938921739219493319533310758124618108738838439582665697882730618720385028115427280042463670410500193940608757052191803146821650425848482703777596112765421097891748023464481985122708019198073305325647834390502973091609354586497064130023164205258862496247975968349714392901683439802287042885159611709961344950409383031169075329382756132566210639973217461935304377084108285732068410754295840603834274553705237203892611154389249303190491727234286592984851316765381086700833132982578860435851294956871793663937956339191725657767400751729047025811091575161848862570563259125333833518317887675238064690990414859359545817406650389542924985854676286410213370864182745976297540563676684107923721271806634081192780965626408)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766340586224888838568381438552898185450203069788989440,51426725787409643563081594318689652211779011236160462996121601,20690385396243394936048721648166914,301056917670446806108219395,1328618560003072688061276355232602759899140,766317930853006039331588286402123936855100611464800261,152211859682143577202560456828615141382,1393962082942511902632002124646677793220615,1393966070626449728893289681509158172764168,11240817081016593283683731529252153904535447561,170161873746816970995601926929207535626,252573766324358365350327731258912548881,379621155274132930663098386,2535607085402733487132348000276,93544669288135320914780007888651947865270696290327,11062498208452303404258849969035896042598705176,628659079673799080498073293021325624758970891102920375375108220964,170161873746816970995674002124021442598,33748837854495123213282218254553842053340049021024575268104233,61388644613058663191211546397989634464717189949482,6277676487720903755258981490742713688300128627492786546876,2773092081736095763897082095895,170159682810768061649384401272850098524,421287737650459800068764273635449225633863409821852396878115416421,10526997206099185090432429297826153314536139121,1393962082049709507610217723719747993086367,19797493857452180266996096667232672,2535602249699455019819556153763,170156762153704373782689215738006153636,20203132146004899392417419003963816,142244434625231412393475328926093519273,93547434923551211195250962869625413696386963352039,766338758277226732997459528182144468578765353593874935,3437798043199984634753579298470430385742358961308292517741303900154367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 34605340781122072257237749932434378675617639192858368849739546062281235709285102603280382144127144581232402364156759428028958095085065492756328747796471712243654773350287041812097451729494446792555391817399901227413306262030945130908243169698082008532973396421786293909062840696090923485181277993388572850754639927503451663292050622139677714555702782596230723006199679177635335946295039998129698570430224155283605115246905395030149968353062282111046362761873112631050411504181166788315619257146598628790157827929731310367119662268464011701529212783306912505179656876780592924656112502094046682863060022952653319280761542968408201053513642656674524039972976815180290820053417322755781207576244903461570854036131387353701062732900706415819308723734622807972281030649533360817712343567213509862995247061220274767822965317364018247309858298158214328924807799937043670869839293020544530245860356933862406683378839489560548449185287590223248086659163479833696469361026576259420346384407238393933218528718560622275168218830657334110494016113975255012138594997472634554631607348456368601760661286068564465367881069834402089408667778240146109466357566737011398129921206319997318695940214623360291019680758079367234995265350657965299812983095945342735972999192265517830103236574206218257460764501620024077142001428458187039771730180766741318380385624080044811773184460343206614031832257334618153631471444377841449798005136229369698883608436856928778320010368004761412585546112719870897572401748609996150462166912943438248365922094643718060403502993492082794445054456798465280587995088163639325998906309377717275431322031896671030662130317472990259545618933864405218326676202572751353969464254770046486369761097652944643423317792754052692854511791449367495541102817784923268415517645346673391800509742648389692545588571481500272801467164500193279389638577943863282930343921717149422133455498355872624376519125376360404532680896549554187462019067762794140930233347944315748813605859785780491177669266488387854530466818925567666947646593473442182629997908147030623030551530048462294897477012853119743210115492681377091437163075899336091514050035516249804551501608091082129378520265341631049987047421647526036303519385186828512562459144534172320773643488753894871000756282705520277527117264989407679411567303216537947783799075412199517473191955646333690467856541392623704896262283735503216166065308716362746778109113089570078573768190379697487086096002411033601787241896487055285164768198126707705333355188609230576444545881199002055492157450230884220547557535661323853630318462179056979311501020815455703495143048480335282320327388462248396266153464691335557205004586092873090798912852099810320843027009407410206162880265466363465113900702675335788076388451021127771306082242874776196522215851438469481203252752640116769068705528120169606733985154811074799923132843418799841207706198392123652331563780670)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [170161386642130420350855702872503626553,93547390191392384830706198517245854647343645993789,11419364604724777577030798209205034090895780672,3723869935610359491758892264257,766340951198846646095464627827019641924208791402064721,299834856075471715239439186,13630878600025299305589505871981395,170156762153704373782689382864847645524,1862086702607173360699125705588,89161770214931117571996574351300998946076566498175,170159682810768061649330395460716997505,11419353687771759254634653891117739010598120322,152214456147497585850287859748146785155,6277676489913379311280744870556451706150431771613574998917,33748837842520675458498600298733386116045847235317972331178892,1852177140172747538361419574162,93546274974456722344056290965691519692110552116135,11419364576808230901330455038728380229468040104,1393924195563146237282970322345542538242985,93546096568495134099071158678763737926450883373994,170156762153704373782689215738006154156,93544669293579838785515023304065941553391588060078,6277835144320013620724466791037895357008390713256132750259,1393966070139671916538503669817528630389687,3451189146832566682163316929534487770542008156800089707753473328327627,340167534276107176443000050356404851217443082341590793980525405335213145598970,1296188635214210574032966377897147299052676706575821823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 470916898137802223060114506104949460280677729581445045941885423292297032147754953512591450469892742478506316624195503610246393900665839874429938871415842287335189588672550446009529210323784506344087512491814539238064724602624489810759383017650011180174733565553841612273170189489141283062181914074592052946195432988121937341044090307020232336492628525281840972855576346707727189730212699634816180606209554904311579456241445768812758583287622380453616452653679526518823977757278467246382224596544736659658487391415245063839556527808733703426086059565053707621183004437620918012306136967435850992031263189053067269773607042001357702582817272825212651403985250422841944709871012197560063016982756074003535396142938814869003929266661584543429079794354261663416743763265970131687249205932399671842976254403835168538999570458945157482894564153941789922928685558257908774026987532480596608874418696739152469584054362460126371480890153619418790095555246975330238158167805326737203761059272998214736153008134588771953006370927220947907540061405586926323152879459127249796417163717591516950402788043160938207761085006445303395800774261451658732402944481019710251324105216310964228808655767301725214220540830218752431103658186978236624202117591612283735463872583693167727445299804238459107789253950327638898884793044794510277561012845527345181584806671905514713701628680280013969077962209146633486258886830450066951310193727758328968479333296141906129485509872824089815977373062480418345304344569052708778901358909555929398083209722327233392358109405607647743423756259188299624877714653410775441757939006225307277448696349925054664967451446482866558911102767223502127174706779341033183376926435699982903520922926352981673697112332876083140457626186554008298519012629876941702561096899954492388600014123218324600390598603232387693761226587424581408861531719784629555575519070389989882959023162191955043778235454445547854485312426390547649996412013207944106706047254351072524685231502763771557295464075235884658839864231436345847860577106202329874304414817783918233180183135312281839079004300610291192264244948073284577177515021158273277881386106350003293426314114769459916726408929524339961829756733943007074308001880215376614105281813808179780025109510219079852410698651506001569571349108191946788502928826630679465176165077880924287927221279500019326206305817873649394581006654527714842457538204293017513142555588949523468038884135652700776777350495055291989604796354032536448040774104395855674154542685631588664025483204301734467017050795094510734043123497079212902400225837807893143266643610742246282644032445652712789828403885647717416588358311742719713594533627331985266993608770171301045564991160519091593123367656185825869571856035390809683517100410355939010912475627925729766473396742623160232819110244642933728370816910438626955382915000121867640688474002378582661639548353683236)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1393924195563146230027790433665502177144085,1393924195563146230027790433669900223655191,15173035123832224987834615833308440,149553322560930495146792760970117917977,162184071506580162137177774108951457050,236616214098674616433171143867116039451,37044431161999783898397,36454927985175495453982,36454639754799343742239,93544669293579838785584361258028129506176976301347,93546988598307063089242584424791486969778520993060,10437973916992727575956677236796878957634137382,5122918125148247455535908174722908439220060999787487555836290423598376,163513299779698705658703533818722397482,64283799446847331925433742675380397987302929552863098884599083,11419027010053293916387659232695904416457567532,11419027010053293916387668382857504893535792430,11419027010053293916387668382317011365600177455,11419027010053293916387663955098391892791962928,11419027010053293916387659232353597856475032881,11419027010053293916387659232353597856475295026,9367379063702942695420403917351504659930550319950341614900,64283799446847331925433742675380556443628843543259425372941621,51426725787409643563081577701716904159326104914751094015667510,9367379063702942695420403917361414225021091050122296700218,421287737650459800068764289978311977445499938456683137750994300219,1897311298298370033616726184777536243565063417864916531173435849990389025636920638,11419027013376445164247439368172112006029258047,766317930629993134186887656427114697308885306907340097,1043073831945574931743565596516039193055826837148168440794593619854752731154845308400526208351,51426725787409643563081577701392029020902169398889760703688054,15172975702709158607789754670132612,93544669266356583763047810829162734899622566964690,17282465159450362732884121850490336,93544669266356583763047810826948278894465056517628,15173035123831043783480257518251519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 128873334293303907587705227763535886153301853667299213198510489060588426927122420964747840086969041243576157962644468685111686626815883847071138576429825715967496960199914315232695373941023133478849270279553353707519822457145335429713179762381565643756156389113374450171206761380462142307634288897859909724347071422879718856313479784377473159553897062129754575250954886122353192093175256183321453927606866722508827934482485294947222120527346651835322315490310943787965677313492460931221205705356204929728487291329525843298378387403688031063930744773241389839540677684309162423131238206798691399997644904599544272474599519705043216282519491524888754848532879883588403964133732809479096640512776906045692839069810354193550040070389493984107788490198795821213507421869761837234440504235461803507143466579663612018908652542366757610212339908555527175677909664366215507500184809367370231074199364653337106156038865396936265717062252156520353654505989985203478548652958353578924770565856043213411545259235750334592577316570909962042360157434577773758432074144499326063897929179135946228055270104879566132979651212299538755189384277957037735476466905234693309752549918639587603376891715923088428025273249153561494784529523276822683402092236072391999145750031756316224587647740497162839907406108858651655285094710158131565230172526979115050605208901688212754752595986914412947150127310765540773476561183384337007838437164528328292766430210238363587282458227590061182031568485168646991569698642350943237133828424927692828804541289837480116062235810934943063562902985269471461363803743892541895765511512705913431126710059644369829415390297007884444377627653555161380242441645766682928928765547887910067008871906889994297193123365605378936701219572310430665082907339143467392489484998006080932807243834859451158960648733615848044799561976518554267072107328862349838057004765828918841027711574861486410418028225369147020648588857016474071314826241134495154020084600948505653547408620549943214046252770654649956940071982641907727202477133063784940534523397413415141155660072845884853448806872090956616080745998293326398083410908427736472055806033536536921845174377187398774089809076844445295263170683756768605636987246994031769425309951630425160068140817647398559276529820941224334000243650150403452686606533283360036069602375037704977741568868071468851386844324959807264604838222824208083016508804366449244209693303526076675088080148364508792683326003319662956151918494171763652495629041687301064734078199560349161231480292419886095916898685758190138844807334626740457242660046810118990824438414403856803236363570369101476780485439375154610922503252419586859422238039767915772645321583499107635259090715380014934622709514250829402841450791399194578106017990659428783950981034477389020724443196310878679463476815772270625885086501894934818781888632937043985004993618344491311473041802192851582023394624583916152539198729299387865254865252225648985771860162367894560429816501908407405)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20771089130090865940269679655530338]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 355 s15 11776 (Replay.Compact.unpack 355 11776 66005294123787139243863028292944136747465247728616153431569580788494514214913624970691975670317318156203136768492955770120614854726336221760139246455683091632430523672579946711153145327234656006888733458401926008943499191993289170377315133366645700714719924536936990118668221371721179757078043726242690210179239226279673653555344654851699702213993791851924160255730853913499442832376937559585669925166591075576975430074728616546837582059897218882282636440884018135070151532870743897775822690410755117068015933141299424694251969692999154799667438765370939410264685903891867335913280486512610750669902581782853095588470845726585221866896960127970628200308204276020766604504055624866793625654270556668759230659499089739361513120181491325411137046531243475632741588035778172932366239828937604991894931236832687081723288973021648553312743802846991325585484324255117903342912672975796856859428854577239959054039882769119626426518828883686039789373113892950832628818282530671515246475028707698849614113782338218612328339997420251436777310470587880312778436600992572988519033514068397211784714163587635133223215798048383429110563493585958679245811212965506632112496076324530736151687877294512761083768459646209029782568333998096377577339820569057070750320020057989987682716893613785059276221209992061290789454639850901971407684360689181919321833684620940771805758166317396931703323319255274345193232214006674557347556217999809640987262176220749469211061850375797069877331978308101162250313188847325165447733918838930611764295802112281309994391384408921547684690784261497878238752908683722022721487446272721960517564543746575783052007567520877420992839004177813909993010917986421160172646569373893170727725651141649449257519171059954521210833571711434590648101676639336650751303164278522775278648110602802957918622892467339500898229950554980745482503427953055406032768954128525811189865136524252799435942622054946872707584793760018325141695674184)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282091646890811633434095929910090119640315177686007808 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12130
  rw [show get s16 12130 = 115792089237316195429857282091646890811633434095929910090119640315177686007808 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429857282091646890811633434095929910090119640315177686007808 : Nat).testBit i → i=40 ∨ i=44 ∨ i=157 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282091646890811633434095929910090119640315177686007808 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282091646890811633434095929910090119640315177686007808 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282091646890811633434095929910090119640315177686007808 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=157 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
