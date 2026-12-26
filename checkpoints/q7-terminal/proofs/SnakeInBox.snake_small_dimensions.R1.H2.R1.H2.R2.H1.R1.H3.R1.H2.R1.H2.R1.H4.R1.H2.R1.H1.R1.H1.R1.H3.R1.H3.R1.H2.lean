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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133852274697)) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581))) (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 7527046280383705464964) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600842263877932630150) (leaf 1187857)) (.fork (leaf 18143082831885) (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 114908697059465)) (.fork (leaf 97316510998665) (leaf 114908697043081))) (.fork (.fork (leaf 114910844559501) (leaf 97317584773257)) (.fork (leaf 114910844559497) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 45631276212227)) (.fork (leaf 85222151577731) (.fork (leaf 116008611373187) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46730922074131) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832446984211))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48930482233367)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715631349911)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007049) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (.fork (leaf 102815008792731) (leaf 120407194837147))))) (.fork (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719763613))))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636831121435)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 105014031999119)))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 35736342749213) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 87046200935750735069642768)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (.fork (leaf 8265006124671624741008) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (leaf 55528357404707) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 125906229436579) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239724199971) (.fork (leaf 56628540137507) (leaf 56628540203047)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 127005338427555) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 96218878664867) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178)))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 33538393350187)))))) (.fork (.fork (.fork (.fork (leaf 59926672416811) (leaf 59927477723179)) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 26941189349415))))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 61026049777679)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 97318524510375) (leaf 131403519221931)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 105015240155279))) (.fork (.fork (leaf 131404458762415) (leaf 131404458746027)) (.fork (leaf 131404458745999) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849681)) (.fork (leaf 7084346957107568115856) (.fork (leaf 8855301943827497320616) (leaf 8855301943827363070096))))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923)))) (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 103916265447603) (.fork (leaf 101716973740181) (leaf 103915996995749)))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (leaf 66524816023577) (leaf 136901614280857)) (.fork (leaf 9150449853405433495704) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))) (.fork (.fork (leaf 105016045559979) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 33539064504365) (.fork (leaf 33539064438813) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (leaf 139100906021021) (leaf 139100905971869)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576148527) (leaf 34638576148511))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588483047582) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 5839069255) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 48933703852103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 44535388921869))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 101553901350691461298454544) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63227623530515) (leaf 63228026216531))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530437) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 122610110881991)))))) (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 135804653068487)))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 52233044189259)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715324264476) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 105785658228184424395685918) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 123710025179345)))))) (.fork (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63228697403427) (leaf 63229100089443))))) (.fork (.fork (.fork (leaf 63229100056611) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930430972003)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681061)) (.fork (leaf 128108474179749) (.fork (leaf 134706081079461) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808365639) (leaf 61029808136231)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052578913616040))))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 61030076801099) (leaf 61030076604459)))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 59930565189677))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))) (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 2039929)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)) (.fork (leaf 136905775325369) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))))) (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 140204310257855) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (leaf 3326217)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3211535)))))) (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3195157)))) (.fork (.fork (leaf 3277077) (leaf 3227927)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3391773)))) (.fork (.fork (leaf 3359007) (leaf 3277089)) (.fork (leaf 3326241) (.fork (leaf 3359011) (leaf 3309861)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326245) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943)))) (.fork (.fork (leaf 3457327) (leaf 3359031)) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3506487)))))) (.fork (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723)))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193))))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (leaf 3490125) (leaf 3211601)) (.fork (leaf 3293521) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3359063) (leaf 3490135)) (.fork (leaf 3178841) (.fork (leaf 3211609) (leaf 3277145)))) (.fork (.fork (leaf 3490139) (leaf 3178845)) (.fork (leaf 3195229) (.fork (leaf 3211615) (leaf 3244383)))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (leaf 3178857)) (.fork (leaf 3228009) (.fork (leaf 3309929) (leaf 3391851)))) (.fork (.fork (leaf 3457387) (leaf 3539307)) (.fork (leaf 3195245) (.fork (leaf 3309933) (leaf 3162479)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3424627) (.fork (leaf 3539315) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))) (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 10201653272) (.fork (leaf 11274616839) (leaf 11275395112)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12886007872) (.fork (leaf 16107233392) (leaf 16644104312)))) (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12483387450) (leaf 12886040640)) (.fork (leaf 15033524320) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 116557896908816)))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 105563719991326) (.fork (leaf 131951999451166) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95668786282536)) (.fork (leaf 100066832859176) (.fork (leaf 102265856147496) (leaf 105564391079976)))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 100067235512366)))) (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606)))) (.fork (.fork (leaf 105565330604086) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (leaf 105565599039546) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 17046683727) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [6, 5, 15] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.upC 7 1 [3, 15, 23] (by decide))⟩,⟨(m.upC 7 1 [3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 29] (by decide)),⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 3 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 15 3 (by decide))⟩,⟨(m.bitC 15 5 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 17 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 37 4 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 4 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 2 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),⟨(m.bitC 53 4 (by decide)),(m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,81366276542476,46182978195469,81367350284302,151736094461967,81369497767952,151742536912913,310099059052562,362875617185811,433244361363476,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,59379265671196,59379802542109,182525104853022,340888606314527,464034445496352,464035519238177,85771840229410,94567933251619,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,393669996810281,499223113076778,393671070552107,499224186818604,23356280877,27651706926,57720213552,62015180849,53959954482,62015639603,57718050868,62013018165,178140481753143,195732667797560,230917039886393,195734815412282,230919187501115,230921334984764,195732665831485,459649822396478,477242008440895,512426380529728,442056560644161,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,512426378563655,28725121096,28725579849,398961164933269543421546571,58794086476,63089053773,55033827406,63089512527,63086891088,34536232497912903700562,204530908565587,178141553659988,239718501879893,204529832726614,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,32174977212080062009450,195736426352747,208931102888044,195736424386669,191337304133742,208930563919983,477245766996080,490440443531377,543217001664626,477245765030003,490439906529396,472846644777077,543218612277366,543216462696567,208932176760952,204533591281785,208931637792890,490441517404283,486042933760124,486042931925117,490440978436222,481642737930367,552013629591680,34536448719079703908481,244119770468482,230925091967107,244119233466500,244119231500421,512434434576518,525629111111815,543221297156232,512434432610441,525628574109834,508035312357515,543222907768972,543220758188174,244120844341391,239722258862224,244120307208337,244120305373330,525630184984723,521231601340564,552018464051349,521231599505558,525629647851671,552019000922264,525629646016665,516831405510810,552017925083291,31947657372,33021399197,31410196638,31409672351,31408623776,33021464737,31947067554,31946543267,31945494692,33020809381,33020285094,33019236519,26577834152,26576785577,22281818282,3664450022650534889795930886315,66311590060,67385331885,65774129326,65773605039,65772556464,67385397425,66311000242,66310475955,66309427380,67384742069,67384217782,67383169207,60941766840,60940718265,56645750970,302267762492004626020765883,274910391472316,266113224183997,266113223659710,274909317206207,274909316681920,257312835670209,556419732115650,547622564827331,547622564303044,547622563254469,556418657849542,556418657325255,556418656276680,538822176313545,538822175264970,538817880297675,279308438048972,266113761120461,266113760596174,266113759547599,279307900653776,279307900129489,279307899080914,261711418069203,261707123101908,560817778692309,547623101763798,547623101239511,560817241297112,560817240772825,279309511921882,274910928015579,274910927491292,274910926442717,279308974526686,279308974002399,279308972953824,270508584964321,270504289997026,560818852565219,556420268658916,556420268134629,556420267086054,560818315170023,560818314645736,560818313597161,552017925607658,552013630640363,4107749085576597741,379611858025047785011482863,25962752060549764190518612958613745,3723878398533908715133967536371,33945864616760112255222,295012731564574974149791992,2416686261896018120986900336889,2505885644570463920013420826874,25962752021863252519119547878772988,309522645737434884140306685,295005647204103767823323392,25962752021863695240977312612389121,311907879299243541086212355,23909610725211147211012,2416152838,4026765576,6174249225,10469216522,36780085516,38390698254,40538181904,44833149202,3490025748,4026896662,7248122136,37853958426,38390829340,41612054814,45907022112,129757137703201,120959970414882,120959969890595,129756063437092,129756062912805,411265941475622,398071264547111,398071264022824,411265404080425,411265403556138,31289353326164871090475,33650536567599693697324,394124871286943072905269549,33945864629959086248238,191337842970927,186939257491760,200134472864049,472847183614258,481643276636467,468448598135092,481643813507381,472846644646198,481642737668407,226526510551352,222127925072185,235323140444474,235322064605499,508035851194684,516831944216893,503637265715518,508035312226624,516831405248833,25962752060549764190503219527389507,2525699939344351588937154597189,229719520423821942130184519,110874169672,86178107721,2476177510334501902959958921547,220047817025446136090661196,37635807919851809476942,379619974628471217820340560,257527913381994995692802386,2079954478262363281442927645011,3179184782133857213496648733014,3109892780192054758674024436055,111947911513,110876397915,114094936412,4209126706414113260082641113437,29856974723800339790458176694391134,473913975381508598435877215,2476177510334555939557612818784,494455678061052546466845026,2525699944067294602927847412068,115708039525,24339961177120204072243441976840551,23041778044314926414897535674814825,2416735834053376898483818205546,2367220645020199975997378335083,2060145022143449308805405741420,2476152119350389026202514690413,2476177510334592010144664064366,102822875503,116243075443,3733781910583041524623104545141,301056917940763964056211831,5709682305685905030576451060872606052309700984,291385511383846930658562426,36750364204313750999420,20771653705709708026163038458679677,461828554846805749273661823,3268312835528038054057002471809,2198811229291259196762999067013,102823137671,84567363977,116242747787,102286266764,113023685005,110874038671,101210362256,229719520423821944277668241,309521760167592166357209490,1709784646780773366659653855012440492937620,102284431765,3773395991840173693419877044630,696981374102783336584288512231770890441111,113021522328,110337495450,696979375635865440794415236090395668844956,3080069778227238724361444069789,83086161844304760700203810415336296864,478750269027835068952154529,304681923214942141158134179,484784271504135513069195685,3723878398533872666537954611622,3070237586602510439716137669031,101211738537,3773396000105323967912179667370,696981373615926277934134157719443315626411,37783490022612003590574,2535609512110016986025940718001,232141652103999644434764210,2198811231504886504404969623987,162185370026511246986551563982979010996,113022505397,27747218134252147839415,3080142315842685162934636974520,37783417958417406103994,3783299521305122794240196153787,2466236504464184582819367489988,170161387127468202615645079795671437768,470287788290532664729211338,105505984971,20771653705709708188292620749050318,8600633083084023788327799076557264,67797605706495997883648211980384342484,301058836672367999631790549,84567036375,3070244840157428127491185906136,2535609513438380735319826698714,1992894264339822927009259099388007521128926,2416744297419774144189433156067,309522645683402684265075172,20771653687573164220604610439746022,81753850605307540441347916236635574760,85080896402656397139494066357909393900,2535609513438434782898367205871,302266581756288517379789296,3723877189608053071708579172850,309521760077484981921518068,309521760077451992008266229,170161387157184808187556202357419348474,70456386216624327301416111297609929211,102823268860,461828407236833154376339966,696982703574227492932242776316835566326271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 94926859219428417982558063450483060015479969911849828132975162721168099216037971250381732831549865897929391863514096587146869543812539882003954310085600100662351704265541084091152053821659816884450550845482527648168866789681009185454301121501788334339408353986154745339383457189534900687434390728007937282536587957027554528834275313866380373801345283160017486828504058387853476985222192716530580786489567266358800326654377715453566912452127209755044682682586209928117280990566768178672655096656002987214405197766659294557026041673537735596102155803230794120375946095273859719257335255834318393089173658715264284180144757196515947099328288203864340676587195878809380676048463016080372632543461813580979748271098090004824023141010580455510971148995047322542482821495124116412954275138817728623144888125460570089944578201248916205062060947979861021807618301592073696244069141924091829298268833185518226133103954986816076532937309758907595503386071771055926812109442375277789655756992286285412163615821724889050705979065356148031174998951779023872720578488484671851485748411909246419097561537245214139875553356856909124810070538715262342607417495713161005154997698911562916165259575587491726199593298716369604056810090835810039493728931306515690595173744956831805314537998324250037223130662261282200542563970771384854824549848293640423303124850853582817359560591082190041495949232138310214876197677199138008749793104670906030373633198339726008201413175029591525555872450970838362269700342645666895220914939168276605529354798188770523540579625339469325852666635183825531580042297669449419962127278458181488864660720333195501144147864308950419218304871920017023088547595399159910614145393436366485656279971915761751211964505519649950722248416974079788977422710645358591360000143460497641066559420927293698209674216942553619675170499730435440557314065465243313019350899542662989538385995390225371267973255299914979138223693361516764309925986746540645605111982809804442209467992379646129246952013991782753647381989394624975495600075673398153284121532783043801380911304091478899379122728390781377516985031037812838992724752740425922117440200996843775863743784417145990139813666724385190875318635632140640610230250842063733987480463607121972329415510172803951748336335536703253623483729662045934779736494928828011697631051780136817485296857720991005619220747471906572363388367126492281216118068062036736660383235202532299776151408913043249275791518610468551108997987275735862491628210766740875207233653607738306612659847142693159513849696418240056749410626355026106376082263078148261342002597560016156897794758356941994620390849780044120298016664398531872070548236537228793797664115024538711898667061189729910488914790308117774790682750861812842675102561003020709601742535624159707225947137339289819992427073861028677961080856695749765789006993173989989074766099654947365329246487834849004888780423081907363683658206216409419882244337419522675881288216454055709989221608528440447424003343108777789905704229769048099139064497167263639913086425913204879917004104792968424130932947943795502191350793370668182602184576965507177208370418318518317010962605371463851190707358821497903259622063217523262286118853309740954595024226105578922833648805114356522220961548923088369039878066289051013110896194714512764828764647608154551071841763079911785982175827975443596494890472865475030487667140785897793615042476567529405715443695133890638936291829123564121541019173655452500355752199068390404349216085601811971550861093089629378764472127899765269547207048949528736555728243270893890438640820307378139703724206005308054316899112381813925944157696173789611739586699950981673301005727798934926889574117488690994850700504410371082017015247827768569500932777124780877775143100039162939322986695899322279916985102348418626405193048235738836417760699253625140845260244811780693098700132249270808808543737566981675753844588056036498313279232058838962407169215341814953545740191270716037184006533073683669152921737251454579815715042524130944370013960059135137398227158391255353714959957552896416780306255209195584065176419652997612925471574392927838927290202570049590179686718978626682478722110747876476824997767073322726984453721329492711339722254787328023114319045882978404505554905448562676715472389875819375062826354403453423319128262278155617079370285871989642041898327773726061686108658185235755510514497814886532416317675307727856717000605698)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10304702164991478401066422056653314,111948763651,309522645611327497235796487,309522645665357482517565960,10304702166201142054406405964435982,2535609513290716715134036709906,170161387176991852063163601292348789270,37783526058004213338648,111950074403,3793203041324257920268678074917,25151356591633120091278263918105127,3783299521305122734857978090024,25151445801896717317554086385226282,3525797111177821447951515521579,4169529558678970041954773570093,114095002158,2674044785940832235261180187184,102820975154,295012731672674566863458867,3723878399419406515654096589364,1881880445346907620353327534645,32616672055589132177977,299841497570000761255694907,299841498002418893250695740,46773449806549502104435078530350984275945695023681,309522645665377284733538882,2535609513438380752900200043076,34536232493505190302278,297430878405763610013012551,309522645665335495506235979,2535609513438380695726400180812,3169281252668854067275066937933,10304078169458791172989369094705742,309522645611292299977790032,20771713137710892578834817741558362,696981374102783336584288512231770889917020,37192671561568915329630,302266581756288516842918495,37192960000856571286114,37488324078818037895783,309522645611314291016176232,37193104116044647141997,3733781915305984538622387294830,2476152119350389026202514788983,75729922594317519256485578309858745209281148339661022053995139,36602664210315653419653,23203690671332491853376231406244489,29856974740725743986936139547644557,696982703330798953933988280747377105998482,30830530399284500837764638853993107,25151356598886822673028006196384405,308312391481982579375968918,86177976983,301058836456188620449813145,3773395991840173693417729036954,70456386216624323759461067773664432798,111946928801,115170382498,461828554846790351815905956,3783298311641415349487571767973,30992789678531565930457468298039975,116242420392,479948568225676996370371242,101210690221,479958604479581744309408431,70457359891139638563532955323616924339,110873776820,3179217422392036054068375392950,1709726168700643943845543476688374083588793,29856974723800339231959038557590203,3733781910583005487027845075644,696982703006230821012279327862065770959549,24339961175909507221069350174233278,30506011840789780536677421982454463,25475914766627096899847914417197760,696982703574227489305465605738508566008513,461828407164757958756635334,2535607095586705433272448357063,455783925748717205942375113,114097165002,2535602259293131190784249074386,276870283918123871910335191,287750321236769538634388185,3723878398533908688737902826204,268405146651490075718423261,116242879198,25475914766626949163759140548285151,309522350535497500080345825,3763492480676610742045980365538,3783299521305122734856098255588,3783299521305122776637540635367,3783299521305122741453168022248,28558900509164714133691707108659945,30506011840789780536677421714019051,25962752021863695313052498836361965,2535607095586705459660727423726,31289353326164871385839,253892933046530587658666959617190630128,102821303025,696979375635865440794415236090395400508147,2080014525801965732134944946546010033033973,3763492480381408725488492253942,31289353326164871647991,213351479155282403686396023352931914495,3109780340941191465814249509632,30506011840789780536712618435154689,111947453186,86177649411,3179160593728676871368181158660,162184964378319173067663356096038966021,3763492480381408776077034001158,374776154674522877107835656,127895220370994013727906730510039206600894300590860,257527470516024240295744269,3723878398533818651929728488209,114094019346,4080405121582948001594859852563,113020539668,110873252629,302259497341767517918794519,302259202175810550217937689,109799772954,2080014525801965717620751525415156205392668,461828554846790343225611037,3793203032468739777816115024670,2416716485041508486718147040031,4169536812676645655884194386721,29856974723799011120428926998319907,37339633152170875228965,3070233959825105641224507953958,1350402613336522240233946066489203586143017,25151356598887265412911167240442666,3733781910583041515824864039723,3080149569840360739476367479596,25962752021863695313052503131984685,388084079850297972158829358,67797605706496000835523644320311874354,309522350535497500080345907,163514598081719703039442570109407990582,34831632655246777520952,25475944477188039748974511996179257,111949288250,1246944813012393125806699218289617168831297,374784861591768861665694531,454574557099129818909020998,3624823851101936661010415194951,696981374102783355927101626065837685216073,83086648750900355681845256572353123147,374784271350003903954096973,252695751842387430690394959,287123632921345234632269049637967237970,84416120135595684984141948115236295511,489630011036498777707058009,84415795448678549124482310457865507675,3466348180898822679940456747869,9612955464063916838501131592525276676139279777032563299170,3723878399124258614864468775781,3783299521305122770042350179174,32470161148251430589288,454574999821002989960434539,29856974723800339718409370964759404,379620269776376397172642669,37192743583977506771823,26043881735241000870702729293337462,30992789678531565930450872033055607,696981374102783361978372380764608531010425,3763492480381354750475570647931,232140618113349487755760508,4576057476125528960,35420667275173707649922,36601258895891119215492,26861378024972473799558,20284846164662158320711406885868425,2476109802223759500190170059658,696981373615926245292694270235690526577547,37487062721259958670221,383168100815253521239532163320635263188547134939370382,220050178208687569570337679,3773371812585659403318149387152,3793203041324257920268679123857,23909772878986988360594,32321614270791040504724,37191986873674107360150,3763492480381300700669818606487,696982703574187872805471228394173193687960,25962752079892577412450068075025305,37191554706249824998299,3793203037191682791817545257886,3763492480676610709047746139039,2971226568764546171632350270368,37486702611429177889698,470287197922664710911759268,3763492480381246595901639005093,459410703171527897864082343,2505892906980809658449489990570,295012731564574974148907948,25962752021863695313052498836493229,85080896402675740690495679971961869231,680637185043761743939122031412482794525616,33060384698677232178098,30507259758095331026126583596061619,2416724952245188739340851319733,2416724951802412891149093475254,5709671416650001142840272022768066078206071735,374785156793719442012574649,2466254643221563339705142219706,282920816586794545225929659,2515763782460643896209788113852,2515764992124333273787344884669,2515784337298990773601278628798,2377097571032919162774279689151,2515783127635229215284381619136,2377133843235266624495679706049,301058983453581488350827458,308312538371269263399064515,278084522940468074709783492,2377115705658155273129506902981,2218658173032152630233998300102,2466258271770738309985568297927,2515764992124405432539136922568,170161387157173928150219454293667484617,2218641246004390487587191788490,170161387008599358048277781373330396107,1393962083348219515827363953236592911717324,11419359170176116443972000213427214986715075533,170161386850106762883707198903420195790,170161387157173929478096797224603489231,3763492480381408751883483222993,85080409446555291025279223808734008274,32174472690159508329427,33945288098829449794516,26861594246142497985493,34535439789602838221782,27451890065298370401239,34535655962384952005592,31584104822205959607257,29517817271173190390746,31584104809011551474651,29517817253581004346332,30108185121534821667805,309522645737445879256585182,33945288085635041661919,232141652103999660541088736,36159672105764133966819,340930363327552033328272356,423142632912737697581175781,442485446296811935570007014,442483380261475680100226023,336094069753274360757031912,336094070185619924984599529,336094070185633119124132842,319167042423459685991584747,324003335781555780356019180,442485446314837330271343597,355439244338615427194229742,355439244482730615270085615,423142632912737698654917616,423142632894712303955416049,423138205676134613663028210,308308554216915279507526643,308303831273901288814711796,305885389230775280165753845,406213243949297436000261110,406215605402765843581375479,253902021276796855387788280,160190797836360653598226758748907770876,19797929666754312224090410596013055]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4770689148931909855779985472728271993711179226914694156454148023471885199100240491978314973994512001838714570249770097008832707887820594785649061179823788272498086144751340398882930993540504179515046301587485510877697238570556239763330202580323693377796014764296605076454767124966666246310050247646869729545684743093174286424291697586817309349541086687805207543927166935574159824350426670099687584902738101119087539315377300893088694495367978661846268131142658010459390482209282280038158964788457116304083187692137276810785325246347964911289599255528842899904283081023985413127159421272153068917619658577300833609017464428062907966595222300177606944416698827718544394943166004268015332983455730631649518990644924227275595542338163515864145819804058502795891336009486267671433840775331188517760279059362678638340654204235139920673244411702633846859416065526962883305982333419782290480915261069948308505161553063523487510335119822780621142732075813323312664586918444377694914115683452920974359070572515203904329806958477441553190887094736690963781549634207947638779015698961089817802545917651489094132461439090659911302943086101356532725294756351958136323531825794729245270710086334599093753694895046465380930372532800399106868612622572318816730502620273577477934863223038404228117841035647882483175981789558706930259511329336159886992916340992200724727852341840556867900037149676889903242297053689511337397339414709232191110798406468582846743760059257629017021230421562754225285209901680455533128969924761679211385527615401619070300478007889684658918250830506579699414532219965276524765345568801836453747201750651997247457124703522185624324628243387324317629878604311231133433206813969576853056893463434871816135609866406441345242183879531713799259229206156414140242223356315866154577367585683973641827802796377129128839723719193262657786618732746307168826279009442993287874782691744727512251575280450379700133055336994351659741634945865202185261785881891574980374228608129266150738024466363521195783690286686115089473841745077789189790955966558278970711889475964841148189368519184798318775393373324504515165919086248570014373988174019972160157383425202652902623803117303281608995007599637365784009671735809824837063872786117762413914767213137950853331353323638958798903062678155480378740626340068423015630882659162138706477814889770904577909049895295110614239604280819350642516251402219632106970738535478869674878475291965679303251101659491629727403599668229819371532837998781145055736689624432657875754455424960129317443705571961705609652843000200593708268727015664600282048367981152133486461746250212602104717983982704680904642121007984210022082797157623923655961272085653867940102661242910775431360002590727622177839816344762135743741519970922933729404668695058118987257496565490877173954691737575518229729605578700553698034239297799163932867732146218451742061413100539491597872255575732363158518946001444066989224344424136275128524914012109058214994881424045115956547890234102324588771664306687670188304482720276821930610178812427588143829577758384663274342635388310134876150114629396703198334119214089735516218603048991042802972415725403342994947583686923982915879512190669405041440188072382344330560335031885646187480468033874752867674462203498001640244364267159506204355965472951875446615418449937605640424109945199373657739002579033501048135481910382686642059256570502114726428352279573740485584227350409146603521595311744180137185369826551617229913513262348725526408650174689955467929036175065005839608734157870797227230595965057199836756530463050181985422302193301065517631765894724706949044844753125400385095066020438090214094212182597064297336939841263654673317954991711705795244779997742661063912989048386197489343617905631855151882676033669141874002761618736901142692510938727298418395174997523628629255781340281765616341748382120496996726384470468477800155997490869673706957455535361578262279765205684233580661844187300712)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [19554540751508868847439789883134980,2971186666981249111185874326533,1257898213499540007081870234630,3070244848864345375677988148231,1257898213499503969488221246472,1257819624170995367112986006537,3723878398533872686328894493706,3783298311641415378067088446475,3109856503562975099229216085004,9979718091468205620281728056235021,8600633083084024328786146398639118,35049271596843900279592537636475919,493256788495342665231176720,4278468280955347790035913348113,4278468282136083506145896502290,4090272371908672979719595070484,4090296556919147956344774661142,4209143638755366494641562391576,4248740792394188442878695838746,4248752881947676631531862561820,4248757717651027156438692467742,4129915476241102157048018441248,113023030305,104433423394,105503953955,105504216100,105504412709,105506575398,105507099687,475112864947218479671546921,475123491568991181428036651,106578023468,106578547757,106580710446,107651503151,107654648880,484794307758040261008233522,484794898125908214825686068,108727407669,108727866422,489619974782594029768021048,489630601404366731524510778,109799380027,109799576636,109799248957,109798790206,109798986815,109799707712,282920816586794549789332545,282920816586794547641848898,282920816586794543883752515,282920816586794551936816196,282920816586794546031236165,282920816586794546568107078,282920816586801150348760135,2317687329479273182044364215368,2515777080644479513137025127497,2317687329479345239639475885130,2317694585100622522853365126219,2377127796244516922344565118028,2456355958758781259940256552013,2495970040015913428738102269006,2317687329479453326032143389775,30255578934535570723920,34682797512225863111761,4863988760683451476,4863953572553266263,4863988756925355098,25680894486251025208413,39845561740338169025631,32470161148247404024929,423138205676125801732084834,1267804147680352996499180033124,1198451700629332496592531133544,2505892906980683546669371757673,4169536812676645655879899419754,37487135036140255417458,424348016056649290152481908,24795342688717003560057,443690829170483356947780731,278084522940468083568153724,295012731618624756815860861,3723878398533530386369204687998,3070237586602510439716138194047,28337477852030614410372,2060145022143449308805405611141,30506962616218127946426125511300231,3819512132756706441,25962752096817538851023880478266506,2416735833167861145145346495627,2525695107773648276458404779148,2416739461273719756116578145421,4576066273292424335,2476144861072528324441068770449,2387034944959824488510545728659,37488252071820866032789,2317670402008789161868189242518,26043881732822558899625518589285527,5709671416650001251793502589716905819424724120,30831778316589461103425851427263643,388083340809480362934342813,3070293205897184004040505758878,256319725251937743998358688,270825064199759061132022946,249913038346299138246847887147439756453,3070293205454462146271476520102,167502525477800362327216208234809529513,28337549850234917917868,155537688445777277236064237862169875630,2347406355559875410397355840689,302267467019816075650634931,3070244848421623515705372251321,208703562655783283247874723706804442301,30507259808878185001849201125790912,287752387290192760381084865,63810651965122397204138449283530167493,2129510768264001333967905723590,308313128739137215874208968,2476109802223759500195002422473,308312391481982578569745610,383169562539996314090547665756871221550233069853807844,10385831803404903968651367227888880,3723878398533314149815147074801,277154422952952319775800802829289526517,264782796933714012697236727,166172485977601756558102564550025909498,34978161647371867460859,2060145019929785945975989376252,295012731564508993519981821,2466254644403037698934866973951,411048357058066173695497473,696982703330749378297483459456909171987714,166173297343346817027320409715485775107,696981374102783355927101626065837685740804,166172485670591416561234960056685761799,10081102089497421340724027717861088962437977353,2228558066273847025726294824202,16950613574683404086865992612748328347095569675,229723652998950395410486541,2218658173032206673429526746382,2416730997464582686614689027344,3842681951956134581177951196433,3763492480381300674281539540244,309520579431788082558932245,2387020430027524740010880668950,2218658173474874488003027539223,2971262829455368706821523379480,3921925832277013384419533460762,286549955535124646797251868,37783490024808610927902,122302606976214152304122268360259015968,309522350535433726526887201,305890702469599640033039650,3109858921414632362678089487652,19148892559436573398894741836928293,20690543862242339103217288863814950,2287984024895895360799943955751,309522645611320897482626347,696981374021624002115848816784934402692397,4107742508908418350,295011108088942715088803120,275661947511497510402856242,2535609509748491449034037269811,309522645611320900167079220,696982703249649489134464017534816590239029,696982703249649489134168797521465664574775,37045314008291889780025,295012731672674566862411066,2535592584787124932802786137403,2416724951802412882353000191292,2337507670653596706381431477566,144902403650779691568502618205111719252,15172906370813698856760166757700951,36455018197933184128345,1285060426603059688525387742198205064156507,2317670399204721928679705548124,27451889966313866499422,11419293828651806578139780986464524385821922657,2159214076980386613862436443492,297428959638095568348845419,696982703574217583366856150860193460917612,10304662541236600580203819610641774,25962752021863400093072131648689519,2179001774795568621825156584816,2535592586705766480249178592625,170160494612241416774290725262301074804,19797899952564673418709661704131960,23041728512206245164304390127392122,309522645467170511610942843,25962752060549764262578405214033277,25151356650877569018342764038395262,309522645683378491520423295,3109856503562993133419739551104,193451598171349688572155266,3783299521305176813237878625667,28042438110221288936837,27156489905753658496392,227305653569578170133058953,290166990302589735440487818,25680714168521618855308,290166990302589734903616909,25714074064434744971474952225306577451899612429104711260411283,287750321236831137860654484,67797605706495997293460516603259196822,3783299521305176784648696468887,309518217960358055976408472,1393965406093581490570422784974870319207837,2436561009897618968197820126623,276876482852898333780481440,309518217906306064357266850,461828554846816746537981348,29856974740725743986936139279144357,304684728399065841694840231,19311171596153290128352630305920426,309518217960349259883517355,2129514395926921905593511450028,301058541308287839143499182,25962752021863400093087530717975983,34093618750726335108532,170161711735163218228594840032641291702,170161387157184803759653009348942370233,168167626213903181131345639724951934396,2080011867345974132072969990744461946951102,388084079850297963568534975,696981372966780223431342817348940668376515,20528116209853075546777845056673221,20528116214689959416857079166801351,2416735832577565334785567102408,85080571794990405781694210867874371021,2278081712621087464774601807310,2466267943767591037377671599568,222466703393909317098968530,74445774203715787254945616538280203731,3783433726238289540885537297877,2495990589688505296403941299671,2416716488878863553430177355225,2535609513438380730910772794842,170161386850106764802438809541972071899,696982703330798934589699265315005591983580,32617663014660034663901,374785156793719442013099487,257528946742000473762338273,3763492480676610709049088316898,3763492480381408725489834431971,303470489178662211870266853,135596509794256877749766121605765010918,309522350535433719547336168,3723877189608053051911195858410,309520579431856254428026348,309520579431796873013663214,30506011840789780536712617361970672,85080895838114635599865756829499790834,25962752096817538851015077942564340,577178715886279451109385750502753301632502,19797493857452180447155474391045626,3763491271455481086042254513661,2387036148129485328603557598718,24795342664527747749375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1101973159491260387513763040273120968857042196022062875112225988763222580351164621960852978551148334044071413706660274072437366886750935032124894996570557310808161151068596768181462392817095008708097437067331161256726274519536002319913661768716758317909223250022200720382080236184798220361014173101647340131979465628227269408279152468994647339964777397082234295618480557561628346069577455835833061835275314852481444251748212548789960563051720026647165265503866055454916007223475942546582098461821865838966963467180870072147714737311620721822136961001014121416996305154034372810969136595458106451871565761393848705494369867594340639769496826705659093886890646997811851617186116570478251243635087494509079542939963314527950171334399301880995231799478493017527040957829936642482756207352132749699656560257426373086870365763822264689659029133184254566055040496576118331093915760627089599356526366947607437959871341482489731587241116791811317880538276056428779808870484642132617755411562556794620085651966658244065657966597988571154114983155413488087653467614221046053479095664782690767562033152528283437805818820270308488180847451834319948983379319531428327731877977049032783327762800592916090901847368945382040103514775932802502889413551163845442413072319403479110676569239164365982107064848069235132976915639180279594915300793550514324196708791526864884155687747555490734729462195379417342840659239975921760504032377474770031291423957669979350830637359365362415528603565425214895491971161192155178064431533715675700735388356881646963610010280341612893755329777716902132947789277274647641151901934842079357334335224675067992349403238352110481332209486993317986033307782888313804706015824350603628553587254176563067278876943458368881867412881164964425974782876623684667512490974096240771923843439568378590084137354388052075897568232196009177045974845043814389026898217020001268991102951424240718828017213460317698485755020197497589478802230143902028057720017144684124166044190904988172638093409667460464600923752116506635131248244264872038891268616155209367559056554868797865982338579375464930540001886306140388410926975847116426756001037548455792458898563367724916208808184103505470227707583389823776187322899141577929553131884976108381164919185234496798571407092656927657710915048966508687609139675319360155819410000912675429145321262621637621979279568552539730999942973949034291301942250408127680485758569322530809390677782565597647944498364093438095700287342484810774641518176494503149540209549131306812776289879772443605718820581154729598482134522686807631147874033117183860349908149358984494848496347369510529970901062085688932803669905768482655521222337635901448090504667838650568558069286441980772460942489668645822802473981267320671000336193434990588487804879574030326836751492581507376143019105855806570754665296140731909641050048660774191758225244761317418539867859086464819088445643823312578474463298630781301774192796807249801037847198511056254574270352736005647931485751711512630742092774933919733180392927725731669537161194351588074523103617380368855704899085228317049697532492750856976928072659825782918580357774756296569340380164557769635829899136549194036652653004892333101553184556164106490421757733928406517937952737592146216595378631117812711353794276945489970867111353970859972639958390989500006019894706694510223816108912276151579565591866018924496918283036221881087613979088130287051112884326011133208550667539055412741493733771082905289932047751624316048570976479388933176763529539767590807665062610577146249981884596105242325210856138145367593400520299547558572890898964655313218773893284069616759905298463419748163350815665182100137974875134533099482348600692939960926708477218551806780000913585244507470274778050285180620516920806474334701015477573001499353893155725937304079703975946150546817007047752174978667387381386527100417450857553659449329)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [369472147035649,229723357652873638582654471,309522350535497504375313928,170161711735163211439886776132865103371,25962752060549764298615998326019597,3070233959825051595825124316686,305894981537693609132594703,305895129976429699126924816,1663987281658921707677504771602,3763492480381156539303864473107,305885979526585640750290452,2535609513438380704522493203989,2416735833167915194939288622616,2535609513438380717724418381337,1355848464654430051047490749235955831674394,19554233678300153756698561294374428,2436557382677474330519436203549,3819512132757788190,25962128096456822802563099775243807,28558890586300848794977315641628192,2535592584787124941598610724386,2535592584787088910602568504867,155537363828188413600471696454991484453,2476149696628070683185024570919,2476169039441184532649277724201,2466271568626570575564973413930,302264220284781517201020459,25962742176372263129407868882032175,20528145930086162822584424415368753,272040631477986096472167992,11419364598742845947864640156965109543256462907,37487819466748268156477,37488107906052837643844,25680714304861597832774,5709671412662073875523514545575574218505492041,35049241881443712377145271124760138,30992779768966032055331598674662987,85080490189924980418096507144166086224,13827159004460654736820486876101890863656539730,213351479155266679680882796648219743833,3070166259093691409269766526554,374785747035484401603122779,295005647204103770776639068,295010370201167567222085213,74445774203715786664649797383481398881,36749301299813494134371,257528356446190115056555620,16414045439516299805913073099222574590314288745,272040779520321841877620331,3723878398533872664338930374253,67797524626382444011397843746247808623,264782501767774641478080113,2505882025615091074130676815475,3070196483124643542324197758581,247858867972308196580267639,1238086335248711590374569449080,34387757689040325973625,3179184781248305345582339823227,478752777568851908727477885,34388009943404070901374,206050948117094091949500404585345521283,33507511276721658901699567054591621,2535602259293131190783443768966,90989450219101622767189114682154341345686369605258,3644650234838800546445638768268,2535602256193681843239114413710,2317695794468569520117130729106,308312391481989175639512723,3109856503120181183866148918932,253908023169185270478725872963636598422,124241020251881724878482384709882280823702773995162,276871759855834540557342365,3723878398533818590357076350623,33797822254624552359587,276871759909884328860096164,295005647150023189973276326,37634727000954654070443,6179764410997087488492465270121025027554686104480881874698,36602663981589582616332,85080734133492976262689068728862938897,213351479155282402505389974711704524566,84416120135610193865369177693877606168,25962752021863400093087526690985753,25962752021863400093087526422353690,304676020346983128644851484,307093871986212386994329374,247857539806734889492551456,37487243005998113789730,37192960029470452225828,35422018535405181605670,30698553024673011177257,37192671700111676970796,304682366134969280585013038,37488324008449295554354,37488324131611509561142,168832077932698467794864947035156780856,2307798318193863359834839324473,303470489178662207306864442,3927605124642084667,51652612997558112589628,35421856179289668884285,37783489989615380240190,37340461887071689807679,1663987280330666062377869645632,19960278086147424687330798748309313,442483380261466868974720834,459410703171512495842432835,276876482798848542256011076,454574999820961199659194181,264782501767774642820323142,20771693307695065503735886782928715,20771653668225480481719766138230604,272040041236183747312162637,309522645611327484350404430,309522645521233511772428111,459410555597559907776632656,302264662988605082016061265,454574999820965605759784786,2268179400643084937144448980819,170161792736032894879019378615631746900,3723869935610413561351290263381,162181069680248262223097674804340463446,4248756508725117450018513262423,155537931874327154052174940522367162200,165508034338067274143306388834926991193,2812711000024906160493820417882,1267792054142494204109090363229,20284578701906152033814639065143134,7789386226204146541703005213366111,9087618921352024811390322480584544,85080896363065285472934564519535351649,85080896432395979681468193672747456354,84416120135610193864954839932163856227,253907698650631607918955630976775788388,70456386216586847059251190246918002533,85080733846238899944036504130804291438,15612209517943605191394862202922440310777485167,46773628239745643809881306854939173011306607482736,9244375313765968602896380110397918853172734368122965006193,37339633152170874705780,180796912904545092915170873944362456949,9724148600216066858924958178253050954378385274,2505877188731220994898714171260,2505820363018980637602563233661,220049293881869139562469246,2228535088418015971499210839936,138255939153299035482877715916137830273,2387032521352242677289356564354,309522350283243140362934147,2535607095586705494857716995972,15172975706337559452264304295024518,85080896283814154106021377108231067527,691534862065506381993547226121776928298898,281713808976379604833343389,299840464750361257841006495,15416364608281867225941056737023904,568767850125938106952591614470014138351862868144822179,20771415987368700022588562332882852,9724077810849355291300445584440702304708204455,279289906552890390252820396,93546141257103133598481973929881653384547665188808,37191987010030463195081,38169241705025310875583254587828748372355050787619003646089163,82218566838479671345881258260471207827063969159127,4659310308905810453416311405666904199751199329770626357209,307103760846097398615807964,307102579389785553017804766,37488324114002409986019,766340586492535914509566434240532392480889300464179175,3109858921414614328486222698472,11330150702989952645843465047823348424774457324,309521759915375181981063149,10304078168249422613473980783990768,10348770921576691481564386137699648059164858357,308313128414886849001101302,142243623358550576223581226246453073912,3006346736819802781757934707360957889963095738005254899482461237090303]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1246574724915886048011227158892978578012888055848999075529270728458542647307913826248522810744203819798577366568587313143520346039561840850527367758203493936896610050215015632876311526581644433611543362616689116598871186099941613522129325810345867809643425421371470500696394308734612338973044228356240756007930384877407965148890921194399603947951610488020733301677146380379212048519110742938523730970444088781405593292112338364931376261070631351523919846666978811874095364593783239288893785334341732073166691831095083165382277321347070811512832712077666423106722512979847962512152423536562033283026685434279643044976737303367843095788741213299833201656601452744491683170310786455183666977355949207802696837881397875648328448206632488816707539938146413464273509263700118421480847757640482006838646458168959712343522871898963049455633471900177550205989244079897968700757679936068186875947420141644350488122081977568449519274884851793262828396741049902208917851113263069288449055891300606724449033092678002935935176810268082767637894419226108791845664223218032868650205535165662442797471348531433890219015161247772748783832184623753146277212326176587054149388121612891917697888821931298048474916997891420255512540955937301239995799096518866939522612843004855298609892014568038147697847567506978999173122457845165056235301770020995765098465285250385763390304217029309198129589752893611845101578136108855335167460554668180569821393524446135016289237536054847962484577815079680706013217846984200465444220809519110741595205751239533998972489059177342871933766721948711471891095676257136465391763232416413319934642581721826649784481383736107366473360803013775936700938281582158723434081400341292195514248587994683124261270338155779197395174964037808833526326373853654026283000339284750527840085793230634187974730744937763966118689860139240457200398245557770296890933762125195484730000685376966906449140621873754536924503494978331853633659770163249860942966107722951517232233715855169544720621141307941005637900979231880147608854208333394047194923437217871635960492165420323896819445143470979198255895836332494487638046393695419647509468808565336062392757780427861589055891604002184889149411492580156761613925655599969248641389081171897910526760346591656533113629818991950882717275425752319647614014765982917896772422541244326021201364549530661973563671129898771235278505635327689972854700475068440598720206628730920866504348633592907362826297611482754912218414865975942288613880520729905963450865671860293065606891421938856132610728140747517072595056572439508509366048932587916283075024939962764061047437050231100329005912715950742312533601220871105021159147792656122432218793026527707495929548305369552775427009851575275701733555275901459736677561953224810078689311671118904391040740891037747381141142767291461151044961941301525493123686793199488953741026292881118037110107221776902581091213376461431732284406441517034786247260717892843089072335749841845675914463166989065462088868611393380268514979468540651859446413648002553703011821070247114783797549070668601719311205101177533853878055368528783317679765178659850225724587600424437925166234569145273296409932294105086804810304010640774816108599046344834195991356200322790788999362844367994605140418214453448817693525371888027177730171993594826330599311084674085894302999973689995280149826265972578608720329191875380871670636627773237105568617989616536450866856026488911439282178883087323420071761734881332800346822563121291571366170929852084442618797962320900123889060482293580196563594279259500983631876)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10036348127343187082320538655409276188305561615,1274163412085565954763347884287455269230631,700480570425325913841784906944139343826203002698733612,3109858921414632362678088964141,1274166735317814692673022323490898125789471,1225142812747953741813633900685001932151116,28272788621729492152204081886068364713905919388516572114832841355621046630,284121477454383237738666344,307103760846235939496827241,461847149182795861154797932,24340129601038615233457584094714226,696982703574088819461061451322748981090675,2416730997464690779602815687028,421294366515118598456698828908319503914524967680927692106754693549,3451243450491851558557276851018445103087217170521655948887090909157824,127330170234019238566229018158987221539608472169772362064566347175413775879070412157753825,573444107552731438669742714644139408769506190292341068720631277043194372722210671263114218904083085138420,1043088754982059249327968131106092772095488192396312090780922759211587614832718472795898780159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2660356520485507078092426377706741713448583639799886360027454384118427300655035950102286306317765990456879169505076816411813229922343123083986373819455019197136803199163786520771468676138113405054985727074310929710053859436959113043343137111454856638657477158826449020729585368158949108349522030643072357997999707541076113436371495292459620858934659908103717155983755706383172351572343830585189982200339171081340770481121834501042566894840308515254358253431418936644759756033257733200719575146720216307691599304569770032168099503760143905302773801161174760226523861511172258248878416765693177290542270325140488196599701087350847238125520041068622896830499743795480955776355601123010125701509373749092020009025957536804435729667881101795916969179795355283172730650441816836767477361716605156617415517746679354186853067681326918433540174676195284716859233419463776558224892500584497078923186723005558505745237055776466528507587025681396241090285432042253366289036993988836577892909597857022717592482091494671516539660987585145149378321609557724830575690033588426917169088285413371941504227363943299019358978363074619480716366451518280898436663194068952120480051107200703974808575154690804855655333097491396860269381384555649726819329154631874086825583343379990241802624462399132639926733155462008451673269417740752831746654339625190387710520025078250470722680216178514365787807906518549245042938029613375328270158943195725547360897804751228389981213775676483736432617904293988295562606483466355962782589733320447319721270806988300524361187873870607062257308373182338996915003987342544157518592428578158783058910942349983117919830232600951425099972186756068001972240168840025952194731549651197390173950606703892138037549081054428588235344604910588678516162112240586987708849181996825738922636706843141666480652165857273860040047947027459992965187262632771600194981684971401188540084868092575074380821734932490311273153762723869263280976731514248405162500220113579472939606026526822286630762967037524256751312233157353562261057379158736513949367552508854341885690805593777877925661926234999442810757611026321675403287751540905803719663124233446086142421303065873405104621784376540168461045805494062154806047737932892421469528647751704567720410865885930834422396253941960542099837402166931139137098680162380920550457720270899064485752227513516582167983761794863089038950509855894731152819023134848828044199338573967237258425324640450646348630297626323673753414763842268342511943779957579813088038813411414640162092533562817866525749834401289775856459603849121283974923620606417717939027036496132427604993380391581542382406359304410943889044618542849678164055320866054524557171053029037697339933998651767431727405668076793984447238848586789454564775286276370079937766486192706159778374996171997958582269206332807497766175529203756016070979417007052629085686571396575325189198113)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [193451598099274489729489465,295005056854228226041059903,2139382856949714265776266058305,162184314905402554967696391214505007684,696982698705854903083654755735878830332485,3070244840157428127491186432598,2535592584787124932802786138711,10304702164991035156725125017770792,305895277099907959672281898,766329988464521471265888499243413889966898198954646316,10385851542738602978499239236574023,170161711725256063757795003500927916872,374784418923954293264587594,430393531643407235837729612,34536502762275232357197,155537363630074483623923312809081051983,3070233967941727076852239113040,374785747035486605189782354,461828554846755158048349012,2535607095586795531661597350741,1822466577016127052733388954454,253901135869125508853242713,2525695107773648283055474547546,3783299521305050719057461844828,37783489987422799666015,2505873560772323853564369967969,3783298310312817347042902776675,285340734711847580704873316,1306833179064121069555352740368888683043687,308308849382854663074552680,309522645611292308568742761,309522350535486500937538411,3763492480381246611295070231404,3763488851832612105955277445997,379621450331966117467986798,2505885649293406934004113480559,24502408684908899866776931010026353,309522350283243135798516594,309522645737445878182714228,165508034357877941549331317120837098357,295005647258153567937764214,160191284663678515975019082395018632056,17201464286141474253042658635291513,302259054493771569484635002,25962752096817538851017276697385851,309522645737434879845342076,2047287610133040995634280564431437151083393,37488252021223999970182,249913038346299138246847882733287086983,290166990302589733560687496,34481364113432920647118142201961354,1355837825962051556914609976451709145455499,37487243104964090764178,290167877601823504884571027,290175846847588086878772116,307094019776269566512962454,1230603282409353191006351039777964958161815,20203696714369596246749858442812314,2505873560772269786163211148187,116070898748993955215154077,150905753736704127701821282953430936052896224910244,291385954105731089848114087,2832519253416520878227651763119,2971186667866800910915966475186,170161387157173929478655243578397432756,85080896402679367467954523859485957045,25513133222168874695677458120313057114057592465028437794134976,84416120086088964778120943507185507266,25962128096456822802563097896197059,85080734143406172115689785660422921158,85080896432393562271902303833058974665,1274166735155585137285527123814519420492746,227305653569578170133158859,25962752060549764262578407898848204,2416720116099134307285116033997,10385851605610567035968202602879951,696982703330798950301011905231397888138193,9087618916508056544830887241522130,304684285785520993186749408,5709682299035464655925693369731698959655410657,2535609513438434796092506741731,10304424798714567805537474441616356,66505818245925492641811252633911912332411718867942,483584496656866072398339047,74445774203719413442108641271005518824,11419359170842271994150201006772177949814954985,1393966071762502398335646880875913449577456,3842681952546502449131768650737,94229994482,1393966071762472687780312526587237726493683,20771713132875189750676890151984116,309521760167611957567560694,309522645521213707139390455,3763492480380958365525756189688,305895130102515090966092794,4278471909355921905637561998332,309522645665370679878851581,20771653702075403430929383030004735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8510100813176274479268277581207273615025527580229871082503103348102503011350049792525651221576377802269235051616073897487949447705691075517494719669197966037454658706592294676555254481863105596144395626130644310270419725762039185447397906035921711358698271381577123407980946462181882000101681976912119569896027229675447264784323472201666241456748330295737443439753802543909667540823748082520227504658706388441593070589921498690671939641253564890847597169333756043080289389612664033863620949698263694651617370378106972833605488201589992827228082997914429686493217123156183139018860546140351585442127446319257100489812422970986957139796418692238358383747444572791369699779736839729953203195873443503350272147583701736799226770401092358894460179755566315551338203870806277226226335291532829703944045683437374842328527242904875884563087105584697810244068607714804861736052455410296840433491287334732101342441977698868509769903403755579550058869543497205121138541259726842255946788643129580738313297015822481279832817092879867632901914740512209723158893477861160187401699651482445931523843099520299916982278121365531779986372277854565561670532498890945304158349369362117213749493618224163640501909244599770696499937835376730441996470321736455815313192659760574403994381839463286149132281346097672722360933373711596840951424742758522874589879990328302361393732363769257664488955362183983210354724617510261839863611045912845840236846474355615553122954782823464019916586613211512405904654377937761257114225791940780540914454533383162125862300140895534717578293364482023708223004100149645584600771827177543225734194226098801202865889490549198314736934750407595679951926386923745023277276810999782443994913930929523876875684362053372730340179595097653038352803514909852882273763143372644238632144484251689474796586438822076464493906512635078441150505374668286884977242383775492905237574346637206205352117080267471878634508108278176649505830636838575574410034330808162699334313081996435214913303049923230768764404252775587723290833029509826576887485996098353088695990619095053978104099841121347699158955091428913898234397605066052653642336251516076817499659419201378378440942218814004194689332769182692529615727173891156894273401511973744720475944485832713001636891725870007954206862334592257581486828381744611203560595720545294296442326423661052073403758991104625495899748854367608702751362861117735107395148907205610976579927875286423421955687089529307366368521612986066775864035028006733892255996896689778928018013589166814894362254780446691603709579746790963055209313502694069342162575101243565811995613164816566592161753285930555898602471305555816073885276109388229305927309767291669373834564850731220837863897182408953498445966030161919773114632596898113615840348306355249016655395462873313816536241554409113801676812993826127094272812192199377535379717731473465023897690755010659241319320528872389697186531519169728725941446751550827549343427668627224165434440709964227001999111192352594381030115386570756191462207752148856595060948839414263703123832571291727630120472742864459313718190802602171891777775066327707190235381343079275684153031162716314035349647071913499630179675280676805225249036107745748279684830297185781270409965534621234442041059281)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535609513881156653861535980547,459410260377623521054333957,309522350427345129734839303,295005499630151179220687880,696982703574227486886433140666165929942025,85075865770817532749033080858889460750,170161711735163211439886776133401975825,2387020430027470696815352224786,20528116209849090617688168699534355,17850382531872038398223483368840216,2535607095586795531653274835993,168167626213910435128985185269029411866,4090275999424091667344141687836,309522350283243135798516765,340930363327552033328438302,275668145617477685215927327,29856974723799454220641849069542435,3723878398533872686337485446181,3109815400085126236027799542822,3109815400085126236027799641127,1393966072005891313579466925963280465009704,268405146651481248755063850,3783299521305122741461758975020,295010370147117773816503344,28883300214535330769677722660805681,2535602256193555731454431829043,19797969284462789789188843414658105,305892768649057673128713274,299841940742315233133206587,1350402613336522240233946066489200364624956,914746799889189085788320324952079732972605,75731075045930027171175509669228894928801967824826248154258494,3892286588954501474704605453375,3971514751468765812298149403712,4011128832725897981094921378881,3921997159638240410497545673795,3971514761209655621493510642756,4011128842466787790290282617925,3852672517438259115103194717254,3892286598695391283899966692423,4050742913983030149891693354056,3931900670211633643501377428553,32129000735384866431295449568910410,914749458669699214114196137807873013062731,111664239264854285348731183386030513228,914749459643373729428114477731924622384205,3921997162146781427337320995918,7493731023891333137299940461641261956857011280,1350402613336522240233946066489203585358931,20284598508946780599894638062115924,7493741914255329007830958923515170754182454358,56377825827973983312983,249913038346299138246847887142071049304,3109849250008075445639590812761,84415795567515961177601501204367514717,253898125888145605391393394132514774112,7493741915586260765646334495643692962712591458,2466273990020326920764349258851,22067737062483081221959263700819045,302264220284781517737892966,2535609513438434789491678878826,3070215825937757376390993779820,26861594019615182003310,6277775265501359892610158585802046587641847713964141059192,26861305789239030291577,309522645611279106643565690,268409573870074366037433467,31436566948994058132619,290176585582277488735952014,2743478232497668579598218173586,374784271350003903954623635,696981374102545643634264981916586035649684,2525616520510814678365701938333,32026574493789018430623,25962752060549764262578406019603616,37193103907133142899874,3763492480381408787072150281380,3931900673015845035858402090153,1034570063735885040519894489866705799748782,1274166735155585137285379549861929744080047,90986684550984061440086087666515008580734752529591,2466234086612545340366073207992,90621219933226021120842209127193301064792231124159,259945322245334287285591233,30992789678531565876379096182627522,4107749086650342598,1663990909469398235086463442119,37487135018548069375177,309521760167611957566512330,33059159596418252709067,252573441568105699873661650736127024338,2047307549526969234807441359943370072661203,1393958760278249887178221021078019966639317,3783299521305122723869572930775,22716853391916786698027702912457952,1393966071437904593545115028827048378637542,696981373615767788967370575634326090685673,696982703574217560394166525173456816282862,502895776268746819076542077066179230188908804988673270,33748837860482896358188916876279030563435303153070324069637370,502896873064084296795560364007159652676395892986551558,2416724952245188803117626334471,2179001773910124906287098076425,37635303532075701673228,2248670961509706490331322045985120718822678,2535609512109836822241314643224,13871760494860150426920839419245234446411767069,22067737056437418890038610371976478,309522645521220304209157407,31436512846421143690528,66505818245925492641860737593748256092691027139874,2515714210007956893611530132771,305895277099907937392139557,309522350517430324744297766,2317695794468515452723488103719,31436620998791220075816,34831578539479455079721,272037974534283957713116458,308307963849053923833486635,27452034081501942357292,305890112173789270858407213,20771653705709708188312407660305710,2535609513881066546688106077487,301054999191141112865398064,459410260233429169751366961,285340291827831633759870258,20203617472906831084594368697605427,2169098254481609867387779128628,155537525889351312689712738602470087989,3169280050826692272139925953846,1257898205234768078945442569527,10385802025136883935279261779664184,10385831768339709429784969992772921,10304702158946406058651975116922170,10142413171556249846133802480868667,8276074915343750101992632363326780,8276074915343749669611879468178749,914762088850677948372416124251036289539390,1355841817297328231270419952432262981885247,10385831735697826784416854743260480,83085918455395565346629861907813145922,85080896432375420562882314982115384643,85080895838114635157125884663571356996,8118386015683550392172361992417848520610946373,84415795567515961472821514555293179206,83086648671663730686843616574586756423,696982702518977619131554366400334152899912,124235132778921410630245824107710448027714759892297,628658271104509069804718520315004978547119546170447965597782187338,2466261898843615275038140538188,92085665628270618446059007491689377335153338916234,4090226434055945436083524836750,2248670961509706489121953486469736703073680,380175310703648249740319280444387830959365997758029202,1393962083348219529120825458379667855908245,2466237717670549623838492695959,1393962083591657961967397510298750395096478,309519988901836724865342880,303466651949645713753873826,4468072241212071334,2047303561842684755108614097231221586861481,309522645611318701143825835,2476177510334555939558418128300,309522645665335493895429549,11419370059211776794283653964235606855527964078,290166991725762402598526384,33060024428309432409522,307102579389785554630385077,232140618852133339080695222,5709671415985387303434368606771769558005456315,286548627387671304760991164,2377097571032865119578751245757,7493665687683042392767060768374501249753750974,155536227834967902260213001824129785280,37192960000873484819906,309522350535431527503633859,309522350427358332196888005,3109852884902137712962876284358,1306833177279249217391015669432535135559118,93547479546857567037703042677725363108406271155675,249914985616125770868377612486201548253,307103760846235939498663391,3723878398533872721526152502753,991013915901493646626209377577836809952739,286547594045645037872881124,25476608158129787373475687858347495,577178715886418113692707796806582042566120,276871759909884330202275305,162184396074659886682524796468812062190,159522126811748659098829404485979643379,3451292827079230882240392067821823211233786665780431279871888324828670,8207659802462006316799322410352929400672099839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13230322138543985060703537781388464487409202186763217767488992506579023057506472523012887642199797132791728877426040789318153075091860143404932839640370514229858931966312567660274252709515284521440983336281335920560551618769366459262907892747256698731788539279207495631219458203610967147923481771219861348763278534944510326784300179186033282648363272212165793705872219025123269179792212753082712890099585742916644791794474540216134723492267584708536875680375844719757546378620928933765342217556308412213029973358408279917299936675612176851207253223671379813992736972488081869156721445397004886382069272647641290972657224758798730415884797742402987803395393393678828599278129294255589067694295006333700947124365896258742916896974203991088976241149890702318699579353399276584225048162505191005155823761811188569964696984400970687974748481133579706900515126589098785518083620811342675919311048898150397580087427000765821823978332334133131873532351637495656030154882252652978465880825496881854758219680067480242414552703426540704671649010264851723675774448726872863205216887663768511699679059333001642588603335523593594957750744785291389384601020459465023150227201654754343727594040283275011271656163010810463053741716510335966977684763852629045314082987492634464331246425583304801754693572378766934899062688660221760150446780342835735797614204641705111209681752127517603439502363907386790774939449588325900599673435551351829821663736163536956863263112805181173324462733741057361083184386385541900891619465351468064145742484176619962187728881338864854192161174940429042784620689702839038217919741186343258851777983361031820560115486794015999153273709118214001282813126731004735557259015716832969905326644606342018130352641355332559754022224408863952507407286776462221778242009309607040240730510697217794998880073138513162214545656351661287489008767841538747641113200117359401145605630092666388281067983145973242189485024018660206161877854827727088410753860095898036904968853392334600193031058123655067285653190099455995799483477318400199920923524169339246018069546715315866606980242366641729141100930554574852103846842482243035650377525424425018670076509842954196543566138591932110439251049204600980025136952208304394157954554366878721317560107051436697582653834984958666436309623366640807804332661953749283184990120282980147233498325739926537852981939246214004790281014008955494376291930452627248338098037795693326725822952014039005112103007834297534846292024903820177426290578017633449228955583978072165007480626731620544499552427235430990744239785345514334855155037659383595710739950133436439180052125358122388847479184407564198047835462483206220435414570349783540224184836495751010139377657769371354659771876449867503816923943565667264390056106365973716679339105100644834474664337158536756301343711068375613412327825947122217062622484166569779269891998430566977653220442440823336853373495284108306892355807364523941572921015111354836149565008671652957954986190815208056952439076751158028673420339395317283989333968719000884205437707704271952650640794395292172839156685197315648317573653736067299445930696122557189119974973165144171113891220272862243031124067143410565909032462202680688278271341035812403073422461564712255091626609711297200885296041155495458168938636611355386229647372965324126681565812741969966884809363634105205897509831532546292710184596459248430240206622647762318835855893322448507779136736764519072771357828772338538842579668150521681302149694813075996300641563138673670917705571498172434345476149380738354121458158839984700359885212756771690477286047489023179633114936712279397972716539475958319344906476231108824294320973475072931804222186851286646999218223609487634371514924902498157988214)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20203142045896517683165678238178823,336095397918854265183116824,2971186666981141018193452113459,166173459780896683451999504693614681654,70455412472758985807693058785398693432,309521760131525973862293050,170161387157170296649817633798845898299,295005499630151179220852294,1393954104004357694018971918657024278404684,295005499630151179220655695,167502768866715606147261295601824964176,151546921076557315087465407751392009830,379621155166037741365796455,37488107835667181903751,766340584351392120311477479355447565404239191069695892,299847252377682207286140821,16994158855199644188288334982818811977516982169,27499873920604187564330264547531931428642731487584369531505018888116248487,15543241089977618330084061091548452824742364800349896575025362550968165745500227903487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 120756459027899529414188241513280552555935733259339859707992551225767916283009112305964316570597065969997077933413118844656162857877569267685050565712899546430090351035365999910961000806641784777161192113822372625941320891554584768763452579100104738186721430185642698638231417037659981683377493580228031485589724790431601622362964274192575994987430576360396913148214117544738227930750121402024752742782486027581461289152990244745553108447684587795098694347554139208766654541845850746226532085140092141381185742339765049260480834437799416549921764725128814510463146098529217807893422899058370435907034791876561302246579124221083831799460449721470303026024493726896399280200380580563569489246085817892025159282206862423471136521064525425329554286844313535019004336957476582490367656682869156409475113673182643726256219054841371626061453784588362083887941864205469014535824485779643470939432547586003262443877575126795273276780591798183578102627062505878366746522494772404002860102217004013261674976241609588296555908043307616053818002761944897622972517665767678649138516599725664767363528448362444236269363467696466939410738604798944859018090554954470575280462732181201543514034181845913625246805066633046540168567433735616424699717254134545465763333766744747156982450141618327226460872327167474602963796812968366233076756512466921886011028573011307143804473892134392604345174131203020507660096640107358894085812259158498361787754139984111865796415313867804689928461953876249222933517667628909988099964409671263189616432106204972417010497299295475831722033595145780669752009290361101480802954914015248501366823197420622140150203652665856297728368491674021304731386532312851643217349602775331412555534140721693614123869064553083617311755374368974947822129487241365613464113633602412431716480508893744131761469824727754911711405196931057934040764588108912710266645005270075848440711524395536326836886879246025237722326625168398437992792561277319761036454859349917815707643503336787693616323865587059526369858959946054241516597995536507974097158149679856164391848935893536695238099989468948072890802250452693969844397497994195692643934421177750243518005708654736763304786323133718422093106387732931126203292834948796252447352603771437912194909655623349104007007424708943598445476242391213075834484185319494303453912259746542407674263284096008062662123296580969242490493347002972151813176099786627934927745775512020346126934974474923249368759092825152314254939948524284820428817197489475012048382394776972278973406802017822752353362597251582749207151979862329017145865357932504409126995037207415564919948873552159466835805753589061009859162531805019674931086668111768543957193802517910812721479339394027894978862746160724685895474236558512318307208975143914553233722861564000956409759643722496796857771136807939828033694547784149879430770098611627697300401356341444315007835456884394126849011254087744466196920738258272)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [290170533932934933614174266,24340010752750362258767647353643076,2129514395926921918788456292421,15254075620891415865506705872920647,2535609513438434789498658201672,270826244305052601908142153,34805684582175295042088001696079946,2317687324166160478299095310411,7493540445160713799436724301084631473301102669,24339961226687048228242968230928462,20203617475326897377956381836189778,61387797015938465480965807025547766553805410410580,3666829212792547363259518014783770263332330484598268846115151522504793,305894243776030252389769307,2080014525801965721247528984259043729514588,20527650699663326245325584716800093,73923269767097693118195486167753230225847151550302683478040674,29856974723800339592255804840255587,3783299521305122776650426032292,33507798548936882687172607150039271,5709682303027043301730011855023843929941483755,1393924195563146230028087238895344670744822,20447154954256502023191889649475832,20447115340175244891023092877500665,168827047380021262749158692696104542462,307104350853815922052735232,10385831735697826784405859358646529,5709671416650001182430174320750046927195119876,231605383093062748244278397262635939000141932507552684973957016453056516333830,46773717306586240691852218624334817233959721378067,18421635229617928817938947511187146009670983956,1747775317402085072113234623845557911560469,1383075706630698069138869406955815168123159,302263925118853128750178584,307100218206544118195167514,170161711121074831305069108358485909793,170161711675732421837286665394842771748,199392961962955412395102782254962549029,28272963881132698889499698848582586057449643043691421358467326807214596428,373638685475684544436644894732181780439617653472160284856362623204495918899537,76738991254134389039796247067680256345210323833075318873891158,46773717306586240691852218624334817233959721509207,25074467701586614191587922363571416402465674006943268236403875501272898003523808797023,301058836564314606005330272,2535609513290716609567498674529,1203323530166581812971524697892494775951714,307104349844871049873989988,93546854973524902818163141249415411897611584807272,2386991415808124235677608485225,618743462390627966974150782576576597837231607112241242645133992299,10127113704334950619196780080748165732237146098005663555950,373638685071268889182626044207385426796455268229729429970109666448821109662066,2535607088944868643863924449654,309522350373271147880817016,13828062789775710001088009932119039520344318331,3723877189607710771740029985148,302259497341767516307956093,299847254161309967449891199,2416739461273719764912671170944,32912919032622482006401,3763641178699997294024145641858,84416119897888222538150001747999334789,9724148600216553676369527075511429880612135305,170161387127454899560968204114778661259,6277856092753732270550348819124157214683039836046108139977,2535607086731241386802706391507,766329988464521471265320502640410371181412981465686525,1350402616338358482909352967107745107059198,168167626213903181131345639724951904767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12765339935410509255479879534473484788981654704880402060086001369328630948192852816303215840563389054203075653750482640241723586453045562974240320089752819005939266898432057074105975948897426580324669647292404307373420942307543865647888989560360241663694996674418178276796349511327938022840727131418252393947050665194271524095365798095259872697722523412405682975943603266429445810702631565463066968599453355608879541404500324182592189750551965038791545059070891429433936989143286794127957087871907392585082127705682795084472625199502448265438863336222360989231403762570161378720922026369053245878096149710130946977280557749256526115856097940904313129363030397491533668575126073756433333612109836457740600749464212785928733363363987470973394745332789724166271391157861208179036168202794437324384166363123381585486154619743504334483308075249518555481890660874645525148694029552674716539184217961951523784547123415397315102202890051920762745585812843739837726541962529179959018040292718843415793042497520546911083571892012603779663776252929932422732539375106817974932612269169868938071501155445033072015994885363729454174134738565782002701357987453163662409620534472286130776736772309785746588514819578397485129646714839467814094762863360385937397588242393172550706806965637811628628769870887578833088012219997168903819823932595393246733985426904897956675943756308254431464954798801615445219304667736552607754038582735242247740359534007091744560525190720553704620117850269690851013638673484756761969074193710104415469280651499386702003967586121772391227958091447533232428348973740961268883053182160819183807895844519017819560593323880275695522231866751224130070331776396089468217863576506704199237561756914841700366996759467381122891184220601572174728197184486860197663336132439421246477767981673379981787146652692908244925955196154165596391160350671052247923822048426186741023563601888080620938214448224885679312182099834560032290829667543862690374556810333584481932301306246739225166014459787840653058047229974873378876378021037608947912111799937884917665808502308229017465803082977611027940504395593523435399039492188582304080687051292374277648351560123343533738980780720189319355352959990812825699607236805479398988652352362230735521231942828130343004346419933191153077996568632015960118533729133867512783718828323454315181257386940495699788649589580297276786261093171764355920889380511257531462346432365816031997750420046329132054075607679073550410467492621070900754717207505075939669203599939299369019270921387404504657055664157204541864538274379983667244553173349385483937704007147865140740732765233214226011704318254010947305325024225533672350030081153015264571223184782022556970907621342099003895941721705228602521048977748993164357011878119538553531251743741550630332022803403051189617225046239054107902687530549563519412434010978287120124748636556151287293074957465869648560896472772814667400482613094382133709367603475175745825511847458333368504399784301717816859405256966823273072824896830632626140972470502094425770193137347366367185388717840)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20528274684314352480884928457843200,15173035132295148428980419835470340,544815663070621635722204559431673280251439849521029638,25475944480814817207829395441787400,1230602618687999198556002313456496120439305,170160981320802880477821166983538057741,276877220794718876200477198,2525701150631336408585294062095,379619974628471217819820561,388082455365773622042763794,37192095226146978177556,2476164204180808097878546817557,20690553701682943596173550993973782,2525697520459190242202844209687,29856974723799454148540266781778457,1361291648915733000280632564531543892304411,2476177509301538271429877998109,261159413982044247963116063,28558900509164714061609924083753506,2971186667128732985183248458276,295009337021345648611598885,18256278320419099347183525222588967,3723878399419406447471489753640,2535607095438789152135241966121,36749283285416058593835,2228539928253491229706305446446,37634745028551598252592,227305653569562776970371633,15254224195458713541794656292774450,162183666115914681584691928581572010547,309522645665370679878853172,308303831273901293109584438,3109856503562993133414639051320,166173459780907564964967657078699663933,85080896402675740247755807804422824513,5709671415984737790900041144030294450558181957,23204007592447390921342438517285447,309518217960358054099690057,2535607091896960275367265739339,691536856232048340511687632346929394360908,766335836433808616182557345210467535183934344572707409,1361286998889536086218461504771320827880036,208698694095027766174269825507474252389,20771713137705284642493839025906299,11419370059878176198870362038602164987548148348,696982703330798934589404045295049274860158,84415957876310391371615899266912559745,309522645665315703492354690,3451189146832566682164049107764221345872387560957380537319848615879310,84415795567515961472821507958223413903,2060145019929785963570591343248,1388518230497209830032462206716756895015569,23204007592448571530990749651608210,257528799168047884085928595,138255939232536870584416698647663747734,85080734083956028926662957472991421079,25962682755250377431154673724072600,61388778450205602554492563067688520138807860732570,1361286998889377628683178810733422567498395,212686865177167964631703080961911333532,212686865038518680231740483573186863773,25962722369331634563323470496047774,309522645737393087933489823,305894244748919932557599393,305895129688128941343548066,309522350517454505678578339,304684285785520988619186852,290177175950145438522712741,275659882268902548737270438,34535439787401395217063,27451890063096927396520,34535655960183509000873,290170534095326230542197418,232139881090491989481661099,30107680711777067639468,167502525477800362327216208232658150063,475132640253235043298845365,484804046810152076696494774,489639750088610593395319479,494475453367069110094144184,479968343531693559997670073,2169098254481609845396737532602,166172485670591416561054809473175429819,35422018535405177447104,160191284663678515975019053803954938561,479968343874004520978752195,34978161645170424455876,2495990595001978371716375028423,20447115340175244891023090726118088,15253956775020424180203468629648073,304684285785520993182589644,170161711121076042149548394806005474001,275668146175924032565715667,2466273990020272877568820814631,696969406425897053925368457537443566363433,3109777922941762106782305297194,25962752094399687247816815367070507,13630888574881387629948059094623022,13630789516704225927292148277977903,111665131344196806358135442493397345072,111663752279013594183406598375925228337,111663752279013596839953944164252066610,1128480956642777132558457697450082917389798696614339379,78749331284332803279887822553819789746561553914744459527693108,493266528664461552213304117,473923715550627485418005302,479968344648700631291536183,470296938091783597893886776,484804047927159147990360890,478759418901152393321521979,484804047999225539195052860,489639751277684055893877565,475132641442308505797403455,3921997160081160453030136783680,13630829135621776633729820454429505,111663752278976117483106659851211023170,13630829150130953333196330930283331,478759419207366377093735236,111665293930341797132789188261496234821,13630789516704226179506927188386630,111663427720841018796305234298323673927,13631017339982825448426382319428424,76740511609437142310146303749390256170300760460444701668877129,111665456209411159274407334344532435787,7493731025885743187018365816268010958565417805,111664239264854285348659116995899564878,111663751971966987740332351678644134735,421299992220590992114853650362322086243498466855914928732908725073,1101542558775807814571194144602913114813672766236271443,28272141490852386260287890290849113647478263245535148386572084225588339542,54640013170131256628923386555181253034020986955165455727764312,111662454066129125075743457971095610201,111664320344970261942849468713617597274,111662454066114617965908082420999136092,61388733837823510565617931183775929344444240274270,61388778450205602554492560649246440999398040118112,20771683422316460042462569393333090,1742413216941406617474585339568209886454628,210377886208024209373012837,232139438260286119052845926,28272141490852386260287890290849113647478263245535148091208004065098474343,30830530399284500837718460707808104,165508439986249675770392146723002917740,165508683375167337294772764128053961584,85080895838114635157125880259350733682,2080011867345974132076659447647800379876212,37488324114019323519862,2047307549851606683909311612120307435053943,4090275999424091673941211456376,111663427819896780467443807188530504569,111663752338455275187744868016048710522,28272411106775308886775946217499329790853028298916566329946433956806402954,111663752338457693482141983840446391181,23041896886558697577210145881334670,766340221518501861798570581877761553117630572262597519,166170051781438978803560000545224926098,421287737650459800068853650850124351412006930507322247782637773738,4233205324112886936486071091040287324993330576582569062903557418558385,4233221793419716382593569207422359775691698691058082066488737542349749,208713946784002256839533280177427555255,13630789516704226035391739112530873,696970071039894946382862043457019874255802,3921997160671600378576918291388,3109834742898240070094595466174,10385792149422749001145461331370947,25962752060549764190501019967267780,11285527438509498233835089965977350471377232837,170161874024156652128461731210282312651,3070233960267827496788071064525,10304424798714567733427097402385363,2416735827854622320783062639573,942905324919530599753175105313943119585617623387481059,37783526058001260553189,3783298311641217184497502233574,299841940490027910347105256,295012731564574978445976553,19797810808792143196604501081727978,2505885652245102108008663393259,25962752021863400093065534578926572,11419364617354309776250818843911924330215515123,309522350427393520863945716,170161792894508559178887019111621338105,20771653682732590317095314087224314,2535592586705766480248910160891,28337477656300900819965,111664239264857912126244101255408657407]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 144688750207207639441742758970515234582151900716512682768873531013592188005225631432987044620283012645728532199869343012605704012911041153252271818922960825168562960392575192386112114355822960364245189184654012929559618574898573771425507498652456919922650407120069418044589048260111211182880275405681332259229013416803179432945282091996957231552903153511388611037307673706204370470903526719612487035110224985694951283115326264582936258442803641368495317440846698581031911797183062566873039013635067113693324718232577855629799880024409300692649640562834053299399432850117946429047158449373299842067524681444196036154018099791647749424087829421098344165934827412592155791977157009754466993479426088549880296770916098251881433368381137057663957677229838888397766225381143857197428897683967799611671795211097073140990641671144567504169845407704145886148209109575320167863880303387969683335198055996809360017073534229140926950913526202279071370377564816104129704436820532554502140215724694709960569209545911766664297064333412097091843512426172901935237084334318111009397365643248721388312110793316343444490520101663092495895581319887670090529350051140824965816801530095331143194556833443789753647956712707525416498781439950477622539494114329889238518622703769901707040323708728208593064695286599958482871356310247259466163523687870104390436899361531005225182924368325945467402331064418039272223301357711297857228292305625372431071359858604663266292140890039229418624362001996675729871330749105282618477705903052236730955368312166305323243334164475564396519873990384112020977298051683040392143717293171555088419421576948702421536559165338644286516678255450739269319653424216660979839835900279825195343717622761456897639579360218423310563763232000551558596807326838152221622981843025548743215285587379667984534387173551508588390282331323861906054798689958968395718825217988535020855236083035251561015238843784535947495078529346559965038979223037987849258068120830025733858187854329488713044563194719277996512153837544199867245060167713666552632686391269965971654781781265389697589252603230106834446129755062445473739619622806428700289756939606455194243327721518367941735673912791431025414259998673994539063771445400759691819737985350396832036802503707556799621958134793717073681229345103026079673429071884809463435443520218927094290911913967922304158876171080503451836137490477918172999938363307142510579781834060218980451980043070631805873846589191980461924387982048950874697205135457745305602474625496734039522968628319272830059588752564732279890895220170306805218773168514648397424021503910371263760077059686479006391675391689273352993913130695665275112982754530827660193668185325316563295046711062184106629640601200501622010261294696642250964569824911588660274893056397479400666093028468943823152040185681064177384203522186418697003838296073177469778419365790376761956749794376153986962172412884616858847118112041221902258932294422301805457952170980610858300645191192330297047620277009325767499908656017864935126487221898579910814540096271853140312241767678283169607513092528632756150984222269470714432794401392205586699226381329226119027873520119731915334100038829037345512748384609168877987192544314044240093595936195693850803230265582749187825048236487093619336335216220759913575777376532241916404682852368898036213932788242913018622605494506283365496489288916146436161117966865376256984312638955144991837001977274803264175100859137653419963594232765524268802131168360931860944289766872443346175210496152165056754253049632471866066817525007922410800374730107460073728364258131580501725882058498500473568118008)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [76740609689152123325471801466362164521054015358470594816648195,443700570132328147255043076,628659074573534194282264997612439581923220225276726374838954075141,30992789678531565426005931521188871,2535602258554126395377118880776,270824178864266266725852170,291380788044465580995552267,45610191048738878074051030787034353856989168485074393306826092848274482188,309522350517454505409946637,2535602258554126395377118880782,3783299521305050683868794790929,2535609513290716679936242852882,297431321127621364546642964,2436561008569273250905637692438,24339961177118580614623372737946647,309520579431856258723259417,93547479546857567524520502967971803475062990054429,85080734083975371739830841334800851998,8118386015683550154479411968887533337903899680,308313128739137195741553702,37488107835667181773863,37487819605291030193192,36750202129710532731945,37339579102378276824106,2466261898843615275029819040811,309522645737445873887749164,309522350517430316153349165,37783489987423336539182,302267762221753456221332527,309522645665364082808562736,20771693310116754191828838711043121,276876482852898336198140978,301058836402119036642305075,284125610047548080298370100,280504588657459513487664181,276871169560024179972154422,4090307440055771812398194140216,3109856504005696967994166813753,3070233959382329738054484141114,2505892905800091855576773010491,1862087913304042560185091040316,2228549599512852503118748755005,1257864355311836881521593852990,11419364617354309776191581478750807500654912575,2109703731620454446423601914946,11419370061872261601263971239423714382948082755,10385237513598046985390305850467396,421287737650459800068853650850124676009789960374150979967700444229,20203548137384151657264068176782406,7493741923562439789122951066445182179172361287,253908023169185268706937721962045547592,3451189146832566682164049107764221345872189451865025926952161159423049,164842852066229718428332432609404691530,8118386015683550441657321828761608799919219787,85079273245348761317871070309357364300,134465644376358654492254403121665050555739272389709,696981374021574437365432512788460351759438,1687995946017542724742188712394883097896015,502896507599455649055453876620739255039610147170100305,46407717476387955861424800254378032711136975823954,111663752308741080087730329781950096467,6277676487720903755260313314926541952843978848807062611032,9023836641491417616955254836820492286915566454601953715297,2486041130340668893880459797602,84415065212564653396971846764115829860,2387036148129485328607315797093,111663427720841018796305240895662040166,75530207811354491364332466015596309469226542411164604779177064,1881880445199297638966632162409,342141060322854506272466027,109625290238385477457649492281969434623558860055663,271419072950181132695906048202813260008460659156549313593239682301435555521650,19488642436583761706233813472476316033770937578532978188176821981626662327131352638610,5709682288401640689646366534165284651285619859,10304583255039596334212659381970073,10142323978210235342823097411904666,5709589710994398601618888193412633170004649126,1361294976529536858080047013021757680985255,10142323978210678118726260724507817,2773053392567967126222205527210,13381971624003563297959823989270695592199365806,30505942512520507894598563736069295,83085918386032233683047832667863655600,85080896313528341826275293399736100021,691536856231860154286297341609638661760183,301055737060904061247464632,696981372966463275720961035451447728972988,691536851607124102752367858209905695302848,2080014540567569833150925644613477519566017,10304662511008142319449672326227138,2515792797565920492434624881859,914762087633971095331503064470683739497668,212686865038479993867570992698153215173,927939547974747280655433513662479370962976230299739336,3801447146244121802,18986563948292719939091668554491084,305892030635161947978441934,499301269460948690666628303,3783299521305122719464814519505,31731660751601301824724,309522645683327904588473557,23204007592448571512971953095615702,305895129976396709213676759,143608950130991412296095685754019604523105660445912,30505942512520507678364206554195162,1361286997753582499129567998439486859257053,212686865157380271538707378892490712286,1792740300332734803542508053727,218840368692960791444595936,1274162082857698925283409992866776078361825,34535655960184314307810,19311171596153290128352622249682149,280504588423245939216590055,33945864616756353705194,249914985616125778837641376060657116398,2495986961139816662103760315632,206751110550833501406766328,20122596739361774322672202171720954,203120789515474282090865915,20771693323411248552530269636404477,170161711705383740692247884558392108290,37192960009647294948612,421287737650459800068853650850789289878930609595861292758500386152,309520579377813059704202648,1393956766192847482679684316559761602946462,2179000564984305291657923143072,298632719864896031839659466,2466275196732194972976966968786,766338027124994653972692608626566975456783955563652563,2416735832134789414024431576533,766338027124994652643221214007169604368037342394721750,276870726603950640061490648,742384379816773679969912244670117697382854533730575839,127330231001698620408566798581070181284190540100658833792028260477153916687514372580091391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 36586021505364767805991225220248857387890391035067581465171989620057207299121360288361774928692791651968576861965648729468949128266896362992226922906910729991647760916127037859330986342933859491496227435159668441958177104957650579120981427925068381111602678737074294717834617752041437102093378797775984448807216122594896198732716407563357798602877361985531574458616443639088060312561291345879900246959961849021795563554571325763435656971703418474472825708475920579519368907160075181423639450006301885069733147345282539982704647266901087073025979053091641176352798714831306798860450986837839635394507284929667819817786175075361577818323619606940782226473960730337025145953600812690134470955647737916056985915493042109194072965416944551785093845132845720521154400148513318304705557402217068573631259452229172000285215990126558643123621888422798965866658990830201229068403177019791964593679443646151813925960403360436084888313251658610880528679073320827784360216106647438561835575102000650724281543110742026514842660782723257985381490712686483224005010579493595982110871541543660764777760212329018247285854819559187094015535977595544136798331022234265024823068456391278787450445791447227696676362696835929735726831825786639797236021400352935007409853283415942505728836681522041953784476317895464484123815506947675026663330572945744236928016516284777544964086583478524271433930454260234086663474649916943752153237724406099667858349150361815209467393595056555183063415892699347427019786886439855417796372886253776288118127875158027605104356931318256896679328151933314750961890439456269080395193781360732770760310829296805274645401197462581335499230330752480112268890342875843077017492704497617323229105698561976148309225363791970004672058182860504864277132471298640701537004682527217318437856116828688646605465304935486810573993485482417921586700856922568867555638154731545095315069397615620885502842994459795050907830439199371329659172958999375848760762847271569745239639420506990023130913061782493418107755944526538330940773415618282217155397888391041284862203872280150536794652199636210848302537551765198485477954707856374879920225034130219847121300610247228645797049903004065359332144613186818131032442453855738944659822374986675658565947954158212834481499476163223435098854508107015806815414842269228715732595292006994525745458351930074916710898123849334452250604895283789292350761416840703972627180623865790066072066165400546838693041027331467853965383699096868514363639578349682981643303662593929232561283423747347475979463334287485279194449407832926357382029993210477023675073785943401433167282051797430069030340774273774454984482192774430439583827877228352282662617655766479420776884613190227878184467380609319104250469373740226938456884854988482542046294963654559859250319274461453143136765586543673739815562186264019953767255519523215087432216732395871683780340343044314591330250225998212444138058813734796313102759909928046180101499171894366167534178848740648764291256240824707436822744401494197785043159568377463578954853395890932764096337639526262652061274211718180561182448020847480386946514899640004342413182293769359658011385308196392853970787864560128644146934737539769414318330357252346969131309210019766786511588180442266162721987664695376319222012343340160935091111503846927003794737104458630753537867172593919929787369284871260149)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612340943135896684119504390892291274557362696219677185621034348607219475970,15543181789047856409114231960068924224965432907250464050703278041165997249593936717353,766338027124994652643221214007169604368184676952843858,305890112173789277301155411,309522350481401517523773014,1306842482686674560739539740471879649371738,290413120931947873721934398732390546712533776552779835667569993639671607633528,7356481484989956371254913154356663005640860063213246391933,275662538906157580147467903,305889669397868521534170765,421287737650459800068853650846136424035742983697717866571299563150,20446471524295478615605792992405233,766340952179937870719951698325687987983715960695826198,23041728536385499426359923345762097,421287737650459800068853650850124108023089268835655954351875434303,421287737650459800068853650850124675980098746524150417515428980546,6277841126977367469963884340730497946108514565598053935001,36750364191111018456987,231612230569147158090146943628672079547866241981399737253194230186700329723811,20528254877272395623007671396607909,295011108088942715084646310,28272896440117972326169711483807092878954859958470527371662004917728192432,13784822205727014720189267049996135242481030556327604409099226956948636509745409246578608295520185,573444107485985910407921778018048960158863323432151099658762906534495869086980731799231819627702715721727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6859352894798523605579037579547193700342266900494940819348557517893707506606817799226319613466233904530502571253161539215920244554311390152777627385159871630001608442377096244581568286905373128898341708018230563687822363762518052913654188182033057284874922106149264520260288374043450353562581594721907871597989130058881168959704480483638982376614669210274491389673337602315840249441285897970304760494563594435979485883894747531839737194714890788647469639768132007278250644123546380427722720612752777219001112858596317686582316232100363623561626411795315943506098016274021215319050738461913242564244214741171354165624658196592962727269203490833604300546973495212948274600772413600521314500236569808740677337111186837081630927943647863223032716640888473224802121772173097061741885529408398073671860720534781112862392951079895968942267315119762833118732109515519024671367120197566299265681720892616098742127578113604306502641616032568047588994323746311094145134412855465553448477029046857324383479886881502650467204282296604926679431522009793994339572150040078370007400450214183046441358420399553389102910232585476776787582458368151789210614437887238612330503734669922956389702417501068579183219114738135488718954029523129292288988100659634926390350551274880640008661776190838844534815569954145565160532939103373267349192918068210211070179536691659675534971098359904348600806303124225998662994637877782645631105865241465045470682265156413091113783377890762750413325845947583171122678519042427710218092450258697523825678498394438460928696744667661270480608843436385716920857499183991926735169303894509162431808336143660667458593445566158258341172770757099427840711337194924676816865291046234032483116321058391237172548149404400544226730873439934859502981947003688374236338341842648476223697867868060513711007559654194328038970329077283368242351257052141837936262914089515751458668344881590492553302381650117928498135728471073308769917654682184987301159159312195594582948128563198464724997172008215721882886436429089144196204170448635897156716828588678395263150173612295390834804573802813078632366312073960109460410277890135209014772348113165240192240241399217503564905768123166461655830002954975611011260953907806577033610908782783853092861410648367440894181434256024225329948971570918952983555877029974374651293644009011453672195355199559718596103492691354832102237461869597522001347682942246333107202856891972649540692267743995249767489681403980303976973633097357523234500828674479180487692312055701652368018251835756658686323112969152357378100970999810344451215785927809108516984052639062856365320234185058537251919700773561506572632887575856859681230470883205632724579369578589303914223321106943922062649852744641197727014567910282703803100710217191239798670836590566934376690186520024521447930766101243261992083000690199643959288161596523162672043783684215968676228653526281845539201893236)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897311298298370033617128630375513612289146388848157687923656738831349329360103646,28477513313932414715351006578977010,28272141490852386260287890290849113642825316233084146292220236396412283207,6277844128170578261113608944658274177963113765809188776300,3763488851832612072969928616301,51428074413418986579412049680247782576515696311142180583647728,20040902584573217888609679325800947,20040872869175686029030269373393405,62272968943219184669971950189554130668604620064962316057455103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 349310596952229334112727622468387948681476593237120456163389532872292304353575815594812303678568065111629194024334182866781808485349141517682384056473098970821150611989875559209340408312793606966028760314275848190452531241255292071042495203539376141965061691743446623354621232043521579508504216231070897810751781559033683094254129011333897677534422010457001134053190746805493456303495930106727987180789008083162591627943981112202475540044910711430107394872965753041376185570051040983735944074761184644878466136084935112630556539253343882915972978793886855994172785425066154625369530834142470513353881434694148576886440540891715315696406815906166443578670337904422918655332722878206527884927584004674888152386898666799106065081745531108005454382993514400152712690035872574287717125184414811959359147278202311131712901737766461521159326979329444543657665937455380220500396212186483780242043049389429348000684941496237076644744820920251394569832667042161461867298167118440383388174501424560403805378964608782224067528535475150601212696440995945525318987722058950023045521866238809252980294175310163095361028966159656877251226070294148270687288599076154730504958188165564878600643747008077958065027192704181416785869452520922115725650347709308446558229830486229246532368772117924512187515914156453271451834040187208819779221723808883516006073326889763117284536352099045246105231501681161465694358860309028224628770247717103366109240684011139388326372736460012473487259434527203527664275431955632953625959519164066752230050856755898521297142705773763217665782901975875589266720313294975413333441001476405458858080761171226241595756924019290699187638158267031254601139569242703022178316845692059724409929802635215511901492863534272961028201690582933824144638934924656525028696915124363951312985475234864017681410019082247485817180664989122253892895749916008644531211212215237004828889371584742341662065178727704466510430548851443686631222898084966888959406918773748182083596736188312493575862735568101322700170293403478959859926393224499274707902163921349158543154122770096399541424473818249006839290873662141136262895828197806725227588801762390111096969128047362880522998743150178812442547888678398161353488886655493896533520630932768301859799285315757715054441871616856436097384241123007241044910511605727664757677237972688406545789623990100119520669752963040919078318630149064877756468090644441929528227804859203074905315821469340546900373068531516682686209861637108266375503693823325911270765665096358676258929944659758395023720861800696676343706805756177227083294559310309796759972165143238479778500623860426481822618868566636603551881015319604024285013517766007153071652608825523260264511242152449793551066164101959359134360369638397167489670648)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1556478519692048376128454431177987296095693742334338835922865669414733357168803003256553089540,15254164774336532659592070390098448,3060848108103834740184072554146901416316594259670196635875122520371098147888179735,479973215778121580369160821,93547122402774266507735671741575245101313587161741,6277775265501359892605505557630240552530023162899455552144,208698937622595921024090337371296803668,6277841114919131473767388142854033202496696021052443339678,423142632894703492829916065,111665375089701655376168053712367135737,51428074413417525033102443666260249898373248087508214330174458,170161792181366841423144573378814553084,20771713051870665573697291401505790,11418972564208917774065465819669247331308678143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 908296007873167882337848551762863566278502199991994583452721653829144118981931079202799326727928364592159135115234394686318226309213995220320026640628123216041813631858302217111076143743700409877415558346453023692848369549499218446053815526541101982959879581933838506727207565868607529730324221314804214036756902376209314678298197923061063940699924814633459176179618997891910592287037455284066382309779905324915305274378403051036486950013055155950269750976917759048019779807124170092952928335816729388346883977255509847256792116962243734154882392923342041886612064092892967539465890599633554354935716770229918529486112485513242508538515379826508830730919188880507848031491070681968379222225008598381117441749333008202347671182360581075263734808552312974340367485674992077205730164252091138336963110578753797577151332720620242664044057144818990907135423020898671278147615154191534074970595923171032277705798306164240735112818109989535068643952517588905754692108751443103569093388499384084380157742642169397083002354569332830998528194867611709950082939936837691026831770693464087083205094749628265320714416948337644064470300717161590529976018320860707886352374153097948727194334872559324653289838994109681356685546220566902085420122661663832734879668069000660446330641416782430928565057622616835578691002032626820161455412353328052879457017837483457652678042169285435697365369917487825100684623287513542809259532630892773617973954557629957287666063274387157721428946507702846444700948231785821431483468659388540484578723232028767305107982581557448478828065680786990722098135787644570170993868355389360739150293751919563389950947685250633899020702240189318318042598917616462089279854632500305389651080356009114080215635528987406132067440290744543805941195940440797245670124779213824457966265177810131386650014761190539890582979028293153055248536888352432884458436839153430642333495896215392478547789501742758358368685176124002199205595336189065274223859784743350314271836161672715125649418500982071823915010790913716173957004849259726802763285194507273814849371122218934234345707891842894658121743415349723692052458116845011773871685095686378624499237367082147886254511515594348136657168619551683310011660353583637572585382721190508294333393824018412904876327895141129221952612768919146499421068065065768658285591239228639737276569742575395550676872179485782199555699785114581105526029845166465425314529374296203077129880108818174651591496157385325991940237416697416832595673869568036248547149239392562396904275006822959820191899541482933683723801776519840716746047387765657449141742254045056183657494218212180875663661080133516655589299489584171987099231647510841769666503135480980730740981551426477533131783125465922152637005742624994742217619275112807382464368881581435971338346985152953531938919145724746252260884679954664888174440461402508)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11418972564208917774065465819669247331308678168,4044413298858190685565123438271458604444277063734246276065012016917791,4044413298858190685565123438271458604444277063734246276065006379773335,51428074413417525033102443666260180506030316674006055589784989,342150800095625834081168799,111662453709572168402184039660689436064,914760754592268210498005660587938174610849,4233208602867750227692689103877369076147981121343864191643561473748391,284085822193052282760859142904887484810997779335730099701375207151472774393304,115114149586911084577662765819298771129624485434338354347656949727895106465744936873956463804621663743]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6721556492447102749666809803432656070948790573973437034864505152489814847483727892291081637570500966268031532808807599640744209068284754691059803851712194647006939751039969603872102253628640869214704748714840756611118059492266778318498085792006085519309639622040770376352097403016458983658771883661682619727384091130613586939887514943559004597962593913654165137338322708668419100604732526622955044417522528973640233662363563517909998759061496856108392358055524307375550359233426090458522871454432924193652102563421381866537431183318114334993814415379393032071037212340898717520979984056065393668686213203485200594403543419792969490188080827291417809396510940881860510691752197562720463917817772631796917723333377759538121919531017516176654349806212385580254032236780598593184780995200629406035665776452267092444195776650587279788982598955012787203090069725966876757743224462037271347607253049251103587902615617486192174598006655529031173904064594183776075024752450618646440928610157844199718934649561909293980094888239376438109216673870962487535352104880179108514419286862916237560605913683458688821153184919163788981276504934905950646806336618096935404028908888191466615778379306836863126002388398051424825840678570074823684455091170590152424592392180054313067218996340628382157058927937538256850149708568793775031259581862902630472982175892861617283403817416819215403909092736057216635371427749107109839974697971691378842593739658586190679169134098821355504454518479918102795729202580261173163641661719844481716816898170631295144172608229379692074858325866497614359803954900881881186177729689456962242597128654472778979245467130076511652324440618486928066770782871633953641943762145996585449726384000324787049912407580854395373639506104559830893166195567664469891784441903957445154010811923451026190540688145648835909783369514898871315681560892182210282447493926188629976826796763283428745332576105547543297603630165466213938191485316687898509526193793697649811419792817062323177476553555880763830146223192856822809532561522950612151867305648800123421690888445484366420985581960230035650673260038702119198100974197672738970851703487080035664873914984131008541837082465260333493277709300516403072282939646908638585793404714607368804006528936085036202503758922156573073070231181031775490669279710476405974855379711051556815471448827410711655242372650410379102609871370384184111252415517517107363493297222685867829213596763564220765177689407386777868280047062557264986813210078522831864384495962797137058761052831519557658860597967824196588988108695708430480606423458549190921706073501302486116700432945482306242127730761847457629214469508639127783875551777868626425493535624257718595142786221831526792934580872706999641571881045916784050352446713597243838066599299854386138)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [14005782746766082317841933234121734636417855157,20771415946257989897001589383048888,282920816586794547373420218,305893801954967172131598013,64283799446847331925433744006960836369966151825302554937962231,1897311298298370033617128630372517167977269518680927845102649125149471191652151048,84415065212564653249325814590168936201,93547122402774266507735671741574380396990992494509,3723869935314923277035865157550,170161711735163219262152984099615420335,170161711675738470008826177447794061232,93547390311171777986876537656649368771663943184316,1663987281954069637048529334205,93547122402776925044985636632641731030189004304318,3451189146832566682164049107769667193295686431339739757225339998449599,51428099097985434949571021552911119511330805540404907750993894,93547479514152572109369103799522459365109967106023,127330170293312929776608427408864244061361965036410625429426520719288149818796519629729791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 81193132579555935766379833074031243042310242431000667227658736403336625823827943237782160997228990824032061098512636575931898575407482157819364096787123085552217779702897296198660156785590345349813550761783796593996827193025609471976074249329689367760272743026929624629034510039787514492067552857645552252776110386979625626762046005122668038343595063192583799480281211784002329109290063655334632238819943007122864429707271164013917721502691948316942958595828702634790748474670790580796824187282932002127504533922582185820089840940397948676278726618778353781930139558406081399747418173250154106004855639702377356768353316817931938677874737688339651974198827873266380150851413024922852179105187500784403781392637440491997785459322852346255472711082841310894923743893692945265218516273498492739099495818716152918428282500091405248531671935677598309759762316905600468162417072624679390422272725723935034719524701905839288206165065025888828659406334036115234700622729014519489550513994126354222017371430771031616224234559933336378841305928168359212046450494767350264493394196030101440860425703440191878319723953687262170223846308806415943055176805608753821900616694068490104584628610588175909322951761468921519118154997762924452337231935225425075478432973819544675074702513330308278943359257017931408468409912397678143556776471730333884364376649842369885868802822167316399383434163255548827194080952910136119347181158380327830551358148366896016831440547689029546338066389652744868224913074439888164741104754527718311005904847485533289794773231666396502418594641417598223084169543456276678874907624808946830857443296727504002999894686649941954413080804118814005077774661505993464896725144096908214024747089862802643216070032266736317174100071750083626720627319224793462235999858528330511649872245521094223949202210415962764771177956347322814341180216055481841654289028052220362529299305388640572391668556967574666347040004608431669076481506015838120973639854992307491468751853045811895996634419206002162043754071166792240130239199916059245640730804800246565660187682244902498180403813685868366503850261593760550892030846730062851929760730166211360336622997772222211605561937352916368511738026895372714234089156610551360955525501752916498467825531956493686493272416676160910211412699461376115274658492141014573856460173871469484772329249154023949300335655857283074943593076284119765776638784626783115764444064817296422457484647124637124463755812164561008695835183790329300769561472426564315511045751322053819420128565479042492988590906470977600192390163036211107417604509023212609644598021635349858112916923414830127346715071005548907607413545037534470736060517673808560042855792048618062762581354969633600238922736376011987042289077402643104973991043936399125915592042165503117625072288855616852403221624543847976256291818692683595068026341512636213279959309652377718623405)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2387028900330870629520073469976,309521760077504773130825758,11419326465182405579557577116891403853296316451,301056327482821820817911844,1393960750144336618598337050401777328074789,111664239264854283577591484758472503334,23192937139232192153480321772941758748446826900582477892657787498239462995893079027759,8564477174141454544058284523454543496356474930,34536232493505190309939,2476164203885642158507863912500,304682366927719370751422518,510163864924321457557027071312222037127108338916424084866443292732,2466254643222392035027027505213,2416730997464690779610332049470,20771693319792293485995137892102211,170161711675738468237272169643408371783,127326405883168746007687313326376611916307137194422987075549161527579233450737655368921160,766340221563206829940380081576651560413579825017794635,11419370061872261482375785335222643082508120152,1393964742533892522623410977904065637953628,3451189146832566682164049107769667192321893048399773635955011536302173,309522350535418324773154911,85080896392756504340593674185050206316,1393964742209789920444961525690534257242240,766340218976010010840770375834843270790368065093906602,1274162082857698925283114790911802248278187,29856974723799011426673701659521201,20771693319792292819418409623367860,305892768648958714129428663,301058098604442265301823672,305893211515041625350090937,169495555976994165431253667692519108794,20771713132877550249368978829258943,2317690958323325808568800915648,84416120086082913803342902408424960194,421287737650459800068853650850789452306602343000769194972815831235,309522645683363088961089732,170161387157184810844229622547298398406,309522645683385090199990472,25962128094038380723412692691300553,170161387176995478250362725197010448586,766339125392388233060814461576395689101772027098575053,2505873561363520493802665291982,13630888574881092229810505693507791,20771713137713253635933681015337169,2317700629729882789376825766098,2971186667128732985179490136275,170161874024156653751649093513456660699,2466254644403037800099063541980,170161387157173930216705258273140650205,3109815400085126236027799711966,276870726639981640939581663,162184396035040969574486173396979953889,3644650234838872595242509938915,3853654164139115989289470387999907671275585574222716356579472348993626391693462266818188655239474850481752519829904503054,301056475002731203686314256,31436620992189586911505,7871399994760269260824600548079128756849839707895677038879,1125487801601826444264051550917427077841342075304685858,1197918892624690990879270869101635458838819,13630829135621776903983187397587237,914759429583667341326782718153022086852902,276875449727126210991501607,165507466272091265195126142193055838509,18580549281233080041535069918343471,152214456147492749851861476288266252595,17201464286145606377764962173071670,295013469470373315278418232,10750244246118282175332814375716670334011978049,162185370066125327062785783724791574853,295005499576070600296902983,84416120145490741490026515558602420552,93547434945363845689106735764653855334405055459661,11151728446399520941594979980771227224096649557,2466271571725911845522662109527,13630957900730742111050651386786137,2525689059306906763283541832026,766317930629993134187049965203413514119376224201748840,20203726411631174452468219689316715,25557103902333738253865460967059827,63078595913653089218777272437705588416024448583767394725671420,1361294976367129029654307263697712495997438,421296978819283509088480361225104040232638543549550167469914862079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 353206701543736420954055283886941926542243984432817154647404115669904479442086109670955827247277099314885515606768257594992253806480401634825354426606201756341574020085733392981223189842845382064380551314088854929373257912219679296830315479294934330523721744765784282981386993698859556366080522533988545617974901117449543890311572534406338155681824766977284980855934518222941876296901437002029578976425836437841283006762831123014192165998652343259641113030207649849577031795860947250255728102211258381020286490689170551533218861333200037241204016802472569021665115990655814765874706404840780348277849727642388826272309377936200876321468432695037901905341943528076833911561572270272439890160803308045524866086863185958594727047439813127703610191275562064441398279753183196610719191409791838455520933866990691904268672101040403851639888792214630578761044541036627096285630364551392080114514259275526397065428966822508794250839958797234043182817354784152769567217606392082654431406762543891805417253909916170293961660569487102962861211933556540705396951436383028162189657034934846690430142984907875495347912538907652458505358423409215601467686563060685701518969329525672849245765519881639938620920323219922595372940179610986737915443247499298722934005986140452646650221508975507541596837612448503274724683945988063258848829235928174614170764656205727790863379204075459649357142917078851896355856047971401020623283042304549162973314127194746645472488279865512806607294094434285826783726867217475547500855937884458749561353043855273753123773708907124626542162663273075491931290874326575786677387396895998183239904635585050863327245360003305145187958760895108250831967927961445443508764818132899345340454150467366427204183490161773689098228463219602099047014628367613195933868335901524076860361155337250807375260445311746702591195774701205677754096687370845637595549874298330616339328183491135675807861536804579781993801239920689826243186043334227989383497877627177661000764573726529175517573380749253496824036403278979191961375174142905781789464620900328241274991573537440987812946166646738153754023998245831076198483252066689124519289270876840236555379458522987746122711114520008712658083975558716153851617278722898802883755650297565886464395655647959796342671266670436264670828493087178137936549660979206910628856417705778338868386218080942449833969726703020039294598924088401414205071052567606782788237217343236904278682042404007209675871209952089710404747768165835722559824770528046297492304418105577723949535510879784130664464518558622343468652529805415405564721171288034670263870925959897619873754131177960796992677237911969067090114961070974796002529346821523669372842527993659165825618101642663761357844837980525237093756001345712199759347809111264091848609545838287260732295977035049749945437283347611769793133865611337022536239877674900883351805307732385288419377826291949908910238549229070530115642419046661123871178839578237321449522539276953545984245607812651521756570302388631175980309337907369053188023484598874488478982914765366315822455088944278145125593403749416248883716094819867264657620041714199639024461922605991533049912756112)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [301056917940763953852592646,152214456147497585850486042348387316233,301056475002632243613283043,766338757474345456682829724749406669834309431226282725,111665375079792089842274924432102535910,69429713871657687532851621531149845734391169692393,766338757474345456682829724749402537763636920286720889,3783299521304600310704133354362,2535607094258197599580035003259,170161387176995478250344712985709392764,2387037363106611702114427351951,20771653702081897495618814194496404,165508440015973535340555447330231563163,35421946477810069812178,11419337366846624365367304898280142325371122661,170161874024110706896658202941644354546,37488252056425285596148,37488252021240913507318,93547434945341910749848692117523277682492195484671]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2182933272863284076599286401593234868480806614843377340112745355531467826585710722931737709297441329015381325611717330911574277567021644400445929332711958494346932286101736879262096958415760700469648417573404302516020515386133647761803092312424417893582650026860823593484038086678286280735995814721138912510110210121449539741931582443604123721978237082467781856444807252192256560204832041988599701208944439044628326831243398707483291047393175550492129542834436453417477589013597594159912054724628192380079597253954811450407654510904808616983291985379371946381725523151932625075473454918566874482207653366592421298472770878947826408699553313522305779610485152669792574142374516871799443037743130006783925722239259338911051400003184631463331969652860216593465295033673476582516599649242044992845314736489557155253155918944518453389065497014326666955620159914522873630899683362644868717135871258832503740289303842476333910627130819217443889218785941220003605972935007687656134176485466471804029988164340033273416021106473802981805472937379176465051633212572893672053682328836423939647471874835181522680917659060936511669388303802129327613139683808276791210875503382392353568048915474138653419609665251842344066092489665730010453217005905392729909163120441437312242335801983399574677443924516592369897536640676310345830343105820199852768025561694945405742260401263622593616326065711305758775893159559572859186026526785623737123522192815897980913878503128679115822740839141633948279057364102996299825078907527509131877972498294458597483037179790105777155065231165600936530062345049396237125414849027189324155640215800296792599191721614823239802589842468374318266379937784014331636931753618624318975597467213291481434211778970745268573945355486454419009320257535877854726532482474873302647538019531684971363395758359748401010081365072667906617665040076180393592487223064991604858188259431956031102241679311150590629330770934374217545044342496390392131490798745802547299378541513567745229228334092484937129453137289940457136017285336048704928951068897317899091030102398961611355972455614917887625730548681920537734613252382498762528036000828100383238793013180822429259768014532026406003645689783223737253580615838799391369474928773723360487005888657567891777552058381231938868906397476468085958660070584907075421599907463212695728719714501009290340816437375235004803518506083024272923717413877147846933474992817375037706236178012816595613230346745732683757209071678040993715837719455595399007906280807083173473185420814609428934776310128549651559890071980593088205501639966657195607684390674901785500434718023463318039439586005103057641744296485265814815828254704874549117418045403097786280010208670862792855861813916043436172489352422620877585173205811690619967782674547941370927146292313619018541971884802704124729096578082671327587580370955445086065651548542446083934904793845994039588294608795661923275714475390896223833809402460635924)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [291386101679666075253617667,1393956766030548583309242237212172351714312,1393936824040462008925040640213592348832789,302259497341767511475598358,282921849910707452722295832,19148892559436278196847410905625628,156197920393309750008492733044645704733,1137460423014841192329994164469921397760090499156554782,166168915966501173424446394785768682527,1361286996617747753074191723257927493235744,3921997162147339836302618440738,83564898032651635172882451695413113120103023319786072705348647,17039479116329450884118891165019729992589751336,203123447504174285474509865,165507466272091267113641595444267332650,3451282952243713850297021933619747619392536075447165842432083698660407,87698662640774493868766943725645686028771634623551,168165922333020803450208385129535255619,2337511298758914933786897200196,93547479546857567037742667644628434841812260369481,20203548128916948229182234786280523,152214455890001220057044805226478187600,1383056427794137215023029089073080501580896,32026826679974988854371,18662085013551253532863860032418921,421299188530850616010472632135628709684516925305133890362737439874,2109668667310980931622802830467,2535602249699455019819556156548,257532193476997654453531781,2268133457181772466007695438986,20203548145847665718470579772994700,26861594224124881777819,1897362869141733636956578922582186098881758997051686313212524273770127781818283185,170161387127454901184281467067949135028,170161387127454899560968199698210108602,170161387127454904283568893957330187455,25475914766627096899858909533484224,305892768721132859352691920,20771653705711036353817545027106005,170161387127454899560968199708947526871,679627130937848027690789746105656319987752305236107366985028646210,8386098439798918176591977126402300734373901666,124962604638914387201404862883817600356,25151356629110853625134670737814888,93547211872567012110088848843884220104000608155115,84416120086082913803378940003683939821,15421801991517374426674484583228861552595934745207818284255724732765759749771705923071]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1541101778082580257645651802971028686854439476058253478758696760738545987638391710348563578320497558666780958135611430549445585193374613969983665060918974913494365474047738160118054573727780245146935562156071545322282571696118507744996713165521181124707774105323294507251186482664628482944957279164261974931040708696636047231833627551935217401358628554505387428631556116655056459853524789144288659394095999486244652190734483824611752910400009074548381156645808687824654997637250542422701273649945299512737952812856253124855624779839779194886172227086084216738622757959769466200322935203279760496613807224929002455030997215233731642027918370191076110603549698256224717410071456571158504983209774875823585530613753663732783245779601044860863528168945713439574008329535988259318558922204517113660660434928219584844035806278790015124350904042817909520491595754275923513708061716259741576480318912103242362222488109607618989152602317265106952900982729133134802702142432094294389084078904773955989246464308912974744366941322495067546927428108220002346252849707557203457942715415680093033431968674417718747922632617983097500502506249299432143539511764371135430511412143341301266382231375883539772120266206667122438115353361368837152924373452539934830543735594490668628597058108631377389046061757472993592683195553357694750103835342805819409439055743415129907660516651392353183666620242506402577198114924880426809298601760735175737146484817768652410741035649049490489358045698305718010156074174479119459242987729899972370270016928267277796573912002519437466102748066781200232647892866493159980039475489331133764895921224933120885535433225335530564898701612574409645195898247192612865261373859505696381779211418313109862095815405668522791889873760381530043164933743391764807269471587668725927724552535250867329354622101022702079952729434669454555503128845553822308038716344619468441929458396400981449336867963092383650740148376023830659231737407693918965681503358884317322586987387116285571094895022204367032972498581995673056020265179382775903737200792409336438614252073777199111486375141681956939129166975678682662074165847269798302163118139375541590859683120799683757378005371792004098722603309526404516830114798165040489325632000355853989833824793373496810698025068994496669963473897148597326677726733055919762860474166135639422039237390451979403386261074013047788017595028966462741499062195325223844578441657976279353288086229863590973728887682898848937870043195920716152423962499235947554615800297152315896082471827477218583235586251425915594528095959887528064211419572547465383600464100126938080008255089009923253459724646131380388943277957342415851180837421339091090754846743759119603608253867629104165784445902662133963560410980044853212707432948471187439610873592764473432117063178746179138178630248988317044637071617097778575500699048971562057961631433119297380246762110467617880257678127228981073128310156737720111055287707833085441615370077397228850018867059656470733600041582341915263188479902887670856912309849774547004837438)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [7601680777009263527600502527661880221238337168785766790753,3763492480381408793662777603704,282921259470781905940788858,257527913490109977001735804,35450820426263168178947070157762267456770250565923198719893804406086088321,307095495659912849838290562,3070196483124643542324197963395,1388515571878800519791148287559465268491913,170160494513225559102166450182854817419,1393966071437934307737558459946718817498764,301056327482821818400781967,18580866228942576397764409462896289,302259497323739918826583714,61388733837823509267543718968511137413016910247587,19797483950303169991664352072316580,1238076657496366618994812565157,111665294049139306073508917363614463654,286549217377131310720759463,272039156062703967096026792,252695751986476219209365161,286549955661304589926708906,281713662087026933195388587,20771544752475598581801618116982444,20771544757311301860260134815807149,20771524945434970015717219730994862,20771544757314844211583039353140911,301056917940662783750452912,308311357329288577345140401,308311358410152487914059442,308311358338094893876131507,305893211082586094927361717,281713514026615199984006838,272039155990646373058098871,11419337376151220286342903592712325094201112248,272039155396120644710315705,288968249680038880519403194,214005698540230395326379707,11419337390111684411658354710279589853782095548,19960248367123704854113895973140157,167502525418376822147102688461461042878,11419277493768641779502618823449961537970910911,203116214722944002122069696,170159439827960016481508086198404658881,20771713111114525105717535629915842,37487819605291029804740,92085665312487916274635929633661251181810421642949,210377887072750523273983686,20203696699860567391509100359104201,20771653708127116943450941269751499,20771653708127116366990188966328012,2495990593821332564853233465038,232138551825778662972864207,20771713103853590571646161568151248,20528215261982212797415192014370513,37488324008449295300306,20771713132869581255948918653728467,20771653653718813368201979165423318,305893211316773275550627545,154209028436700308670416664186380891866,11419277493768641551707140648055624121994983131,70159572339251419735461977052923917855158019471068,37488251950855257372381,766340221563206821964687578399090461022318379293488862,20771713137704398964566918471890655,170161711675719119963561777587060750048,20771693319784471039618985248437985,93547479546857566875384350775682618112259776591587,19797919763229569929757807894345444,3451282949230631430579382273803456547425454903380934972665777561548517,1393953442635971234255861551938457771980518,1295922874538893641164783074424582957348583,10527215014066758554404194714911441975413847785,286549217611318491344025322,165507709819502735237403749352752821996,170161711487544977485625080258952967917,6179704542045353915541753763906053515427997561221536167670,18580796889792676051060726282073848,18824344281917985924757045023880954,11419370061872261591359241999320956370788038430,281713514260802380607272759,20771653708120032529002522997962555,11419370021325371459680900428841295857115739971,11419310162205418783192075104386868603369305924,162184964348604983133475781818138769222,170161711735163216900429266714010859336,11419370055889680845812871962620054786656188235,11151712107529240231471714259587872904212395855,170161874024097409155130092805839665001,308307816238953788271703919,162184396351992309980552005928030058356,421300393905906563885198348436462634601848615518502695152068605819,379621155274132930663102398,18824344281913263558234592960067525,93547479388928661082463749245000603933573358303196,51428270755453714708746200927410181179271206644326884925781984,28272896438472467768848505441652123696396373093849115434111897930753128437,187012601225896040715302156140293972032554361041363667365082298552275637420422082687907837,1377618559633550735509939439192621242923007]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 623917582710136524947500389118367545895696898369986917703810282464119949708177625482013068919738225341889608985214555651906493673348147382745200928957269067391195945772613638177467739423826053035728988585241343624884533163670518022289238043371874335772784034010103722675438946113498984705602280129024154828264750363993402585792579273061663015454761363019954292223085085950135183496336191701000315167829565658325833301460132173950395233419471021982462166028322326044138065617604314229486884843847058791048859988910816023472709880750770522127322793459782801531258240608000477892471425571097383588135339363658045775754517577618053080227744215660901264005695505347189096294763115965567274215775911820709727695743191153037128779276398797693510232396318679507871553699319965054071031565581460257532728013828433129763845506941624112257509146824950690795317284873397720742010844350625740790096091395809429290965938261893600474754049866971172915026553490016907533971567899773321768121650642760174388513784830239114930489783407928505620663445530040339740352991093908115795485362511678472795869871397706958996454540421829112767078201480842531023345029673642817105269265182537130491894188590714056036621157594954764649376446873775739012515265658473809621675586291756003623858502157307243807861828265631476597921512171143742573178904058422232540899651153456936684411544149266934028109704150318505996880835206753845590463739788957546789150173656003767958225587794250962499645558721667842875771508665298168008041629470911645570762936661211429608985667262538290976793755623953214362281370443153561339991587438158402775821001664886472050046681121514917607630917390344780348485423040800166506925955730777053772568973580959306934705020212828349587480231971596834715748203548310263697986349010017723916050611756518191157309645201184875190095026524382754424071604406505320171522485070696970707937992458962128882278193359584106070290520360801200289142099617781441070842695991962586381343732182965444762974869881411542598579639668205505414554137012319357099087926036147424510695973155713109993395885357129041117933703933572530306784632681385978073341658532699325248923884763348233683714217173293215041460727012682888762741087368050053766584389948924362369446190051683327245115764257059210286325638957283008258992920789053485024935826430835630683234748474819243537599266738824865087448547874873182477936194068171679277698662277828502338389655688673800523146477342368409355710228138761786159141158382889678343445155693020158698850864855972781979596816275465417932981162314225781352329015723257990105874469486016407928029953177544343382544795397616486929902144877945021374970972546930642605996477378724861992551438392349528893577405720847128572896566229530753236486036236633980150059314198688507298598657692388283771300843225267727536800590264396212692249666807198257751628068053110111889170494727643136316466117691239043099770749116049668070853756273586248902171906450082801483872418001629883273018875365768215664948048621332995021114610966517343164507808135731861796167993538291509456634225216598237391444357872352831085021355667930094646155763648983702040834471513574860979122714997752762849379684576506090545840170827032154711269026752822688769617781264771582308594257254440525961735421437327534449170088331872)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11151712112845908795969853706026918036743928061,11419370042593830698542938140258862766874704127,11419370021325371459680900428841260672743651648,20771693290774678947757734793328965,11419370061867636637424218297364065140939700577,11419370049904584675359975441229801598416599400,3451292818842496323113829358120778972110587220035444625669675363350916,93547479214703424604945363493816353042570079910283,766340950128269318437066137204478760512133176994576818,51428270572846755866876313534679695427387808437006848438319551,766340952313905684094127771983557934221926539482905027,6277865081354177313940006543974229206889862005313271773665,421300393954970366801108230750067318193874096891709372860325968383]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3005991981121716270245675337829912129803954636942088929759770852025500370171940750575686845739903491087245988280121342009544455452756363789274673406648513280244245520110090373198390353768095506336359699243207917690111972298422080170351775920918473554308363463697714151771814402984664685454677981045234936351806133649679547699101793996375195359609450622313264286595112669635061483346928538102010993249119105469981850120634177678798468627090308567588163389716712123830768720348826479495727183379883462057800330343351535493391087676784096206142090003662837808025724581947157542413607008663865634332708052577847648889338979014119135781173166910447124273381284891277537972644676074284175661162598045652460949788012840378392328229785703262556138299585586743072611867214756895305926579431688929969891994926915431013935039597501447352759952105867501890750057957424049925792902453920128456501882549313553868024356685734960421004893711232946806681180764752143455111514533862486645957199250738813513689691613236603359727621776422126411353233335191860290207937037626071131904939456146386556551477146200165268630126621530164235845822778436138028834787576449860825406502015518392567445077752257194625146865699853659429930866728787413965849281505068588225872783321560450525959414128139212476973140916278115179102779093371613343600490589872720849590368967681329562111866277445960601569002277527785509776515989988685442680482900047309588678030939696282425291132141277914714861161314271582951657197088764992173718544730421614652100861494354225375703118299769913310274642910350180806329825900830246458214097551153829384959339193301964661254787835909138113344719962418037289091957677474314758105774425753045194435551174823704290224547053261572478706460014194739689396797832452454517291870755677608504856420257849470213405701479143107982068225557189036684666740046960002641920258964024522888195781088291134715574817484117053436775843167966179369925143847975409671581390477178723734912584123295831841886273484854999153155080671514792626827614345853557175494042363306156277755679448434567281599929885039207397252642241737154278245588670257899590117987029304647351781741179479172068622456838812828843129933344203690859179518133432283529644790518726278800716950664864185877918661229342425112987008188228471177496544299045944356807263102877718664876583286779489365011620738890176208077710619171053526382242388872355410131134244337930988978606188013058143046286190661206667222291413996774098926662555493002490094228397171864079324451664939592921849028394708135451007788782715255976674928713357034696637517277320250562717935885195473419978211848128938978467335593508341442094687042873197430330157415942570090241318293559550753260429276974597103556218958402556727423184326040128052685931998540520193101901859220)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393966067056319758261828665630018449455684,2535607085402733487132348004934,162183097921208625914274398856499444300,1328619228187190665770298213176139935136336,93547479525077501388201225127231233210979561257560,7493741923562440254592032615207009428498332251,137388647656472954622076605336599894987470307342949,6277676487720903755258981490742713688300128627493054986861,6277676487720903755258981490663427496461025004774939736855,679644808899445505053565364882861799048861917180829266413983382316,1328614574590972735514535232119139674110766,284125314881608709615467349,1393962082049709507610217723719748261526455,51428270755453715377997255213762127615826721660010985996696506,170161874024156652275909567616692534206,168167707274197605707291688596338392016,2535602249699455019819556158418,93547390322085405257574892814870997159689508043731,2079954478262417318041386335188,11240795279683133154227440203766132879909501916,6277772272346185050331075904363011627570511980978017975261,11107110612478826195784082851599204768655096802,766329623089133917276742664106812942818622031495216099,5983569060981107703863589827806548319703847517288987376614,231611678348539829592250525640732302443926850308910580028569586204370766412799]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 49287372431698774600670166136515349257319215375716232575852507510699537543527190200456611655200461479901346009861432120842815667950367662675894958705768284541528283864519726414765123610066170203473565290779142779876739769969340772788176618577529894602378930517881578282118990079398136458993529758391719404329563338031723256260049085840225679523291592514944260746249247744357996030367878420627239213057433229193766839466691270888359768131716080949802255410282022705777326149018429592455134171593135987997542485163114543558972971181519005886741654946745687715390853285187721079409372587555011410296294931925752538231769468259288519229031434539865410536148905209686603629261680271853883353950554498276130732202410306496903852653501238834202444434093267693003760881984135198452396065278071513703996632942187316800028941243398023582507900704250008460651762097582748478143969687615154980156619900855293338539266140162712244135005892084398887995511999784258977186222707020312533077119108559641173867810933879703179279168750532828668654876624851555611259466364409053043540596787896760566030014959991111274993509253387046316964545571866045677355132971168523732391730603631314155705181498135059935713476127510940579405691433143560911587685693700137734809364359938323427426387948171717781186676820148462600941491515565701377634051855951371674274925816260641281944285589055691144431940535287935725310886743587992812009386627914952057628846468329194031906066745597923955713860645642104310544602870178455547490843613607628351272910099799630303158726896330953841883154252578986632751336396919898526089437237166194943701724864135761987161369076954011529660455530402389674589239202532023735794552959811983843964349698223861676923470498144385478619661439824298083844397982399601257565418027026689272290619662840900314374030591689843070058957336790534619315376928991491628377647591992544619784148391792913483273495913268364335465553692256908140192881390135319786307591888222586049749405458170301909759830976389164524957498309697961390633621136989871127442139508126509485781828199211682243467232021619417065556110695440334876415026748906512254362199858656137170286229637980859233880538627714608180691965708386100999840314829743882580109187875382388250341567944429703119629020729190062415980065511318712274826358587593924739297633537977790386441629976696632023483485897924302267250560484316208237801598643729710082607818763701923497602453793111707035793755568331031193061937319436418085268619440603322527898931257744382605609302721708441559114997041316293854117369152283592014483785958816700996352774546091802500181920305290839551328382375491123774218082504820740348095239499213185068473179127490565970639619603501438175258142708538441034497360659095533331105218274518715586248245088829702861151393418209815430716090504178109547799897648523806060273063974728197709872009809493876025018162329377037150085)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11240599273716636049993955770441464478222007369,1393962079372332403514209917933748642331782,1393962079372332403514209918083283566214630,1393962079372332403514209918107472822025704,1393962079372332403514209918114069891792368,231612340956609287999588142105232352707283824757680500838583047777297932008959]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 461568576042911688720853273711445377994424000607143229306406049831225660357272926192710236528885397214790773090276798944995288177973512210352228676248050534604758038898980490234069024775017774725344848564101236595663659623120914846669853816307100676364179357881070606098110413384881974608834387862767750357406104594650497840991995573627367648949126741419791116452832653434282531467626569607848323054999529904204717072136870280615209354431955163599674973387320604751148825159752458053774788715376472307258828003916168206078250735397928801190985418979008785889033120167570039983243421152483029859779710040743796251299223163125836195316552887247145119401225837049530762996776825459066287878602394250885783663260273700921641551268863202755600907697893534548750498858427703568643760122410464546679419149646123367113240067145979878175707028210882526781291562255997460065415841116353990683251723014787720780004912207022318051508581761441107808004578151978271052495010977870851488088343349482795949065887179217599753589888901130826521426490141172738519042292746151132052517574863294679633887806373424290966260287488586561204828489532446724952783087659296342577829155893416341413213237460496993993669246039734100639289699500825837367611248755339211598345789127936508533262139602085487118404389756112841461160562452700069291870213931937728111022231589409382919211550228839854836187549448790087461998151469378820314812564750669183394329160990794498315203221941144061826735125086001477853148005951112732648030775923963109330705165249639254386592306699221603981479711395556819112188445148274118352779584702559768293151081436840591630394545627721316026177319624270993106023300351504740850040139778047775426757772147614290606295319961637216675892741418928578352470214530165707900588906571754511386315979207670147201630230742858850169903842029380216298917618045568921875488850599588625355458247000317577655825975284898138001112509921415515431907623144512111807847027553825074849895271885917470409035773257101582192106177851007084165782182360383033031378115348049215498410016398585206645374548863101081964461512324864050956155203086118684829586909937043682250399931054291537155383284773926673657184350248476093454240446880066605606609786870280520692778122658324746047677668242102325774989846733813954201094617615113242263932941544052843641999932226570109498978033280099062967555281731691268986743001510833724934325661932161916639674466893247443815585641063752873408940599141442532748991182539869742505096378848494665038994380654723025765782883409433387143997780929020758214128476557601968898493539286085013199615900916582951813586249171810790667979010662889216864725895177301123831587984688276891161702004517518231003337616253486900446416295656686097422311662488572339381654863688036133861256070447447331489533181859781421)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [170161386642130420350855702872772066857,170156762153704373782689382865116085802,11419027010053293916387668678545784853836873260,93547390191392384830706198517245854647343914434096,5709671412661667801437751461716731398862978612,3723869935610359491758892269109,9220421113397474433061034699482293285227196666919255195193,166172080042206384599042372281566510650,14006555826428095419675884380261888324557979195,7493747369409538985392363754530598204315287134,20527828966655760672804066276163226,93544669266356583763047775761163408202112947207841,170156762153704373782689382865116085940,170155869589003507994645992557878984373,18580846423115005487746970186694326,33649887875509037317815,7356541377695819738980985775755103691623070767422282809023,1393924195968804341338798787228674592882615,76536702034322132776441204961062795496743430244925993045475278,421287737650459800068853650848795123218114130910479780285699604448,156867727846904409283745762516837613537,766317930629993134187049965200995071824039840864026597,6277775265501359892605505557630230889388400246413929496568,205410039648548788583086689569546848190462306495081327161429362093886248140634054209060863]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 16009340999081336043760167745753025452291028645294124779252895753830506080098427300317906445843540729710529162426908241995568044255591109896751124291681926127976322955411732541462372233797211187698956272904789909493321409918532766067623961606292845245288996951808297384044509230905134074237512500345316215393374327380269620344372430845674775018097224036642491535938885440468304120959995985249027358608103673172062188529487603586567379927849889359669281852122792564879613616466211512821998661897185096360656061809956621021237038108474914291323708826125899697640053857383000229200298398870776643649572513473981069504995753511203880995004658638573320208933737547510282989031967634489437926742783360195889826671066890991407410981823678240629043674736590186538320631176969551466805825262805554271539857403992743581388953263068116373994306927405376944861038021150479091109263558538309207983677228054072677643710908012191432399008116759062824420170947653055184417082145226248108044124788857870757263933596036505054135787440188011137664393867349428327544973381576873328865611850294468845762793189875884993964610904908780568004308123812438085188314608213554667438424869837199604779237225543736648532772490294345954394364120067135860375710889702635981369723948392442364699936544886707702399605408730275236774957862187044218272626336009560177335235635481273586186632489710563389066649006584098439395772229968238969204617887324894145147226058545428573374157794192007664310374232393842765122992275830419342314744215471036848741711095828370200287354628978622610377523134700249490924178574786490865829450969894918851804432787449152884147367487721325648593793091023186649999978654680003856890628300696382617173858245943288497646861993003134354269853218344030962907825788169849926958430691533344118134146614351482778867795342266706830875190662291920455427240465364487692629030168804163675500596070540312692142189635755652578398367666612669239588392800287445815901213779329860031353928906842958499571210537028714947091147845220457295871458305971042895996695902324162391143280034497973979164055272813266145021186212716750175196830873182416290319131930433846576340348891905533381815995961943340592663834550775501891398039968935984845209585409889713731022751247014072112733330634186966536988327161616672719914944055701757095021447392747113175301861641141982296140156455332620998227998708145413716951220937999973122312684697324359809475970578803397732912394467357798044012296610965081704060093853622061597789741465814058260886021652833746566084658734879127527220285940078288116786450319812946449561155566252339378337849324891537116859275695246498690661758368301483792844367640863527648338978964572198562958234428534751248049913020972733059509668063550219414899529987317106549627630522699747047686720101256974827506918644999296907092455489894455242568)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [11419353687771759254634653891117739010866561049,20771693301654273454526434488107169,11419310162205418753477885613191467042149253459,170156762153704373782725493025995506004,3723874771756359779454902059350,28272141490852386260281893384077296983406683706022728588632680997923373406,10142403264407829938674408676049248,109622837559363796483105610109008236492522586915175,152213887982532317810290949103293841774,11419364576808230901330455038728380229736481135,170156762153704373782689217937029415280,30108059020745252454769,3070218249840036750417498554834,11419027010053293985725613193532636575340708311,5149771109198750432951245445603988045577641716103200586946726038094300,11419027010053293916387668678329612071723090400,421287737650459802261507520260716893931936802861200523672618811903]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1458151983842144727530126090874261408345953837527807252284512696899091923820972549515850220642896770871802570122703558379722892232788487750172507273781331700823731656131232076423895419387568068400022589696360962071966757570389718856536909413133195160866856633520536829445570159798691258668544912779879279050824997566036587210784737609233304520969877083006295293151800725778041998305225739753354354790457231690149841521711869123607452591449353733586166740381347039222097938118767624809572522581660264079742891953908469575451582305581841923729268867181690126929958081526114873674904331007798970879832844092627379354741072040299866425751666868089782945745012783999733025856946874728789598037843064462910806257543404060990120476977813033137412348352068638813491654018657702272093216945736926829327863394004500103019069623030504747225813956579881887371125113937242466655695250956945000858410464086848186429632825045177281374912041279128390084437877606681104266816455674843431627852120346905573062723677371642027976167163387679593033368974572875266025819019553392575776965363785779245092845973227309001659148930793537608777665433528110382168944742558518183131614902445945827898231119556788103223913770376615289506058462217949437456577729436551091978484562787025479602155245145343505934855076273872295615265889712013145811656549619349239936771591627939312771630841499263091214730031136798857485186231150137411185084908581266425903623813256051704044149523256645626447080105663525581513364455840170546465402133051394920849137119069148633164172591285348279387738415725481178794348797401692135243742749719216268677464525743803370775982172897734683978976160856864103647268929501834289745290460257506970758028040750297815602882071152734565645506630445878986484162666666051755331017112034815412876019193331874842574667516763516649724487355584964283392676645323797551940423635506953670425613647038643889035927238770690353213016240874794310775621055004418492759868769798161478878640786019262517553078222821435583554702771456552644747864163097341193710621169844847697924161850042549335311945240787570669704648255698997968430112917049879985049530069243302695512208272884578748557827362681357349203060041391494642503706487299621734062148757519036351866257981287651068148737288127688709787480263916900407415448234831557125305513799382548343149465170609382597408693868069941880872354964521672007638761628855541728579400842783757685626244716772171839465634136729489477509038922411206688176153991603807744073415461169253895048395686399219509984655320925819450172306761351610241384731338179353583719148785709810504486965256084658286773733217474110701690728655280152129942121284791879960192254593820902762331810935615613757842909159520601393398375829762985958000800390150834873103186573662938119083578086677857422539320606277632020605925973621506450228430966418625515942894108142738980188042233921912615522752527386345786987143892653)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1393924195563146230027790433665502445584914,1393924195563146230027790433669900492096020,18580549281233080221712042777920024,19797899952563492664886775977886233,18580866232573486287544573828022810,3169277632975053047279622996507,37044431161999783903773,36454927985175495459358,36454639754799343747615,230932431028417650748572192,288967363497640644595434017,272041222350241805456654882,288959099356295622716310051,288967953793451003301085732,2535588957566367664831682855461,20771663611648758923692090062029350,170160494612305497223157470698293969451,64283799446847331925433742675380397987302929552863099153039916,11419027010053293916387659232695904416726008365,11419027010053293916387662479178724209955947054,11419027010053293916387668382317011365868618287,11419027010053293916387659232371612254984782386,41634785152987513332488610678006205970987236918805495867784455044472128051,64283799446847331925433742675380397987303519866703249530962485,421287737650459800068764289976981694447492101274339636678620922423,64283799446847331925433742675380081068608243397432980691272249,7601944200625438730591588141678135122687966542244561044027,28272141490852386260281893384121871247888400591077782340592256616015643196,11419027010053293975822092879249603172240736830,3451189146832566682163317063485998166919761194582852610917075316949567,28272141490852386260281893384211123237987154794103083012342948824869782088,75530207811355952999719815619750107627414571405373385736995408,35049241881443712250993904023487057,93544669266356583763047810829162734899622835405659,93544669266356583763047810826948278894465324958619,170156762153704373782689382865116087196,28272141490852386260281902518640963493704512211887320602915391090703221759]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 6511856783082140234398273594713625657315801160384569037086156291309070127721175005889051560617276003148189350589066027828307536717446710692970500699578042075701628559802898896822284829585832431260204489016171267411951635293994439864570480237400386609227936025395752441631577208375662016935883180674750615880177503286472549610650556322878697989203381618907585569940552424336069762090051970491103040971695299450059444259970387331155494065178366555425853962582560550085776983855650741625977365677857090775217865969500563444282559300711145475024844014118434620177063150693409036400065812343065587450981240437646737982019642328841803567878563648976728548154870868711180807141681653242983237258823090156849139748176776572406151859645793697204313705595166477017674412344879882546077872739206780212538345615492228752040399787199270772391166712381763204887635340422643415220973057110084863939732832291648715712469254361616677002246500254854970685143089737217130352855296900869415682310878754131021523379311610729080941544516834438841883777016215142545838360055479985471144154783211716480130686196299166972153212395510385723796524707328489410106946169715696167540239681117975022932740133701209322995222493144669078827436085366901576687400233249537987133294380245065518277920329985696678798439358431677839073386633943849232200283265753799652830953178587603878905684279699582021477695111260615863051498518249719112389462166599811917905863019014400856547817193944107456154116713642136168322864555625068035806898510969822590345646443219720328127021411746026962856484609145612380959130231698400867900246266746680453978142528931856927063488037590432344793252116006839059669884186500804032301725968522746466017153476915087933865384660076668831372531666799640547801756409435770430559682428576818330278151250949635918178917043924653767501360805749755892660668715019995013175019371142179838688796748187690366673121443657139538355249510288373104830778032540143715582890231000004049417698446490400813298520682641028605800952790088804225876348929713304080156928826781128479344183411846692155061264174989699096727130652136515485878482461085552741088405558403491276599375824236580072273439117489715964762993331188624944238650720205225023502776821251407365099110287723430952338557169465175779262830493066913650873728002082788609705892775983451002790978037099025853954094382887027562954963539798616304146177779139088654992989500109109252086948693355417803288143769998728479531052741608720736715476393504804443151836516829620195424513217447767152315321534025889303956211051714460696968799781239582026720271475799063462035216006024496194968099308490609976910706042020229177419871831304157835022561110381817969282431629183147811995425822350788904052398870163668942076010772608131146570783736109638977750595423596167387706971640079708624852222901149467046703021475047314133033840472311677729093472943034301274533774804276384410899835313310613972740918077860436471450992567615876641325193973505947511645101161169)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771089130090865940269679923971509]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 438 s26 17408 (Replay.Compact.unpack 438 17408 805109417539642992814624259478337593248583550129869156385562663607557962284093627492208120336193148310091964310307299110846922351928620554435648285415712495336968635332487950583023155686632606225205102581902901446748204879454370020032506443199201422351881690739839998227115299116338451142027361848661278176456545710286205367096335725816404315407318334599452523999922541423660318484431836995919770891928507335203655483869127132816761552298375942705769383144999895498784070293357017369216010235788359110189903973357679152347509748709326359629833552995463549530438006830035663383016846975569475324278699754295185661790267726305192212308422429031350509930684902937585997769856343386721912068739432722261913076654655208765574751552913834267819142634777694924437576470850004092335151144590758703914243439464821204938377394143670547341018733281291302640262142668579956889193605440959448411561922081126658911105303548891316189096346065698527200128257716862983048910281668256770302659756305283045560211971935007058568459589233117238828729700182311850329093734030696253308347896432349065473208945437199053304735395211871871583130766226119025421071885623256578450441586580679733061226031479492526331107113804621586619925773836279710103492487754195240699597738058825874220280955470639296401965934087461361529092693332980960591682351319827891264219242781844441131449570721430629776736414165685156053583665451644325295321374075561839179248277696690634402625154908984243314162702310511303799272254911534733160869300182236939218261008843439404260640490808161684990937308653958201364358175746877183836232383196905708647040888747747055249207970265580494385542863520152589980601511309247597378196744528842452331076031931594629306290028782945726186059015891585468267513522605719934770668171369801152322620248169928769894593469399992944205945339332745941809707090341043256463432094851412257055499447224353793395187930929569440418677735613503102720392542724919591320700219175677096358467210564960644972387377018373542341428312084441257962120043429526506465269087737477800151611549126688215252252457020589246236247483717014903140325186872720636112476967879613063392921182727329110231645384828570264277738851782693064346672038469335569455826148247383637558392882270418936143860256987334524207316018786854668809669341743030908467930778774010038889850009697288928648029432806454506496653817944028117892693366209995617052907111490172660540438305373036958844513749072)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282091646890811633434095929910090119640332769872052224 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17845
  rw [show get s27 17845 = 115792089237316195429857282091646890811633434095929910090119640332769872052224 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have bit7 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857282091646890811633434095929910090119640332769872052224 : Nat).testBit i → i=40 ∨ i=45 ∨ i=157 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282091646890811633434095929910090119640332769872052224 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282091646890811633434095929910090119640332769872052224 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282091646890811633434095929910090119640332769872052224 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=157 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
