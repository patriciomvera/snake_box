import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117659824472116) (lf 548883) (lf 548883)) (lf 12684992683) (lf 114912455614601) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 16040714443) (lf 141304291885304)) (node (lf 6241361941) (lf 104466222637210) (lf 52233044189267) (lf 3424567)) (node (lf 56627600613411) (lf 1597507) (lf 15503777959) (lf 3342701))) (node (node (node (lf 1417373) (lf 136351656640566) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 1663051) (lf 1153051262549885104)) (node (lf 118209782210711) (lf 31339772813353) (lf 6107586627) (lf 3195149)) (node (lf 4228112411) (lf 8389107765) (lf 51133398294605) (lf 3227973)) (node (lf 819750800968704162) (lf 5704818755) (lf 1630363545496281162) (lf 3473785))) (node (node (node (lf 3422740499) (lf 1638472) (lf 3422740499) (lf 3422740499)) (lf 1369121227842879528) (lf 1053955576194228418) (lf 140754200232120)) (node (lf 119309428007063) (lf 8120639529) (lf 990910679573102740) (lf 3490073)) (node (lf 10805821592) (lf 1135011022027194524) (lf 1135028616763703500) (lf 3473749)) (node (lf 128105521160357) (lf 47834058006599) (lf 8389500973) (lf 3473791))) (node (node (node (lf 10182836931263069331474) (lf 128657222615126) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 33538661834789) (lf 14832738501) (lf 139104060407996)) (node (lf 102815008776339) (lf 1116994424628641944) (lf 14430027926) (lf 3457321)) (node (lf 2751766563) (lf 140200551866551) (lf 1892515) (lf 3375461)) (node (lf 129205167055019) (lf 963883583378350274) (lf 69826438291535) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 119311039013061) (lf 16040960177)) (node (node (lf 47832447049751) (lf 139653681234026) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835849238) (lf 184723389923404) (lf 3219847)) (node (lf 14832345243) (lf 1548349) (lf 52232909905947) (lf 3391803)) (node (lf 56628540137507) (lf 5570617411) (lf 15638257833) (lf 3482023))) (node (node (node (lf 385055) (lf 116560715481146) (lf 385055) (lf 385055)) (lf 12819243183) (lf 12175256455500821782594) (lf 3080313)) (node (lf 963870386419859607) (lf 3825655833) (lf 51132995625029) (lf 3326221)) (node (lf 6375858207) (lf 68723570810909) (lf 68725718605853) (lf 3424585)) (node (lf 26940786663461) (lf 5704884293) (lf 15906726059) (lf 3219847))) (node (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (lf 97318457409704) (lf 7315497035) (lf 68726792364093)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 990910679573102740) (lf 3244315)) (node (lf 2885984291) (lf 4228309039) (lf 1135028616360984732) (lf 3424599)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 15906726061) (lf 100065759117336))) (node (node (node (lf 99516339626131) (lf 1785946) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782356) (lf 1695823) (lf 210015244632126)) (node (lf 837756402579759250) (lf 94902964506261946789871642) (lf 136903762043081) (lf 3244331)) (node (lf 3557105701) (lf 140200551833759) (lf 23891640388) (lf 3506533)) (node (lf 1417261) (lf 1646665) (lf 16040943847) (lf 117659019165736)))) (node (node (node (node (lf 145140366901257) (lf 102266795671606) (lf 145140366901257) (lf 145140366901257)) (lf 8707709976289488486564) (lf 128106595131529) (lf 17248919785)) (node (lf 87421443301523) (lf 105015642742935) (lf 114912791199944) (lf 3416479)) (node (lf 12684861589) (lf 8389107771) (lf 12765570287405265141786) (lf 3375425)) (node (lf 100616656707747) (lf 1614019) (lf 16712016073) (lf 3473779))) (node (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 129206509478091) (lf 25233924152)) (node (lf 13745439023113) (lf 66524279136281) (lf 1531274456545771588) (lf 3260687)) (node (lf 10671579287) (lf 139100906021037) (lf 12839492372788972978204) (lf 3195211)) (node (lf 10920724719606218145800) (lf 117111747289283) (lf 1071986469458493610) (lf 3441021))) (node (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 7315628109) (lf 1711436585126035516)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 1540282755446358086) (lf 3178789)) (node (lf 11208532131) (lf 8523341855) (lf 69825364451407) (lf 3359067)) (node (lf 58827831861283) (lf 113812943986883) (lf 16980484269) (lf 117657945423896))) (node (node (node (lf 117108525703317) (lf 139652607492186) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 7449731147) (lf 17181958382)) (node (lf 1286173) (lf 11584825526706189451290) (lf 119311307448473) (lf 3375413)) (node (lf 99517145063587) (lf 1144019321196232862) (lf 195720318058532) (lf 3424615)) (node (lf 3288703013) (lf 1477224663142154248) (lf 17114718439) (lf 128654135607336)))) (node (node (node (node (lf 13423149193) (lf 119858981978166) (lf 13423149193) (lf 13423149193)) (lf 7449485359) (lf 8560226109437932765320) (lf 1153052362330144944)) (node (lf 118208171548823) (lf 855785096552431766) (lf 5704933395) (lf 3547567)) (node (lf 2214846491) (lf 68723570860077) (lf 120960977551514) (lf 3547567)) (node (lf 127005875314855) (lf 1613893) (lf 1117020816129196200) (lf 3375481))) (node (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 129206509461699) (lf 141303956054201)) (node (lf 10330428900450345582600) (lf 31339638497305) (lf 121510599237781) (lf 3277077)) (node (lf 2214846489) (lf 851282596235411612) (lf 139103053766861) (lf 3227987)) (node (lf 101716168335497) (lf 116561655931074) (lf 7315742765) (lf 3359103))) (node (node (node (lf 29139004497941) (lf 139652204838996) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 15906480331) (lf 139104127525053)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 119311441649815) (lf 3309863)) (node (lf 1368227) (lf 69823216672815) (lf 12913148743045081579550) (lf 3277149)) (node (lf 129204361732267) (lf 127008023060679) (lf 61030076833871) (lf 136349643374616))) (node (node (node (lf 954848893111279762) (lf 2064508) (lf 954848893111279762) (lf 954848893111279762)) (lf 101167217803412) (lf 14027448523) (lf 141304359002361)) (node (lf 2214830101) (lf 103916399583387) (lf 1117012018962530456) (lf 3506485)) (node (lf 98967322140834) (lf 1441185969646010416) (lf 196819494158374) (lf 3391851)) (node (lf 7315234853) (lf 128106595147973) (lf 17114718383) (lf 100067638165556))))) (node (node (node (node (node (lf 548899) (lf 119858847760436) (lf 548899) (lf 548899)) (lf 15906218155) (lf 128107668906183) (lf 9372022478413690945710)) (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835947558) (lf 16040714439) (lf 3162371)) (node (lf 6241624093) (lf 855787295844155546) (lf 52233044189211) (lf 3473719)) (node (lf 30239724216359) (lf 4765294659) (lf 1071984270166769830) (lf 3162479))) (node (node (node (lf 1679517) (lf 138550679928886) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 58829979623499) (lf 679987)) (node (lf 819742003801809042) (lf 31339772813337) (lf 6107586579) (lf 3244301)) (node (lf 6375596059) (lf 8389107757) (lf 68725718605909) (lf 3227975)) (node (lf 1035923583082487970) (lf 46734412161093) (lf 1630363545496281130) (lf 3506553))) (node (node (node (lf 5570224147) (lf 126457259802696) (lf 5570224147) (lf 5570224147)) (lf 11879702701) (lf 1679437) (lf 136904768684216)) (node (lf 119307280490633) (lf 8120639513) (lf 120960776315028) (lf 3522841)) (node (lf 10805805208) (lf 1564735) (lf 995415378645057692) (lf 3490133)) (node (lf 6789194545579406164104) (lf 56630151028807) (lf 13429788191944845393964) (lf 3539327))) (node (node (node (lf 10182981046451145187346) (lf 136353804124246) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 33538661834773) (lf 15906480325) (lf 2089087)) (node (lf 120407194820755) (lf 1116994424494424216) (lf 119311441764553) (lf 3522857)) (node (lf 3557072931) (lf 140200551866543) (lf 1925315) (lf 3391845)) (node (lf 129205167022243) (lf 1035941177416278210) (lf 69826438291503) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 136351522422836) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 128107132035269) (lf 17248936169)) (node (node (lf 10256632915856673923090) (lf 138555109113976) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 105015777091751) (lf 14027448525) (lf 3227907)) (node (lf 10805813397) (lf 4094124085) (lf 12765570287955625001034) (lf 3440955)) (node (lf 56628540203047) (lf 11880072519325024026691) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 647199) (lf 117660227125306) (lf 647199) (lf 647199)) (lf 16040468655) (lf 12175328513094859710530) (lf 25233924152)) (node (lf 963870386419851410) (lf 8120639543) (lf 51132995624981) (lf 3162383)) (node (lf 10805829787) (lf 103916399665325) (lf 68725718556749) (lf 3457353)) (node (lf 22542605918217) (lf 11953868503918762827842) (lf 16040943819) (lf 3375485))) (node (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 5436448837) (lf 208915598770268)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 1761367) (lf 3277083)) (node (lf 3422855203) (lf 4228309023) (lf 52232909938767) (lf 3473751)) (node (lf 8560118009301034123400) (lf 12027664488512367419458) (lf 139104127639757) (lf 102264782405656))) (node (node (node (lf 117108525670547) (lf 126458467762266) (lf 117108525670547) (lf 117108525670547)) (lf 11363446580124630417428) (lf 5436465223) (lf 210015244501054)) (node (lf 981871590655615122) (lf 11584834534455804051498) (lf 119311441666201) (lf 3309867)) (node (lf 3557138469) (lf 860289795624386718) (lf 23891640356) (lf 3539301)) (node (lf 3288703019) (lf 40136939708425) (lf 17114718443) (lf 119858042454056)))) (node (node (node (node (lf 110512261243017) (lf 109963377180726) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 128107668971721) (lf 17248886993)) (node (lf 100615582834835) (lf 104465954168998) (lf 5839167571) (lf 3449251)) (node (lf 14832345237) (lf 33539064504365) (lf 121510733373595) (lf 3408193)) (node (lf 127004935774371) (lf 13624729795) (lf 16712016041) (lf 3506547))) (node (node (node (lf 1695919) (lf 128655343566906) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 120410282221763) (lf 25233924152)) (node (lf 10330428900450345598996) (lf 3825639465) (lf 1531274456545771540) (lf 3293455)) (node (lf 12819095707) (lf 139100906021021) (lf 121510733455565) (lf 3342667)) (node (lf 10920724719606218129416) (lf 117111747322053) (lf 1941613) (lf 3473789))) (node (node (node (lf 29138736029715) (lf 128657088397396) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 14027432139) (lf 1711436585126035516)) (node (lf 1269787) (lf 101716973658265) (lf 1540282755446358038) (lf 3227941)) (node (lf 11476967587) (lf 69823216705591) (lf 69825364451359) (lf 3391835)) (node (lf 10994520702001000833058) (lf 118210990497987) (lf 1135037413930401964) (lf 119856968712216))) (node (node (node (lf 117110136316053) (lf 1884262) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 6375989319) (lf 140754603065534)) (node (lf 2214830107) (lf 11584834533905444192282) (lf 136903762026649) (lf 3391797)) (node (lf 99517413499043) (lf 1144019320927797406) (lf 1892455) (lf 3457383)) (node (lf 4094042157) (lf 1477224663142137864) (lf 16040911055) (lf 136350717116456)))) (node (node (node (node (lf 368669) (lf 1490998) (lf 368669) (lf 368669)) (lf 3154468903) (lf 8560262138234951729288) (lf 1071986469257216176)) (node (lf 118209782161559) (lf 104465886920854) (lf 6107619411) (lf 3383707)) (node (lf 4228128799) (lf 68723570860061) (lf 120960977551514) (lf 3457347)) (node (lf 100617059360931) (lf 4899512387) (lf 1925227) (lf 3408249))) (node (node (node (lf 3422724115) (lf 116561655005256) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 129207314800843) (lf 136904835801273)) (node (lf 101715094462613) (lf 66524279119913) (lf 119311307415701) (lf 3227927)) (node (lf 2214830105) (lf 1135011022429913260) (lf 139103053766813) (lf 3375445)) (node (lf 101716705222821) (lf 116561924366530) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 14027432133) (lf 140754468831452)) (node (lf 102814874558611) (lf 833265998702641304) (lf 14497276102) (lf 3375401)) (node (lf 1400995) (lf 69823216672799) (lf 12913288357382577569822) (lf 3318163)) (node (lf 102815948431523) (lf 118211393151171) (lf 61030076833839) (lf 138548666662936))) (node (node (node (lf 954862087519248530) (lf 2080894) (lf 954862087519248530) (lf 954862087519248530)) (lf 103366241058964) (lf 14027448519) (lf 17249067261)) (node (lf 4093911069) (lf 105015911211163) (lf 1117012018962432152) (lf 3522869)) (node (lf 98967590576290) (lf 1441185969646010400) (lf 15638257863) (lf 3457387)) (node (lf 7315365933) (lf 110514274869385) (lf 140203773485263) (lf 102266661453876))))) (node (node (node (node (node (lf 141841429446674) (lf 1474612) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 119310502125705) (lf 16040960233)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947542) (lf 1071971074416656582) (lf 3187075)) (node (lf 10537361557) (lf 103366643761306) (lf 51133398278219) (lf 3522871)) (node (lf 56628003282983) (lf 5033730115) (lf 16712016103) (lf 3285391))) (node (node (node (lf 1679533) (lf 139650191573046) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 58829979639883) (lf 24830951474)) (node (lf 963857191877664914) (lf 66524279136309) (lf 102157552558725185994768402) (lf 3260685)) (node (lf 4228112407) (lf 8389107741) (lf 51133398294557) (lf 3342663)) (node (lf 1035927981531652258) (lf 5167980613) (lf 1630362445917274154) (lf 3539321))) (node (node (node (lf 3422773267) (lf 128656283091016) (lf 3422773267) (lf 3422773267)) (lf 11879702697) (lf 5167996997) (lf 1153058409375531192)) (node (lf 119309428007061) (lf 66524279021593) (lf 118761551593620) (lf 3162395)) (node (lf 1335331) (lf 4228341815) (lf 1135028616763703452) (lf 3359063)) (node (lf 8560118009301034123428) (lf 56630687899719) (lf 16980484331) (lf 92369177608216))) (node (node (node (lf 99516071190675) (lf 138552827412566) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 15906611405) (lf 69826438225983)) (node (lf 120409073901723) (lf 1531963) (lf 136903762043093) (lf 3162411)) (node (lf 29140078370853) (lf 140200551866527) (lf 1925283) (lf 3424613)) (node (lf 837765199746654370) (lf 1035945575462789314) (lf 13503516619794991923246) (lf 109962437656616)))) (node (node (node (node (lf 13020446866) (lf 138550545711156) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 114912455598217) (lf 17248936145)) (node (node (lf 10256777031044749778962) (lf 139654620758136) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 105015777091735) (lf 14027448521) (lf 3293443)) (node (lf 12684894365) (lf 4094124077) (lf 12765570287955625000986) (lf 3522875)) (node (lf 10846928735012546469922) (lf 13356277955) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 148439304618014) (lf 119859250413626) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 12175328519692063703115) (lf 25233924152)) (node (lf 1253401) (lf 31339772715033) (lf 46734814781461) (lf 3211535)) (node (lf 10805829783) (lf 103916399665309) (lf 68725718556701) (lf 3490121)) (node (lf 10920724719606218145828) (lf 112713432342723) (lf 16040943787) (lf 3391869))) (node (node (node (lf 10403111059) (lf 119860995244116) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 6241755205) (lf 208915598770236)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 52232641470535) (lf 3178785)) (node (lf 2886000675) (lf 8523341879) (lf 69825364451415) (lf 3490135)) (node (lf 8560118009301034107016) (lf 12027736546106405347394) (lf 139104127639725) (lf 109961363914776))) (node (node (node (lf 117110136283283) (lf 136354072559706) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 5302214727) (lf 1720444884026638398)) (node (lf 981886983952629915) (lf 11584834534455804051482) (lf 136903762043033) (lf 3309873)) (node (lf 10773132750418941878306) (lf 1144019321196298414) (lf 23891312676) (lf 3359079)) (node (lf 3020251173) (lf 1477224663142154308) (lf 16040943823) (lf 1376296)))) (node (node (node (node (lf 11275534473) (lf 116560447045686) (lf 11275534473) (lf 11275534473)) (lf 3288719399) (lf 119311039013001) (lf 17248886961)) (node (lf 118207768879251) (lf 104465954168982) (lf 6107603027) (lf 3482023)) (node (lf 14832607389) (lf 33539064504349) (lf 14765744330) (lf 3440961)) (node (lf 100617059377319) (lf 1630403) (lf 15638012073) (lf 3539315))) (node (node (node (lf 13825851550) (lf 136351925076026) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 129207314784459) (lf 141303956185305)) (node (lf 10330428896601853558792) (lf 3825639449) (lf 1531270608053633044) (lf 3326223)) (node (lf 12819095703) (lf 139100905971885) (lf 139103053766869) (lf 3178833)) (node (lf 101716168335525) (lf 954875284611965122) (lf 8389501035) (lf 3506557))) (node (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 13758980293) (lf 141304224653533)) (node (lf 50031738724379) (lf 136901614280873) (lf 1540278906820018198) (lf 3309861)) (node (lf 1351843) (lf 69823216705583) (lf 69825364418639) (lf 3490139)) (node (lf 10994736874783114616866) (lf 118211393167559) (lf 1957999) (lf 1245208))) (node (node (node (lf 117110136348821) (lf 1917034) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 7449731143) (lf 17181958334)) (node (lf 1946378261) (lf 105016045559979) (lf 136903761928345) (lf 3424565)) (node (lf 99517413531813) (lf 4228358193) (lf 196819964190790) (lf 3539303)) (node (lf 7315267629) (lf 114912455614661) (lf 16040911023) (lf 138549740404776)))) (node (node (node (node (lf 630829) (lf 126456051843126) (lf 630829) (lf 630829)) (lf 4228243499) (lf 8560262142083443769480) (lf 1153052362329948336)) (node (lf 100615985488019) (lf 1515577) (lf 5839151171) (lf 3227913)) (node (lf 6375612447) (lf 4094074925) (lf 14698496154) (lf 3490115)) (node (lf 127005875298467) (lf 46734412128323) (lf 61030211084363) (lf 3424633))) (node (node (node (lf 5570207763) (lf 117661166649416) (lf 5570207763) (lf 5570207763)) (lf 3288719401) (lf 129207314768067) (lf 140754200363224)) (node (lf 119307280507029) (lf 66524279119897) (lf 121510330671253) (lf 3277079)) (node (lf 1297054836638056472) (lf 1135011022429913244) (lf 139103053717709) (lf 3391829)) (node (lf 97318121808009) (lf 1630279) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 46732801155093) (lf 1753174) (lf 46732801155093) (lf 46732801155093)) (lf 92484965266054652776169490) (lf 14832771277) (lf 140754468831420)) (node (lf 120407060603027) (lf 1116994424628740264) (lf 14497276054) (lf 3408169)) (node (lf 1351717) (lf 105015911309487) (lf 1925351) (lf 3342687)) (node (lf 129204227498147) (lf 127008023044291) (lf 69826438324303) (lf 139648178307096))) (node (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 16040730831) (lf 17249067257)) (node (lf 6241394717) (lf 855787295844155546) (lf 1117012018828214424) (lf 3359031)) (node (lf 1368103) (lf 1441185969377509408) (lf 16040911047) (lf 3178861)) (node (lf 11879686315) (lf 119311039013063) (lf 140203773485231) (lf 109963242962996))))) (node (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 128106595147913) (lf 17248936173)) (node (node (lf 47832446984211) (lf 138554169589866) (lf 47832446984211) (lf 47832446984211)) (lf 11437233557518980268054) (lf 1712209) (lf 3195139)) (node (lf 12684861595) (lf 104466155389082) (lf 51133398278171) (lf 3359035)) (node (lf 56628540153895) (lf 5033746499) (lf 15638257865) (lf 3309935))) (node (node (node (lf 13691617436) (lf 109963645616186) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 58829979607107) (lf 2039929)) (node (lf 963870386017198226) (lf 3825655849) (lf 1744981) (lf 3293453)) (node (lf 6375596055) (lf 68723570810925) (lf 68725718605901) (lf 3408201)) (node (lf 1384489) (lf 5704851525) (lf 1630363545428901930) (lf 3187075))) (node (node (node (lf 5570256915) (lf 138551887888456) (lf 5570256915) (lf 5570256915)) (lf 11879686313) (lf 6241755211) (lf 2072701)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 120960574849172) (lf 3195163)) (node (lf 2617548835) (lf 8523341883) (lf 1135028616763637916) (lf 3408215)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 15906726093) (lf 98966247473176))) (node (node (node (lf 117108257235091) (lf 139652339056726) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782372) (lf 8707854109071898132676) (lf 210015244632158)) (node (lf 120409073868947) (lf 34638576115739) (lf 119311441764505) (lf 3195179)) (node (lf 3020234789) (lf 140200551833775) (lf 128658297077922) (lf 3457381)) (node (lf 1053937981860438178) (lf 1035945575865442498) (lf 13503584176538449985582) (lf 116559507521576)))) (node (node (node (node (lf 40134926082057) (lf 139650057355316) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 128107668906181) (lf 17248936113)) (node (node (lf 10256777044239291965458) (lf 139654889193596) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 101717107859607) (lf 14027432137) (lf 3350935)) (node (lf 14832378013) (lf 4094124061) (lf 12765561280206010400794) (lf 3350935)) (node (lf 10847144907794660253730) (lf 13624713411) (lf 128108608430249) (lf 3424627))) (node (node (node (lf 1433759) (lf 1523770) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 120410416455883) (lf 25233924152)) (node (lf 18143619768341) (lf 66524279136297) (lf 51132995510293) (lf 3244303)) (node (lf 12819112095) (lf 139100906021045) (lf 12839352759550854397980) (lf 3162443)) (node (lf 10920724715757726105608) (lf 117111478853827) (lf 15772246187) (lf 3416479))) (node (node (node (lf 84672462880915) (lf 1736788) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 7315497029) (lf 208915598639164)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 52232641372183) (lf 3277089)) (node (lf 3422871587) (lf 8523341871) (lf 52232909938719) (lf 3539287)) (node (lf 1400875) (lf 12027736550504854519879) (lf 16980484301) (lf 116558433779736))) (node (node (node (lf 99516339658901) (lf 138553095848026) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 6375989323) (lf 141304358887615)) (node (lf 981886983818403986) (lf 11584834534455803985946) (lf 136903762026697) (lf 3195187)) (node (lf 95119098552483) (lf 1144019321196298398) (lf 195720318058532) (lf 3408231)) (node (lf 7315234859) (lf 1477220814650114056) (lf 16040943791) (lf 126455112319016)))) (node (node (node (node (lf 13423018121) (lf 117659958689846) (lf 13423018121) (lf 13423018121)) (lf 4228259887) (lf 8560262142083443769540) (lf 1153052362330144976)) (node (lf 100615985504407) (lf 101167352037526) (lf 5704933443) (lf 3514795)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 14765744282) (lf 3522881)) (node (lf 127005338443943) (lf 1663171) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 120410416439491) (lf 141303956185273)) (node (lf 10330428900450345598984) (lf 8120639541) (lf 121510599237829) (lf 3178773)) (node (lf 855771900802187414) (lf 139100905971869) (lf 121510733455517) (lf 3342673)) (node (lf 92919941079177) (lf 112163609419970) (lf 7315742797) (lf 3539325))) (node (node (node (lf 46732801122323) (lf 138552693194836) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 14832738507) (lf 141304224522429)) (node (lf 10404224882845128286226) (lf 136901614280857) (lf 1540282755446259734) (lf 3227943)) (node (lf 11476983971) (lf 69823216705567) (lf 69825364418591) (lf 3178845)) (node (lf 102816082665643) (lf 127007486189767) (lf 69826438324327) (lf 126454038577176))) (node (node (node (lf 810733705035423890) (lf 2031736) (lf 810733705035423890) (lf 810733705035423890)) (lf 103366442524820) (lf 7449862223) (lf 17114710206)) (node (lf 6241361947) (lf 105016045559963) (lf 977398781112287384) (lf 3473717)) (node (lf 94569275629730) (lf 4228259873) (lf 196819964190758) (lf 3359083)) (node (lf 4094009381) (lf 119310502125765) (lf 17114718415) (lf 139649252048936)))) (node (node (node (node (lf 147339658756124) (lf 128655075131446) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 8560262142083443753096) (lf 1153052362061512880)) (node (lf 118209782145171) (lf 3825655861) (lf 5839151123) (lf 3178765)) (node (lf 2080595991) (lf 4094074909) (lf 1810525) (lf 3195205)) (node (lf 127005875364007) (lf 5167947843) (lf 61030211084331) (lf 3449251))) (node (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 981897982156300482) (lf 140754200363192)) (node (lf 101715094462601) (lf 3825541145) (lf 120960776315076) (lf 3408153)) (node (lf 10805821596) (lf 1135011022429847708) (lf 139103053717661) (lf 3424597)) (node (lf 128104984289445) (lf 56629748359235) (lf 8389501005) (lf 3441023))) (node (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 15906513101) (lf 140754468700348)) (node (lf 120409073885339) (lf 1116994424628740248) (lf 118761685827734) (lf 3424553)) (node (lf 29139809902627) (lf 105015911309471) (lf 1892547) (lf 3514795)) (node (lf 129205167038635) (lf 127008023109831) (lf 69826438324271) (lf 98967321215016))) (node (node (node (lf 30238247673875) (lf 136354877866086) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 13893198023) (lf 17249050873)) (node (lf 4093878293) (lf 104466222637226) (lf 1794139) (lf 3408183)) (node (lf 30239321546787) (lf 1441184869865881632) (lf 16040911015) (lf 3309933)) (node (lf 11611234469) (lf 128107132035271) (lf 140203773452495) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224615582b70ff1 0x1f82449c29d04ea 0xaac31848958582 0x225e03984c48c63) (w 0x1e6244cc09b09bd 0x1894315878b0f76 0x227634987b09137 0x1ab4016489f8c96)) (q (w 0x1a1c3d486ac9143 0x62c451c005005a 0xe9c42048a58312 0x22a61ec84da914f) (w 0x19a2455c3210c99 0x10ec28a48ad86a6 0x17342e58026915f 0x22c63d387348b97))) (q (q (w 0x22ce34d87990c51 0x15aa458c8b10d55 0x22de2d988b582ba 0x1e6445cc7bb0df9) (w 0x22f631782831177 0x7c34187a70d3d 0x12460c005117f 0x1a2435046838d06)) (q (w 0x1a863568689803e 0x9a461c3330b95 0x5ac45f48c58a72 0x1a6c39d48bf800a) (w 0x1a4439e84b2918f 0x232e453884e9193 0xa0a463c8c70e89 0x21414248cd830e)))) (q (q (q (w 0x234634a8766919f 0x39c28b48d38ad2 0x235e08a830091ab 0x12ca46cc3650ced) (w 0x1e243b948db80a2 0x201246fc70311bb 0x2292470c7d500ba 0x1e6a043c089010e)) (q (w 0x23963b188e38f5e 0x17dc473c67b0ce1 0x23ae1cc856c91d3 0xd94476c3630069) (w 0x116622c865a91df 0x19c236dc7bb0db5 0x1eec3bb48f18cfa 0x22ac2d087778f56))) (q (q (w 0x16d42d048f38b6a 0x23de27284dc91eb 0x189222cc45708b1 0xe9c2b648f9892a) (w 0x23f63dd876c91f7 0x61c13585790de2 0x99a47fc24b0542 0x137a480c24d062e)) (q (w 0xa5a481c3d909d2 0x238c37949058596 0x1342483c62f11c7 0x152e24d854b0792) (w 0x1efa391c7970e45 0x242e3a489098f3e 0xf2426884770ae9 0x1cb634b872c921b))))) (q (q (q (q (w 0x160a487c7630ad9 0x18ca488c5870be2 0x245634d89138f32 0xbac383c69b0e0d) (w 0x1b5e3cb86d6922f 0x243e3cd8691121d 0x23f43cc49198c5e 0x1eec3dc491b8aea)) (q (w 0x19a448fc799123b 0x234437b49218c66 0x190a491c56d0def 0x1ebc39e492585aa) (w 0x24a63af86f8924f 0x24ae3b387890e81 0x1a5c3a1492d896a 0x24be16382968d2f))) (q (q (w 0x18b2498c91f0c59 0x1cf434889338f36 0x1bee34c86fa926b 0x1bf249bc90704cd) (w 0x1a443b74915922a 0x24ee45c86f09273 0x190249ec4e90c79 0x1394321493f89ca)) (q (w 0x250e3d787ac9283 0x251e32789458f36 0xf7427049498c66 0x25362f886729297) (w 0x1e2a4a7c43b0a39 0x254631286f10f76 0x193a370c6950dc1 0xb2c14a49538622)))) (q (q (q (w 0x255e24984b492ab 0x25663d088dd0aed 0x19aa4adc32f0601 0x199a4aec69b0f72) (w 0x19aa4afc4d108ea 0x1bc24b0c62d123e 0x1ea4363495d92ba 0xb406c86ad0d8f)) (q (w 0x19ac23b86688d5b 0x25962cb892492c7 0x259e349879d0c55 0x25a63ce879f0e29) (w 0x1e72362c7a70d89 0x1eec388496b8d26 0xecc25f47118dfa 0x25be2c8863c92db))) (q (q (w 0x1b02484c9090cd1 0x25c63d186c18ebe 0x1d8a4b9c5d1004d 0x24c433349758f5e) (w 0x1bce3d786f292ef 0x18f24bcc2cb0c81 0x8cc01a497b8b0a 0x24be0cc892e92fb)) (q (w 0x19a44bfc8b30f71 0x260e44e873e9303 0x25ca4c2c89d0de9 0x24b447d49738b9e) (w 0x26264c2864e930f 0x1b7a4c5c91d0ec1 0x178433346df8f3e 0x1b8e34c86e2931b)))))) (q (q (q (q (q (w 0x244c34d876d0af1 0x263e07383069227 0xf8a4c8c2cb0c85 0x39c28e4993871a) (w 0x265e18b82ec932b 0x1a3e016868f0d69 0x173c01346b58eba 0x266e1e285749333)) (q (w 0x266619b83351331 0x1d124cec8fd0ec1 0x231c26847458f76 0x1d263cf8748933f) (w 0x19aa4d0c90b09a1 0x1eec3b049a3869a 0x269e2f588f0934b 0x192c4d4c91d0f55))) (q (q (w 0x1a543b3856c9357 0xb5c32046958e82 0x26b61a686688ecf 0x1caa4d7c9270f35) (w 0x25ac314472b8f12 0x26ce4bf866a9363 0x1a444dac79b0c51 0x26e625a873d136f)) (q (w 0x18b24ddc8e50c51 0x14ec46249bd856e 0x13741fe84e0918b 0x219c2728858937f) (w 0x270e2fa861e9383 0x21724e2c4610775 0x11841da49c789d2 0x27260cc81ca876b)))) (q (q (q (w 0x197c32e853f12e5 0xcf4010833a9397 0xe3c22a83ba8677 0x1cbe3d3872e867b) (w 0x23024e6c6f70ad5 0x1e1a211c4270846 0xb42f286b30eb6 0x15a449584b08bcb)) (q (w 0x26dc3d649cf874e 0x274644f8764936f 0x9a24e9c3a70ad2 0xc8432749d580ba) (w 0x1e8c34b84b293af 0x276e2da864a93b3 0x1a0a4eec3c509a1 0x1eb445546838d0a))) (q (q (w 0x1a16317879b0d22 0x15a24efc9bb0ad1 0x17425949e1874e 0x1e724f2c49313c7) (w 0xaf4316479d913e 0x1a7e34f801e857b 0xadc126830b04cd 0x279e185837a913f)) (q (w 0x1db62bb88b30ed9 0x9a2459c05d12ad 0x175c4d6495780b2 0x27ae2da88aa93d3) (w 0x169c2d184490851 0x27be125828493db 0x13524f8c08509a9 0x7c41bc49f3877a))))) (q (q (q (q (w 0xb24fbc1f713eb 0x1ea434346a18d42 0x4ec02c80b28d0f 0xa0c484870093f3) (w 0x27f6129862493f7 0x18fa4ffc5b50c99 0x15a2500c5850cfe 0x2302501c5b70752)) (q (w 0x15e2502c4970932 0x16cc3304a07830e 0x282e1a282849413 0x16d43284a0d810a) (w 0x284624e8682941f 0x15da1d2c3a50ad1 0xb2c13a4a138bae 0x227644e8764942b))) (q (q (w 0x27fa50bc2530509 0x1d942b54a19913a 0x175c2ba46938d26 0x1c5a50ec3c51437) (w 0xb0c31746998d32 0x287e33d865a8e2f 0x15aa510c4410a39 0x18b43cd86910ec6)) (q (w 0x288e249889a8ec7 0x12ca512c9bb0ad5 0xb5431f4a278926 0x28ae4dd88fa9453) (w 0x12c2516c2cf052d 0xc241334a2f8926 0x28ce1d384b09463 0x1e6251ac08509a5)))) (q (q (q (w 0x5a41354a378e8a 0x28ee0b4856c9473 0x193a4cfc99f144d 0x231c2584a3d8612) (w 0x124c1e283a709a2 0x1d1c3d7878c947f 0x1c00485669483 0x1a6c3c586249487)) (q (w 0x314060804e948b 0x292618582ec948f 0x268a525c1890aed 0x18ba34dc69b0f72) (w 0x1bdc47d47b993b2 0x1dc24ecc16904ce 0x293e3df8a4d8f3e 0x1e32380c79f0e01))) (q (q (w 0x61c2bb49399272 0x294e02e826a94a3 0x15a252ac4e90c85 0x1cf45194a578b66) (w 0x25fc33346918d22 0x296627687668e7b 0x1bf252dc5ad060d 0x5a42b546fd934a)) (q (w 0x29761cc84c4934b 0x297e16e807305c1 0x2972530c06d04f5 0x16cc32e4a5d80a2) (w 0x5a41334a638612 0x299e16880ce94cb 0x18aa534c9670f61 0x26a43334a6b8f3a))))))) (q (q (q (q (q (q (w 0x29be4d4864e94db 0x29c63db86fb04cd 0x1e2a539c64f02d2 0x1b6e31281af0db6) (w 0x99a3c5c3170c9d 0x126c51a49899312 0x29de03e828494eb 0x288253cc5eb0ced)) (q (w 0x187253dc00901ce 0x1dcc2ba4a7d8baa 0x13443a587738f12 0x246e48d862894ff) (w 0xa0a357c6af0059 0x1972043c285010e 0x1a443cd4a818612 0xd1c33446918c52))) (q (q (w 0x1d0c49482689507 0x18a44d784b09253 0x29de53b84dc935f 0x1d2a542c39507c5) (w 0x17c43384a8791ba 0x28c2704a898cf6 0x2882545c00907ba 0x2482510c009009a)) (q (w 0x1c12490c34d0556 0x1c0414247058e32 0x24541444a8d8f62 0x2a3e27188a8922b) (w 0x2a32394c79f0e51 0x2a3612589d7053e 0x1f02548c5af0a39 0x1e7c3b247738ee6)))) (q (q (q (w 0x1cfe3cf873e8ecb 0x19c2549c51f12a5 0x1a542584a958cf2 0x2a5e12682668d2b) (w 0x22c35887850d79 0x1e9c3c1408b805a 0x189452084d08d7b 0x2a6608889728f07)) (q (w 0x2a6e2ba899d0ad1 0x21b643684ef107d 0x2a6a54ec38f0881 0x1bdc1334a9b878a) (w 0x2a861c883b6953f 0x1aaa469c8d30f21 0x24e42ba46ab8f4e 0x28d249cc3c50c4a))) (q (q (w 0x13824fec9fd1482 0x4d42704a41950a 0x5a454f89a49547 0xd41b48674953f) (w 0x2a9e4778674954b 0x234e1d388d311f1 0x2042554c4e50985 0xd2555c24d0496)) (q (w 0x81c19c4aad86ce 0x2ac61d38694955f 0x13a44b74ab382d2 0x28ce24a8a3292df) (w 0x2902558c4951561 0xd8c3394a41826a 0x1d7c3c94ab58bf2 0x1254258874311f2))))) (q (q (q (q (w 0x23e64be85828e87 0x19c42fc8a410069 0x23a433e896f0cea 0x1e343124a419512) (w 0x28a62c98a288f1b 0x94c55bc3450505 0x124255dc2a71573 0xc44419445f88be)) (q (w 0x9d40888078957b 0x19f431e4abf84f2 0x8c01283389583 0x14fc29e80269587) (w 0x24264848770958b 0xd6c563c5570cd5 0xdbc017836c9593 0xdbe09a88f686db))) (q (q (w 0x83c0838459004d 0x197c22cc5170a2a 0x67414d4acb8a6a 0x94c1a982ec959b) (w 0x1e7c3b88576959f 0x2b460cc82928ee3 0xbfa569c49b1099 0x22c40164ad583c6)) (q (w 0x2b5e2eb86669163 0x193256cc1ff05fd 0x19323d6c7af0f5a 0x242c51a4adb9352) (w 0x2b7e00980c695bb 0x1912570c15302f5 0x1c7a322c59709ea 0x1e5c390471f8f52)))) (q (q (q (w 0x1a1e34380048e43 0x1342571c9430e8d 0x1a9a572c54d0936 0x9a2353c01f0eb6) (w 0x88c1414ae78202 0x80c0f34ae9844a 0x1aae355802c95d7 0x9a576c1df05fd)) (q (w 0x1e6a577c5c70b92 0x1ebc3bc4af18f5a 0x1bd63cf86f48ef3 0x4c0684af384ce) (w 0x2bc6578862c95eb 0x233a3bdc7890ef5 0x10ec2424af78546 0x186423e862095f3))) (q (q (w 0x2bee012834088fb 0x15aa57ec1150a92 0x79a57fc25502da 0x160a580c17102ea) (w 0xa140be862313e6 0x115454e49f38512 0x2b860ff8ae0953b 0x27e2322c2d90c89)) (q (w 0x1a2c00249f9856a 0x1634680048d17 0x7a346c6a5003d 0x1aa400f46a38d46) (w 0x1a96358802c803f 0x972016c6b30059 0x1c741c5425d8dde 0xe2e38d838a8d53)))))) (q (q (q (q (q (w 0x1892252c7390949 0x1e3c31246b18f22 0x1bbe3c986248d67 0xe2a312c7950c49) (w 0x1d7c3a6438b8f12 0x1c763af87548e37 0x1b0a354c75f0d51 0x1c6438646c38e32)) (q (w 0x1c663dd87508e1b 0x1d4a384c7af0e11 0x1ebc3c647398f5e 0x1ace3cf86b28e9b) (w 0x1b9a372c7a70dc9 0x1ea439846e78f52 0x9763d4825c8e63 0x1aea34ec7970d39))) (q (q (w 0x1e5c36946bb8f2e 0x1a2e3cb868a8da7 0x1a32252c7970949 0x1e14352468d8f0a) (w 0x163ad80048d4b 0x7a016c75b0059 0x92c57f401f8e1e 0x1d460b3856a8e1f)) (q (w 0x61c141871106f1 0x1c461298345054e 0x1d4e12682b314c9 0x13bc3aac58b0c85) (w 0x9dc10581768eb7 0x1e16036875f84f2 0x19323c4c1691201 0x1c3c2478d930a)))) (q (q (q (w 0x1e3e03980ca8f0b 0x12fa3c8c09f0529 0x12fa3c9c4c50226 0x323cac7930a8e) (w 0x1e7e2b187978aca 0x1f223d3c7890ff1 0x1f123d4c2bf054e 0x1ea63d487e10552)) (q (w 0x20423d7c3530cd5 0x16d42b447bb9346 0x2c0e2da888895ff 0xd1c3354b058ad2) (w 0x207a3ddc7bb160f 0xabc3e24b098b6a 0xb143e442b18562 0x186a158c2b10fc2))) (q (q (w 0x16c2204c409081e 0x94c1414b0b83b2 0x21a42a6885c961b 0xc2c3a94b0f90f6) (w 0x1f7c15287e08ea7 0xabc15d87f89623 0x2c4e3158b119622 0x18b43cc891d160d)) (q (w 0xb0415b87de962b 0x2c6624d84d2962f 0x1d4a58dc6c71141 0x12c24aec34712ba) (w 0x1bec3a94b1d8752 0x1ef258fc24d0c4a 0x1ef45834b218e9a 0x2c9635d86ae9647))))) (q (q (q (q (w 0x18fa593c5b90ea1 0x1a2c3644b2985a2 0x2c6e58d80d69657 0x1d32596c66b10f5) (w 0x16144394b2f849a 0x162e2c5863c9663 0x1902599c3451049 0x2cde2798b3585a2)) (q (w 0x18aa59cc5850c7d 0xd543504b3b8576 0x16dc3444b3d86ae 0xa1259fc56b1142) (w 0x4542a14b4186a6 0x2d0e397869e8a87 0x99a5a2c1871425 0xc4e189816582ca))) (q (q (w 0x228a5a3c09b0529 0x1d325a4c1850302 0x26c26e4b4b8942 0x9aa5a7c4e7169b) (w 0x25d4379856d14ba 0x2d46272863c94bb 0x1eba1abc3570cd5 0x18aa5a9c62b123e)) (q (w 0x7c3c04b55962e 0x113c34447818b86 0x25825abc56d1142 0x1a2a4b0c3470582) (w 0x1f447b4b598946 0xbb42848a4496b7 0xc2c4ae86f10e0e 0x1fb443d83470ea6)))) (q (q (q (w 0x2d764348805049a 0x2d7e24b84990d05 0x15b25b0c6f50ea5 0x2d8e13584ad895a) (w 0xaec189c24d0625 0x2c762908b1c96cb 0x196a5b3c74d0f35 0x1972565c5351596)) (q (w 0x116432d4b698b96 0x87c35644598cbe 0x15c60b4857096d7 0x2db60b48907152d) (w 0x2d5a59fc5df167d 0x2d5e0b489a50bc6 0xfca5b7c5b70b45 0x17c1344b71801e))) (q (q (w 0x2dd6126831516e7 0x107a5bbc49309a5 0x13d42c54b7989d2 0x2ba4592808c8b17) (w 0x25ac385408d850a 0x125c1ce84b0964b 0x126402b87b8873b 0x86411181ac96f7)) (q (w 0x2dfe069851696fb 0x137a5c0c3df0069 0x2e0e04d84eb07b2 0x219a59ac4ed1669) (w 0x440d74b858926 0x29da008c69d0302 0x55c0f2469d8dfe 0x125c24c8686970f)))))))) (q (q (q (q (q (q (q (w 0x289c22684b49713 0x3642ac805d093e 0x1a7c363875d027a 0x1aac450868f0d9a) (w 0x87c23b80f3047e 0x19ac1bd83790246 0x1c4c17682eb0cd2 0x1bcc383891d0d2e)) (q (w 0xd1c12686f10df2 0x21d237cc2b30616 0x1be43a94b8b8bae 0x21ec3f684ff0df3) (w 0x2e34565884e971b 0x1a1a5aecb5d10f2 0xfba1cec69f073a 0x16c05c4b8d874e))) (q (q (w 0x2d765ae88048173 0xe76355839d1141 0x26325c7c6f50f11 0x13425c8c5551342) (w 0x15544af4b9388ea 0x2e5646e86b092bf 0x2e5e24c80570965 0x2dd4134805701b1)) (q (w 0x13b45a64b99849a 0x1c1c5cc82ec9737 0x9343d887ab0dea 0x7bc48b86f0973b) (w 0x14b434f89178626 0x2e743c5864d0a56 0xc5c35286ab0d96 0x1b1434f4b9d849a)))) (q (q (q (w 0xbb42958b99173f 0x1c245ba83130f16 0x1efc3de86f51286 0xc5c5ce89631733) (w 0x1fb427f82b3049a 0x2e8e5c7870a9743 0x93418b821f05d6 0x2e945cc8668974b)) (q (w 0x2e84159824d062e 0xbb25ccc7ed09fe 0x93418b81231746 0x19ac5c787be9743) (w 0x1fb45cc82b31742 0x2e3e43d8b5d068e 0x3625ccc90716c9 0x9a434680390d96))) (q (q (w 0x134a189c24d0626 0x245a5d0c49f007e 0x13cc3204917849a 0x14bc34687589747) (w 0x9a437a870a8a5f 0x3dc08082ed174f 0x193422889170a5e 0x245e12683170f16)) (q (w 0xe45d281230d59 0x19a4335896301ea 0x1c1c48e826905da 0x245c3d887ab0dea) (w 0xacc356c24d062e 0x13fc5ae87ed068e 0xfc06c4917971e 0x245c43d4b8f823e))))) (q (q (q (q (w 0x2ea64d4866a922f 0x1e2a5d5c10f01a1 0x1edc176866b0a06 0x1bc437d8707123a) (w 0xc5c43483470f12 0x1fb448b824d16ba 0x1e2643d87ed0566 0x245e45085bf0d11)) (q (w 0x12425aec2530d39 0x61c45e4bad88a6 0x1e6445c8a76917b 0x17043264a778c5a) (w 0x2d025d8c319175f 0x17043a84b4184a6 0x19340f782ea9767 0x1e2440241ef8632))) (q (q (w 0x1e2615d8b988633 0xaec31688e316e9 0x1e6c3798a3891c7 0x93418a89569473) (w 0x2e66228868892af 0xe7218ac31515cd 0xbb40af821f0246 0x227c334896305d6)) (q (w 0x238c12683470616 0x249c15d8b7b0f12 0x2cec3cd87090de6 0x2daa0afc7ed109e) (w 0xbb417580570246 0x1d321cec24d04d2 0x1bcc0b4826b0956 0x93459d815f0f36)))) (q (q (q (w 0x57e3f682bb109e 0x2c1a471ca391675 0x2cfa0afc87702be 0x93418a4a3982d2) (w 0x18ac45d8b0c862b 0xd1c52448bb830e 0x414025807695cf 0x1b3e35286ce96d7)) (q (w 0x3251cc5dd1471 0xc245044bb5887a 0x25d415d8b6d0ae2 0x131c1cc82bd0f36) (w 0x21dc29a851716d6 0x28e43344a09815a 0x255c2ae8875068e 0x1e243cd89750de6))) (q (q (w 0xaf643b82bb057a 0x25d41a38b570cd1 0x1e6c379895716ca 0xaf443982bb0c56) (w 0x21a42a9855110ee 0x1c2457342bd9412 0x34c1268b3b0f36 0x1fb443c85350a2e)) (q (w 0x206c1a38a768f13 0x1e245878b4f09ce 0xaec58382bd0faa 0x57c43c87ed10ee) (w 0x2cec43b415f849a 0x57c3df896b0fda 0x57c323868082bf 0x2dac28b415f8632)))))) (q (q (q (q (q (w 0xe341fc83b6857b 0x1e2627488a887f3 0x22a604d84ed14cd 0x13423aac4f50ea9) (w 0x250c34e49578926 0xf0c3b9898c9413 0x261413447738bc2 0x299e15c89d49473)) (q (w 0x1bfa53bc9850f15 0x1bd41344ae79286 0xbb40288ba69677 0x93428f85031552) (w 0x48c2918b9c96af 0x1c1c3db82ed0f16 0xae453386f10df6 0x1ec2533c317049a))) (q (q (w 0x2c3c5ab878b16c2 0x129c4ae86ad09fe 0x1ab61598347062e 0x148c29581190625) (w 0x2dd43c582ed06f6 0x1bd44a187090d32 0x9343df87bd0f86 0x1be2189c2b3062e)) (q (w 0x4f237cc78b0a46 0xdec09186cf8d9e 0x1c1c34c8b7505da 0x1ec43d587b70dea) (w 0x19a45d28a670df2 0x213c189866b12c6 0xc5c1a382b30d5a 0x57c3f6867f10f2)))) (q (q (q (w 0x130a0afc24d0632 0x138c25f431389ce 0x57e0af887a8633 0x145c356cb6b098d) (w 0xe3c22a83b68df3 0x15da5abc4bf14cf 0x61c5864b618302 0x57e0af880496cb)) (q (w 0x1ac25b6c5850c85 0x1ad42ac4b9d91a2 0x1ad60078b8c8ab3 0x1bba4eac2b513a9) (w 0x1c343db4b8d8d2e 0x1eac38c850a8e1b 0x5240f681d4974b 0x2ede15a8062974f))) (q (q (w 0x14325dcc04900ed 0x15443334bbb892a 0x2efe1cc84be977b 0xc625e0c5511319) (w 0x4c20d4bc38766 0x14c1288268978b 0x66416781c880a7 0x11cc09488a0978f)) (q (w 0x2f2e2b0800c9793 0x4c40514bcd8abe 0x2f463448bc8979f 0x2f425e9c2cb0525) (w 0x2f46226810303ee 0x2eba5eac24f0e99 0x58c45f4327864e 0x2e765ce8568917f))))) (q (q (q (q (w 0x2925d7c36105fd 0x2efc2b44bd786be 0x1a4e0b48692977f 0xc04182822f15d5) (w 0x86c0a681d295d7 0xc0410083068437 0x2f6e04287dc97b3 0x9a5eec74d0dfd)) (q (w 0x2f741424bdf88c6 0xcdc0134be1868a 0xf244514be3866a 0xddc1444be5878e) (w 0x1b0c38281b1016e 0x27c43a5874f0dc2 0x61c04283c5001e 0xdde5438578816f))) (q (q (w 0x1b0e01180210ba5 0x15aa543c07304ed 0xc8c3294be782d6 0x231c4f14be98b82) (w 0x29143d548c7946a 0xea41d088c093c7 0x2fb62cb864297d7 0x344066812d027d)) (q (w 0x145c0698ace97df 0x1c6c4f84bf18e12 0x9a238dc3c50dde 0xc84134478d8f1a) (w 0x2fce16c864093e3 0x5a447d4bf589da 0x33404c813e97ef 0x121c53e4bf981a2)))) (q (q (q (w 0xfcc2bb85b30476 0x1cac46e85690362 0x1bfc38189750dc2 0x5b20d8c187161a) (w 0x1d8a368cb5f0da2 0x226a3b1c2bb02d2 0xd341414a7d8936 0xd64574866897f7)) (q (w 0x5ac18e826697fb 0x30064db864c97ff 0x289a601c3110c99 0x289a602c10301fe) (w 0x30141bd80fd01f2 0xdf407d837881f3 0x25664ac862a81f7 0x193a603c705050d))) (q (q (w 0xe142144c09936e 0x30362da8af09817 0xc02607c3c50f05 0x3046286834301a6) (w 0xa1251bca3709a9 0x35a609c35b0102 0x11343254c158072 0x15c62df8571182f)) (q (w 0xd6c14281270cd5 0x30662ee86aa86b7 0x279260dcb891141 0x275a494c05d1252) (w 0x307613486f50f62 0x156260fc9450c61 0x1a2a610c66b12c6 0x16343214c238742))))))) (q (q (q (q (q (q (w 0x4b609680aa984b 0x279e14f834513cd 0xf062aa83c109a1 0x25a6316896906f5) (w 0xa125b9c31f16e5 0x92c14f834b0112 0x309e0f383048113 0x275a614c32106f1)) (q (w 0x30ae291854d1752 0xa0c616c1a91851 0x1bd4380869904ce 0x92c14f87bf0f86) (w 0xc1a3e1c321069a 0xdca617c1e106c6 0x11cc2ba4c31846e 0x30d60f083069867))) (q (q (w 0x99a61bc1970b05 0x5924fac31d13ea 0x148c2594165863a 0x19fc4bd4c39892a) (w 0x30f6291864e9877 0x27ca61fc32f04f5 0x2dda4f9c7010e92 0x11ac2444c41810a)) (q (w 0x31161f98c4387de 0x311e12b84990e99 0x856110821506f1 0x68a624c2510e99) (w 0xd8433b4c4b8466 0x19dc3058674989b 0x46c08e866a989f 0x31462fd86768237)))) (q (q (q (w 0x19d25e3c58d178d 0x15343354c538cf6 0x315e1a886a098ab 0x134a62cc5bf0a5d) (w 0x8ec1bc4c5b8a9a 0x317e1cd856c98bb 0x316a630c5d70cd1 0x15544c64c5b8936)) (q (w 0xca402c826e98c7 0x3196050829a80b3 0x193a633c5530cd5 0xf1435a4c698a52) (w 0xc740b5826e8d6b 0xe9c4968bf6863b 0x31ae09880a4925b 0x31b62e083230c99))) (q (q (w 0x2dc60078c4316e1 0x2402621c67b0ce5 0x1744964a7794ee 0x9aa637c493125b) (w 0x2302638c163049e 0x59e0b38c7382c2 0x2df60c28b7d0aed 0x22840d681f50d11)) (q (w 0x1d446394c759692 0x2df463a4c738ad6 0x1aa263ac16718e6 0x31de48683c7085a) (w 0x22fe1d483a1117d 0x5da329c3210ca5 0x31e613b827b05aa 0x24de152824b126d))))) (q (q (q (q (w 0x79263dc10901d5 0xaac4b34c7d83fe 0x41c07449678f7e 0x320622a843e98ff) (w 0x18a2641c4f10191 0x15343334c8596ce 0x322623183b6990f 0xc0e08a81090605)) (q (w 0x20aa1dac40f0769 0xa0a645c85f16ca 0x323e1258c8d853e 0x208a648c24b0f05) (w 0x2282649c837156e 0x19a44b1811b0432 0x325e59c881c992b 0x197a1d2c5bf0749))) (q (q (w 0x25ca64cc5cb066e 0x326e32f865b0666 0x142c09080f71635 0x9643a645118a22) (w 0x1abc365868b01ae 0xe407a82250d4a 0x2eec33584710242 0x2d6258dc7390a16)) (q (w 0x45401344a18942 0x139425f4b5988ca 0x327e00a8418993b 0x328616a82d70029) (w 0x9a651c58d1249 0x9d4196c32b065a 0xa5c6258294994b 0x32a619782fe994f)))) (q (q (q (w 0x32ae2c982cf0c7d 0x27360b489cd0ea5 0x632656c3111021 0xf9a657c02d0db2) (w 0x1cc2614cb1872a 0x33c02480aa9967 0x1bfc4674cb581a2 0xe446444cb78e9a)) (q (w 0x32ee3a289dc9973 0x146a65ec1a5038d 0xe441dd4cbf81ce 0x330e184826e9983) (w 0x192a5dfc8e5177d 0xc5c1344cc58a4e 0x33262da856a998f 0x18a2665c0e70609))) (q (q (w 0x7d41bc490f921e 0x9e40248abe999b 0x334621e8514999f 0xde2669c34d119d) (w 0x178c3344cd58646 0x24744af4cd7869e 0x11dc5c9495f8e8a 0x20c2ab84d29727)) (q (w 0x336e02e826e99b3 0x156e347875d0ab5 0x22ac3aec6930f61 0x1a46249869099bb) (w 0xa2266fc493135d 0xb443214ce18556 0x3396296864e99c7 0x4942694ce7864a)))))) (q (q (q (q (q (w 0x15344ee41258cd6 0x92c1344ce98936 0x3f41bd4ceb8642 0x33be27384dc99db) (w 0xf8a678c5c50cb5 0x5440bd4cf38726 0x15da0a8c1cd0396 0xd340c38cf59212)) (q (w 0x33e6160862a99ef 0x33ee184815d04e9 0x33f62da89ff0ad6 0x90267fc3510cd5) (w 0xea44d741f383e6 0x340e2798b6c9a03 0x2bda682c00900ed 0x8842bb4af78496))) (q (q (w 0x15aa683c5e30cd2 0x92c1434d09828e 0xdfc10b82409a17 0x1cc57a421786f6) (w 0xa4a1bfc2d309e2 0x1cc13d4d0d8322 0x34461848c009a1f 0x1982689c4f10985)) (q (w 0x54c0bb4d15865e 0x3466190878c9a2f 0x323a603cc070ee9 0x12447b4d1b869a) (w 0x347e18b864c9a3b 0x1cc690c2d304f1 0x17415182689a47 0x333c0038ca69a4b)))) (q (q (q (w 0x1c03b4d27957e 0x26c16482969a53 0x34b61b082929a57 0x13a697c927145d) (w 0x1346354d3180ce 0x2f3e0268bce98d7 0x33ca63ec15318f9 0x8b45c34cf388fe)) (q (w 0x5961598164970f 0x57a05bc2a7016d 0x8c2a24d338cc6 0x41401345418a82) (w 0x2f9e2dc8be68a8b 0x1372669c2a919a5 0x116c1dd4d358142 0x1f6a69bc41b083a))) (q (q (w 0x34e63fa88470c8a 0x34ee1b385fd0ce5 0xa4a69ec1110681 0x11842a44d3f832a) (w 0xcf428e85150212 0x213c29188689a83 0x351602680e89a87 0x3a26a3c0210a91)) (q (w 0x352628e85150212 0x1f826a5c13506d5 0x1f826a6c29f0566 0x5a43f147a78f4e) (w 0x354614f8a0a9a9f 0x1fe26a9c4570881 0x273a6aac7fb04a6 0xe9c54d4d578926))))) (q (q (q (q (w 0x356e2eb8cf69ab3 0x2c1a6aec9431805 0x1b940e94d5f9352 0x108447a4d618d3e) (w 0x29b653689da9ac7 0x19b63a687bd0cd9 0x7226b2c3bd1435 0x26a460141938326)) (q (w 0x73c2d14d679506 0x11602280d69ad3 0x1a6e325869b0f55 0x2eb2048c0910019) (w 0x121c30b4d6b88f2 0x4d402744878b66 0x35be39f8a2e9adb 0x8425b3c25316cd))) (q (q (w 0x17dc3384d71839e 0x142c0918c149ae7 0xda45564c158a1e 0x35d60998516955b) (w 0x136a6bbc5d71011 0x37c1824d7987aa 0x35f60ae82109af7 0x19da6a2c1311a89)) (q (w 0x240524d7f8c02 0xa6a6c1c3e11b03 0xe4c21f4d85813e 0x326432d4d8788fe) (w 0x36265f18b689933 0x7926c5c5390a76 0x36362b281e5845e 0x363e2f585b10ce6)))) (q (q (q (w 0x21e1a282ab010d 0x146a6c6cd8d0b61 0xdd41334d918a66 0x1b8c37d8283035a) (w 0x15b43b0876b1172 0x6b6150818702d2 0x13741bac0490145 0x1dae0848d448dc7)) (q (w 0x364e28e84e10a2a 0x83413e4d958902 0x45419f4d97841e 0x9e46cdc20b1b33) (w 0x61c4394d9d950e 0x11942634d9f9036 0x16d44e9446388c6 0x1a24127816493a7))) (q (q (w 0x83413d4da18d0e 0x36965f1865d1b47 0x14a6d3c55f0019 0x82c0bd4da9856a) (w 0x36760398d9c9b57 0x43c2614dad8592 0x139c262410f80e6 0x14dc29980269b5f)) (q (w 0x36ce2e285b09b63 0x36d64378c55111d 0x17cc6dbc3d70b05 0x7ec1334db98b0e) (w 0x1a8a6ddc16b0ad6 0x9ac2b680ff089e 0x12644524dbd84ce 0x4cc63d4497892e))))))))) (q (q (q (q (q (q (q (q (w 0xd263dc30505fe 0x7926dfc5ed0bde 0x76c17f4dc185f6 0x9c09983311b87) (w 0x5fc5fd4dc581d6 0x33320bfc2a704aa 0x258c2f24ccd83f6 0x297c13d4dc78cd2)) (q (w 0x19ec64d4dc984ea 0x272c1988ac49b97 0x9a6e5c67b1b96 0x373e1998dcd8662) (w 0x374632f89990cb5 0x2f8a6e9c17104e9 0x375632e865b0a7a 0x375e27785911581))) (q (q (w 0x37664e589991ba9 0x1f226edc1910019 0x190a6eec2c30556 0x165c2778ddf859e) (w 0x2bb61988aec9bc3 0x526f1c4e509b5 0x2e626f2c2d1059e 0x275c0fa8c9501fa)) (q (w 0x1efc614837b1156 0x2e6619087150f62 0x37c64ac435004d 0x2f7a6f3c5170a2a) (w 0x2f7e5548c9d0222 0x37a630a86110421 0xa5a6f5c5230a1d 0x1bc4b94ded8332)))) (q (q (q (w 0xd232cc65904ee 0x28dc3144def8bee 0x177c60c4a378926 0x17bc122861a9833) (w 0x18cc4b880b49be3 0x5da05ac2c5001e 0x34fa4b8c0790042 0x17e46f74df3858e)) (q (w 0xbb428f8b7e9bdf 0x2e042704b7f92a6 0x2b426fbc19f1beb 0x35a417f4df9858e) (w 0x37ee36986a29ad3 0x187c30b82090491 0x17cc2fa80348413 0x37fe04f84e09bfb))) (q (q (w 0x6ca05cc13b0171 0x18720d9c9f7047e 0x27c5e64e018452 0x38161af80349c07) (w 0x38261ef8e0786ba 0xa62632c36918c9 0x36da14cc369012e 0x27414d4db78bfe)) (q (w 0x2f425f4e0b86d2 0x1e4c03b4e0d898e 0xda401a4e0f898a 0x35e62718d789c23) (w 0xbb2709c0e50069 0x67c6c2470d8e1a 0x24c1714d85806a 0x385e33d8dd89c2b))))) (q (q (q (q (w 0x36ba70cc10701d9 0x5d413e4e1b80e6 0x11845628be31c3b 0x139c70d80730986) (w 0x38862738cb29c3f 0x216a0c9c1710325 0x388e51784b1092a 0x144483c90704d1)) (q (w 0x174432e4e25898e 0x176c2bb4e27866a 0xacc0d74e29830a 0x1cb437741af82d2) (w 0xfb61e2849307da 0x1cb6098804d0155 0x38ae09a8131060d 0x9a6bdc32d1af5))) (q (q (w 0x92c45e4e2d8666 0x9ec1698078917b 0x18a443b4e2f84ea 0x38ce19e85149c63) (w 0x20340d6c24b0359 0x38d644087f51046 0x203a6e9c2d51ba5 0x22343fb8b030ec6)) (q (w 0x38e6340861c9c6f 0x38dc4474e3b8492 0x2dac0b98ca49c6f 0x4fc2618a5f196a) (w 0x165426d8361004e 0x11fc1db840f0822 0xc40058515085e 0x2c1252fc51701be)))) (q (q (q (w 0x2234447862911ca 0x32d66308872960b 0x1e6471ec91d10ea 0x262e4c58afe9c7f) (w 0x221443f888b18c2 0xa7471f86329c83 0x2e644044ca5994a 0x31844404e3f95fe)) (q (w 0x25d448e8e3f110e 0x2d543cd879912d6 0x329471fce41162e 0x18741028b051c82) (w 0xe6433083430d02 0xedc2c38595004e 0x10bc21d848108f2 0x297c06f800b0a2a))) (q (q (w 0x297e719851705ee 0x18a44428aff1115 0x20240b487f0994b 0x1452721c56d15fe) (w 0x16441db8e4588aa 0x297e0058a5f1c8f 0xcf401180e90a31 0xc400580070776)) (q (w 0x124c414451994be 0x367c3f64e499056 0x33c085807a9b3f 0x2c1db4e4b819a) (w 0x265e12689969c9b 0x130a727c9751c85 0x4147268e51881e 0x145428b842f01d2)))))) (q (q (q (q (q (w 0x146452f8031000e 0x297e0ae890e8a33 0x3a2726c15f106d 0xcc1b84e53820a) (w 0x39044464e558062 0x395e5278b449c83 0xd272ccddd0c55 0x39441db4e5b86ca)) (q (w 0x8a411b8e389cbb 0x146454e85149cbf 0x9419f45198aca 0x1d4c3fa4e618046) (w 0x300a731c837101a 0xe440064e658f66 0x39a60258e529ccf 0x39ae15b829f1041))) (q (q (w 0x32733c0e71ccd 0xcec1084e6d81ce 0x39be30a859502f2 0x145422a838f1cb9) (w 0x38cc28b81331cd2 0x102c22d84909cbb 0x39ce16982769ce3 0x39d644385d71101)) (q (w 0x1f8c3fd85b50ec5 0x57c4198837106a 0x39de04f800c9067 0x201a73cc06d0019) (w 0x353c3fd4d779aee 0x39ee1c7800c9a9f 0x1464733ce670a2d 0xcc1b545199cba)))) (q (q (q (w 0x39f65908c609cbb 0x1fa2524c24d1491 0x2f3a645c8171916 0x39fe27084db09da) (w 0x3632740ca4f18c1 0x145a741c2371616 0x299c20784c31cd2 0x22bc01a4e858a2a)) (q (w 0x16c417d851a9d0f 0x3a2e668800c9d13 0x23540064e8d91aa 0x3a46196827a9d1f) (w 0x1474084813301d1 0x271474ac0091d27 0x11846604e97867a 0x290a74cc5191983))) (q (q (w 0x2a7428e80e90b0e 0x3a6429b8033005e 0x2a7428e4e9b8a32 0xd474ec0310266) (w 0x3a8632788789d3f 0x3a8e314879b1286 0x16d473288d115fd 0x3a8c41a88851116)) (q (w 0x55430a82110612 0x17dc2b3867102b6 0x3a7c2c8851f0b0e 0x11841cc83b71d36) (w 0x3a6428c8db10a6a 0x241c78e929ccb 0xb6a732c5191cca 0x164472f40c98192))))) (q (q (q (q (w 0x11847328535076e 0x146474c80331ce2 0x14640198a9d1d2a 0x1d944b58ca49ce3) (w 0x32962ea86690f7e 0x81c123827b1065 0x3296652861d040a 0x3a565338e95076d)) (q (w 0x39c47328e9d06e1 0x380611b8e009ccb 0x2a8272fce5f06e1 0x118474a4e718b22) (w 0x21fc5b288209d2b 0x25ac31588350fe6 0x254c41a4b658e02 0x15b446887a10c56))) (q (q (w 0x193c184827b02ba 0x222c45d87f49d33 0x22ee41b88231102 0xa745b287b11d32) (w 0x15940068e6f0f0a 0xd0c11782290c3a 0x2d962ca85870bd6 0x4cc737c04f0019)) (q (w 0x2d941b58d4b1d33 0x15942f588f1155a 0x12f429a8db115f2 0xe642f583910776) (w 0x102c23083f90a3e 0xeee28c8e651d2a 0xd25b2c5fb0069 0x3a6257ccb6515f2)))) (q (q (q (w 0x397c2b28b65826a 0x3a660af882e9cbf 0xeec29a85911cbd 0x102c74b84bd075e) (w 0xeee73285191d2a 0x9e272fcd4f121d 0x24d45174e658592 0x3a5e1638278926b)) (q (w 0x3a6e089811504f5 0x3a7e42b849310c9 0x3a4e004843d1d25 0x14621dac4b70769) (w 0x393c3cd4ea5938a 0x2a32753c6291c9f 0x202c3ec8ea9810a 0x3a9e75388631042))) (q (q (w 0x16c4755c43b0069 0x3a9c0ef85eb1d5b 0x165471a82dd01a2 0x39c3cf4ea78b0e) (w 0xd0c7488ea69d5f 0xd8426d836506c6 0xb843968c829d63 0x16547538277060a)) (q (w 0x136c758820b03fe 0xe641fc83b70822 0xed4230851f0686 0xd8c6d88535097a) (w 0x14dc1b2813f06c2 0xed628c8ea50776 0x20344118af70fb5 0x39b41824af790ca))))))) (q (q (q (q (q (q (w 0x3a440ff81731d4f 0x3ace6d88eb1865a 0x16c271fce3f1609 0x3ad601a8dbf0876) (w 0xd0c1af8e3f03be 0x3ade2b28e6e9c7f 0xdcc09a80e51d3a 0x1a047008eb31c7e)) (q (w 0x14d425e83bb0732 0x102c1da8ea51b62 0x146423083b70b0e 0xeee7278b12876b) (w 0x21f43f888bd103d 0x393e2ca83b69c7f 0xed628c8461076a 0xed2752c4850069))) (q (q (w 0x192c43c43b58722 0x309a759c79b1286 0x8a41084c2786ba 0x19bc2424eb9845e) (w 0x3af62c883b69d77 0xed628c8461076a 0xed228cc9950019 0x276c55e43b58722)) (q (w 0x290c07449958c9e 0x3afe1da8c4e957b 0x145474280311539 0xabc1a288ba9d0b) (w 0x20dc44587f51046 0x3b0629a89c49177 0x3902761c1691019 0x20da720c835068e)))) (q (q (q (w 0x250c4ca8ec5868e 0x36c43148ca50f36 0x118428a4ca5897a 0x3b2653383b71d8f) (w 0x3904742851f1949 0x3afc3408399160a 0x3b242c38d410816 0x202c2da89cc960b)) (q (w 0x20d444287f31116 0x1454742833c994b 0x1e1409680cc867b 0x2bfc43a412d81a2) (w 0xaac73587f89c83 0x3b2e0cf829a9d0b 0xcf65828ec10679 0x3552582c3531029))) (q (q (w 0x1ac0064d559556 0x3b3673c84c280d7 0x15b23d3ca0b0f4d 0x1bcc45c87a71a9e) (w 0x2c4c3cd879912ea 0x16623d3cd551622 0x27c3cb4a0b8aba 0x353e03687969623)) (q (w 0x20d2767c06b004d 0xe646a7815f1cbe 0x3b4658b89769cbf 0x103c7198e5f0985) (w 0x397e75f833d1416 0xa6c1498e150019 0x3b4e07187969c2b 0x397c76ac5951d91))))) (q (q (q (q (w 0x7f41218eac9cbf 0x3ab63408dbf0c3a 0x57c45d87a71069 0x3adc13d807d013a) (w 0x18740068205040e 0x3ab43408ed30aca 0x34071851c8f4f 0x3ab43d385ab0aca)) (q (w 0xedc727840b0b0e 0x11844e284bd1b62 0x3afc19e83991cbe 0x16ae024800c8817) (w 0x17ac62147a789be 0x397e7608e329887 0x3a62756c34d1021 0x198472f83b317c6))) (q (q (w 0xed42058ec11886 0xcf676a833d1416 0x2a72205c20104f5 0x124c5ce4a0b8902) (w 0x9dc0e0827a9cbf 0x3b060ba82749d7f 0x3b5633b8a0b0a29 0x3276bc347105d)) (q (w 0x4fc6414ed981c6 0x3b76170875e9db7 0x3b7e40d82530e99 0x3b864dc8101135d) (w 0x20ea6fdcdfb02d9 0x3b8e428884b13ba 0x3b9640989dd1039 0x20ac40b83451915)))) (q (q (q (w 0x3ba61e28a069dcf 0xbc4176821d03a9 0x201445987d483ab 0x1f5a178c84f10ba) (w 0x70a459c85f146a 0x21020e1c01705be 0x9d2775c8731336 0xadc4074eed858e)) (q (w 0x3bc6541882e9ddf 0x20c25c2cb8510b1 0x2ccc41c4ef3868e 0x3bd6026800c9667) (w 0x21d477bc5d710e5 0x1fea77dc6671df3 0x3bf6327831113ae 0x2a0a55dc1871575))) (q (q (w 0x136a77fc9531352 0x357c4a94d659aca 0x9d416b80789abf 0x248c3a94f0184f6) (w 0x2714719492382d2 0x38ce2fe8034938b 0xb2c13c81550ebd 0x3c1657389529e07)) (q (w 0x3c1e3f78753100d 0x2a74784c0311cd1 0x329a785c5150a2e 0x67c1494f0d8b56) (w 0x3be677c8ef09e1f 0x164475e8a671d8d 0x15843af433d867a 0x3c4616089769d8f)))))) (q (q (q (q (q (w 0x1f9c4298d5b1029 0x341c3504f1390a2 0x22042eb8f109e2b 0x2bfa788c88b0fea) (w 0x237450d4a199432 0x370c0134f178f42 0x1b4722800d065a 0x27141da84c300ea)) (q (w 0x1b45e54dc3867a 0x370c2078ec89c8b 0xcb456c8e90881f 0x118425e8db115b3) (w 0xcf41da89c5081e 0x27160f18306881f 0x20726e1cee5102d 0x3b0c3fa4f19869a))) (q (q (w 0x209405b87dc9d87 0x220c3fb884910ce 0x203c0d688249e37 0x39c5e54f1d8fee) (w 0x24da78fc33d0a2e 0x20243f8881f02d2 0xd3440f4f21910a 0x115406f80269e47)) (q (w 0xcf2792c5150a2e 0x28644454f279cce 0xed476a4f29910a 0x21fc2eb88f29e57) (w 0x3cb640588851116 0x25d47218ec30ad9 0x3cb4797cb550f36 0x76c17f83311c6e)))) (q (q (q (w 0x145479285950842 0x103c1da83991d92 0x3c7c795833d1e4e 0xc247978f289c6f) (w 0x3c9e2da88749e3f 0x175c3f84f298c9a 0x23543cb4f2b8fde 0x38de71b833d1e5b)) (q (w 0x38da55ac67d1569 0x268c40f4e379c8e 0x225615588949c8f 0x3732797c49313b9) (w 0x1f9a6e6c6610762 0x2a7a798c7ff02d2 0x3bac42e4a9f8496 0x38de1c88e369e67))) (q (q (w 0x1d762da875d13fd 0x1e6c4a18efd10f1 0x21e279bc6291e6b 0x1e6c79cc943132a) (w 0x20ba79ec6291e77 0x3d0643c8f3f9abe 0x1f944218abb1025 0x11847384f43904e)) (q (w 0x11845504e719c6e 0x15947368bd89e8b 0x3c7c17f4f479b62 0x2f64073800d03b6) (w 0xcf42078e4f1e8e 0x36c423083b50732 0x192a19ece370a6a 0xe4419e43b59e4e))))) (q (q (q (q (w 0xf94752433d9ce2 0x393e4a18efc881f 0x2052738c9d71011 0x29a278fc7e7030e) (w 0x2e1478d4a69856e 0x217c52888169e37 0xd1c5994f478fd2 0x3d2e190880a9e93)) (q (w 0x38da7a6c9db10f9 0x147219ec33d1982 0x2212660c03501ca 0x318271bc87f1436) (w 0xabc45e491f923e 0x1fd44458823101a 0x2e6444348bd9102 0x31845cc88809e9f))) (q (q (w 0x35de3348d771e9e 0xc04182822f03cd 0x147422b832d1ea3 0x25ac48e8d769ea7) (w 0x35de58b8b550f32 0xd26a3c0251a8d 0x10dc0064f55886e 0x29fe2eb8a7e9eaf)) (q (w 0x13ea7acc5331d21 0x3d6e25f84c700e6 0x35a27aeccf309c1 0x115c2a44d698612) (w 0xc0428e8db1022a 0x3d7e07388d517b2 0x145406f8433004d 0x16ac2624f618a2e)))) (q (q (q (w 0x39c7a988d49ec7 0x3d966d884c69ea7 0x20224d5c9ab0cd1 0x3d5c28a4e3f9c7e) (w 0x3d9e6d885169eaf 0x12227b4c13b0d41 0xfc61f783f10896 0x112e18b824d05d5)) (q (w 0xfc6347873707e1 0x1ab2244c0751ec9 0x1372356cf671b62 0x327b2c4e10806) (w 0x13c444b4f6b8126 0x1dee3bd87c09edb 0x1f127b7c06d098d 0x327b8c2c10586))) (q (q (w 0x14527b9c09f07a6 0x358e4ed851f1ac6 0x9ba4f5c9eb100d 0x390c1908169095e) (w 0x20243f888531ce2 0x27fc2da8d689eeb 0x1de46bb83431066 0x1bcc7ba89eb0bae)) (q (w 0x2d543cd89751286 0x250c6b14833962e 0x27ac2eb8d638ef2 0x35a65aa879b1286) (w 0x138c4508c6310c1 0x14408084c10d12 0x5a428f839904de 0xd4419385710642)))))))) (q (q (q (q (q (q (q (w 0x1fc47388e431a0e 0x20cc6b4887d1012 0x25d46bb8b170b32 0x23743cd86f31286) (w 0x2d543cc891d0f42 0x86c21485a68ae3 0x16dc37387310706 0x11cc419cbc90ada)) (q (w 0xb941a78be70ec6 0x20345098a1b1d86 0x3b143fa8f111cea 0x23742b88881110e) (w 0x1e6c3d089750ef2 0x15c627f8d7716aa 0x35a623981290ab1 0x2f241c1871f0755))) (q (q (w 0x23744bb85750cd2 0x18ac3cc891d0f42 0x1d8c0b488328e3f 0x2f9c1108473068e) (w 0x17c638818c9067 0xd34501869f0db2 0x20cc3f386ab005a 0x884094847317ce)) (q (w 0x169c2dc821a9067 0x97400084290b42 0x1cc45c4874d04bb 0x2d841a38a030dce) (w 0x1f7c3ff8bc9168a 0x25d458b84ff1066 0x11cc3cd87790de6 0x8842eb8ed11436)))) (q (q (q (w 0x284c3cc891d18c2 0x20ce5aa87a111ba 0x12fc26384f116d5 0x116428b8611067a) (w 0x15c42cc88330a6a 0x19840288cc29067 0x21ca661c535098e 0x2e2462448339066)) (q (w 0x11cc0948bc91692 0x24743cd89770cd2 0x2d842ba85770f32 0xaec31587a111ba) (w 0x1e8446e86e116fa 0x1e6c4ba856d0742 0x2d260b482bb0c56 0x1a9c08d831f06f5))) (q (q (w 0x170c3be877f0d56 0x94463a477f999a 0x1df42e1801b1b76 0x1dfa00dc2bb0d56) (w 0x2d242f0801b06a2 0x1a643cc891d0de6 0x23743708b7d0f4a 0xe843b1844f0f42)) (q (w 0x18ac3cd89750ada 0x214c00dc1690576 0xcf43cd86f31986 0x5a415d85b30c56) (w 0x21f440487f10ec6 0x15c62b886471066 0x97639886e704b9 0x11cc26683890795))))) (q (q (q (q (w 0x740e98b6e8713 0x2a0c1c4874d04ba 0x2f2435786e70e46 0x6040c381850bae) (w 0x318409484730ef2 0x1e6446e891d1436 0x25644bb879b0f42 0x175c12f84ff0c56)) (q (w 0x25d44a18cfc803b 0xfa4160801c8303 0x341c5e88c60803b 0x2bfc4ed89ff1436) (w 0x250c46e891d1992 0x1e6c3d0879912ea 0x11b45a18c0a84bb 0x23d422681f70206))) (q (q (w 0x29b46648aff13fe 0x1de44a187bf0eca 0x1fb21c4c6670f7a 0x762b88599003a) (w 0x21ca1e5c46f1815 0x49c2ac401d803a 0x61c2bc8289099e 0xea42df856888db)) (q (w 0x14b4602864e899f 0x15c62ab88a10d12 0x21d2236c2c108d9 0x339c62b401d803a) (w 0x1d8e0ff8d168b87 0x1df61cc8a570679 0x33523bfc32919c9 0x10d42334833847e)))) (q (q (q (w 0x29b64628de694af 0x15d423985710ab1 0x250c49386650252 0x24743d088dd1a0e) (w 0x1e6c4ba84cf0f32 0x16fc60b85689687 0x193a5a4c94312ea 0x1e6c4a1832519da)) (q (w 0x325bec7a50d32 0x77c0134b898ac6 0x3016228856897a3 0x305e2ab80f90d41) (w 0x77c0bb854504f5 0xcb417f8ad50602 0x15da624c3431d8a 0x379a0c2c1850bc6))) (q (q (w 0x172462bc64b0a3e 0xc4430e882f0b66 0x4741be837b0476 0x19a44b185d51142) (w 0x13fc67386891686 0x1a643cc891d1286 0x1e8446e81850f4a 0x1e6c4ba8bb31692)) (q (w 0x15c426d885c9987 0x330c4b183ff0826 0x249c27f884f1686 0x6143cc891d1286) (w 0x2ecc5a487a111ba 0x1a0443c879b12ea 0x13741e98b1087ff 0xb041ff441389b6)))))) (q (q (q (q (q (w 0x1fb4314801d0b32 0x100c6ff43ff90e6 0x15942b1800d0826 0x104c60b885c8827) (w 0x249c27f846d1036 0x1e9434c87991172 0x1e8446e81850f36 0x345457688c48ae3)) (q (w 0x2d0e1a18347105e 0x1e6448e89630ae1 0x337c42e45719686 0x206c2b4841308a2) (w 0x258c2b8846d0752 0x13fc00d88051686 0x22e448e86470b36 0x6143cd89750f32))) (q (q (w 0x104e2e287a111ba 0x3334236cb431009 0x1a64323859b0036 0x1e6c4ba87510f4a) (w 0x29b2209c5c50826 0xd0c1a3882915da 0x18ac209884e8ae3 0xffc43987ed0582)) (q (w 0x170a1ffc01d0b32 0x2032209c9431692 0x104c3a8cc490036 0x24742cd898d0cd6) (w 0x23740c2879b0f32 0x37c5e844138f42 0xcb45a1c30105fe 0x104c5d98750982f)))) (q (q (q (w 0x1e6448e859b0cd6 0x16c2209c79b12ea 0x123c71d861d044e 0x175401285c7086a) (w 0x33e416089770826 0x742cc884f0d02 0x1982113c7ed07fe 0x2bb4716441397c6)) (q (w 0x123c23347519686 0x6c2364c49886a 0x19ac2e286470b36 0x123c29c84668037) (w 0x6a236c5c5086a 0x6e67c8799123a 0x247433583430ea1 0x33e44b087991052))) (q (q (w 0x330e28983048ea3 0xcf4236801b0ea1 0x166411387ed0b8a 0x6e43983ff003a) (w 0x36c40ef8cc30b61 0xffe6688f2c844f 0x147c11383091d41 0x6c33485d507fe)) (q (w 0x5a44024227803a 0x21e45a4871f0ada 0xd0c3328b43065a 0x6c25383e9044e) (w 0x25d44a18599003a 0x1e8446e81850f36 0x254c41742278582 0x21e438fc94308db))))) (q (q (q (q (w 0x3b4c72947518f36 0x145c6688f6f098e 0x2d0c28f87509687 0x39345cc87fa8ea3) (w 0xb044b5875102be 0x1d443328ef08ea3 0xcf400e801b044e 0x89e3f6897f0c52)) (q (w 0x15144dd877d098d 0x89c2e48db11ece 0x119a113c01d0036 0x10d424783b30a66) (w 0x89c43947518b8e 0x166400e801b0ea2 0x77c18482fe844f 0x1df628f8db10c9e))) (q (q (w 0xd0c60b8961105d 0x18a43cc891d0cd6 0x5a4080826e92c3 0x1a2419288050c9e) (w 0x250c4ba8b491766 0xd4445088790de6 0x17842f1891d0cd6 0x2c5c768879b0f32)) (q (w 0x25863f6896116aa 0x7400d8751044e 0x305c77949bb8b32 0x1e6448e866b0686) (w 0x3db43eb82c50c56 0x14426342c5867a 0xd0c3be832104de 0x250c379891d0cd6)))) (q (q (q (w 0xaec315879b0f32 0x57c403883102d2 0x26ec3f78881058a 0x7400d8751067a) (w 0x3942162c2270b32 0x1df66d8848900ea 0x1fbc4408cdd100d 0x1724577877d12c2)) (q (w 0x1d4411382c50b66 0x89e2cc801d0036 0x44401383311d31 0xcf43308413098e) (w 0x1d4411385350b8a 0x6e2cc801d0036 0x31b200ecdb11bcd 0xa4a113cbb3113a))) (q (q (w 0x6c43b42c582fa 0x17841e485748037 0x170e1a785c292c3 0xd40728bd91ecd) (w 0x199c5278e369377 0x21fc44285d70712 0x77c0ba82108713 0x275a527c32b048e)) (q (w 0x351c1ff4a6994d2 0x33966bd802699ab 0x16c42f685ef1981 0x124471c4ced886a) (w 0x37c08a83049a2f 0x35dc67685489aef 0x3d7c6b6803499db 0x147421d800d1adb))))))) (q (q (q (q (q (q (w 0x14626bbc11301be 0x7846bb8549086a 0x379c2b18ced03c6 0x6940e1451999aa) (w 0x36fc6b6835f00ce 0x1a04248861d1c02 0x332c28e820b0876 0x158c00680e71ebe)) (q (w 0x293c12381df004a 0x165428c8565003a 0x278442b45198036 0x16cc62b4cd5908e) (w 0x1e6c4ba894319aa 0x16cc2e4801d0c52 0x146600d85950a32 0x26dc62bc51f1df9))) (q (q (w 0x5bc0ee821099ab 0x28f4676c00d03bb 0x10ec6df8d169adb 0x1e5c28b851501c6) (w 0x6c12380250b2a 0x35b268bcd4719a2 0x298428f82470ac6 0x18a43cd8943147a)) (q (w 0x1e6a6b6c51f02ea 0x35b43148d779c9e 0x146468b801b0a3e 0x3419d81dc9adb) (w 0x131a0eeccd1048e 0x145c5a181dd0096 0x345c19e801b1ada 0x9da0eec8790a32)))) (q (q (q (w 0x7060898e9b0382 0x1e6c4a1851f08d9 0x3b843534d178a32 0x17040b686d10daa) (w 0xe9c0a289e111f6 0x2104427800d1692 0x1e6c2b181a712ea 0x325236ac59504be)) (q (w 0x325628b851501ba 0x77400d8d170daa 0x147c64a87968dab 0x1e6c4a186d51dfa) (w 0x18a428c81dd0ac6 0x10d42a284c68a33 0x1b566d88f670a2a 0xcf436a851910f1))) (q (q (w 0x278442741dd83ba 0x18a43cd89751082 0x1934188882e8a33 0x325653384c68dab) (w 0x36c47b38515020a 0x16cc00d85950a32 0x7760ee8aef0b92 0x21d268bc2211ad1)) (q (w 0x3b0212ec87304ba 0x9743144d698656 0x7b42b5425d83ba 0x6341a9821b0b72) (w 0x1cc436b89ed029a 0xefc09486af0dce 0x318411084731792 0x237448e8a131436))))) (q (q (q (q (w 0x1e843cc89750ef2 0x39d4314814d8f36 0x9744408887108e 0x6c2ca81a709fe) (w 0x332c676418d83ba 0x172452741ed83be 0x6360c688768437 0x1f6212eccef0385)) (q (w 0x3d7c00646d785a6 0x7760ee8876949f 0x25fe4bf8b8b0ccd 0x33b60ee818d10e6) (w 0x222a07ec0fd042d 0x6340ee8ced0712 0x91c0f6418d89fe 0x17142b18a6d0662))) (q (q (w 0x7b60698a4883bb 0xbb417983091ae1 0x48c4d7815d0c46 0x213c2ac83a71456) (w 0x18a43cd8709105e 0x13fc33284770bc6 0x2314123851f0b8a 0x26bc0a38c1a842f)) (q (w 0x11cc2b883a71456 0x15d42bb81290442 0x247428f82170cd2 0x7743d088dd0f32) (w 0x2012094c6291082 0x1c24332882f1492 0x34c31481dd0f36 0x10d42e284130a2e)))) (q (q (q (w 0x345c2bb42178a2a 0x4a410b86690aea 0x1e6448e84cb09fe 0x21cc31487a111ba) (w 0x139c2098b6a8713 0x145425f84c7086a 0x17141c485350a2e 0x2104348884e8713)) (q (w 0x4a62ca851f0252 0x85c420899b10b9 0x85e31487a111ba 0x15c6417824d1009) (w 0x21cc2ca8129042d 0x16542e2833d0712 0x3b4c1988e688253 0x334426384350a8a))) (q (q (w 0x14d428b85150cc2 0x6c09485c5067a 0x20ba094c877031a 0x1e6448e81dd160e) (w 0x9944dc41dd8c52 0x6340ee801a842f 0x77c18241298252 0x4a443b418d8662)) (q (w 0x21d42eb814c8253 0x69c27f88410c52 0x25fc00d81290b2a 0x18a200dc8730252) (w 0x6c43b4129923e 0x1bcc5b1874c8037 0x17bc585414d92ea 0x75c17f41dd95de)))))) (q (q (q (q (q (w 0x151649589a48713 0xc02348c24d1489 0x5343b7491f845e 0x92c0b482a1168a) (w 0x6e00d887a9257 0x37a24acc17d12b1 0x19824bfc1db02e6 0x1a0a4dcc65f0c22)) (q (w 0x12a43a6825b04b2 0x5540bb4b458742 0x306e2ed8d6096c7 0x31da676c3bd0af1) (w 0x1cbc5a2868315fe 0x25d4267852d0d3e 0x2d163a6825904b6 0x18a63bc4f11965))) (q (q (w 0x254c3ed4063807a 0x43413b4d178f96 0xa944f74d6d8216 0x5b6369816c9ae3) (w 0x1d3419186a30296 0x35ee4a1864d19ce 0x32626f3cd971b61 0x172c3304d8b9b16)) (q (w 0x2a0c4d688109c03 0x38b627884be935b 0x38de29c8dcf0cb9 0x332a71ccdff0f2d) (w 0x22fc2b44e3b83be 0x230c32f4e438ad6 0x22fa726c5cb0a76 0x2547b248bf80ae)))) (q (q (q (w 0x370428e4e4f801a 0x159421a85b1189e 0x3a6c728c5491b83 0x351c5b1801b0bd6) (w 0x1940064e538b2a 0x351c2f58e509ceb 0x3a8604a800c9ca3 0x166472881150381)) (q (w 0x396a0e0c01b1ca6 0x19ec6c54e519ae6 0x70600d81c11b17 0x15941958e3b1711) (w 0xcf42cc8c49004e 0x184c3394e538382 0x9c21a8a571d12 0x394a762c33d0bd6))) (q (q (w 0x70400d8ec50436 0x78c46a8bb49ca7 0x8460b8ce51d12 0x6c2f58e530046) (w 0x2d144174bb58382 0x11b45a2c49310e6 0xa741648ee71176 0x393c00680650ebe)) (q (w 0x1e6c4a184ff0ac6 0x1d1445c87a111ba 0x166431487a30f32 0x7a45da801b1b16) (w 0x166462480270aca 0x2e2260bc33d0382 0x20541648ca70126 0x33e43cc88b91576))))) (q (q (q (q (w 0x305c42888290fce 0x9e2049cbb50aca 0x5d416985631cea 0x10d428a4c178aca) (w 0x7040498c17004e 0x305e627801a8127 0xb843af804b0a2d 0x35d4006803506ce)) (q (w 0x7042b188af182e 0x21e260bc01b0aca 0x1e6c751885d168a 0x1e643a287a111ba) (w 0xc2442786290f46 0x13fc6ba80351d72 0x13f426d8c4f03d2 0x22bc2ca8175150a))) (q (q (w 0x24c5da81c1182e 0x363a049c01b1b16 0x9c21a8a570c26 0x70419e801b0126) (w 0x37428b4093976a 0x7042b28b45801a 0x1e6a049c0930ac6 0x158c5a241c18e3e)) (q (w 0x1844338471f8aca 0x6c2f58093168b 0xcb471d879e8127 0xd9c2018af8976b) (w 0x1b417084c51c16 0x312c749800d0f0a 0x313c2cc8f6d0036 0x184c00d8565067a)))) (q (q (q (w 0x2be67b78e8a8807 0x2ed457c84030ce1 0xcf43a885eb0aca 0x100e00d80930b32) (w 0x1d44201877d004d 0x2e22201c0930b32 0x159457cc27b00da 0x20da60bc175176b)) (q (w 0x37744a38823142e 0x348474b807d0686 0x144c036804f14f2 0x8042b185b1001a) (w 0x362c28f8c170612 0x17ac2b287991172 0x86c5a181750436 0x14cc28a4947804e))) (q (q (w 0x6c4a38435142f 0x842444947867a 0x100c31489470913 0x32e2201c093067a) (w 0x2bbc2e484890efa 0x313a049c0930806 0x77c2d8843b11de 0x3a1a201c01b0bd6)) (q (w 0x7643becc4f1aea 0xcec2b281791bd2 0x19c400d8d470806 0x17ac473801b0bd6) (w 0x253c47749478036 0x9c06f801b189e 0x251c00d85eb1b82 0x3bf445d4b438126)))))))))) (q (q (q (q (q (q (w 0x16c45c38e15182f 0x17ac01384351b1a 0x251c5a185630036 0x24c5aa879b1286) (w 0xd9c60b4b878a3e 0x79402781351d6a 0x2d543cd8943001a 0x44c627851f0ac6)) (q (w 0x2d0c4a38b870212 0x2d0e2b2801b0126 0xcf4624871f004d 0x24c2cc8b43128e) (w 0x1c7c4628a1e8e3f 0x1c7e049801b128e 0x251e0738a911995 0x3a3c548cafd001a))) (q (q (w 0x39425a1c5650ac6 0x24c5a14b8786c6 0x310c33d8b869687 0x20425a1c01b1686) (w 0x3554142882312a6 0x4d475a83671d0a 0x9c089804f00fa 0x36340f284350a26)) (q (w 0x351c2b28e93001a 0x1e6c4a185eb0a3e 0xd0c31487991172 0x305e480880483cb) (w 0x20bc60b88fb10ad 0x374013821102ba 0x8bc1b385171d0a 0x25d419d877d001a)))) (q (q (q (w 0x18a43cd88410de6 0x3344309833d14ae 0x2d0c33d861503ca 0x6c049871f0b2a) (w 0x79600d8c4f0aca 0x79430ac5eb0ce1 0x100c00e41e58036 0x39a4263440383ca)) (q (w 0x334428b8ed30e3f 0x24c2018cd48efb 0x1df400d867b10f2 0x185420181e5067a) (w 0x22ac3fd40938036 0x6c2f58b4483cb 0x3d947ae40938126 0x79660181e48807))) (q (q (w 0x1df64178f271805 0x295e3cd894310f2 0x19ec5a1c0930c52 0x1240524b458036) (w 0x310e28f8f3c982f 0x4d409984030a39 0x35cc62785f9006a 0x250c3be44038ce2)) (q (w 0xd9c3394c498f36 0x26dc4ca4cd58bf2 0x19c43028a1e9a43 0x362e1cb84409aeb) (w 0x14e401a81330a3a 0x35cc3388c4f0bf2 0x2d145a180931aea 0x127c4524b438036))))) (q (q (q (q (w 0x291224ec74d093a 0x3c82140c5790502 0x22ac4024b458642 0x9e40b98db09b1f) (w 0x35826e0c4c70ebe 0x10842d28149043e 0x1de41728d630a2a 0x33240fb81030b6a)) (q (w 0x276c28f89ff12ea 0x2bfc4ed844d1286 0x19ec43c894312ea 0x18a443a801b0f36) (w 0x313a049cb430126 0x6c0498b43170e 0x24e1068e908037 0x40c29784a91af5))) (q (q (w 0x1d7a254c44d03ee 0x13ec2624b4382ea 0x358655d8820970f 0x185200dc01b10ed) (w 0xcac4bf46158cf6 0x1c7e38f851692ff 0x145c26381331cd1 0x37a622b851c9af7)) (q (w 0xcfa2adc1270ab5 0x4ac01a4e0b820e 0x293e1b28a4e9c2b 0x393e55d88df140d) (w 0x358443f4e51878a 0x348628f8d2090ff 0x33a1c1c3830ae9 0x21a6b0c12f026a)))) (q (q (q (w 0x8dc708408784a6 0x21a742c6751ca7 0x145a043c3c9078e 0x134510851d08ae) (w 0x36562418d949443 0x3012744c1751dd9 0x2ab433a4c05889a 0x2e3e5cf8b8e9d17)) (q (w 0x2e7e1058107004d 0x1472747c2c30f8d 0xc4004843701d2 0x3ae61b386769d6b) (w 0x207a72ec0311cb9 0x2aec3f84ec58556 0x1102768c87d103e 0xd143864f118902))) (q (q (w 0x1c3612983111806 0x17c45f4f2d9042 0x334476c8516917f 0x14543b5851c9e7b) (w 0x94c5ca8a068ed7 0xe9c1298e5e972b 0x217c421881d0b6a 0x39443f34e5f90a2)) (q (w 0x3d0a7afc83b102a 0x23743828f759336 0x39227bbc6b10c4a 0x3dde7bb84931ebe) (w 0x20c443e8e5f1101 0x204c5848d589cbf 0x20bc7af82531046 0x175442e8e5f1eee)))))) (q (q (q (w 0x100c2c985911c22 0x19c42fc86751ae6 0x3b42584c01b0cfa 0x1dd43bc870511ea) (w 0x39444114e5f8ede 0x394641b88470fea 0x3b463808a4d1ee9 0x394476887b11329)) (q (w 0x23d43bb8c029ca3 0x20c443e88810b6a 0x219472f8f468eef 0x10843bb8e511056) (w 0xd41b481330a3a 0xcf45848d7b0a3e 0x19c42ea85f90c0a 0x19f433a84031ae6))) (q (q (w 0x181600d85930b22 0x2c2642285d71091 0x136c728ccf30ed5 0x2c1658288289cbf) (w 0x2172768c30b13b1 0x21d42da85d71536 0x6c254dc3a710f6 0x6c60078353055a)) (w 0x31840be834317a5 0x3d7e3b787bd1426 0x7bac5d71ac6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222655534088210),(8,8052849504285466541877236003528728),(13,136355080093915),(14,1058466323251028140),(15,224855228514332),(22,222656339492894),(34,10404224894390134603803),(41,11363464596172608577555),(44,93091900048575592447320089),(49,10182981076687983411221),(53,959373384130732181),(67,93696215596118193891401783),(68,1396163716932083743),(69,23576045938027306682605586),(70,421968579764885573702909716409178833223698),(72,873787398823288983),(73,8744675528078796365972),(90,4464440851152175808532),(91,31133049957880832020783129),(92,10330559518033947336712),(100,4381458567216062779299190237462664),(124,102770500975310554949681181),(125,1441185969377509405),(126,792373506936298732229614698525),(135,7969952806079764340889),(141,210015244001311),(146,115465033918152339079446559),(148,572023680311025726),(150,35893496849265984064577872120484364424),(166,15384967394231975297060),(168,70124486750212318741995656),(175,139650057699387),(178,1387137825644060713),(179,2804202359321729925138),(182,14646949005897947717666),(191,1396185707164540963),(192,1878102211830980715),(194,1612358492499599401),(198,1139539910891774106),(201,70126220762172394527023240),(214,463908148705927209),(215,1333094629511577608),(216,5192611326437339501108997495529497),(217,96724986320915936273833992),(224,207270425108572),(225,5030532812734094830307495147503768),(234,6369414459848786694579663816376346),(238,1058456974851940508),(242,1711470125062791276),(246,1414215499306721333),(247,114859537981652103437107245),(249,1369127825113989160),(260,9445804950007913496744),(266,1441184869865873447),(267,36573142359167619555549221),(269,1058448728917385385),(275,8388976681),(302,337595835308606151976038265856400452518038),(320,124834799207883084621340695),(332,9408668240539762811033),(344,819747501359702073),(350,990912326625591445),(354,104465954168871),(376,12544749857003065770052),(385,995399983804268701),(393,990910129816936596),(394,11363613216609780801565),(396,990910129817329860),(398,1387139475112828948),(403,208915598319661),(406,112162871140533),(413,138551150198964),(414,129758010237125),(427,1720444882952609823),(429,115463853326510728799469599),(438,139650796044470),(439,1121514519010992287),(442,819742003801809045),(443,188573156950054),(447,7859218298442515480729),(449,1612349146650943555),(452,855787295844196525),(453,15680101798509191659587),(462,28685404098480700806685072708070102317776863928348),(466,195721458982985),(474,208922913775708),(477,70728875873038937290121284),(480,12618144951404268740681),(485,12175278980096028401733),(502,31133049971395480401772594),(504,99134795229276349808230408),(508,128106796474565),(511,129207382007995),(513,9445881511752811372759),(516,8781713147908308115632),(517,815246651786821780),(519,4827783002772374940580312335630494),(521,1139540462862434485),(529,32342123319906909152313362),(549,11585118262331840045098),(556,140754468700379),(559,130306155331784),(561,130306423758996),(566,208919692550236),(574,1153051262549876912),(579,1153052362060701777),(580,986405429537317021),(587,31132976175410885589000222),(590,1032473125813947005803440693278),(592,218259165700130),(594,119989208398040966321684498),(596,69288544848912355665586831110648954917),(598,1603328202158407701),(615,195721459048525),(648,57491017589530227767376192838092308498),(652,116561655308396),(663,3431499767861028945948),(672,138553297944788),(673,995415378645057725),(674,187473980727337),(677,1540287703517159503),(684,3505286745255513014302),(685,4649007398022665322519),(696,12483723315),(709,1153058409308299417),(725,106663500767381),(737,940872817863730640681400000556),(741,139104127639708),(754,4095654622004349616158),(770,77078319213416180847698106),(778,17114833131),(786,28991701042),(792,25233924151),(802,1153058407294771353),(809,1711436585126035509),(812,9335119975917104308377),(822,4685968442363786805298),(833,213859441066002),(834,563016481123008565),(835,216058464321554),(836,216059135492124),(837,218257487577106),(838,220457182003228),(839,224855362748446),(840,227054654545973),(841,231454445838377),(842,414377900465750052),(843,3514709),(844,3547457),(845,4686036004055584309303),(846,125736255201669285199405106),(847,213310356422684),(848,2878034374362090684444),(849,217708402933788),(850,220457316237342),(851,222656205258780),(852,15827675751098868072515),(853,213860246470686),(854,8080633278769634050200),(855,217708537167902),(856,28454830130),(857,28253503538),(858,99135717629538678218235929),(861,3252503),(862,3187055),(864,3514649),(865,138554371817629),(866,3186971),(867,3219739),(871,2877899259225504448536),(872,25692736060538478311809058),(873,3252517),(874,208919692550252),(875,9150418326008145838104),(877,24785045562638677458583560),(879,3449129),(880,3481897),(881,7969961813828573528213),(882,3186987),(883,3219755),(887,28723265586),(889,3416373),(890,3449141),(891,2924853),(892,8117553797861740019864),(893,3547445),(894,2924855),(896,3449143),(898,3547447),(899,3383611),(900,3416379),(902,563009331009085466),(903,107605171330660042675683368),(904,3800299527601094262825),(907,25233924121),(908,3383643),(909,31133049957880832020856857),(910,3514715),(911,8117553797861740069022),(912,3252549),(913,3252551),(916,3449161),(917,3481929),(918,117659959255191),(919,3187019),(920,3219787),(924,3416411),(926,69827109437534),(927,3449173),(929,414381199201959986),(930,3383639),(932,3449175),(934,27985068082),(936,1058466323251175625),(937,169328750534697),(938,1121523314298650777),(941,1121523315104096440),(942,563008781320364073),(943,828761848514101396),(945,11476992165),(946,3449189),(947,1153058408301502617),(949,120410080755863),(950,66527836299302),(952,231454580465702),(953,572013783833763913),(955,76170960747878310336053322),(956,3416427),(957,3137899),(958,208922914275453),(959,1711436583582212125),(960,4575283480918569091100),(961,423386199232135218),(962,959367887847751827),(964,136904701567177),(965,1711436584052023349),(966,37782916629923850497703956),(967,65289853400927223680278678),(968,968378385838825619),(969,118761551593629),(970,9298140916629932441796),(971,15772172434),(974,207266331328604),(975,1925266),(979,7969961822627082551445),(980,100066833662009),(982,229256563884092),(983,1720444882952609847),(988,4464526443738177142804),(989,1720477324451766366),(993,14130777986337360748585),(1049,11806479191216153272361),(1078,8043757814362546061384),(1087,93700901641122298884218921),(1096,100067638714425),(1097,846776796510625849),(1098,100066833408057),(1099,972894630655205529),(1100,972895730301067417),(1101,66525956866098),(1102,3121509),(1103,1387175209643450404),(1104,215509513912350),(1105,2877989338365145890834),(1106,31132717844420014532444178),(1107,13422469189),(1108,9187446923243293974664),(1109,208915598770229),(1110,1720444884026351671),(1111,129207382008015),(1112,185272944148510),(1113,846820508001719015980996902967),(1114,23892107372),(1115,23892697253),(1116,3383607),(1117,76171477256712379035877500),(1118,623996741686969793563887370302),(1119,382843905034723349),(1120,2804202360970796040210),(1121,1139541013624758459),(1122,139103053766828),(1123,232760535889618948029510230041),(1124,1878051627853299732),(1125,14228717637),(1126,93695551328666912121307177),(1127,93694961032856553415655449),(1128,3481957),(1129,486438793239928882),(1130,120960977428627),(1131,995399983804162202),(1132,140203705983135),(1133,1531305793096949842),(1134,3481959),(1135,2941239),(1136,98966247743509),(1137,4464364296557258154004),(1138,3088741),(1139,17114833134),(1140,17114833103),(1141,23892369444),(1142,1148531167496462494),(1143,140201558532283),(1144,17114800366),(1145,563010433742094389),(1146,1630371791967707210),(1147,136903627808918),(1148,71939646596765414036332702),(1149,195718774595620),(1150,3383655),(1151,31132422646974139901181972),(1152,11363757331797856657444),(1153,1121523315238314134),(1154,1121496924677259414),(1155,4464382312605236477972),(1156,197370860912702),(1157,3137879),(1158,13209409044479287640143),(1159,8120729636),(1160,1148544912062988454),(1161,544992184458739750),(1162,4464391319804625338390),(1163,37782953604471293047193628),(1164,66525017341988),(1165,66527836299334),(1166,3383679),(1167,846779546028302490),(1168,69827109437495),(1169,37387355201577),(1170,1121523865061073065),(1171,3416405),(1172,227807264501303328064137478169),(1173,38387342839913744695730217),(1174,3136315827835799674905),(1175,1040432131384615062),(1176,25703686200),(1177,27918278712),(1178,4464526444837890195512),(1179,544968543952085028),(1180,4058747614811979849778),(1181,2548021),(1182,1153058409375523017),(1183,1153058408234655928),(1184,1121523864994226360),(1185,3416445),(1186,3121529),(1187,1058466321573306515),(1188,563016480049299512),(1189,127008023011478),(1190,140754603008190),(1191,129207314800794),(1192,20737310770),(1193,208915598639163),(1194,1121500773102297238),(1195,1540282755446382662),(1196,752167665607172152),(1197,1139515171880214682),(1198,572008833682415657),(1199,1860056470931521615),(1200,1612358492499927119),(1201,210015244378174),(1202,1121515067961417897),(1203,25703686199),(1204,544969643799281696),(1205,3449209),(1206,990910679573176521),(1207,140754200223945),(1208,64079267288767121828520082),(1209,16980484252),(1210,3416421),(1211,572023680512278584),(1212,1153058408301519029),(1213,140754200355032),(1214,113262516822174),(1215,9482675895416372175011),(1216,69827109437502),(1217,3121493),(1218,3121461),(1219,3136315827836806266900),(1220,37782326334113491792052260),(1221,210564866203716),(1222,1720444883556876367),(1223,986392784549527699),(1224,1121523865061089461),(1225,1035941177416278213),(1226,1711496513744511068),(1227,11585118262331840045082),(1228,139104127262901),(1229,1612349146651091017),(1230,2941285),(1231,28413151353713250492006420),(1232,1724930340168548422),(1233,210015244501047),(1234,195720317935657),(1235,17114800363),(1236,3137917),(1237,4686036005156035461182),(1238,1720477324451766382),(1239,544986138151632964),(1240,3448953),(1241,69827109306430),(1242,3407993),(1243,3121273),(1244,139103859081404),(1245,8080633284267863400622),(1246,25233924149),(1247,118211527385238),(1248,9372067505057135509588),(1249,9445777927860393476271),(1250,1058450378587398298),(1251,136903761928278),(1252,70126220762173494508462216),(1253,140754468643004),(1254,59377587757097),(1255,486439342995816521),(1256,196271215050844),(1257,563008783468109897),(1258,11363577188362316300313),(1259,208915598639157),(1260,25692367161692399082029097),(1261,208915598762076),(1262,12618036868861838114889),(1263,8121057348),(1264,195720318197833),(1265,25569148978),(1266,12544200349122673680409),(1267,1441184320042999840),(1268,1720444883825385527),(1269,14020561422897990426726),(1270,896368328881499156793367478314),(1271,11437260579666835972118),(1272,11363757330148387864596),(1273,8539483772722273414750446920589334),(1274,96725429042773705840017453),(1275,1441185969377484837),(1276,1261037034668236822),(1277,38387453335714659312222246),(1278,3468379744108913549337),(1279,208915598762044),(1280,139104932913336),(1281,195720251088973),(1282,3136320333084090449948),(1283,1612345296145539113),(1284,115158154280041279920726066),(1285,131407344656581),(1286,93694961019345754533543961),(1287,1711436585058926652),(1288,1751948089373245458),(1289,1612358492768493606),(1290,1121499673590669476),(1291,120410819109066),(1292,68726657941564),(1293,1612358492768493638),(1294,13208440772759500021833),(1295,140204713017564),(1296,1053962723153600659),(1297,544983389372350514),(1298,8121057316),(1299,1531274456680013844),(1300,140754199945385),(1301,66526158331940),(1302,1121496923871953046),(1303,1531274456680013892),(1304,11364045560524539576356),(1305,1531274456948449353),(1306,12617996332616565317657),(1307,544983389372465174),(1308,14056689230934203318292),(1309,195717633581097),(1310,208919893876828),(1311,3800452668132514504777),(1312,140204713124055),(1313,15705358483),(1314,27716632626),(1315,977382834300985491),(1316,1414164371814653978),(1317,1612349146650828835),(1318,3449191),(1319,77078319145840743074250911),(1320,1612349146650828841),(1321,93090424309049696622772249),(1322,1121523864994128056),(1323,207274855186618),(1324,1153058408234393753),(1325,1076489516310028442),(1326,126038486647562444502089764),(1327,11073953860),(1328,959370086870974611),(1329,140754467790909),(1330,11363464596172608782377),(1331,13624737989),(1332,68727597662261),(1333,563016481123303480),(1334,1139539913039372460),(1335,210564866080828),(1336,14056689230934203318308),(1337,37782326334113491792052265),(1338,12617996334815924117529),(1339,4612100382032457539620),(1340,17114685630),(1341,8634062628077853696147),(1342,544985588529823794),(1343,38387342839918694645776454),(1344,140754468831293),(1345,210015244632123),(1346,126457663258823),(1347,959370087072440473),(1348,17114833127),(1349,8523364143188296319128),(1350,4612100383681657872406),(1351,127008023158985),(1352,5111749118739917238046242779857058),(1353,208922041360443),(1354,140204713124078),(1355,11363464597822077575204),(1356,139104127262869),(1357,76775423585594495310929993),(1358,128656686538949),(1359,3984766966688922378281),(1360,13691846853),(1361,118210789105823),(1362,1153061706165313710),(1363,140754602803387),(1364,1121517267924459668),(1365,102266795630643),(1366,140201558532279),(1367,851282596235452572),(1368,414381199202000932),(1369,3394583760615760109609),(1370,140204444180655),(1371,11437247068867953836070),(1372,1396148323836420134),(1373,1396172513293557801),(1374,8634112156675551232155),(1375,7822248249101095469202),(1376,140204444549336),(1377,112712626946228),(1378,139103053717676),(1379,1720444882482872351),(1380,1720444882482815007),(1381,140754468692181),(1382,1040435979809480854),(1383,11585127268431583174682),(1384,1040435979876753577),(1385,981901272838471763),(1386,1058450378654703779),(1387,1720444883825385566),(1388,7527127368819182772372),(1389,210564866211900),(1390,14130629346660748550169),(1391,60755311598650549368701076),(1392,12080996517),(1393,3121495),(1394,1540300897656692806),(1395,3121463),(1396,11437481256048577101871),(1397,8744810636617775857818),(1398,1139539911093215405),(1399,15906726044),(1400,563016481123041336),(1401,15532428756830967447588),(1402,65289410679062857581273236),(1403,767598994579597709721581092926),(1404,8670929084730360234146),(1405,1135019818724262044),(1406,1135028616360861876),(1407,195721459228740),(1408,8633891473697612832933),(1409,1144042956669296749),(1410,7822257256847622438975),(1411,210015244501051),(1412,9371999941715869622344),(1413,8781713157803979694253),(1414,11437260581316170539046),(1415,139652608213087),(1416,1058464122952671383),(1417,1693453527530406009),(1418,572023679438250040),(1419,98967321780281),(1420,1540282755714834454),(1421,567654461237064957555474871973295283519509),(1422,1531273906789957709),(1423,45083936596009),(1424,25703366706),(1425,228706942173243),(1426,3088699),(1427,195720250761257),(1428,1153058409375260825),(1429,155585324793874),(1430,210023767326782),(1431,229253677801525),(1432,16712015974),(1433,1144016572148334655),(1434,1153058408234410137),(1435,1153058408100192409),(1436,140754200355000),(1437,15532428756830967447572),(1438,38386272807148185243189276),(1439,7220852289221612606357741884391452),(1440,11437553315291949621270),(1441,6789217065776499146900),(1442,614088988361421655287255613493),(1443,968378385838825625),(1444,27985420365),(1445,229254281846834),(1446,118761685704857),(1447,118211795673241),(1448,1153058409375523029),(1449,4686017981958144327735),(1450,206720266993785),(1451,990910679573160136),(1452,130306960498860),(1453,136903627808791),(1454,125736255201669285400739895),(1455,213860716535842),(1456,1612349146650714147),(1457,11544101029),(1458,873803341943267476),(1459,207263445246007),(1460,1153060608599883932),(1461,98966449619093),(1462,136904701575352),(1463,1630363545428926506),(1464,101561870254054912559489049),(1465,11363577186163293044765),(1466,11363577187812761837597),(1467,1540282755446382614),(1468,75264192528649149941842056),(1469,4464526443736432287763),(1470,1697925783156621341),(1471,940929338613965645640641241138),(1472,1040449724778659998),(1473,1040449724912951449),(1474,1144031967324389459),(1475,74961296981947241467150484),(1476,15771910290),(1477,128651384184935),(1478,22884794418),(1479,3320756231030534529047),(1480,4685936913318104653894),(1481,1540292101295194191),(1482,3800398612840478859305),(1483,1531274456545533971),(1484,15495837047792337354805),(1485,136903627563161),(1486,59379131383858),(1487,112162870960283),(1488,1540282755445907475),(1489,1153058408100200601),(1490,14056842373115293614154),(1491,1342130966160039973),(1492,209465488687166),(1493,66801121355896757796634760),(1494,114912791191752),(1495,1148521271623344298),(1496,208915598368813),(1497,195721458720809),(1498,1058463023038374052),(1499,83418980863148113956872210),(1500,810733705035440277),(1501,12765570287955625025562),(1502,1720444884026613839),(1503,1697978020294991980),(1504,1720444883556851791),(1505,990910129817362633),(1506,70125667436420724566597785),(1507,9187518980837935972488),(1508,1765463285496799278),(1509,15503736978),(1510,1892498),(1511,100065961246871),(1512,1058458075168858268),(1513,1121500773102297254),(1514,229253677752355),(1515,64684578847892563729506450),(1516,104466155413658),(1517,9371630605862884007959),(1518,20871528498),(1519,75264377018611734270156972),(1520,3025531771256398299158),(1521,139101912670389),(1522,31133049908326391303356434),(1523,195720250826797),(1524,208915598639149),(1525,3136257265096450080786),(1526,1121515067961442473),(1527,7969822187946138304648),(1528,126038634248575665075347511),(1529,1153058408301404313),(1530,1153058408234295449),(1531,1603328201487458345),(1532,65289927187889774153334920),(1533,11437553313642615029798),(1534,115463853326510728799469615),(1535,1387139475112869933),(1536,68727597793340),(1537,208915598770235),(1538,23891517517),(1539,13245014476742516326422),(1540,68727597662268),(1541,12175256455500821782597),(1542,563016481055932472),(1543,3800452665383399792690),(1544,856711333598510710317392740415),(1545,93696436745360302324047897),(1546,7018411948854286449054533474811925),(1547,963857191877664917),(1548,1751970081485447198),(1549,2251612416306386509845848935120924),(1550,37782326334113491792052244),(1551,25569468471),(1552,115457101651563058035015710),(1553,1787975785941057554),(1554,1121523315305283753),(1555,579413671530262612657850040474),(1556,11806479191216153337904),(1557,38388006868658304236109877),(1558,792319406362154828956076138533),(1559,1148547110146531482),(1560,1144045709810909342),(1561,1612349146651156559),(1562,1058450378587496602),(1563,8781695141206178521257),(1564,1531292598890307604),(1565,139104932913368),(1566,1711436583985127484),(1567,1139513522209980564),(1568,12617996332616766644249),(1569,1135035763790397561),(1570,12397689239996937568264),(1571,229253879095315),(1572,207273646833789),(1573,1035932928931324066),(1574,140203705983159),(1575,17114669246),(1576,140203504820414),(1577,17114833086),(1578,1720444882751512638),(1579,1711489366919381117),(1580,37782953672049479398031388),(1581,1540300897656692758),(1582,1441249191698858040),(1583,195717969240100),(1584,1720444883825385534),(1585,1720444883556819023),(1586,1148536114761744543),(1587,1720444882751307807),(1588,1711436583984922653),(1589,117658147291287),(1590,25502392365),(1591,3210116314929519992857),(1592,1387139475112747028),(1593,107598382784731776127565842),(1594,3992318001811002084079546990054010034137038866),(1595,990909029500231833),(1596,9187325324954648723604),(1597,8154442768665032343698),(1598,102266259726501),(1599,851282594758877330),(1600,981897982089142466),(1601,64382716206256697879199880),(1602,8120844338),(1603,1720444884026613847),(1604,130305551278274),(1605,6288116494234483464275679225823288),(1606,11437260579116945915942),(1607,1396149973036736550),(1608,3468379744109651746869),(1609,767598993546580010801077567526),(1610,990909029634605204),(1611,9445854463213790085174),(1612,1153060608600146101),(1613,140754468700347),(1614,1121517267924459716),(1615,70125372288515545213763736),(1616,136901614280841),(1617,1121523315305259177),(1618,76171477274726777411141752),(1619,8486331036854419472534),(1620,1139515171880214698),(1621,140754199961769),(1622,837769594638147638),(1623,23576045938032805247467550),(1624,126458200178887),(1625,990910679572979865),(1626,1720501510016426046),(1627,26297162121900239830269977),(1628,15906439365),(1629,15237474527328594444361),(1630,4706088535477877643381044008992904),(1631,990912328102273171),(1632,986401581649322158),(1633,8154447280511064170666),(1634,1711436585126027341),(1635,93091900062088041737895956),(1636,195721459228708),(1637,986391685037899923),(1638,1441211808303480877),(1639,7822248249101095469207),(1640,129207382008003),(1641,11437553330685045260313),(1642,140754602614959),(1643,210015244574767),(1644,12618144951404268347417),(1645,93090424327065744601022489),(1646,68726724927529),(1647,544986138285875268),(1648,11437526295343385591830),(1649,1121523865061089433),(1650,8080592741425252499626),(1651,208915598581789),(1652,12618144960200965808201),(1653,11363757330148522106900),(1654,196825936879654),(1655,118211795427478),(1656,140754468823260),(1657,126457461932231),(1658,572017632728301606),(1659,572017632728244265),(1660,25233924137),(1661,101167216959525),(1662,14021128878653820608619),(1663,210015244501023),(1664,544986138151632973),(1665,1121523315103957145),(1666,878300893853974677),(1667,1720571878760570927),(1668,195720317820963),(1669,11437233557519181594646),(1670,855785096552456355),(1671,959370086870974617),(1672,103912238424172),(1673,990909029500002452),(1674,1139540462862295221),(1675,14020660505390139277336),(1676,4612172437977026674708),(1677,1396185707164639270),(1678,1121514519010648211),(1679,1711436585125765173),(1680,1053963821322838137),(1681,959366237774971033),(1682,93090424327065194845323289),(1683,569516497928940579173858312344),(1684,810737553594581141),(1685,968374537346662553),(1686,1148520721666203814),(1687,1878051627987542084),(1688,959351393294139539),(1689,98967321829435),(1690,118761685704863),(1691,70125667485961969869537416),(1692,77380550735813898563551256),(1693,1153061708111470767),(1694,1135011022027194517),(1695,855785096552505513),(1696,138553163677893),(1697,119860995530845),(1698,102265051635863),(1699,138553297895597),(1700,986399381552087186),(1701,860289795624386711),(1702,100066832883765),(1703,1058463023441027221),(1704,11437247068318063804438),(1705,1053963822665654466),(1706,102266796671027),(1707,486439343130058825),(1708,4058770141606545367113),(1709,572015983460802601),(1710,229256563884091),(1711,572025878461775931),(1712,7969853728537095381128),(1713,1878121449526247531),(1714,13208841652501574672487),(1715,572025879535648827),(1716,842274297536159913),(1717,14027415752),(1718,101167217778845),(1719,1896066026497024068),(1720,11437526295343385714710),(1721,17181958351),(1722,1153061709319839964),(1723,1697959326180679772),(1724,118211795869897),(1725,8117553797861740110010),(1726,8707709976289488486437),(1727,140203236245679),(1728,963877533245440151),(1729,64685132308770366667554967),(1730,69823399110542519071654035),(1731,119860459299015),(1732,9445872505651323117724),(1733,128656686547147),(1734,71939794188730202729169068),(1735,208919289897068),(1736,986405430141468826),(1737,986406529451737274),(1738,1076480721894891706),(1739,1067454278904684692),(1740,1135028614817333420),(1741,1135028614817333413),(1742,76170481055971205189116057),(1743,126456052383783),(1744,973113960970621588436232142866),(1745,1067456477927940244),(1746,9445872488607349317780),(1747,15503474834),(1748,1387141674135920659),(1749,103915929772194),(1750,76170481055971205122007193),(1751,968391031027605652),(1752,121510733455532),(1753,1139541563380678826),(1754,115461787854213491823665214),(1755,9408884439712907468966),(1756,127007486189734),(1757,13135468919956313620525),(1758,8032715709445342431404074367025188),(1759,16040943774),(1760,66196547819683041766604948),(1761,846820508001935232743575797814),(1762,626463553862685261213461602450),(1763,115457101723629448165965854),(1764,74961259975859206752632996),(1765,140204712829115),(1766,626468994619286449688080244892),(1767,139101912670395),(1768,140754468700341),(1769,1121499673456353443),(1770,1153060608667197621),(1771,140204444393673),(1772,140754468642997),(1773,873798944366583954),(1774,100065759666233),(1775,1121523865061089449),(1776,1121513418693992617),(1777,136903627808966),(1778,136901614297225),(1779,71637009259452786955165844),(1780,121510733389978),(1781,104576695492558151838416922),(1782,1040432681274646678),(1783,17114718366),(1784,8707921676260649328809),(1785,855784546662473897),(1786,1040449723100807318),(1787,8523364136590219919510),(1788,1040435979809628329),(1789,22971509232241996432949276),(1790,16040911006),(1791,118210789040275),(1792,1139539913106489500),(1793,127008022913175),(1794,927846539149631662),(1795,113262516986039),(1796,8523364145387923792055),(1797,1135011022429847707),(1798,990909029164458135),(1799,7969952814327376576658),(1800,1148531167496429742),(1801,986401580642582683),(1802,113261375922331),(1803,140204712829109),(1804,981888635099136155),(1805,968391031027835033),(1806,6936804533563641110676),(1807,76472491149944878255120537),(1808,990910129817165977),(1809,12544767872495180750916),(1810,544757999817130445397331189810),(1811,140754468380845),(1812,1612347497383321641),(1813,102815747006615),(1814,990909029500354713),(1815,64080005230591513344573586),(1816,3080440),(1817,1148549312391266462),(1818,76170812957749643903467588),(1819,9445872506202220093627),(1820,1058464123221196983),(1821,8670956106328527184019),(1822,1860115304400543806),(1823,4746653354685328531133538251554872),(1824,195728774242372),(1825,13134568215973757943826),(1826,1040448624931545237),(1827,14094366414690983952478),(1828,963886880972759098),(1829,534854176828936405283429826696),(1830,9445872506752915431611),(1831,463909248486006825),(1832,8486488672189306847383),(1833,1148549310444986551),(1834,139651869827258),(1835,14130777976444977340457),(1836,206720401080441),(1837,1148531167496462510),(1838,113812272791734),(1839,69521315274641192764522647),(1840,138552223965370),(1841,11364329358777843515516),(1842,824258248618221716),(1843,990912327766728866),(1844,102265185853589),(1845,136351656124469),(1846,986394983572717723),(1847,873787398487720084),(1848,14020579437296499900508),(1849,846776247090618516),(1850,873797844385079445),(1851,968380584794800279),(1852,959373385405841557),(1853,111613651992722),(1854,4685954936512707018802),(1855,1121514518004285595),(1856,1616862092395864126),(1857,8707921659766834151599),(1858,1153061708380094647),(1859,1058466873409388702),(1860,846777347407716521),(1861,140754602803383),(1862,1058466873409495202),(1863,810731503931039796),(1864,918837140468826260),(1865,8670965130570749173946),(1866,8154447278862400741562),(1867,824258248953856148),(1868,139650460450984),(1869,121508182917277),(1870,1053962722549948575),(1871,1135024768069632083),(1872,968380583385440407),(1873,138546586026044),(1874,8781587038872203018398),(1875,8080547705979137245346),(1876,37782326455713980400181273),(1877,1058466322579832990),(1878,837769594772381754),(1879,129207314636955),(1880,66196215769284165007417492),(1881,207274854154332),(1882,986402130935365788),(1883,1058452575395954836),(1884,140203705950383),(1885,77682892686580051850346687),(1886,1121524414011711682),(1887,1049442079418425492),(1888,846777897163530409),(1889,1135006073419169829),(1890,1053942376483864633),(1891,1040432681140420756),(1892,120409946628290),(1893,1040435979809579158),(1894,8117540287062723698850),(1895,7859231816388424515733),(1896,25692367157188799454658601),(1897,1058466321975730331),(1898,9408893440865653530814),(1899,12483289151),(1900,986394981894971547),(1901,527423211087881405179851079816),(1902,74960116246193741512245396),(1903,229260388876347),(1904,544982289659494429),(1905,846820508001989285834708910162),(1906,846820507485345285507434299446),(1907,767592345487607844760214749240),(1908,13208332675371313324073),(1909,1612415123858505815),(1910,846777347407683748),(1911,1144013269855313977),(1912,210019204194414),(1913,1035930177400258623),(1914,106663500800151),(1915,126452360929387),(1916,1720503715952541823),(1917,1720503715952058462),(1918,1711470125062791260),(1919,572025879535517755),(1920,75263454537274165730443410),(1921,1121496924677275796),(1922,170982447480891),(1923,11364230276286700634171),(1924,113811936993429),(1925,8634067138823836876949),(1926,69520392793304724877361301),(1927,1040435979876753583),(1928,1076488967493869762),(1929,70730646904592900950057044),(1930,7748766872050261587590893558546460),(1931,1697926885688533062),(1932,1035927978377003071),(1933,5152301556430949232298961428217982),(1934,76773504971112083230613572),(1935,7822239234750920949799),(1936,74962034712087604405026876),(1937,1053942376886517823),(1938,990912327766728876),(1939,15704498285),(1940,208922913775676),(1941,8634112146777865838632),(1942,74960115993965770475790362),(1943,12618036868861838139465),(1944,954862088324022309),(1945,1612415124798767214),(1946,1697995610467500124),(1947,1135009372759335004),(1948,1878139598783594588),(1949,1697995613688774748),(1950,1058466873409290399),(1951,837739358068654172),(1952,1135009369202344028),(1953,93700237423229859704143944),(1954,14832697541),(1955,108207347321653604620550230),(1956,1144016572147818555),(1957,1116991672023973949),(1958,14020579464784290562140),(1959,1039945803960003394480294527029),(1960,8633923006041897058458),(1961,70730240963632739168567443),(1962,986399931912011934),(1963,990912328437612690),(1964,66801232166982083801284756),(1965,74961518347386872703516853),(1966,1035946125419937942),(1967,125737472542728387660963943),(1968,990912327632511148),(1969,7969952814328316182679),(1970,128107534688406),(1971,120410818838682),(1972,23576857594774247088308249),(1973,873798943896707223),(1974,959377234703327385),(1975,990909029164687507),(1976,92369178271801),(1977,7933005284633897877655),(1978,616560335005066830184706826343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d42eb8d67105d 0x39446f14f7790ea 0x3ddc43d4e5191ee 0x181643988790c0a) (w 0x3c0c65385630b55 0x45413b4f778aca 0x145c2d584350a92 0x138473f85630ed6)) (q (w 0xb2c7bb4f798aca 0x397e72f84dc9eef 0x351c19f817704e9 0x33cc28e85150212) (w 0x3a642b28f771ef2 0x164c2c88e5f0c76 0x3de600d8605134e 0x206c1e284931729))) (q (q (w 0x3ddc3f6885d109e 0x20bc30285931082 0x57c00d85911ef2 0x18144d38593105e) (w 0x5744c34b958036 0xe9c13b827500a2 0x6c61d381b0930f 0x2004159824d13b1)) (q (w 0x29743b74f798fd2 0xb5c279812c9ef7 0x393c40d412d80e6 0x217442087ed078a) (w 0x1644417815f1eee 0x16445ca8e510b26 0x21cc302801b134e 0x57402882788c0b)))) (q (q (q (w 0x814103827a972b 0x21641d388489ca3 0x3dfe2d5875e9efb 0x19c469d85fb1c21) (w 0x1b43cf4d3b8cea 0x219c49487dc9f03 0x8cc0d24f8390b2 0x14546798e389f0b)) (q (w 0x33cc73f4e3999a2 0x2e727c3c5170a2a 0x15c43594b9d874e 0x237c6454f898926) (w 0x266432f48df9e8e 0x389c4628dd09333 0x6c3028c8b8cfe 0x1fdc5c28ab29e8f))) (q (q (w 0x3a62559c80f1092 0x2e342584f8b9e8e 0x6c2c98f8a9f1b 0x3e3e04f8ca69f17) (w 0x3c460048f110a39 0x3e4632080c709ed 0x1ec7c8863b0191 0x352c09781331e22)) (q (w 0x14e429d8aad06d6 0x185447480191aea 0x19d411b85911482 0x6c7c58a950cf2) (w 0x1ff203dcf470c0a 0x3263ff88011aae 0x1ea6bac3a71f19 0x3c2a03dc01b0b26))))) (q (q (q (q (w 0x12fc082833d0b96 0x14d431a84c30a2e 0x6c302807b1596 0x21d4495881a80f7) (w 0x213c43d88050fda 0x21d46ad881a8c0b 0x9da495c87b0fda 0x190a46dc62311b6)) (q (w 0x3d1e2768d5b85b2 0x1acc09184930ab1 0xb2c46d4f8b85da 0x3e2c2b882531036) (w 0x1eac2f1873f0e0e 0xd1c77f84770f62 0x21ec7a0846d0622 0x21cc43c884f105e))) (q (q (w 0x351c6cc851f09fe 0x12c08280789e83 0x15a42ea8486820b 0x23441d3899b07da) (w 0x382a1f6c4930d62 0x9e413b8f0302ea 0x3e1c243c517020a 0x1ec32184ed09d2)) (q (w 0x9e47308b9e9c17 0x9e25cfc10504ee 0x159400680651686 0x334428b8107067e) (w 0x13d44208a9b130e 0x21cc42e84931e82 0x334a032c879109e 0x261e129874d0dfe)))) (q (q (q (w 0x1f544c384871035 0x213c42e8493105e 0x121c0328642890f 0x1967a0887b00f6) (w 0x31b42f18557122d 0x318c58388ab19ce 0x1acc3de87b11de2 0x1944028571165e)) (q (w 0x20bc427885d0926 0x196439887b10f2 0x174243cb3b1731 0x1c046a84917856a) (w 0x137414f807d1732 0x1f545cd84ed1036 0x382c4028571122e 0x21ec188834700ca))) (q (q (w 0x3d0443c884f105e 0x261e3598b9880cb 0x1fb455d8bf10dfd 0x21ec16582d51036) (w 0x245c16c87d49537 0x2a6c402857102be 0x20bc43d83470622 0x1944398879109e)) (q (w 0x3d7428e40659e82 0x13a401a8133026a 0x194425782689537 0x1eac37882d905e2) (w 0x273452287ed0e76 0x201418885b50926 0x20bc43a857110ba 0x18fc14e89a7109e)))))) (q (q (q (q (q (w 0x17e403d8ac11536 0x19f433a8d7311e2 0x2f7455d42f180ca 0x206c3f6849304a6) (w 0x213c417887310ba 0x18fc17882cb05aa 0x17e403d8ac11536 0x19f433a8d7311e2)) (q (w 0x2aec69c42f180ca 0x237438283ed119e 0x124c12986b10c4a 0x215c74288651046) (w 0xd0c17888371102 0x2b0454d863f053a 0x35cc47885f900f6 0x196032867d0cea))) (q (q (w 0x210a178c15d11f5 0x201c3f787d718de 0xaa450643ed90be 0x93448b4a0d84a6) (w 0xb2c31f4b3b8622 0x1fd476188fe9687 0x4bc0a048ff9046 0x397433b4bf1822e)) (q (w 0x31be16c863e98c7 0x334e14f82a90f8d 0x206a59dc3471675 0x127c5084d39915a) (w 0x35cc2fc8a9a9423 0x362a54dc6710cea 0x185422c851d0a72 0x8dc1b581331ae6)))) (q (q (q (w 0x19433c8a950cea 0x19e433a8d73155a 0x1743e84d5180ca 0x1bd435982690926) (w 0x20147c186690f7e 0x180c11a81c5053a 0x11f4184820b0baa 0x25cc123865d0c32)) (q (w 0x1f4628f853b118a 0x213a6c5c67f08b1 0x19fc6c5815f0fa2 0x1ec4178f491916) (w 0x1946458d551aa2 0x188423e84908fa3 0x231412389731c17 0x116416d85390a76))) (q (q (w 0x1ec3e8896f0c7e 0x1f460328c8b0cfe 0x382a302c60510e5 0x23144b9865d040e) (w 0x1812742c5390a76 0x1f446c58e850c8a 0x322c33f8d5100f6 0x29414d47d180ca)) (q (w 0x290c0178237046a 0x81c30c847d0c06 0x14ec46289730cba 0x1ec3e88b291b16) (w 0x8d66a880650cfe 0x8d44b78e8508b1 0x8d6032867f00f6 0x10540e385650349))))) (q (q (q (q (w 0x82c31f863d05b6 0x81c30c85ef0c42 0x19744628c8b1d0a 0x69633f8cf10b8a) (w 0x3a140d284f50c79 0x3a620d2c67f19e2 0x322c11a81a51956 0x3544032807b0cfe)) (q (w 0x6961d38f4280cb 0x8d6427849310b9 0x136a20ac4ed0c85 0x116627484dd1ee6) (w 0x28322f7c2530d65 0x2072301c25317ba 0x278c77e47d19166 0x23a45568c529167))) (q (q (w 0x2d661078b5899e3 0x302a1c7c38f1901 0x11141e54c0b888a 0x11161728f488797) (w 0x2f7a5c0c19f1701 0x3a4c6684bdf841e 0x77601081dc9903 0x2b626a8c4bd1e15)) (q (w 0x946d24ad9804a 0xf261e48b909b17 0x2cfa077cdc501dd 0x11dc1ce4b3f8bba) (w 0x2e465ac8bde873b 0x387a5efc4951bd5 0x158c75b4da585a6 0x37ae0038f8e9b8b)))) (q (q (q (w 0x3b6a077c00701dd 0x10dc75d4e1f8026 0x245e19089169d27 0x21da58dc4951635) (w 0x17c2594eb780ca 0x3b6e583887a9d77 0x2b025cbcb971c85 0x31ba721c59109ea)) (q (w 0x1872637c67f0b26 0xc2c7bc4f0b840e 0xad43e44f41907a 0x3d2625582688f93) (w 0x3d763a9893b1575 0x18627b9c9e50fb9 0x236a22fc61f08be 0x249c4a1874d147a))) (q (q (w 0xb542cb863e8c3f 0x26664cc8a1e9ef3 0x287e33d8e27118a 0x2ad47c1ce5b0ce9) (w 0x2ad633e8d730cfa 0x1ef27c7c6271d6e 0xc843ae4f919ac6 0x23ca3aec8750fda)) (q (w 0x21d428a85d70842 0x229c25848f38a3e 0x26a64d489fe914f 0x13d47c9c5910c85) (w 0x3e5e45f82669f2b 0x92c1a6829f130d 0xb447ca88a6930f 0x1ec439f89e50faa))))))) (q (q (q (q (q (q (w 0x68a453c49313ae 0x279614a829b059e 0x147c46a879f11e5 0x21cc4c3881b114e) (w 0x213c24986271d6e 0x21e442e8f8f10f6 0x25cc32e48a7900a 0x326c29c853b1b9e)) (q (w 0x3adc45389878cfe 0x10f466048a78c4e 0x13d42cb8d5a9f1f 0xbc7c78a4e9ab7) (w 0x30ba7ccc0e5138a 0x196a3cfc79f01ce 0x92c5fd4c2f9c6e 0x1f9c15988151e3e))) (q (q (w 0x3e6e1b286749c6f 0x326a7cec3c70ae9 0x2f640f34e859d0a 0x31447cc80349f3f) (w 0x37c7a84f998f3e 0xcb27a8c32d004e 0x38ec0064fa1886a 0x5dc1058cca9c77)) (q (w 0x124c4cf4fa38ec6 0x251c7d0851c933f 0x3adc5c48fa181ce 0x3e962b288a70c4e) (w 0x1a2a139c2730609 0x16d443c4fa784ae 0x2f5c4824fa990ea 0x123c20c81b717a6)))) (q (q (q (w 0x347a883ad072a 0x290c55f817102ea 0x175c6ac88411f2a 0x3adc7d4887b10ea) (w 0x32ac33e85930c4e 0x229c7d28c8b05aa 0xe0400643ad90e6 0x108465f8dd30d16)) (q (w 0x147c29583090d46 0x19346738c6d0b42 0x9544a187790c96 0x19a473e87bd04ae) (w 0x21e41a685d70b6a 0x3adc43d88751036 0x3e941d684930c4e 0xe0643988a71916))) (q (q (w 0x213a1d6c67d1451 0xe0645383ad0702 0x21ec43a8f7510f1 0x229c6458fa510e6) (w 0x2f5e4958872914f 0x2ad41c08fa5114e 0x308a1c0c6271d6e 0x229e258825704aa)) (q (w 0x15221c0c38110b9 0x2c043b14c2381be 0x253c4be82969603 0x1e44073809f06be) (w 0xb3c2b18565001a 0x373c21a8cbe813f 0x393461747918cae 0x1e463c88946929f))))) (q (q (q (q (w 0x14524a3c20f0681 0x1472617c4db19e6 0x13741c98d59979e 0xa7c4f74dd389b6) (w 0x206c1a6880513df 0x136a73ec7011c9b 0xa9c3ef4eb7872a 0x33dc3f84fa5853e)) (q (w 0x3a0450d4fab90fa 0x34fe1ae8d3e9d03 0x3eb620d83911a6d 0x28b27d7c1590535) (w 0x376e26c83951bb6 0x3ec643a834d1d01 0x354e28e8d530a2d 0xb3c5f64fb3979e))) (q (q (w 0x3c0c0aa89709f6b 0x25c61658d271bd6 0x1f54402830b13a9 0xa124eac82f109e) (w 0x1bd44ea4fb7869a 0xb5c20a4fb98f7e 0x8b411982fe9f77 0xd3412589169f7b)) (q (w 0x21e440d87d5100a 0x33cc6ac4917909e 0x3eca6acc4db09ba 0x136c26e8dd307aa) (w 0x3ece33f8caa9ba7 0x39c632585b51ce1 0x201443a88f313a5 0x23ce42788791082)))) (q (q (q (w 0x21cc1c0809f1f66 0x23ec4ce8a1293a7 0x1ec24cec847110e 0x1dc64ce864f0ee2) (w 0x1dc44298f7510ad 0x276c44e856e8ee3 0x220443e83a70b6a 0x5f43b888511086)) (q (w 0x175430783090396 0x1e4242851f04ee 0x8c217848b1ec2 0x5d40b88f51001a) (w 0xd44e98ccf02ba 0x290c6ed84e10142 0x164c655809f0c86 0x2e6c00b82cf1a7e))) (q (q (w 0x3a1203ccfb30702 0x3d1c48b409f8cfe 0x27e2c9809f0702 0x1bcc3a68f490c9d) (w 0xd3414f869d1286 0x27a3b8c24b0642 0x3e84006409f80f2 0x26762b1889d8aca)) (q (w 0xe5c1ca8e7f0a39 0x2afc0b8856713a7 0xb547a3899d1486 0x164c1c08079013e) (w 0x19fc48b407990f6 0x333e2da8808813f 0x3d1c4b78fb5013d 0x164c03c84e9124a)))))) (q (q (q (q (q (w 0x253a03cc87b0702 0x2545c4409f8cfe 0xe04276809589ba 0x2a4471c494f8aca) (w 0x245c1c085630aca 0x201204fc94f013e 0x23cc43947718ee2 0x27e43d809f130e)) (q (w 0x3c0c3b1810504e5 0x9ce5cd82cb1a4e 0x15942b18e750ebd 0x27c13982d717ae) (w 0x27a479c38100f2 0x8ac1244917933a 0x1174115c6210c2e 0x339431c863b08ca))) (q (q (w 0x159c0aa815b157e 0x3e1c6ac8d4713a6 0xe045218273130e 0x245c4798079013e) (w 0x9ce2b28458813f 0x114c5bc44598702 0x2bf428a8d410882 0x34703815b05fe)) (q (w 0x3eb452183d507a6 0x261c1658de508b2 0x27c27485910c86 0x159404a44598702) (w 0x190c22c807905b6 0xe0404f84e90b22 0x188648f8304812b 0x116403c80950c09)))) (q (q (q (w 0xf4c44e8dd280f3 0x1e465082d71f5a 0xe04274864308b2 0x3d1a03cc09f0b22) (w 0x2aec3f640958b26 0x19204fc82f1036 0x6540e5406580f2 0x13a45f64079848a)) (q (w 0x100c54d863c832b 0xe061c080650cfa 0x100e01780311f1d 0x1166125829f1839) (w 0x3492302c11b06f5 0x251c182489d8496 0x8340bd48f38406 0x247e1038304922f))) (q (q (w 0x19aa4a7c2db0c7d 0x80c665499d95b6 0x2a4623f841693a7 0x210a54dc2cf1a7d) (w 0x2a6c01a4abf9612 0x2c261e28c9095b7 0x2b423e4ccd30f91 0x23545e64b79859e)) (q (w 0xc47aa85149713 0x50c09b4bd78066 0x1dec33440a7814e 0x37a453d477b8b42) (w 0x32460ed830494f7 0x15240f381151995 0x2bee0118afa99cb 0x2352692cafd0a2d))))) (q (q (q (q (w 0x339253dc0e714f6 0x14746a38033085e 0x2f3407388d514f6 0xe044c385610aba) (w 0x21647b98866930f 0x2ace559885899cb 0x206a69fcf9f060d 0x1d8c1824ddb9346)) (q (w 0x29be53786669bd3 0x3271cc02f1a7d 0x231457e498f931e 0x190c05f801495fb) (w 0xf642748fad09be 0x137e1b18d7e817f 0x21726b6cd6d027d 0xb5c3aa4e7f944e))) (q (q (w 0x3941b28e389d0b 0x14540848eb49e93 0x2e744134f518a3a 0x35225cec8291c92) (w 0x301c5034e49887a 0xf140c382ad010a 0x13bc2cb863c980f 0x3dd619082669ee7)) (q (w 0x3e1e33882370ce9 0x20c27c7ccb90679 0x27c4394f079e0e 0x14741cb8d52813f) (w 0x3e1c33a836b0266 0x301c31180b69f3f 0x3e1c7c18f9e816f 0x35a2552cf87154a)))) (q (q (q (w 0x13cc5f94d6985aa 0x269c6b98aa49f07 0x3e1e7b7800c954b 0x3e7e5338cb90b61) (w 0x20124f8c9f11009 0x3dd44024c299852 0x3dd66aa87b10dea 0x28324b2c4ef12c9)) (q (w 0x1eb437f4fa195ce 0x1f5450687ad8622 0x3ed642e881b105e 0xb5c44b833d0c85) (w 0x1cc16b8de709e6 0x352244bc4f31966 0x28e43294de79486 0x281c0b48f7a8ca7))) (q (q (w 0x3abc28e4a398496 0x147c4ed4eaf8876 0x116619084589ef7 0x22ac3d886930fd9) (w 0x3efe15987c48d27 0x2f2a552c67d1549 0x3f066a48f559eaa 0x194a7e1c55f1d91)) (q (w 0x2f32329c24b0642 0x39405347858f0a 0x12e402740a786ca 0x39c52780a911aa) (w 0x17c44784a4f8012 0x3ed67da88789f8b 0xf8259cc67d1671 0x17fc6314fc78abe)))))))) (q (q (q (q (q (q (q (w 0x4cc2af8d529f93 0x7fc1824fcb8cee 0x369a7e6ce910656 0x19c5e64da780da) (w 0x354c0118d449f9f 0x202a6a2c76b0882 0x25ac2b58b1302d2 0x3d2c3c64fd18eca)) (q (w 0x2084445880b1f4a 0x22142da888a8f1b 0x3f56248861a9fa7 0x26ea7ebc5611ead) (w 0x137c62683610bfe 0x186c10789d28bff 0x11fc2c181a1048e 0x34073851d08f2))) (q (q (w 0x276c7e887b09377 0x221444587f31fa6 0x274e4ed8b44910b 0xd46d885611375) (w 0x3f4646a8fd6968b 0xd9401a855f168a 0x137c2ff85f10cee 0x145446a8f54968b)) (q (w 0x15ec3098ea49eab 0x203476189369fb3 0x283e7908a0f1046 0x274e4e989db1011) (w 0x18a43cd894310f2 0x3c860368fcc9d87 0x347908ec31109 0x157c2b08fd90a26)))) (q (q (q (w 0x3d5428f8db10a66 0x313c544867106ca 0x17c42c484df0bfe 0x2d162ae8aa5168a) (w 0x22ac790ca49106d 0x206a7aac9430e12 0x3f1c2c14ab99572 0x3f663008fc7832e)) (q (w 0x1fea7edc67b1595 0x3f7660187e319ba 0x1bcc4a189951cc5 0x38c679d8e309cc7) (w 0x35ec33b4fdf8a3e 0x36b40368b869fc3 0xcf47ef8d7a9b5b 0x3f6c62786710c22))) (q (q (w 0x3f8e5a28aa50be2 0x3f964328a0d1045 0x35ec7f3c5f10ced 0x2d147f4c51514ce) (w 0xdac7e48fd89fd7 0x37b41668b869fb3 0x14740998e691fb2 0x3f8c5a28aa50ed6)) (q (w 0x11fc2c14b878cee 0x3f641b38199006a 0xc47e54fd98cee 0x2d147ec8b869f97) (w 0x160a5c3cfe31f96 0xdac7e4823307c2 0x2c5c4994fd98cee 0x3f62652cca51cc6))))) (q (q (q (q (w 0x3f626d6c0091b5a 0xd9c7e04e638abe 0x2e1c6528dad1cc6 0x3f8c5a286771f96) (w 0x3fac29a851f154a 0x2d162ae8fc30be2 0x208a071c0e31aa5 0x22e44e9880d13de)) (q (w 0x2c4c3cd87991286 0x26ec7e68589110a 0x3d9c003851f0a66 0x2f3c1ba80a30a2e) (w 0x136c03e84e71516 0x236401a83df09c2 0x2a947ed84df0bfe 0x2d142f886770686))) (q (q (w 0x364a2ffcfe909bf 0x14cc2af857b0882 0x3f246ff8fc08883 0x3292442c03307be) (w 0x83c6d78a610386 0x186c6a9804b041a 0xd9c114855f179a 0xd44be84910882)) (q (w 0x147c7ed8aa5110a 0x17fc74a85331b62 0x2d1426f85f10cee 0x83e2ae85f11f96) (w 0x93418582b71c49 0x211477487f08883 0x186a26fc87d10c2 0x17fe12381cd041a)))) (q (q (q (w 0x333a4ddc9eb10f9 0x19da4f5c89104d2 0x1c7c545c5f906c6 0xcc54e8b13805e) (w 0x40c60d4b458a2a 0x27fc2da88f50b4a 0x3b0c60289bb1c7e 0x1de44a18975117a)) (q (w 0x23d6448862d0f36 0x2dac0ac80c3038d 0x91c0b784c7097e 0x9c0a281e911ea) (w 0xd0c01a842f1eae 0x10846f78c4d0cee 0x2354172820f0036 0x2d1428b80e501be))) (q (q (w 0x2a947ed8f5b0a2a 0x27aa061c51514ce 0x110441b416f8c92 0x1db43bb4441901a) (w 0xa6433b817d0baa 0x26540b781e48533 0x18b43cd89430de6 0x110414c88911aaa)) (q (w 0x12fc0288b6b018a 0x108428b871f098e 0x3d6c10780c30a2a 0x211a0b7caa51fb6) (w 0x26f20f2c8651336 0x5ba14ccf21164a 0x2032061c0c31af6 0x19241bc416f9e42)))))) (q (q (q (q (q (w 0x299c06144419eaa 0x299c38f40c38a2a 0x4c45e78def189a 0x30c61784e109ce) (w 0x83c28a851719e6 0x7960f288808187 0x276c430899b1089 0x1e6c4a181e51376)) (q (w 0x17540f2c7a111ba 0x1274489476d8cee 0x176404483c50496 0x211c4438823101a) (w 0x1e6c448888110ca 0x39c2044c7991172 0x2244316879b1286 0x22443b6862c893b))) (q (q (w 0x17e42fb8e128edb 0x37223bbcc4d17b2 0x7f40ed8017197a 0xbfc03981d703fe) (w 0x1ddc3b6832d15b2 0x75e1078aa50036 0x18b40f2849d0111 0x5a044c20f1122)) (q (w 0x3b040ba81c705a6 0x1fd40f2c17d048e 0xf141558a071226 0x220443288471046) (w 0x137c0f289128edb 0x2114762881f078a 0x1db47a689db10c2 0x1e6c3d0894311ba)))) (q (q (q (w 0x396414e8a8683cb 0x22419681e50c5a 0x83c00d81d706c2 0x14d42998db10a3e) (w 0x332a044caa50186 0x11e430d81fd040e 0x39c53d8f110a3a 0x79628f8f3683af)) (q (w 0x137e061853510f1 0x7323b6c51f1329 0x137a422c24702ea 0x22426fc0c31a42) (w 0x70c06081c48113 0x5f43fa84e109b6 0x15d42bb8a51077a 0x19dc33a85d50c1e))) (q (q (w 0x208c1078881154a 0x5f403e825c8387 0x22f46478d71048e 0x2a9400d81c30686) (w 0x70e411820f101a 0x36f43a6803d0949 0x5741358c5f144a 0x13fc411824b0386)) (q (w 0x25d426581e9094e 0x1e8446e879b0de6 0x211c31787991172 0x1dda0e1c80d056e) (w 0x2240e181c586c2 0x12740618db10a6a 0x30c6d8851f038a 0x30c29a851f1e6e))))) (q (q (q (q (w 0x9dc0ba82e08387 0x386c6ac84b91d22 0x83c55281c51542 0x30c299832d1b62) (w 0x22626f80890386 0x2260448aa510ed 0x21fc50686d70fe5 0x19c3cb40c39042)) (q (w 0x97616482948387 0x186a0e0c1c10c51 0xbb224ec5b103fa 0x159479e44a58c46) (w 0x1b5e508874c89bf 0x3abc3bbc8ef0ced 0x23d6044887f8bd6 0x2244ddc61510f1))) (q (q (w 0x14cc5778fd493d7 0x8a47648d7b0a6e 0x3b2438f4a519902 0x294433b4b2599a2) (w 0x6c01a80890bd6 0x294647a820f154a 0x250c5288c57115d 0x22447a86290f36)) (q (w 0x79428b49eb93d6 0x23d44f586150266 0x2242f586770112 0x1b463e840a83cb) (w 0x10ec7a8800d0b62 0x2bbc52885650066 0x17ac59285371b62 0x102e0f288f50112)))) (q (q (q (w 0x186c103820515f1 0x14cc57785650922 0xc426f85371b62 0x17ac00d81e50816) (w 0x21dc044820f154a 0x13c42604089954a 0x83e2d2886083cb 0x102e1b280e517b1)) (q (w 0x138c2788007149d 0xd8c1c444c18112 0x1be671686f88713 0xe4c6a948f58112) (w 0xa6440649eb88fe 0x3b5474e836a8533 0x20bc6638878949f 0x1bcc6aa8891100a))) (q (q (w 0x39ac448880a94a3 0xc421d8d4895f3 0x2d160ae8e90964b 0x20da5c3cb591b45) (w 0xb740654c1b9fca 0x4c03c4c2f9c3e 0x3cec72c4c57859a 0x320c00982dc997b)) (q (w 0x66c14d4cc78196 0x3f4c796419b86ce 0x3962667c8351116 0x21da52bc87714ae) (w 0x3e844ca4d21997a 0x222c43188210fb2 0x6a65eccbd106a 0x39ac3294d598b0e))))))) (q (q (q (q (q (q (w 0x202c4458fd31042 0x1e6c4a18a0e8ca7 0x13c45e24a0f9cb2 0x345c4ca8c1a978b) (w 0x1e6c3cc89431172 0x138465e4c1b9cb2 0x3f6c6528bc50146 0x3a44f58eb90a3e)) (q (w 0xbc5458d490a6e 0x2246ac85f911ea 0x13c46174bc5954a 0x138c6e94c2f827e) (w 0x306c6674d718112 0x34c7348c2f1ae2 0x2f140048a211aa6 0x147c29b8a8b1d72))) (q (q (w 0xcc01785f911ea 0x28865528fdb0112 0xd4548c48d1521 0x2f1628a851701ca) (w 0x274c40688ff1101 0x2244316879b1286 0x2ac06546538ca6 0x194c6bc82dd00a2)) (q (w 0x105c00983bd07ae 0x4fc01a848d083e 0x14dc28f8fdb09e2 0x13c45e28db1038a) (w 0x2245528d591442 0x39c548851c8197 0x183420b42dd94f6 0x236428e867513d6)))) (q (q (q (w 0xb7406580e506ca 0x2a940448d5909e2 0x1f6475488208197 0x1212329c88b10c6) (w 0x10144a382031986 0x123412385ff0c36 0xbfc1a188bc901b 0x250c507830913a6)) (q (w 0x1fca47fce590f36 0x3f4c7a58821153e 0x23fc3d4880b1116 0xf5c1e8800d03b6) (w 0x383a1e8c0150832 0xd424683d1101a 0x36c429b851f1ab2 0x130416e42df85be))) (q (q (w 0xb7a16ecfdb0112 0x32c5108fdb11b2 0x23d46d881c505ba 0xb7e55280891ab2) (w 0xb7c2fb80a70069 0x36c40e28d7105ba 0x356406588f50a6e 0x29e5108aa50112)) (q (w 0x3482065c9eb0a39 0x36da16ecfdb154a 0x3f6c71842df8332 0x29c47a851f154a) (w 0xf462718d34814f 0x1e32260c0e30069 0x202c7e988210496 0x1440098e350776))))) (q (q (q (q (w 0xeee2788c2f083a 0x25d445c8e4115ed 0x1e3672c879b0f32 0xeec76a834310ee) (w 0x37c2468d790e5a 0x2a7423f8fd701ca 0x356428a851711aa 0x29c1cc8aa51fb6)) (q (w 0x75a1ddcc4d0112 0x35e439680ab11e6 0x22433b8363006a 0x202a055cc4d1fb6) (w 0x19dc1a1878d0ca6 0x23640558c2f1ae2 0x147c29b8db1097a 0x3f6c6ac8c4d0776))) (q (q (w 0x29c1d98399154a 0x17dc66040ab8112 0x29c0558a0b0bf2 0x2ac6a88d128157) (w 0x3b520ebc089014e 0x145454e80ab1cba 0xa6444543bb814e 0x192462e84088533)) (q (w 0x250c34c8fdd0b66 0x2d543cd87a51e76 0x192616f84c3162e 0xa742208aff1011) (w 0x8ec1248191052e 0x1b0c06e861b001a 0x25d434c8abd0042 0x18a43cd87a51e76)))) (q (q (q (w 0xd0c14c88770c92 0x75c63583bb1daa 0xc4019848d1af2 0x145428b8a9d01a6) (w 0xebc1cc8aa51ab2 0x2ac6a88fdb0112 0x2a947ed8fdf014e 0x4c64141d78156)) (q (w 0xb740c8829a8533 0x130474e800d0532 0x385428f8035194a 0x17dc28a851d0ed6) (w 0x35440eb8a0b0bf2 0xebc7ed8aa50156 0x19da053c089014e 0x2ae28b80e511da))) (q (q (w 0x74c664816d0dd1 0x21cc6b185a50bb6 0x25d43bc887910ea 0x16cc43b862d0f36) (w 0x8440d3829d02db 0x540f48ec1048e 0xcb40a2817303b6 0x11fc0068419004e)) (q (w 0x12345eb842f1fa2 0x2a946ac8fdb0156 0x31dc28a842104be 0xb9404484891ede) (w 0x159a055cfe1014e 0x295c14d839702b2 0x17e42fb8e131af6 0xc6463580ab0be2)))))) (q (q (q (q (q (w 0x145c28a8aa51fb6 0x2ae053808918ee 0x69c123816d0c35 0x7a413a8dc9053a) (w 0xcb47e8814502e6 0xb947338f25189a 0xecc210825f1ab2 0x2a742468fdb1416)) (q (w 0x29c04485150156 0xa2c3af4145954a 0x15844978db71daa 0x35e46358033149e) (w 0x22463b8515153a 0x9ea0b6cd510a2e 0x290c73d8c7f02aa 0xc40a28d5102da))) (q (q (w 0x145428b80ab153a 0x29c55280891ab2 0x3acc72c88768157 0x54123861b0b66) (w 0x51628f84b9083e 0x3a445c382050c35 0xe2401a848d028a 0xe2401a85f7065a)) (q (w 0x3f6c19681c50816 0x14cc6d88aa51ab2 0x2240538f6d0156 0x5b66b88cbc828b) (w 0x29c7b680ab0a3e 0x2a947ed81450112 0x12e474b8014838b 0x27ac54881730832)))) (q (q (q (w 0x36c46a480e9001a 0x14dc75a848d1eda 0xb7c1458dc083af 0x75c521806d1b6e) (w 0x3ae433b8369006a 0x5d474b41d78112 0x105c20c84b9002a 0xa641e88cb08533)) (q (w 0xd41b486750c1a 0x75c2f885f90bee 0x36c45528d59038a 0x2240538f6d0156) (w 0x103430d4145828a 0xd46418b870486 0x12f46d88537027e 0x19da0e2c3af1a8a))) (q (q (w 0x2a946ac81c51d3a 0x5141d784bd1d62 0x2ac6d885330112 0x12f47588c63014e) (w 0x14cc0448145075e 0x71605380ab1b62 0x3b9c31580c31069 0x1db43d8870112d6)) (q (w 0xa741fd88bb1b26 0x38543c78c8306fe 0x17e42fb851d0ed6 0x12dc0e285f11416) (w 0x12f47588aa51fb6 0x14cc0448145075e 0x5b405380ab1b62 0x3ac45528fdb0a3e))))) (q (q (q (q (w 0x2240a283af097a 0x29c0558db10a66 0x3a74246803482db 0x22475c86770c36) (w 0x1dac5568fae838b 0x17c450585f70ace 0x5b45c38e51038a 0x5141d784bd1d62)) (q (w 0x35640558db10a66 0x29e0538aa50112 0x1022055c0090981 0x51657780270486) (w 0x130c0a280dd0f2d 0x1e7c0178e690ea2 0x145c0538cd10bd6 0x29420a2c0891626))) (q (q (w 0x3964027879b00a2 0x20420b6c8770152 0xa1441187f90f16 0x1e6c3cc89431172) (w 0x29dc44541c59aaa 0x714315880b106a 0x34c457a807d053a 0x5b60b684f100ce)) (q (w 0x136c26e83f51ec5 0x5b40bc41c589c6 0x5b619d821102ba 0x15b40ae8a3d14c1) (w 0x18ac3cd89751286 0x218c78280c282f3 0x22ec14e8179106a 0x3db41bf8d9d0732)))) (q (q (q (w 0x5b4036804f0152 0x3433b8343038a 0x90c2b285130c36 0x4fc2b181dd03b2) (w 0x147c29b8db115de 0x1e7c75c855d028a 0x29c2f58fdb005e 0x2a655280891ab2)) (q (w 0x30e05384df1d0e 0xd4246843b0939 0x17ac6d8853715de 0x2246ac80a90186) (w 0x331a0a2c0a7154a 0x39620b6c4f100ce 0x352c0b688791aee 0x21dc33b812f06d2))) (q (q (w 0x3f6c43f8145001a 0x147c0548aa50112 0x29c2f585650ac6 0x4d433b40898186) (w 0x34769806d009e 0x15942b18089028a 0x213a027c0a70bd6 0xe441dc40899cfe)) (q (w 0x2a61d08166814f 0x213a061c58f186d 0x2ae44174145809e 0x1f144fe87e082cf) (w 0xadc2da868482db 0x215442987ff10ae 0x7167a0880082f3 0x21544298c0d10ad))))))))) (q (q (q (q (q (q (q (q (w 0x7664db877c83af 0x21e43980871035 0x35220eec55d0701 0x157443a42118726) (w 0xa6618686888487 0xc341bc81eb05d1 0xba62fc88e685bb 0x134451b890d0ab5)) (q (w 0x2374439882f010e 0x1e643a288b90f42 0x75a043c4930c52 0x205418882ab0aba) (w 0x20ba0ebc8571052 0xc36314879b1dbe 0x5142fc8eb90926 0x206a19dc8771516))) (q (q (w 0x8421bfc82f068a 0x392400642118012 0x16d43864389805e 0xe4e43c881b10ea) (w 0x324c0a381ab0da1 0xb74515874d07de 0x3c841d382530556 0x1a643be88411046)) (q (w 0x250c384872b1172 0x1e6c3d087990f4a 0xf640eb882f0c52 0x354c27080d3077a) (w 0x3ae4019855f1a8a 0x21742fc86770686 0x13c19d8a8b05d2 0xbb45c7828483af)))) (q (q (q (w 0x1c2445c85bb0b7a 0x1e6c3cc8b7d15e2 0xc4431882530556 0x215c4148853102a) (w 0x204460f877c8777 0x20424b43d1906e 0x13ac2ba87db0bb2 0x13741de821107c6)) (q (w 0x324c142807d09c2 0x208c12982ab0e9a 0x237445c877d110e 0x1e6c3d087991286) (w 0x13fc1dd8873005e 0x18a4027803307a2 0x8461888b7e8103 0x19dc1a181d70101))) (q (q (w 0xcec42e85f91d72 0x842040c2e91516 0x37c20ebc9430e12 0x10141fe81c7116e) (w 0x1f427084dd07c6 0x22ec12982ab050a 0xd0c75c80331046 0x1ec64082290466)) (q (w 0x25d42fe86770aba 0xeee3cc88b90f36 0x26fc0268a930a2d 0x3a0c30d8389175a) (w 0xeec60185b30aca 0x1ec1148033105e 0xcec42e86770aba 0x2a2c17480810bfa))))) (q (q (q (q (w 0x21dc314879b1286 0xba61c9882e8103 0x2a541b38d5301a6 0x18046bf89870abe) (w 0xcc02780810702 0x13c04083810aba 0xcee1258a228103 0x9721c4c1d30b49)) (q (w 0xcec402425d812e 0x206c50f82ab1036 0xeee47480348727 0x5121e8c67b1f36) (w 0x280c50243938726 0x2adc34889f50312 0x2dcc1e8882b068a 0x25d437988b90d32))) (q (q (w 0x92c3cd87990f4a 0x287c15588010c5a 0xe4c425881710be 0xe4e5448081009e) (w 0x92c0278a2310a5 0x207c7628a1f1012 0xe4e43b839310c2 0x38421e8c1ff03cd)) (q (w 0xda4629440591d2 0xe4e67883928817 0x22ac2548c470151 0x27fc6648a030ad2) (w 0x206c67385b513b6 0x2a64a1897510f2 0x514314879b09fe 0x28920a2c39310ea)))) (q (q (q (w 0x21d20f8c1f10b72 0xd9418040a98152 0x2374799441781ca 0x18b400a87a11a6e) (w 0x34b427c829d058e 0x34941f3815704ba 0x39420b800b060e 0x17c42fb80351e92)) (q (w 0xd842ea86750c16 0x13c1c98081189a 0xe4c43c4145828a 0x51643b814503b2) (w 0x16c20abc2a50675 0x29b432a833b83be 0x20401a43938a2a 0xf9c21d839287cf))) (q (q (w 0xe4e46c81450ce2 0x3944e287910019 0x20433a80350806 0xe4c2fd80811cb6) (w 0x3e640a24393828a 0xd941f343938726 0xe4e0a28eaf0726 0x94c155818b0505)) (q (w 0x21e417837f010e 0x21ca1f3c55d0289 0x18a43cc88b9010e 0x18540a240879036) (w 0x105e73a8ade8807 0xf9c42e8087109d 0x13c1c9866309fe 0x21c7088a78810f)))))) (q (q (q (q (q (w 0x3632043c081028a 0x14746a380dd15de 0x17ec0278b25115e 0x21c62880dd8876) (w 0x21e1c981450806 0x249c3798f970961 0x21e0438876828b 0x3947a4800b1aa5)) (q (w 0xa12005c081006a 0x1382142c81b06fe 0xe4e09a81330196 0x21c04080351fce) (w 0xef448d887287cf 0xe4c33b83e70baa 0x21c040803507cf 0x1e6c28f8f388807))) (q (q (w 0x2640988e590a2e 0x2c629840309c2 0x21c04080350726 0x2841f384e08017) (w 0x21c04080350016 0x371204cc6150017 0x147421a85490226 0x4d402781330a2e)) (q (w 0xd4005809914f2 0x13f472f400b8102 0x23a40054099809e 0xf9e6ca8c628727) (w 0x79c7a98afd1995 0x13c00688d51a8e 0x157c2b084038102 0x2a43cd442f8726)))) (q (q (q (w 0x38bc31681790153 0x186c12481551126 0xbdc201854908ca 0x6c6a380df01ce) (w 0x11ec33b85150a3a 0x13fc241847f07b6 0xe4c00580870102 0x308a00dc42f009e)) (q (w 0x10dc749851d0916 0x206027800d1eae 0x5e444880a90c59 0x19c4040815504f2) (w 0xe4c02784ff0cee 0x290c05180bd0182 0x13840058031085e 0x17dc043801b09b6))) (q (q (w 0x6e0058eaf0016 0x2c00d85f71899 0x21c00583e70037 0x2a601888848103) (w 0x2a4018847f1bcd 0x3066ca867701ba 0x250c384877d02dd 0x6f413e86290f36)) (q (w 0x31fc07486c30c36 0x5600a80d31cd2 0x106400a8c430a2d 0x26c14684790132) (w 0x3042708d931bfe 0xd0c02780311a82 0xe4c06e80a900f6 0x2c6ca86770102))))) (q (q (q (q (w 0x354a005c01b010e 0x2c43b401581ca 0x206c30187d48017 0x3a6c780401b90ba) (w 0x2e552800a809f 0x1b3a040c3610ce9 0x1f62043c11901e6 0x1c045cc40998552)) (q (w 0xc8429189288153 0x30b45fd40c1856a 0x1bd4380869904ce 0xd344eb8b990f6e) (w 0x181c33040dd8642 0x5a434a40e79396 0x3ce24a887081d3 0xb5c279810f01a1))) (q (q (w 0x128429740d180ea 0x984194874d0d46 0x250c4ed89ff180a 0x25d4664816317ce) (w 0x1254249885a821f 0xdec11e8f688233 0x2e5425a416f86f2 0x6f62c6863e82f3)) (q (w 0x121a11ecb591ba9 0x101c00c42618642 0x9f66a1887884cf 0xe4e1df83c31145) (w 0x129c2798bdb1381 0x131468e8e0e877f 0x164c33f8b508787 0x2429e83b687b7)))) (q (q (q (w 0x28e1ba80a30986 0xf9e01889931bc5 0xf0c47b84e50146 0x100e76080268147) (w 0x28a203c51f1939 0x18841b940a389ca 0xf9e1f38374885f 0x1c543808b5b1f6d)) (q (w 0x11066aa89f0886f 0x1dc1c68023076d 0x378c47b80491c1e 0xe3426d404989ca) (w 0x13142308077876e 0x12627280490986 0x11021c6ce7d0f61 0x2aa40288e4d1276))) (q (q (w 0x1f41c68efd0a3e 0x4ac09f438d91ee 0x34f4180410d821a 0xc41ba412b97b2) (w 0x2492220c8f71326 0xcb47de44838b26 0x160c7da85610342 0x21d41d9860d0b6a)) (q (w 0x157469b841d0836 0x5dc748441b90f2 0x16d40368e511f6a 0x15f443a800d0c36) (w 0x121e43c855d0ac2 0x17a4334898b10e9 0x24c7da44938baa 0x342d985d300da))))))) (q (q (q (q (q (q (w 0xecc2ae8561090e 0x14ac0b7409387ea 0x261c417846d0622 0x268c4b18ac9161e) (w 0x1c543d887bf1066 0x21ec1a6884f13e6 0xfd63ea885d010a 0x11841db80930835)) (q (w 0x3403684c3098a 0xb5c14e83f50ac2 0x264440d8ac11942 0x21e432189250fda) (w 0x2302049c63d1876 0x40c226838504ae 0x5fc4678c6d13fe 0x1c044a189ab0ef6))) (q (q (w 0x21d43df87bd0b6a 0x17542f484930cd2 0x24943f6829d0126 0x2174560887b069a) (w 0x206c32182d70faa 0x157c61d88791322 0xfd601982488127 0x2b4a20dc4451619)) (q (w 0x27f441c44878232 0xe9c42344938fba 0x1276581888e892f 0x111659984451d59) (w 0x46624381191095 0xc1417f81331861 0x12a66568822890f 0x46225bcae713fd)))) (q (q (q (w 0x24a260cb850016 0x20ba26fc58509ee 0x21a27cc81b0bde 0xdec7788963043e) (w 0x1c543df82eb05da 0xa9c12984f90e16 0x206c43c882f0622 0x280443d84450fda)) (q (w 0x21e26f80ad05ae 0x21c742801b105d 0x27f4417401b846a 0x21e3ea885d1036) (w 0x28d43a487bf18a9 0x21ec40d8869069a 0x261c08c8b0f10ba 0x4246f444df8036))) (q (q (w 0xcbc32e89731d36 0x205a27cc67f1936 0x35bc3df45139346 0x213c74289a31196) (w 0x217443d87d51036 0x2c3c27c827d09be 0x90a00dc01b130e 0x276c12144df8b6a)) (q (w 0x152646584b08487 0x1cfc05f855b909e 0x21a424a82430f62 0x161443c884f04fa) (w 0x304c57485588afb 0x3bfc3d884770e02 0x94c15482431abe 0x11ac458458f9036))))) (q (q (q (q (w 0x3c1f783f3188a 0x1f448188411196 0x59c1428c130306 0x1f5415487010e52) (w 0xfce40d882f04a6 0x1eec4b1812302dd 0x1c543df82ed1066 0x163c29583f30e16)) (q (w 0x261c41782530622 0xaa41a6857d09fe 0x1f5440d884f10f2 0x3eec265887b0fda) (w 0x3e321f9c5850036 0x20bc465849504a6 0x322c40d884f10d2 0xfcc61d84e909f2))) (q (q (w 0x1cdc622401b8036 0x19f44cc827c88d7 0x37422bec51f0016 0x147c2be83f30cfe) (w 0x8ac22d8aa08bb7 0x176c28f84c68bdf 0x947288e0a8c03 0x9c43008cb90bde)) (q (w 0x176c27785850c7e 0x17bc31c87848bdf 0xedc7c345ef8bb6 0x147c2b08177004a) (w 0x18062ed84ef0abe 0x17bc3008a611799 0x391455445ef8bb6 0x17bc2c280930abe)))) (q (q (q (w 0x21a22edc51f0bb6 0x315441785ef9712 0x1d2438287bf141a 0x2f2a300c34d0e9e) (w 0x180e46a8d691ec2 0x316c4348a0d105e 0x3ed2303c08510f6 0x21e428f860309be)) (q (w 0x21443d8c5b10d2 0x180440d87d510ba 0x206c43d87d510ba 0x299c65f460d8a3e) (w 0x1832318cbcd1ede 0x176c1d682d51402 0x15744f1877c8c1b 0x20bc40d8253046a))) (q (q (w 0xb54500827d130e 0x176c492860d09e6 0xb5450088790b0a 0x2e7c28b460d8bb6) (w 0x9f44c3851f0c93 0x1a162ae877c8ca7 0x18347a384e50ca5 0x176c16a89251402)) (q (w 0x261c32445db8b0a 0x176c1658a0104fa 0x147c28b460d8a3e 0x4cc1b8464984fa) (w 0xa5c4aa8649033e 0xb2c4c88f03017a 0x2f3205ec27d130e 0x2f46f68517009a)))))) (q (q (q (q (q (w 0x161428f827d0c1a 0x176c1658a011672 0x36d448584d6817b 0x26a4596460d90ca) (w 0xef4306c60d10ea 0xc142c18b0f0612 0xdc40f38dfd11aa 0x15745e6807d009a)) (q (w 0x21140c98343026a 0x37e40cc8ded00f2 0x13945008b390a3e 0x1d6c00b85851322) (w 0x176c16580bd1a06 0x176c16580bd0f0a 0x1f54506882e809b 0x1c0442e80bd9036))) (q (q (w 0x64e58787bb0f7e 0xef40658b0f0c19 0xdc418285830612 0x31ac09a8b010c1e) (w 0xd0c2ae81cb00fa 0x6646f68079178e 0x18fc5008b391bf2 0x5c5b684e50b0a)) (q (w 0x176e3c28d030eb6 0x180c3038ae708d9 0x206c5878db10c02 0x21e442e87d510f6) (w 0x21d42f489f28c03 0x1a6c4d185b50f7e 0xd3404282a90c02 0x21ec3ea887910ba)))) (q (q (q (w 0x1e1442285db1036 0x340c3ad84e5002e 0x2db45008b39009a 0x2b744d142a98b0a) (w 0x132c43d87d5046a 0x180602682428bb7 0x14403e892f0ebd 0x1cfc3a4808916ee)) (q (w 0x213c2b086010f62 0x1342ed88791036 0x132c50082a91672 0x2fa422485c28bb7) (w 0x21a4335850b0c96 0x247438c895f0f62 0x20bc39d873f130e 0x8d44658d5f145e))) (q (q (w 0x1126265887b109e 0x1122300cd2f0e8d 0x2ce415485db1d0a 0x16742b44449809a) (w 0x21bc44386670a16 0x2c1c41b89870aba 0x1d0448e871911a2 0x3a7c24b8a2f0e76)) (q (w 0x3a142248857111e 0x2ce402684cb0bb6 0x156a224ca010552 0x21d424a89db1306) (w 0x1344c3855d10d2 0x271c79f84978552 0x2ce4026887910f6 0x213c2248a0116da))))) (q (q (q (q (w 0x125c42744498552 0x261c58784e910f2 0xaa45008b3916da 0x12542ad44978892) (w 0x213c587886909d2 0xbac10f8f8a8b3b 0x156c3118a8312c6 0x1cfc1a3884f09d2)) (q (w 0x82c6cc8516843f 0x3a1413c8b9f04ee 0x22451780511196 0x167427f821f10ba) (w 0xc4439f891d0e0e 0x11b441787b10f56 0x87e43d8879109e 0x87a13cc30f0531))) (q (q (w 0x28041548449092e 0x87e0268b6d1672 0xfcc16b84e50325 0x87c16a82cb0cc6) (w 0x17a404289f28327 0x265468b885d0952 0x1efc3de89430c9e 0x11143238b0f0f76)) (q (w 0x250c5ae42998cc6 0xa64236882f1036 0xb5c14e804d0326 0xb2c2c284450c8e) (w 0x2f20c9c663043e 0x1f543d8858f0e02 0x64c27f846d105e 0x87c16582d7009a)))) (q (q (q (w 0x1b47d18f588327 0x157c2b0800d0c62 0x5bc192868880db 0xa240c183a51142) (w 0x2c3c2a988f700fa 0x1a640d989a312c6 0x1d9436f8701123a 0x3c3d887ab0f6e)) (q (w 0x2104434834d0486 0x1b440d87ed0faa 0xb5c14e804d0326 0xb2c323866307e6) (w 0x24a036c21f05aa 0x1b42778585151e 0xb2c323866307e6 0x151a036c21f05aa))) (q (q (w 0x3f1443d40938042 0x11bc215406d80da 0xe45ef8bbb0307 0xec3a641938002) (w 0x184131874c8077 0x113c34686b90076 0x192c25881fb01fe 0x250c4938495187a)) (q (w 0x18bc4728cc88077 0x10942ec85a081ff 0x209424988668367 0xaa6701892e8533) (w 0x22a45a3812f1ad9 0x1cc5fc42eb85ae 0xfce27282d701a2 0x87c02682cb0035)))))))) (q (q (q (q (q (q (w 0xe8458d86668037 0x109602d84b2809b 0x112626284611551 0x87a237c5930c85) (w 0x92c130449385aa 0x2e62130c34d053e 0x12843a64497856e 0x1c3c3a644a982c6)) (q (w 0x167600783f08b1f 0x13c089815318f1 0x31ec1018ac5004e 0xcbc32e865f08ca) (w 0x840898c78809f 0x2bac0258d8a8227 0x1c0898b69004e 0xcbc32e865f08ca))) (q (q (w 0x13c29a89868407 0x13e197865f0406 0x9da101c20d16c5 0xcc1b9420d8596) (w 0x13e33f804e8bb3 0x29fa2edc7530fd5 0x2c7c3fc45e98a9a 0x181e24d89388c07)) (q (w 0x183633382250cd5 0xd9c1b482df0069 0x118408a854685bf 0x15344d08c548c63) (w 0x31544858c5a8c93 0x1a4621385108ca7 0x205a34dc2c9168d 0x19da361c82b04a6)))) (q (q (q (w 0x28343eb46cf9b1a 0x1eea36fc831103a 0x2c3c555825f1f72 0x1bdc5fb46e98cc6) (w 0x5a4150824b14a6 0x1c2e57081c68e0f 0x106a386c52310b1 0x126c324441b8f5a)) (q (w 0x13741ec84fc8c93 0xcb417e470f89c2 0x19a20edc02503b6 0xc1217ec5e306aa) (w 0x260c61c41e383c6 0x1fdc55d883886ab 0xe02394c883104a 0x3cbc400472d8a6e))) (q (q (w 0x165c49e47378ffa 0x92c5c685488ea3 0x12544028cab1036 0x1d44027851f10d2) (w 0x1d6e4c38541161e 0x201440d824b0ddd 0x21a22a4c5490d2e 0xeea2a4c549092a)) (q (w 0x19c433a823706ca 0x213c4c385410eb6 0x217446387d4846f 0x249c5cb43bb900a) (w 0x2a040a246ef92ea 0x249c3778a270b66 0x6f451f8872828b 0x3ecc2a446ef9082))))) (q (q (q (q (w 0x1bba2a4c84f0ea2 0x21741dd82d90c8a 0x152408c884f1036 0x13c28f82371f66) (w 0xdca11bc9870a82 0x152618282ff0266 0x261c2a0867f046d 0x92c59089a2846f)) (q (w 0x206c1298d748c8b 0x14f464d46ef905e 0x30d23a8cdcf0cfe 0xc8466d475b86ba) (w 0x21a424a892c8ed7 0x2c323b6c987109e 0x23323c2c25317ba 0x1bf612589a50dfa))) (q (q (w 0xe7e343839f0d11 0x17623c6c2a10df9 0x2e9432545d98062 0x1a8c0088bea8f1f) (w 0x1e462c68f468023 0x9da034c0690019 0x186a3cbc06f0592 0x150c32e479f8492)) (q (w 0x1bc5d545438cb6 0x1eb6306808a80df 0x20043fc854d13f9 0x203c3e388030ff6) (w 0x8dc51483388faf 0x9429e845d0456 0x2f3219cc67f022a 0x15742fa80ab8156)))) (q (q (q (w 0x13bc2a1800b00ca 0x81c30c847d1c16 0x45431e8339004e 0x19633f865b0cba) (w 0xce63fc8a650fc1 0x11f642f854d10d5 0x44a3ecc2d504ed 0x2162089ce9b02aa)) (q (w 0x44c4b940f381e6 0x32089c06516b2 0x18fc2af8561148e 0x234c42741558c7a) (w 0xb6a3f9c8691082 0x1944b9810902aa 0x556089867f0c7e 0x20143f689cd105d))) (q (q (w 0xc140ad8c268ff7 0x16cc3fd48098602 0x27604e800c8ff7 0x55440481130ff5) (w 0x17445ac89730212 0x20a20aac0650b8a 0x20260af8827139e 0x1fb4420876d0fa9)) (q (w 0x1fca3b6c809100a 0x33923b6c76d0c46 0x151640787f70a8a 0x336408f850d0fa5) (w 0x217426884d317ca 0x29140c2824f04a2 0x1d8447e87450e32 0x21cc3f68b0f134a)))))) (q (q (q (q (q (w 0x13a440285450232 0x147c2d98b290eda 0x18f42e88ac5118a 0x134603281130cfe) (w 0x18f431f84f505b5 0xe9c55f45458cfe 0x92c1a6866d1f1a 0x2acc0648f131036)) (q (w 0x253c2768119161e 0x147c2d984d10a8a 0x18f42e88ac5118a 0x17140aa81130cfe) (w 0x424180454580ca 0x2b141a18345173a 0x3e3437f81a48cdb 0x147c33a83650e9a))) (q (q (w 0x1f9a0d2c6630982 0x19b40d288510f1a 0x147c064867f0496 0x204a064ca41158a) (w 0x32440a88171aae 0xb4422f85f9006a 0x147c4b985b309ee 0x1942e88ac516b2)) (q (w 0x554089863d0c7e 0x19fc2a288e91482 0x55620582da8193 0x69601a85f911e1) (w 0x23a40648e4302aa 0x44c33f863f0a8a 0x189437d89d48193 0x198c52084c102ab)))) (q (q (q (w 0x18fc1678d5518de 0x32411b81130cfe 0x102e03285d1158a 0x2c3c3eb86e90531) (w 0x232c3a142998232 0x13a42fcc869109e 0xb3c6aa840b0532 0x44c0648c6f046e)) (q (w 0x147c33f863f0c7a 0x1942e88ac5118a 0xb3c6aa85f88193 0x2f32205c51f046e) (w 0xbc11484d11b0a 0x174412482db0066 0x44c31f80c900ca 0x102c33f863d09da))) (q (q (w 0x1942e88ac5118a 0x19fc089863f12de 0x44c63782988817 0x102c2a282371956) (w 0x174456288c50cfe 0x324304867100ca 0x552064c0650cfe 0x290426081139aaa)) (q (w 0x2a8426341558cc6 0x173c0aa8dd70817 0x32ac032865f1532 0x31bc0648dd11936) (w 0x173c20541558cfe 0x19fc064865f1532 0x31bc6e8811300ca 0x19fc0648c9b1956))))) (q (q (w 0x13466aa8a448227 0x13bc26886f113a9 0x18f46e88d550226 0x32464d8cab18de) (w 0x19ac07941138cfe 0x13446aa8fb889a3 0x111408981070a2e 0x197c6558c6f02aa)) (q (w 0x326c6e8806512e6 0x21a2268c67f0192 0x25bc26885f90a02 0x355408385170532) (w 0x32ac0aa8c6f1ba2 0x19fc064865f1936 0x44e089806512e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,222655534088210),(5,2089179),(8,27038928894708062193443336888008855700937034104850),(10,8634062628077182607519),(13,9372067512759489044648),(14,1058466323251028140),(15,224855228514332),(22,222656339492894),(29,126035128795224718052622357),(34,10404224894390134603803),(36,9187446939738652967064),(38,8458710629299623772347559611768853),(39,139104932552885),(41,11363464596172608577555),(44,93091900048575592447320089),(49,10182981076687983411221),(50,139104932954344),(52,873797844385112213),(53,959373384130732181),(54,136904701288573),(55,66801121355909952204644488),(59,972895730703859909),(60,8560118013149727498376),(61,128108541468858),(64,140754602647735),(67,7896044233144138448978),(68,1531341535277973524),(69,23576045938027306682605586),(70,421968579764885573702909716409178833223698),(72,873787398823288983),(73,1135028616763637933),(74,136903627448473),(76,1116976278525124663),(78,873798943896756375),(79,1396242340805787816),(81,5132066193384604423805111000006808),(83,14228717765),(84,11474446839723655102517),(85,1053969321096233134),(90,4464440851152175808532),(91,3800421132487614603289),(92,10330559518033947336712),(94,1396218151281295447),(95,75264192600710593008705704),(96,37782289562238477230555161),(97,8781690621113876734121),(100,139104932921565),(101,128657558921370),(104,9187437914944326279304),(110,314474552304802688367904309289),(113,8634062628077182378131),(115,1139542112129949884),(116,3394583760615424565289),(119,9335034398176925941915),(121,1144034166347645011),(124,102770500975310554949681181),(125,1441185969377509405),(126,792373506936298732229614698525),(127,563016481055899684),(130,116558635663509),(134,12684894363),(135,1878069771271569461),(137,1139547610493386921),(140,119861130461267),(141,210015244001311),(146,115465033918152339079446559),(148,572023680311025726),(149,9298014799895232462997),(150,616558824954601489610138919048),(162,567633528451667911353215786688028862726172),(166,15384967394231975297060),(168,70124486750212318741995656),(171,544983389372342325),(175,139650057699387),(178,1387137825644060713),(179,1396218151280508966),(182,450660954792535819095554613288),(183,53170702047531346281888693449975382041),(188,102765483884260872266743845),(191,1396185707164540963),(192,1878102211830980715),(193,12175328522440708546626),(194,1612358492499599401),(198,1139539910891774106),(201,57495804322383866304505198210952896531),(202,1121514518205628585),(205,1148518522038804630),(210,140204444336286),(214,463908148705927209),(215,1333094629511577608),(216,5192611326437782245484764661620761),(217,13355929156956256428111),(222,1153058409308160169),(224,102262970982492),(225,1058463023440797845),(226,64684910857752442342907963),(234,6369414459848786694579663816376346),(235,15385570914515798155314),(236,128655343722617),(237,7010605020657361379482),(238,136904970035412),(241,1058449279075770522),(242,8117526769666905809044),(246,1414215499306721333),(247,114859537981652103437107245),(248,66527634530349),(249,1369127825113989160),(257,15906177189),(260,9445804950007913496744),(262,1121499673590669460),(263,109416420715180136038219818),(264,114859538405025103227609138),(266,1441184869865873447),(267,36573142359167619555549221),(269,1058448728917385385),(271,136904701313205),(275,8388976681),(277,9445795942808658739368),(282,14363033683),(283,1121517817478733993),(286,9445872497955345768629),(289,208922712449116),(302,855784546662342809),(304,572025875844210708),(307,128106460676233),(313,1121525514261569719),(316,216059135631419),(318,138553096568925),(320,124834799207883084621340695),(322,11437819095289929547798),(340,1040449723704975529),(344,819747501359702073),(350,990912326625591445),(354,104465954168871),(366,792376528107145132633334587418),(367,77077581330124838779936937),(372,1135035761441554458),(373,9187446923244703260808),(376,195724143403081),(382,1720444883556589615),(385,995399983804268701),(390,102266796187730),(393,990910129816936596),(394,11363613216609780801565),(396,990910129817329860),(398,1387139475112828948),(403,208915598319661),(406,112162871140533),(412,762626076966171219227253850162),(413,8781713157803979792557),(414,129758010237125),(426,1715940183612497940),(427,1720444882952609823),(429,115463853326510728799469599),(438,139650796044470),(439,1121514519010992287),(442,819742003801809045),(443,188573156950054),(447,12483739711),(448,136904634491092),(449,1612349146650943555),(452,7342970121430263846237767754678306),(453,15680101798509191659587),(454,5050852369908321552109592451719224),(455,119860593516741),(457,31132533399492327435911186),(462,3501636242490319922691048324254520553920438300),(463,14499451614501533876242),(466,195721458982985),(470,140204444131497),(474,208922913775708),(477,529892744084259003325603266615),(479,76775977001475885534470167),(480,12618144951404268740681),(481,75263602232841539679584408),(484,572013783364026447),(485,1486240109874995269),(488,1053937981793280162),(493,1139547609352544425),(499,41376886855392946000521438505370574997),(502,569517102982132678900369375317),(504,99134795229276349808230408),(505,9187446939737377677448),(506,113811333152936),(508,128106796474565),(511,129207382007995),(513,7527118359970660556956),(514,1148557006019682478),(515,1121514519011033181),(516,8781713147908308115632),(517,990909029701714068),(519,4827783002772374940580312335630494),(521,1139540462862434485),(522,1121523864993988761),(523,4077244706686494667585091468992662),(525,628928550693938084902699720742),(529,32342123319906909152313362),(530,12544200348022960529433),(535,76773837048544656140517530),(539,794832768786544435389847232562),(544,41376886855392946000530453952975798421),(546,139650460467263),(548,9187451444438664585364),(549,11585118262331840045098),(556,563000534647611412),(559,9445804950007779492016),(561,130306423758996),(565,15054020386611113000968),(566,208919692550236),(567,136903694680233),(574,8486484176281428344927),(577,136903694655657),(579,9372022453122037629098),(580,986405429537317021),(585,136904701288617),(587,15495837047796296826933),(590,1144052859521712237),(592,218259165700130),(594,11584929111147557642266),(596,15386372536557168377893),(598,1603328202158407701),(603,170982447603772),(608,117661972283475),(615,195721459048525),(623,15503171693),(636,1139547607473234088),(648,57491017589530227767376192838092308498),(649,14094276342698436444246),(652,116561655308396),(663,3431499767861028945948),(672,138553297944788),(673,9445872506202018709708),(676,9371792768990950310058),(677,1540287703517159503),(684,3505286745255513014302),(685,1531340434961039442),(696,12483723315),(702,1148554808405696605),(709,1153058409308299417),(711,1032549597935337824152220696616),(718,812112242518231857629761880089),(725,106663500767381),(737,940872817863730640681400000556),(741,139104127639708),(748,139651869827254),(749,11364176226488867577909),(754,4095654622004349616158),(756,38387342839917045378334790),(759,127008358490202),(767,71939646493170526301003912),(768,1544785255562125380),(769,6715425535847140081705),(770,115464222261395501860978719),(771,4058747617011338649650),(774,210015244501039),(778,17114833131),(783,126037305911864474783621202),(784,103366643802266),(792,1135028616763580605),(802,572008835225935925),(804,572007186294161470),(809,572007186294095894),(812,9335119975917104308377),(833,213859441066002),(834,208922712948861),(835,216058464321554),(836,216059135492124),(837,218257487577106),(838,220457182003228),(839,224855362748446),(840,470968576149794289299374800117282030075922),(841,92367366225973),(842,414377900465750052),(843,3514709),(844,3547457),(845,968378385771700377),(846,125736255201669285199405106),(847,213310356422684),(848,2878034374362090684444),(849,217708402933788),(850,220457316237342),(851,222656205258780),(852,15827675751098868072515),(853,213860246470686),(854,8080633278769634050200),(855,217708537167902),(856,28454830130),(857,28253503538),(858,99135717629538678218235929),(861,3252503),(862,3187055),(864,3514649),(865,963872587053187123),(866,3186971),(867,3219739),(871,77077802713590413867303084),(872,25692736060538478311809058),(873,3252517),(874,208919692550252),(875,1878214905463980066),(877,24785045562638677458583560),(879,93700237360177263883894871),(880,3481897),(881,7969961813828573528213),(882,3186987),(883,3219755),(887,6863008501135374434377),(889,3416373),(890,3449141),(891,2924853),(892,8117553797862075695284),(894,32644797438128138798669865),(896,3449143),(898,3547447),(899,3136275285543548690457),(900,3416379),(901,70124339158242581575680136),(902,9371900821843076685915),(903,9150625510285588496534),(904,3800299527601094262825),(907,25233924121),(908,3383643),(909,31133049957880832020856857),(910,3514715),(911,8117553797861740069022),(912,3252549),(913,3252551),(916,93701123002053386583736446),(917,3481929),(918,1121522765885300893),(919,3187019),(920,3219787),(923,846815671782057824739752845364),(924,3416411),(926,69827109437534),(927,3449173),(930,3383639),(932,3449175),(934,27985068082),(936,1139547609218130107),(937,169328750534697),(938,1121523314298650777),(941,1058448729051619482),(942,128654135762997),(943,828761848514101396),(945,11476992165),(946,3449189),(947,1153058408301502617),(949,93091900179181632049414169),(952,65289927169859430845685815),(953,572013783833763913),(955,140203706138811),(956,3416427),(957,4685968450062046019646),(958,208922914275453),(959,1711436583582212125),(960,4575283480918569091100),(961,423386199232135218),(962,3025545283704615002150),(964,136904701567177),(965,1711436584052023349),(967,37782916783066031587999818),(968,1121523315238051993),(969,118761551593629),(970,9298140916629932441796),(971,846777347407585433),(974,207266331328604),(975,71939794175222701240975528),(979,7969961822627082551445),(980,100066833662009),(982,7748194933777551284767832827682834),(983,1720444882952609847),(988,4464526443738177142804),(989,1720477324451766366),(993,14130777986337360748585),(996,819754098428944437),(1000,846820508001854151458145681490),(1004,1121499673456353428),(1021,130304611614888),(1049,11806479191216153272361),(1058,8560118012050081652872),(1078,8043757814362546061384),(1098,100066833408057),(1099,1121516718034165913),(1100,972895730301067417),(1101,66525956866098),(1102,11363577188362450542617),(1103,1387175209643450404),(1104,215509513912350),(1105,2877989338365145890834),(1106,31132717844420014532444178),(1107,119998431797099968550330419),(1109,208915598770229),(1110,1720444884026351671),(1113,6862999512078531313714),(1114,23892107372),(1116,3383607),(1118,623996741686969793563887370302),(1119,382843905034723349),(1121,1139541013624758459),(1124,1878051627853299732),(1125,14228717637),(1126,93695551328666912121307177),(1128,3481957),(1131,995399983804162202),(1132,140203705983135),(1133,102765631471777038054629427),(1134,3481959),(1135,4665484103398464323853827831218232),(1136,98966247743509),(1137,4464364296557258154004),(1140,17114833103),(1141,23892369444),(1143,140201558532283),(1144,17114800366),(1147,136903627808918),(1148,71939646596765414036332702),(1149,195718774595620),(1150,3383655),(1152,11363757331797856657444),(1154,1121496924677259414),(1155,4464382312605236477972),(1156,197370860912702),(1158,13209409044479287640143),(1159,8120729636),(1160,1148544912062988454),(1161,544992184458739750),(1162,4464391319804625338390),(1163,130304208838818),(1164,66525017341988),(1165,66527836299334),(1166,3383679),(1167,842270448708567194),(1168,69827109437495),(1169,37387355201577),(1171,3416405),(1173,1144042960427745383),(1174,3136315827835799674905),(1175,1040432131384615062),(1176,25703686200),(1177,27918278712),(1178,4464526444837890195512),(1179,544968543952085028),(1180,4058747614811979849778),(1183,1153058408234655928),(1184,1121523864994226360),(1185,3416445),(1186,3121529),(1188,563016480049299512),(1189,127008023011478),(1190,140754603008190),(1192,20737310770),(1193,208915598639163),(1194,1121500773102297238),(1195,1540282755446382662),(1196,752167665607172152),(1197,1139515171880214682),(1198,572008833682415657),(1199,1860056470931521615),(1200,1612358492499927119),(1201,210015244378174),(1202,1121513418693976233),(1203,25703686199),(1204,544969643799281696),(1205,3449209),(1206,990910679573176521),(1208,616563660731802033510881231000),(1209,16980484252),(1210,3416421),(1211,572023680512278584),(1212,1153058408301519029),(1213,140754200355032),(1214,113262516822174),(1215,9482675895416372175011),(1216,69827109437502),(1218,3121461),(1219,136903896236219),(1220,37782326334113491792052260),(1222,1720444883556876367),(1223,8080547707078648873122),(1227,11585118262331840045082),(1229,1612349146651091017),(1230,4686036004055584063548),(1231,3468402264857574424596),(1233,210015244501047),(1234,195720317935657),(1235,17114800363),(1236,210564866203708),(1237,4686036005156035461182),(1238,1720477324451766382),(1239,544986138151632964),(1240,3448953),(1241,69827109306430),(1242,3407993),(1243,3121273),(1244,139103859081404),(1245,17114685564),(1246,25233924149),(1247,118211527385238),(1249,9445777927860393476271),(1252,70126220762173494508462216),(1253,140754468643004),(1255,486439342995816521),(1256,196271215050844),(1259,208915598639157),(1260,25692367161692399082029097),(1262,12618036868861838114889),(1263,8121057348),(1264,195720318197833),(1266,75264118629069118711808150),(1267,1441184320042999840),(1268,1720444883825385527),(1270,896368328881499156793367478314),(1271,1396149973036736534),(1275,1441185969377484837),(1276,1261037034668236822),(1277,38387453335714659312222246),(1278,3468379744108913549337),(1279,208915598762044),(1281,195720251088973),(1283,1612345296145539113),(1284,115158154280041279920726066),(1285,131407344656581),(1288,213860850753570),(1289,1612358492768493606),(1290,1121499673590669476),(1291,120410819109066),(1292,68726657941564),(1293,1612358492768493638),(1294,13208440772759500021833),(1297,544983389372350514),(1298,8121057316),(1299,1531274456680013844),(1300,140754199945385),(1301,66526158331940),(1302,1121496923871953046),(1303,1531274456680013892),(1304,11364045560524539576356),(1305,1531274456948449353),(1308,534854476071523319708075335721),(1309,195717633581097),(1311,3800452668132514504777),(1312,140204713124055),(1314,27716632626),(1316,1414164371814653978),(1317,1612349146650828835),(1318,3449191),(1321,93090424309049696622772249),(1322,1121523864994128056),(1324,1153058408234393753),(1325,1076489516310028442),(1326,126038486647562444502089764),(1327,11073953860),(1329,140754467790909),(1331,13624737989),(1332,68727597662261),(1333,563016481123303480),(1335,4686036005155095937084),(1336,14056689230934203318308),(1337,37782326334113491792052265),(1338,12617996334815924117529),(1339,4612100382032457539620),(1341,1053962723153895571),(1342,544985588529823794),(1345,210015244632123),(1346,126457663258823),(1347,959370087072440473),(1350,4612100383681657872406),(1351,127008023158985),(1354,140204713124078),(1355,11363464597822077575204),(1356,139104127262869),(1357,1121499123834806441),(1358,128656686538949),(1360,13691846853),(1361,118210789105823),(1363,140754602803387),(1364,1121517267924459668),(1366,140201558532279),(1367,851282596235452572),(1368,414381199202000932),(1370,17114800315),(1373,1396172513293557801),(1376,140204444549336),(1377,112712626946228),(1378,139103053717676),(1379,1720444882482872351),(1381,140754468692181),(1382,1040435979809480854),(1383,11585127268431583174682),(1384,1040435979876753577),(1386,1058450378654703779),(1387,1720444883825385566),(1388,855786745685713044),(1389,9187406393047214530718),(1393,3121495),(1394,1540300897656692806),(1397,8744810636617775857818),(1398,1139539911093215405),(1399,15906726044),(1400,563016481123041336),(1401,15532428756830967447588),(1404,136351657132089),(1405,138552223965364),(1407,195721459228740),(1410,7822257256847622438975),(1411,210015244501051),(1412,31133308234820811101757493),(1413,8781713157803979694253),(1415,139652608213087),(1416,1058464122952671383),(1418,572023679438250040),(1420,1540282755714834454),(1422,1531273906789957709),(1423,45083936596009),(1425,228706942173243),(1427,195720250761257),(1428,1153058409375260825),(1429,155585324793874),(1431,229253677801525),(1432,16712015974),(1434,1153058408234410137),(1435,1153058408100192409),(1436,140204444541112),(1437,4686035991408851460121),(1438,38386272807148185243189276),(1439,881451695461622613919794446364),(1440,11437553315291949621270),(1441,1153058409375260853),(1442,918837140468695077),(1443,968378385838825625),(1444,27985420365),(1445,229254281846834),(1446,118761685704857),(1447,118211795673241),(1449,4686017981958144327735),(1451,990910679573160136),(1452,15906611389),(1453,136903627808791),(1455,213860716535842),(1456,1612349146650714147),(1458,873803341943267476),(1459,207263445246007),(1460,1153060608599883932),(1461,98966449619093),(1463,1630363545428926506),(1464,101561870254054912559489049),(1465,11363577186163293044765),(1466,11363577187812761837597),(1467,1540282755446382614),(1468,1121523313560445097),(1469,4464526443736432287763),(1470,1697925783156621341),(1472,8523364145387386757278),(1473,1040449724912951449),(1477,128651384184935),(1480,1121526613773295805),(1481,1540292101295194191),(1484,15495837047792337354805),(1485,136903627563161),(1488,1540282755445907475),(1489,1153058408100200601),(1491,1342130966160039973),(1492,209465488687166),(1495,1148521271623344298),(1496,208915598368813),(1497,195721458720809),(1498,1058463023038374052),(1499,83418980863148113956872210),(1500,810733705035440277),(1501,12765570287955625025562),(1502,1720444884026613839),(1503,1697978020294991980),(1504,1720444883556851791),(1505,990910129817362633),(1507,9187518980837935972488),(1508,1765463285496799278),(1510,1892498),(1511,100065961246871),(1512,1058458075168858268),(1513,1121500773102297254),(1514,229253677752355),(1515,120960977592515),(1516,104466155413658),(1518,20871528498),(1520,3025531771256398299158),(1521,139101912670389),(1522,31133049908326391303356434),(1523,195720250826797),(1525,3136257265096450080786),(1526,1121515067961442473),(1527,7969822187946138304648),(1528,66497967581803813602001044),(1529,1153058408301404313),(1530,1153058408234295449),(1533,11437553313642615029798),(1534,115463853326510728799469615),(1535,1387139475112869933),(1536,68727597793340),(1537,208915598770235),(1538,23891517517),(1539,31133049917338539434254361),(1540,68727597662268),(1541,1486237360290619461),(1543,3800452665383399792690),(1544,856711333598510710317392740415),(1546,7018411948854286449054533474811925),(1547,963857191877664917),(1548,1751970081485447198),(1550,37782326334113491792052244),(1552,115457101651563058035015710),(1554,1121523315305283753),(1556,11806726923830677667888),(1557,38388006868658304236109877),(1560,1144045709810909342),(1561,1612349146651156559),(1564,1531292598890307604),(1566,1711436583985127484),(1567,1139513522209980564),(1568,12617996332616766644249),(1571,229253879095315),(1572,207273646833789),(1573,1035932928931324066),(1574,140203705983159),(1575,17114669246),(1578,1720444882751512638),(1579,8560194574343392796825),(1580,37782953672049479398031388),(1581,1540300897656692758),(1583,195717969240100),(1584,1720444883825385534),(1586,1148536114761744543),(1587,1720444882751307807),(1588,1711436583984922653),(1589,117658147291287),(1590,25502392365),(1592,1387139475112747028),(1593,107598382784731776127565842),(1594,3992318001811002084079546990054010034137038866),(1595,990909029500231833),(1596,9187325324954648723604),(1598,102266259726501),(1602,8120844338),(1603,1720444884026613847),(1604,130305551278274),(1606,11437260579116945915942),(1607,1396149973036736550),(1608,846779545894019226),(1610,990909029634605204),(1611,9445854463213790085174),(1612,1153060608600146101),(1613,140754468700347),(1614,1121517267924459716),(1615,70125372288515545213763736),(1616,136901614280841),(1617,1121523315305259177),(1619,8486331036854419472534),(1620,1139515171880214698),(1621,140754199961769),(1623,23576045938032805247467550),(1625,990910679572979865),(1626,1720501510016426046),(1627,26297162121900239830269977),(1628,15906439365),(1629,15237474527328594444361),(1634,1711436585126027341),(1636,195721459228708),(1638,1441211808303480877),(1640,129207382008003),(1641,98966247514167),(1642,140754602614959),(1643,210015244574767),(1646,68726724927529),(1647,544986138285875268),(1648,11437526295343385591830),(1649,1121523865061089433),(1651,208915598581789),(1652,12618144960200965808201),(1653,11363757330148522106900),(1654,196825936879654),(1655,118211795427478),(1656,17114833079),(1657,126457461932231),(1658,572017632728301606),(1659,572017632728244265),(1660,25233924137),(1661,101167216959525),(1662,14021128878653820608619),(1663,210015244501023),(1664,544986138151632973),(1665,1121523315103957145),(1666,878300893853974677),(1667,1720571878760570927),(1668,195720317820963),(1669,11437233557519181594646),(1670,855785096552456355),(1671,959370086870974617),(1672,103912238424172),(1674,1139540462862295221),(1676,4612172437977026674708),(1677,1396185707164639270),(1679,1711436585125765173),(1681,959366237774971033),(1683,569516497928940579173858312344),(1684,810737553594581141),(1685,968374537346662553),(1689,98967321829435),(1692,1720475121737383995),(1693,140754603040951),(1695,8633932013241286017178),(1697,119860995530845),(1702,100066832883765),(1703,1058463023441027221),(1705,1053962723153952922),(1706,102266796671027),(1709,136902687924377),(1710,229256563884091),(1711,572025878461775931),(1712,7969853728537095381128),(1714,13208841652501574672487),(1715,572025879535648827),(1716,1121499123700572329),(1717,14027415752),(1721,17181958351),(1722,414377900465791026),(1724,118211795869897),(1726,8707709976289488486437),(1728,963877533245440151),(1729,64685132308770366667554967),(1731,119860459299015),(1732,9445872505651323117724),(1734,71939794188730202729169068),(1735,208919289897068),(1736,986405430141468826),(1739,1067454278904684692),(1741,1135028614817333413),(1743,126456052383783),(1744,973113960970621588436232142866),(1746,9335020892327054221465),(1747,1040448624058974357),(1748,1387141674135920659),(1749,103915929772194),(1752,121510733455532),(1753,1139541563380678826),(1756,127007486189734),(1757,13135468919956313620525),(1759,16040943774),(1761,846820508001935232743575797814),(1762,129202952257684),(1763,115457101723629448165965854),(1764,74961259975859206752632996),(1765,140204712829115),(1766,626468994619286449688080244892),(1767,139101912670395),(1768,140754468700341),(1771,140204444393673),(1772,140754468642997),(1773,210018935758942),(1774,100065759666233),(1775,1121523865061089449),(1776,1121513418693992617),(1777,136903627808966),(1778,136901614297225),(1781,8486470648993630453907),(1782,1040432681274646678),(1785,855784546662473897),(1786,1040449723100807318),(1787,8523364136590219919510),(1788,1040435979809628329),(1789,22971509232241996432949276),(1790,16040911006),(1792,1139539913106489500),(1794,927846539149631662),(1795,113262516986039),(1796,8523364145387923792055),(1797,9445795942808390533296),(1798,990909029164458135),(1803,140204712829109),(1804,981888635099136155),(1805,968391031027835033),(1806,6936804533563641110676),(1808,990910129817165977),(1809,12544767872495180750916),(1810,544757999817130445397331189810),(1811,140754468380845),(1812,1612347497383321641),(1813,102815747006615),(1817,1148549312391266462),(1819,767586904140746863177292742709),(1820,8633932013240480686234),(1821,71032472450065443151257762),(1822,1860115304400543806),(1825,140204444295321),(1827,14094366414690983952478),(1829,534854176828936405283429826696),(1830,1396215952123617302),(1831,463909248486006825),(1833,1148549310444986551),(1834,139651869827258),(1835,14130777976444977340457),(1836,206720401080441),(1840,138552223965370),(1842,824258248618221716),(1846,986394983572717723),(1847,873787398487720084),(1848,1711496513341857884),(1849,846776247090618516),(1850,873797844385079445),(1851,968380584794800279),(1852,959373385405841557),(1856,572015983460925502),(1857,8707921659766834151599),(1858,1121523314298626201),(1860,846777347407716521),(1861,140754602803383),(1862,1058466873409495202),(1863,810731503931039796),(1864,918837140468826260),(1867,824258248953856148),(1868,139650460450984),(1869,121508182917277),(1872,968380583385440407),(1873,138546586026044),(1874,8781587038872203018398),(1875,8080547705979137245346),(1877,1058466322579832990),(1883,14497276099),(1885,12544200348022960726045),(1886,1121524414011711682),(1887,1049442079418425492),(1891,1040432681140420756),(1892,120409946628290),(1893,1040435979809579158),(1894,8117540287062723698850),(1895,7859231816388424515733),(1896,25692367157188799454658601),(1899,12483289151),(1900,986394981894971547),(1901,210023767326779),(1902,74960116246193741512245396),(1903,229260388876347),(1904,544982289659494429),(1905,846820508001989285834708910162),(1906,846820507485345285507434299446),(1909,1612415123858505815),(1910,846777347407683748),(1911,1144013269855313977),(1912,210019204194414),(1913,1035930177400258623),(1914,106663500800151),(1915,126452360929387),(1916,1720503715952541823),(1917,1720503715952058462),(1923,11364230279586041364582),(1924,113811936993429),(1925,9445804952206936875181),(1926,69520392793304724877361301),(1927,1040435979876753583),(1929,70730646904592900950057044),(1930,7748766872050261587590893558546460),(1931,1697926885688533062),(1932,1035927978377003071),(1933,5152301556430949232298961428217982),(1934,76773504971112083230613572),(1935,7822239234750920949799),(1937,1053942376886517823),(1939,15704498285),(1940,208922913775676),(1941,8634112146777865838632),(1944,954862088324022309),(1945,1612415124798767214),(1946,1697995610467500124),(1953,93700237423229859704143944),(1954,14832697541),(1959,1039945803960003394480294527029),(1965,74961518347386872703516853),(1966,463903200903602217),(1967,125737472542728387660963943),(1970,128107534688406),(1971,120410818838682),(1973,873798943896707223),(1976,92369178271801),(1977,1153058408100339881),(1978,115157047326842945460961316),(1979,9187537021075908370600),(1980,1153058407294869673),(1981,208922041360491),(1982,1144030867007455301),(1983,7158165462447820128407),(1984,129206911934613),(1985,1153058408100077721),(1986,1035932929870848162),(1988,1896117709784670293),(1990,414377900465750066),(1991,128107803115717),(1992,1724999062195650667),(1993,136903694819512),(1994,136902688047257),(1998,1612349146651091011),(1999,1071985917353828522),(2002,98967321255991),(2003,1787965339641208866),(2004,16913350765),(2005,70730646706404276883505207),(2006,8560262144282467025032),(2008,1053912138705846327),(2015,756688304107593752),(2018,17114800359),(2019,589329584920738304981307089065),(2022,7527113854721228750996),(2023,127007888449685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c0898f730815 0x194064865f1532 0x28743f441138cfe 0x20020aac7f10fca) (w 0x9343ef429998aa 0x326c3fd440b8fc6 0x44c03280c91ba2 0x12543ff40658cfe)) (q (w 0x1c1c42640c99006 0x20fc3f588030fa6 0x20640d8886a8227 0x1fac3e9882d109a) (w 0x1e120d8c871107e 0x20bc24a84451b3e 0x134600d81b11036 0x1fe43f0895d1049))) (q (q (w 0x19fc3a889ca8a03 0x5b458f88048a8b 0x1ea41a288df0936 0x181c409416d905e) (w 0xb6c0b68c97102e 0x2dc435416d9aaa 0x216c3f587d31032 0x19c42ea816d10da)) (q (w 0x19fc31385451d32 0x1942c885850b26 0x44e089881882db 0x1942c8816d09ed) (w 0x164c16d867f0c82 0x2b2c1c0416d80ca 0x174603285850cfe 0x20a43f38b1f0ffd)))) (q (q (q (w 0x209c58f87e48bf3 0x2c7c3f446078ffa 0x1fda304c82b1002 0x18964078839163e) (w 0x20743f78fa51da1 0x712313cd55100e 0x4646aa8627181e 0x71608c85f90c0e)) (q (w 0x20ac4138c0f1061 0x16442c98d55038a 0x174408c80650b0a 0x201c07487ee838b) (w 0x1941d385850b26 0x1cdc0d687e881d3 0x1d146e180e913ba 0x164c1d38e230e76))) (q (q (w 0x16442e881190b0a 0x71464d851f00ca 0x1b7400840e98cfe 0x2dcc135814500ae) (w 0x25441d4816902ca 0x210c12582a1035a 0x1ff441e87e51026 0x2b42c2859301d2)) (q (w 0x16442e8811902da 0x71464d851f00ca 0xf141bb40118cfe 0x214440a8ee3030e) (w 0x44425883b0fce 0x17442c885930232 0x1ac2008c0650b0a 0x20b2074c8dd1aaa))))) (q (q (q (q (w 0x3a424d88030bb6 0x2c22074c76f0de6 0x281c3f587df0936 0x442a280e9078a) (w 0x3a603285930ba2 0x20640a2c49b163d 0x3a43fc87e11022 0x151403285d10b26)) (q (w 0x126c4a840e98022 0x164c074886b1e0e 0x355403285850ba2 0x217a074c0110a8a) (w 0x200440b87e91eba 0x16142c980e91056 0x3a6008854500ca 0x20fc7a1849b17b9))) (q (q (w 0x15146aa80e9107a 0x16442c285930022 0x1972008c5d100ca 0x1bfc2d986f31462) (w 0x61c1a68bfb0dfa 0x212412581690542 0x1ff43f288131086 0x6bc1f5856c81d3)) (q (w 0x25d40c38a0702d2 0x1c0c46e86e10dfe 0x1942c987ed02cb 0xce453189a482db) (w 0x3a46a6816d0fc2 0x16142c880111482 0x25d433f80650b26 0x20520d6c6ff0de6)))) (q (q (q (w 0x35540b4854511f6 0x3a40b681ad0fc2 0x16142c880111482 0x25d433f80650b26) (w 0x1f9a0b6c8050dfe 0x19143f184950a8a 0x1942c987eb02be 0x29041a688cd0ba2)) (q (w 0x3df478e41ad8496 0x16440d687290a8a 0x35342c280111482 0x38da0d6c0650b26) (w 0x326c2a2851f1562 0x5a42e888190cfe 0x6be03285930fc2 0x20940d785011021))) (q (q (w 0x16142c880e9035a 0x201433f80650b26 0x460088a4102da 0x20c2074cb3100c9) (w 0x44074416d92ba 0x1fa44ee87ee8023 0x2c1442c41ad8fca 0x2064603886a835f)) (q (w 0x126c41f87eb0fa6 0x376440041c58c46 0x217c4158abb02ca 0x9ae41e88170fd2) (w 0x7141358dd90145 0x16142c985450ba2 0x71633f80650b22 0x130c262853d07f1)))))) (q (q (q (q (q (w 0x190447b84db0176 0xce627980650cfe 0x21ac26682a11471 0x443f588031032) (w 0xce4135812d0936 0x161433f81c509e6 0x1942c885930032 0x21a20e2c5450ba2)) (q (w 0xfae2e8885d0936 0x15144e58ac31541 0x164459b89790786 0xfac272867f00ca) (w 0x12543e941c5838a 0x12543f343eb8f9e 0x125441d43f98fd6 0x125442844cd907e))) (q (q (w 0x714427450190d6 0x23ec37b8a528bf3 0x188c15c81690bf2 0x1644266859307f2) (w 0x46459a83eb00ca 0xfae2e881c50cfe 0x2cd41f589710191 0x7142c981190cfe)) (q (w 0xfae03285850ba2 0x19fc089804f0361 0x46452085850b26 0x1942c885d1038a) (w 0x44e2fc849507d6 0x6c6153816517f5 0x61c0898a590192 0xfac2fc84951032)))) (q (q (q (w 0x3cc1fc84cd0a02 0x188c0e281191482 0x16442c285930cfe 0x6c2064c5d100ca) (w 0x21c4401824b030e 0x3ce3f5881910d6 0x61c0b28bfb1e39 0xe9c3f6824b1f4a)) (q (w 0x206c40280650b26 0x6ac20540e981d2 0x303c2bc83ef11f6 0x1d1c4ba83c5074e) (w 0x27743a588dd0e56 0x201c0b687ee8227 0x164c304854d0226 0x44e03285850192))) (q (q (w 0x316c5d0811f0f59 0x2eec3a2891d0782 0xe9c258873b0e32 0x47e51d88008233) (w 0x28fc08c80ad07d9 0x1d1446881ad023e 0xe9c258873b0e82 0x44c64d8b0f0a3e)) (q (w 0x17442c885930cfe 0x1614074827f0192 0x2c3c65d411380ca 0xe9c0b4856d0ec2) (w 0x216c3f5886b1006 0x464089887a8233 0x174403285850b26 0x147c51941138192))))) (q (q (q (q (w 0x1f2c3b48c9b0d2e 0x24b40b48b1f0ada 0x44c59a8805074e 0x1fb4064867f01d2) (w 0x1f4a08cc0650b26 0x4643f58803125a 0x3242e880650b26 0x19fc0748113166a)) (q (w 0x147c64c887481d3 0x21741e28a3f0bd2 0x2c3c43d811390e6 0x3a452c80c90ba2) (w 0x46603285850cfe 0x1c9c693897505e1 0x1f7478d86b50596 0x129c43387f71106))) (q (q (w 0x47c5878112823f 0x16442c285930cfe 0x3a406485d100ca 0x1ea426841138232) (w 0x19fc03285910b26 0x13c2e884a70232 0x464089897101d2 0x3a403285850b26)) (q (w 0x21042e88869094e 0x2102074c0650b22 0x972089c0650b22 0x18742fb81a51ca6) (w 0x1964124854308ba 0x1744032859319aa 0x19fc7138dd105ae 0x47e1a287848233)))) (q (q (q (w 0x3242be81190ddd 0x46608980e9094e 0x182437889391e0d 0x355447885d5148a) (w 0x32403285850b26 0x101462741659482 0x4640b2816d99aa 0x44c07480650cfe)) (q (w 0x23a41b281a48233 0x3a40328119189e 0x190404082da8233 0x164c33f84f909ee) (w 0x290425380650b22 0x5b20d2c11901d2 0x3a40b6c0650cfe 0x1b0c4cd86de8357))) (q (q (w 0x1cec7c688fd1172 0x19c41d385d50962 0x6940d581650afa 0x3a452081130232) (w 0x32403285850cfe 0x3c36d40e9894e 0x1f2a08cc1870227 0x5a41508119163e)) (q (w 0x200208ccd550192 0x355408c87c7180e 0x1942c885850146 0xa845ee82868233) (w 0x20f43fe87cd010a 0x355406481870232 0x1942c285910146 0x1fa438d87c48233))))))) (q (q (q (q (q (q (w 0x3242c981190fca 0x16142c880a31aaa 0x180c408411980ca 0x1942c981190fc2) (w 0xae408941198192 0x1f3c3ff8f311e3e 0x164c08c883b0fce 0x3a406480650b22)) (q (w 0x59444141139aaa 0x28c008847d0233 0x1614089884310a2 0x3a42e880650b22) (w 0x3c12586da8147 0x1ffc7988f1f0572 0x1f9c42888150f9e 0x164c05185451076))) (q (q (w 0x32403285910b0a 0x29040d740a381d2 0x94c60387851096 0x1f3c4148f1f055a) (w 0x164c41d87e7102a 0x3a406480650b22 0x3762089c0a3009e 0x376408941658cfe)) (q (w 0x2142089c0a30cfe 0x19fc05181131bb2 0x28e07480650b0a 0x64096847d0021) (w 0x28c2e885910b26 0x3a4032858510a2 0x69619c80a28227 0x69409681130231)))) (q (q (q (w 0x210c05185930032 0x161442885450b22 0x213a089c0e900ca 0x151404f411981d2) (w 0x46403285930b0a 0x3ca0d5c7750e0a 0x175454a86250a9a 0x19fc13581ab1336)) (q (w 0x151408980c90ba2 0x69409680110b0a 0x164c2c880190146 0x4b4303811900ca) (w 0x28c08c8545034a 0x1942c885930032 0xddc4ee40118192 0x5940af40a3878a))) (q (q (w 0x440b680650b26 0x4641780e9109e 0x3a40088545109d 0x13a41e984da8023) (w 0x3262fd8e3280cb 0x3a666987c90ff1 0x3ce15a82bf0fbd 0x3ce0798fbf0f8d)) (q (w 0x2e429288c90d7d 0x350c1aa89d68173 0x92c15980dc8227 0x46616c81bc81bb) (w 0x13b444c857b0829 0x5b6249838082cb 0x22ac19087c914e1 0x2401880e2834b))))) (q (q (q (q (w 0x213c7c4885c81c7 0x261c43c877d0f62 0x5ea0d5c01102da 0x6b65e389c9040a) (w 0xb3c0ca8561002e 0x15840bd41958b1a 0x6be123838102da 0x1c0440d8c8d1009)) (q (w 0x5f443c877d0f62 0x440d781c90363 0x6542228d550b1a 0x261c1c0816d0356) (w 0x440d841af8016 0x6ac0ca84451aaa 0x2c4c3838102da 0x21e47ba877c8363))) (q (q (w 0x72c0e3829d02ba 0x6ac0ca858d0022 0x6c44c3816d0702 0x24744d641b1802e) (w 0x21ec43c877d0f56 0x1edc34c8c28837b 0x6bc14e88790efa 0x4400b81b10476)) (q (w 0x5b40d58195088a 0x1e2400589870702 0x37b20b6c3810356 0x6f404bc2d9012e) (w 0x261c00885d51bfa 0x6560b683810016 0x22ca071c0e31799 0x147c6aa8879046a)))) (q (q (q (w 0x1e4417480d30a2e 0xe040b684930022 0x1e441f041ab930e 0xcc0cb85830abe) (w 0xdc456841af8b1a 0x6540d781ab012e 0xb641c0800b130e 0x5b416c875502da)) (q (w 0xb6461240978702 0x16d468c416d89e6 0x4ac6aa8875100a 0x656262805116d6) (w 0x6545338a17076d 0x21e42af80e306e6 0x44651816d0016 0x25c61282cf053a))) (q (q (w 0x328c0b6804881c7 0x38c0198fc68093 0x1262c680970092 0x65411c83fb0e15) (w 0x21e41228a7b06da 0xcc0cb80c3179a 0x328c0b680110016 0x163461282cf053a)) (q (w 0x1072071c049012e 0xf5c2c181b9091a 0x163402480e30156 0x12744554049984a) (w 0x17cc05540e3901e 0x203a024c0490bea 0x91c0bd40ab869a 0x6560e581c90ac2)))))) (q (q (q (q (q (w 0x92c6858bfb077d 0xd342da8f4e832f 0x250c19080e30c9a 0x2c0cb86ff0e02) (w 0x21e4074881b0022 0x5f40cc88050022 0x38e024809702da 0x65e2c682cf0359)) (q (w 0x382a0cac58d0329 0x6ec48b817b004a 0x6ae6fe858282f7 0x36c428a8a670d59) (w 0x5ec00b81c7048e 0x38c2b081950c72 0x12427780170b1a 0x126249809702da))) (q (q (w 0x378a071c4e508dd 0x1dba0bdca1b077a 0x21747758805021e 0x6b60248ef6832b) (w 0x21cc0d7cb8b10f5 0x6e62778f928363 0x5920dec07317dd 0xc84579416585a2)) (q (w 0x92c53941c59732 0x5a40e242398642 0x3584038813e84bb 0x33614a80cf019a) (w 0x33e32f853f16d1 0xcc44618ac50cb5 0x99c20a413f819e 0x26c1688899019a)))) (q (q (q (w 0xa9c125825c819b 0x2a60548c8e84bb 0x190a11cc2a70471 0x1cc732426789e6) (w 0x641f9812c84d7 0x37ac1758e4a825b 0xae604d82d10032 0xba614b8159194d)) (q (w 0x134c4ee80850f99 0x1fe2175c7d11dca 0xe8c4d740ab8156 0x292178c4950a42) (w 0x1c07540a5800e 0x2600480ea800f 0x3201bc0370019 0x19c006404b8096))) (q (q (w 0x386070800c80cf 0x6a006c0db0019 0x38471c401b8926 0x3ae15a876a81b7) (w 0x2e215ac4cb05d5 0x97c0d240b980b6 0x2a614f80a8834b 0xe720b2c1650571)) (q (w 0xafc0b7429f96ea 0x157c2b085aa82df 0x63e36c818e8573 0x2d320a6c6230299) (w 0xec61c42eb89d6 0xd3c334403b924e 0xd161a88ac68673 0x39ba1aacb491e29))))) (q (q (q (q (w 0xac215436d80a2 0x1434285819301ae 0x864355402b892a 0x3014680419388ee) (w 0x58c0a68bd486ef 0x120c074838c829b 0x11ba04ac4e5012a 0x20c1f8438d859e)) (q (w 0x1c9c3a384d50a96 0x32621cec3c50936 0x32aa067c0cf047a 0x39dc47b423d8cfa) (w 0x59627681648747 0x34121cece290739 0x4d405243a789e6 0xf062b08da6877f))) (q (q (w 0xa4c48281351b01 0x17408943d38596 0xf861908c3c87af 0x33fa1f5c24b1135) (w 0x92c1ad43ed8aa6 0x25143bf43ef854a 0x178461943f38c52 0x11841db43f9931a)) (q (w 0x3bd4098800887f7 0x10140988006880b 0x94c157889a8263 0x13cc0688bee855f) (w 0x155c09240d180e6 0x10161cc890e824b 0x39da205c2550e99 0x25c74c44158ac2)))) (q (q (q (w 0x2c1c0801b130e 0xee291803a812f 0x57a237c2cb043d 0x2b040af447d8cfa) (w 0x13946ef8094893b 0x30c200861a899b 0xd46fe822900f2 0x161c5688ded026a)) (q (w 0x23e2061c1991b72 0x6642c144d19bfa 0x13cc4bd44eb8b12 0x92c4a8889c89ef) (w 0x140624a861e89f3 0x139416882cb0785 0x150e6b98aa68a43 0x18122a2c2c9150d))) (q (q (w 0x88c2ba457d86a2 0xb4c0de42238af2 0x153c04184d2837b 0x3340aa454f8936) (w 0x13cc66e87ef0fee 0x3c9c45587b1149a 0x164c00c80d1100a 0x340c3218f950cfa)) (q (w 0x33627982d1166e 0x1dbc1ce41559036 0x192c1cc8406873b 0x101e4ba89430ad2) (w 0x3d7a1cec00f0739 0x61c08f41818302 0xd3450488aa823f 0x101c3de45758496)))))))) (q (q (q (q (q (q (q (w 0x57c4c3882e8b1b 0x17465b5812a8b6b 0xfb43558c191779 0x207478c825c8bd3) (w 0x60616581808be7 0x32da068c2d701a1 0xa8e24d82a30496 0x25d449381790ad9)) (q (w 0x17d61de8ae482f3 0x13121fdc3fb0989 0x17e62728aa91e8a 0x99a2fdce7904ed) (w 0xa8c3ea460385a2 0x217440d8869100a 0x180630089568547 0xbfa16fc2df16f1))) (q (q (w 0x8042d846059c0e 0x181e03384c28403 0x373205dc0bb11ed 0x130c25f80710b96) (w 0x4ac3ad8e048c13 0x131420f8b6b091a 0x18961dd884e883f 0x189e2df89d1099d)) (q (w 0x6142f1834f1211 0x82c0888026830b 0x191603384c48417 0x291232cc563076d) (w 0xc444a4465b84b2 0x225c00b88448cdb 0x2f3c47b46758b26 0x2fb233fcdb117b2)))) (q (q (q (w 0x312c5a3469789de 0x14a44a446b19a56 0x1afe283874c8d6b 0x129c61e81dd10d1) (w 0x2f20eec943062e 0x1efc38082e504ce 0x52436b46c3960e 0x1b0c14e89010d3e)) (q (w 0x112c12681ef0de6 0x265c07b88ab08a2 0x250c4eb8709068e 0x1f4c04186a08d87) (w 0x33a411184d70ee6 0x37844398841078a 0x1d2452686c30c06 0x2c3c42e8b070f7e))) (q (q (w 0x3dc22881ef0cc6 0xd1c793855d132e 0x250c4eb88ab0e12 0x1332041c593049a) (w 0x20e17280830b26 0x1bcc12686bf0bb5 0x1c241a389970106 0x14ba041c94313ae)) (q (w 0x11440f7808309fe 0x3c9c0ee899701ee 0x275c4558709068e 0x2132041c24d1286) (w 0x157404183810d7e 0x275c4cb8f2703ba 0x250c12688ab068e 0x9f43c540838e12))))) (q (q (q (q (w 0x20e041887a83bb 0x191c0ee41ef8016 0x3c9a0eec1ef1286 0x20c4a18d1f134e) (w 0x934254889e8107 0x21dc29486a30de6 0x347c327832708a2 0x7be0418943062e)) (q (w 0x112a254c00b10d2 0xc9c34644cd974e 0x193c68f84510d72 0xf45db8943062e) (w 0x40454b8b2f0956 0xc5c13689430c9e 0x138201ec6f3049a 0x7bc297426d9dea))) (q (q (w 0x7e437982690956 0x193c68f84510e9a 0x93401e8943062e 0xa409084cc83df) (w 0x27fc0ea804701b2 0x1a343658709049a 0x193c22886a70dd6 0x250c68f81f9062e)) (q (w 0x3dc3a68507007a 0xd1c22589970292 0x193c01e8709049a 0xc5201ec943062e) (w 0xc5c12f864f1dde 0x20c44686f31286 0x7ba023c4a9007a 0x223412f80471dde)))) (q (q (q (w 0xf62548083007a 0x192c19285bf0d4d 0x149c35340478c9e 0x12fa023c0470a52) (w 0x26c438a40d9875e 0x7561a686528243 0xbc01886050a91 0x2b542b180e083df)) (q (w 0x9da0fcc3650602 0xc56163892f0572 0x161c4e182291299 0xd9612a8fa6862f) (w 0x1d32225c51f1811 0xd6c23b808d0086 0x22b43d783531682 0xda4052404384a6))) (q (q (w 0xa4a046c90517a6 0x2202052c297077e 0xefe40387ef0be6 0x170438e87b50b85) (w 0x189c215878f0a16 0x11462a68523078e 0x255c300804d0e8d 0x1a3c3998451133e)) (q (w 0x19ac56b860d07da 0x1361e4854d0a46 0xab604282ad0511 0x1f0467383ed0d41) (w 0xf263b788dd1286 0x114604281d510d1 0x2374140c28109a9 0x11de3cc87450f42)))))) (q (q (q (q (q (w 0x12ae6368ce70d3d 0x13362de85bb0d3d 0x13562b2832d1c75 0x201200ac0310029) (w 0x14443c881b08b2 0x4d428f85651cde 0x77c0f7832b06be 0x3d9c0058bd9002a)) (q (w 0x5607285170a6a 0x39400a83970a39 0xb1c2bf81a2802b 0xcae14a86770536) (w 0x39ba147c28f1cdd 0xfd424844d789b2 0x39321fac22b1c16 0x1f5442e881b010a))) (q (q (w 0x65c6f080168923 0x13661698e1c832f 0x24a283c1711d2d 0x17dc3cf4093804a) (w 0x8046c645bb8066 0x16f673b8ca68403 0x23da2edcb5b1681 0x64c34f43e787ce)) (q (w 0x23f43a282808be7 0x8a422f42818c46 0x32743c9854688bf 0xb6413345f789ca) (w 0x65e2b0819684cf 0xf9e64e83e71551 0x161c2f883170411 0x72410281ca8413)))) (q (q (q (w 0x72e35386ec8393 0x4c169806f0379 0xb347b5829680df 0x81615d88e2837b) (w 0x14d46e780ef1921 0x2f2077c53d158a 0x1f5215dc09f05b2 0x250c465839d02aa)) (q (w 0x27fc1e28e4f1432 0x164c43a88410fda 0xc4442e89a70b22 0x1614439800b10d2) (w 0x161403d4317905e 0x3c2a03dc317161e 0x158c2d88ea71ad6 0x15946df85c903be))) (q (q (w 0x65218bc015003a 0x21d449581b10302 0x21ec4c384a7062e 0x164c2a18873161e) (w 0x1ee03d85850b22 0x3a2a002c005031d 0x20c37f41819ae6 0xb6442e8805017a)) (q (w 0x28a403d82e50c7e 0x20ba0c0cb0f0302 0x60658781810a86 0x63e3df87010921) (w 0x63e0c781ad0cd1 0x3e0c655881b069a 0x21ec514859b130e 0x63a0cac1810016))))) (q (q (q (q (w 0xd1c514859b1f06 0x2c43d8195105e 0x6042cd80970302 0x2c2da40979956) (w 0x20147938cdc8303 0x166c03d8b43031f 0xb6a0cac0970fda 0x3184439863f09ee)) (q (w 0x1ec12f87c30302 0x21ec1a680970fda 0x6060ca881b0016 0x1b44398e5718c1) (w 0x21ec1a68181100a 0x206c04b87ed0016 0x12dc55d4181832a 0x25c3f68fc510e6))) (q (q (w 0x20bc0ca881b0622 0x25e0c08b0f0a86 0x1bfc30c85b31ab9 0x21cc3888abb0476) (w 0x206c188807b0aba 0x12420c0c09710ea 0x157437f83811f06 0x1fb451488050106)) (q (w 0x269c43d8b0f0302 0x57a0c0c09710ea 0x6564d38b431956 0x175477881d70f79) (w 0x65440d818104a6 0x21ec03d82e5068e 0x25c43a89a7161e 0x18f427783168303)))) (q (q (q (w 0x2c3c0c0882f130e 0x1ec04b8875134e 0x116403e836c80f7 0x1d6c380881b13de) (w 0x275c01a83430f62 0x147c21d880517b2 0x3a342d884d51cda 0x942e481df0ac6)) (q (w 0x5400e8dbf0aca 0x175c7c88c60812f 0x261c04b88750303 0x2c43d881b069a) (w 0x1fb41a6825c832b 0x1b4024880510f6 0x25c40d819510e6 0x17fa0cac00b130e))) (q (q (w 0x75e28e8f6708f2 0x2f5c12ec7ab1ef5 0x5641a18e6d1c7a 0x31ac5168ded052a) (w 0x378456d801703ae 0x21ec2c982cf04ce 0x261c43a80150016 0x39b42af8ca683af)) (q (w 0x38f43d542d998d6 0xa44402858313ae 0x2f647378fcd0686 0x147c22b84b9072e) (w 0x32c28b851d1ece 0x56405240cb85b2 0x25c0eb86430196 0x654301800b10f6))))))) (q (q (q (q (q (q (w 0x1d7440240a5930e 0x6540eb80a50596 0x305a052c987012e 0x161426282e9019a) (w 0x18d431b8611067a 0x25c00a81d7014a 0x2964c3819500f6 0x360428e84811aa5)) (q (w 0x32e4c3801518d6 0x1fb417482cb031d 0x180c06580151bfa 0x25c05281950c16) (w 0x9720c7c07b130e 0x12041a185151c7a 0x63c1678adb052a 0x182c6fe86030196))) (q (q (w 0x25c43a8195014a 0x21ec03d8987002a 0x60443d40978016 0x12443940a58016) (w 0x3182052c875014a 0x16c2065c8731352 0x175463e85ff1ad6 0x17241238669039a)) (q (w 0x97c04186ad0f7a 0x5c417800b10f6 0x31e20c0c59304ce 0x21142448e79067e) (w 0x158c7648181100a 0x5c03c80a50aca 0x20bc1a382671bc2 0x2c2c9887b012e)))) (q (q (q (w 0x12203cc2cf0c8e 0x1e603c83810aba 0x20bc052c46f1a65 0x1e4005887b012e) (w 0x20bc1a383110196 0x32e005887b012e 0x2940058f7702bd 0x20bc03c80cb10ea)) (q (w 0x1e6005887b012e 0x250c38483470421 0x1b44398abb0dfe 0x2c43d87ed02be) (w 0x20bc03c881b04a6 0x6b46b340a5812e 0x2c43d88751e4e 0x3b2476c871e8197))) (q (q (w 0x32c2b28cd11ece 0xb544b286751b62 0x2941c08097105e 0x20c37f84908197) (w 0xe0413380cb100a 0x1e404b882f10f6 0x32e00580a50b26 0x34e42ae81ad10e9)) (q (w 0x1b440280830f7a 0x20bc03c80a50196 0x1e6005887b012e 0x132204bc1070261) (w 0x1b9c45040a58822 0x1e433e8b0e8197 0x158c0e1407980f6 0x115c2a3407b8bf2))))) (q (q (q (q (w 0xd8c0f083030b62 0xf646f141818016 0x65627a8ce2831f 0x3aaa0d6c3d31efd) (w 0x77c73685b10eb6 0x9f451941d795de 0x1834450421190ae 0x42c0a1425d87da)) (q (w 0xb66312881a8217 0xc5e7e284a70035 0xcf642e8079147d 0x1704395801f08d5) (w 0x273c3a080b90b7e 0x1f542ad800f057e 0x19f41d687ed14b2 0xcf424a84a71196))) (q (q (w 0x614355400f9082 0xfb467384ab1bf6 0x52c48e87b11782 0x35d439d873f0b82) (w 0x232c2ad89cf0d2a 0x21043138495094e 0x21a46a1800f10f6 0x129c18b838110e6)) (q (w 0x22c62d400f84be 0xd341a787471726 0xec537805706a2 0x21a46a181131856) (w 0x2c8a02bc321094e 0x261c41780b983ba 0x217403c823500ae 0xc5e0078805094e)))) (q (q (q (w 0x59219fc00f0ee1 0x13b419f881b071a 0x2b4253887b062e 0x27c0ee86fe862f) (w 0x2fcc0b28ab5105e 0x59633e8fc509da 0x210440d824b13b1 0x46440287ed0566)) (q (w 0xcf443985851652 0x350c33e83211082 0x201418b81650016 0x21a208cc4a7001e) (w 0x596253800b07ae 0x44e253811310d1 0x44c4c38b3b105d 0x1f54470816510f6))) (q (q (w 0x129c00788050232 0x20bc05c8804801f 0x2c4c3887b0036 0x15a05cc4a700f2) (w 0x198c00d880507ae 0x129c11a807910ba 0x68202bc0b910d2 0xa2c11982a31ef2)) (q (w 0x244433985610686 0x19f42f8858b1672 0xb7c1d682d88227 0x162c08983fd0412) (w 0x15c43d867d12f6 0x8d403c800f0b22 0x15e25380b91a86 0x1ef205cc4511035)))))) (q (q (q (q (q (w 0x2e4165804d0c3e 0x8d43ea83d7100a 0x129c1c08d4310d2 0x13602b887310ba) (w 0xb5c3f680dd1009 0x6547ca8d5b1036 0x350c0078591009a 0x13625380570702)) (q (w 0xe1412a8b2b01ad 0xa1c1a5805500b6 0x224517850b0a1a 0x249c39c8705055a) (w 0x1d1c3a787ed1b3e 0x21462089fd075a 0x21a411a881b0776 0x1f5442e84a70702))) (q (q (w 0x20142b880c080ab 0xa7402a82cb0a86 0x1644721863f0faa 0x21a403c885d001e) (w 0x129c02b83811a86 0x136026887b0cfa 0x23846ad80bf1b3d 0x129c12f82610152)) (q (w 0x2b0443d881b069a 0x3c2c8804d09d2 0xef41e4857880ab 0x89c7d686270bc2) (w 0x350c253818519ee 0x21cc3f68d9f10d2 0x6c65082d50702 0x129c40d8055100a)))) (q (q (q (w 0x29542748ac110f6 0x6e0078591009a 0x1ec437a816901d5 0xb443ea886907c2) (w 0x1fb452a82cb100a 0x13a42c8801b071a 0x3eb202ac00f009a 0x379402a838107b2)) (q (w 0x1342748a550036 0x3e00784a70b22 0x6e01c80f501ad 0x3b1a01cc67d0101) (w 0x1362b0855f1cea 0x1561f68bc10d55 0x15e13080510985 0x36c2040c1eb0d3d))) (q (q (w 0xffc2b1872d03ae 0x22600a85651b7e 0x1eea054c76f02f5 0x57c041838d0f7a) (w 0x20e43d825f05ca 0x11842a3810911ad 0x130c262867f0173 0x3bd426e40bf8ba2)) (q (w 0x1e9c26240c18c42 0x71c30d8401081a 0x3042cb8dab1722 0xdbc01a8dbf048a) (w 0x159405f8f850bb2 0x1882032c065071a 0x2f3c26184c50c62 0x2fe01a84dd06ea))))) (q (q (q (q (w 0x30660e825101ad 0x174426180b90989 0x143400d80c08173 0x97435786c70942) (w 0x19ac1a8860d0642 0x3064eb87ab0e32 0x289206ec1550701 0x1e6a075cccd13ee)) (q (w 0x1e6445c891d0086 0x1fbc11c88068087 0x2e8c7c1815505ae 0x2452089c00f10a2) (w 0xa0a08cc2c1030e 0x99a0aac18b0692 0x11c406041658b26 0x14342858a6f01ea))) (q (q (w 0x29dc1378623049e 0x275c4c283211312 0x15e41118cae8183 0x5ee29a8e8c81eb) (w 0x12fc26183b31d9d 0x2c3c6d886f8832b 0x2dac10583048343 0x12d47708060838f)) (q (w 0x75e04b82fe80c3 0x77668482550505 0x31da0f5c34b1141 0xd52037c4f100de) (w 0x92c5fe420987f2 0x8e624f874c8417 0xc1a09ec13d12d1 0x19a04bc605012e)))) (q (q (q (w 0x36476642458c12 0x19c73c82e284c3 0x36606c819484cf 0x2dca0cac0a109c1) (w 0xe8434f868b04a2 0x289c18e84b5089a 0x1abc12d868a8507 0x1e0838006850f)) (q (w 0x6aa077c53f01dd 0x9b418241ab87be 0x15942b185af08fe 0xab6128868a84db) (w 0xace17f81df1589 0xc2471242d98cc2 0x1cc73942df8cc2 0x2f8c3cb8402862f))) (q (q (w 0xa3c0708b80867b 0x2d1c14d8acd018a 0x2d3427083dd1c12 0x37dc14d40c58136) (w 0x15842af80db1cee 0x36a4047428f8aba 0x284a047c31f13f2 0xb160d382e3058a)) (q (w 0x199448783830d0d 0x36ec075816b04a2 0x113c3c0431f856e 0x2f941288238867f) (w 0xd2e3b18bae8473 0x130a1bac2b717fd 0xe9c2634245848a 0x213a1c0c391097e))))))))) (q (q (q (q (q (q (q (q (w 0xe4643c838d801e 0x13721cbcbc104b9 0xe9e2b1839d9cee 0xe421ddc65310b9) (w 0x158c2de43918022 0xd0c1dd43c98aca 0x101c05443bb80fa 0xf5e349880487a7)) (q (w 0xd7414581ab0069 0x16141c8894106be 0x161430184e50172 0xc8440241ab8722) (w 0x149c1c28da08517 0x15bc02c825d0a22 0x31542ee85df0182 0xc840b480530936))) (q (q (w 0x1fb43ea885d10ea 0x6ac03c8667100a 0x180c0cb80f305ca 0x1bd43b283910b0a) (w 0x1eac38c891d0f62 0x137c23786471b1e 0x14e2ae886910f6 0x1ec43a48c5b10b9)) (q (w 0x30617b8e6e80b3 0x122c24240f392aa 0x2b6c6df8431032f 0xf9419680f3013a) (w 0x353c7bb85f90fb2 0xe442b180530aca 0x3ce1c882cb0372 0x341a185a9060d)))) (q (q (q (w 0x21ec03c85650cd6 0x32242fb41ab8ac6 0x1eac48e81ab04e6 0x16cc2e38aef1b1e) (w 0x3cc1c885630c8e 0xe442b183a28357 0x361c19d824884bb 0xd4246841d0c36)) (q (w 0x2e41af835d1b7e 0x378427786031bca 0x158c1db8ebd0372 0xe4407986470356) (w 0xb446f2841e8493 0xe440dc84ef0b22 0xc1402584c684e7 0xfd4103809303be))) (q (q (w 0xb3c31d86391c16 0x81e1c887950ac6 0x91c2c981c70399 0x16ac0138ca703be) (w 0x71e1c8856300d6 0x45473783bb0601 0x71c26385470212 0x1e5410384f3002e)) (q (w 0x21a412e824904e6 0x15942b1887b00a6 0xe4407986470356 0x7366df8ea4838f) (w 0x276635809d0eb6 0x54417d860f0b61 0x329c14a8cab0b26 0x18ec31c822a82a3))))) (q (q (q (q (w 0x2747378151059e 0x158c22e84570972 0xe4427984e5004a 0x16bc2d68196813b) (w 0x1d6c182835f006a 0x2742638b6b0ba2 0x139427983e5002e 0x6ac2b2856300a6)) (q (w 0x9cc0e38afb0722 0x73204ec64701e6 0x115c1af835d07ca 0x12fc05c83c308ba) (w 0x14c139809d0c8a 0x3cc32385650ac6 0x73204ec1c70722 0x279205cc35f06ba))) (q (q (w 0xbfc18081e11dea 0x116c1d183e50172 0x2bec04e83b314ce 0x158c0798565038e) (w 0x27602986470722 0x1e443d81b10ccd 0x363c16581b88173 0x29344a181b11e66)) (q (w 0x3c9c05c87bf0f7a 0x21d41e988728173 0xe4404e80b91e4e 0x2c42029c87b00a6) (w 0x4443c409d8ac6 0x181a029c0530173 0xe402940f389e6 0x14e08a83408073)))) (q (q (q (w 0xe546f180dd18d5 0x343414a8d3f1cda 0x21e41c8827f16f2 0x2a6c16780390022) (w 0x31ac0e48f6681bb 0x22d477641518522 0x39b417b83811e4e 0x4443c851701be)) (q (w 0x38f43b08a2d02b2 0x180c00b81511bda 0x164c4a0800b10f6 0xe446f082cf0072) (w 0x39c20cbc0dd0686 0x65c28f8db11ad2 0x5446f68e3d0f56 0x164c3018941002e))) (q (q (w 0x378416780dd0686 0x21e4005887b0722 0xaf200bc0390022 0x147c50a84c71c1a) (w 0x15a41da815d0732 0x1d843d583090ad6 0xe4443d8e3d133a 0x21e400580791e4e)) (q (w 0x360206ec0390022 0xa4c0ac8567019a 0x5417480dd0686 0xe400888790722) (w 0x3c3c69f40cd802e 0x147c5d483b481bb 0x39b406e83430a2e 0x21ec06685610abe)))))) (q (q (q (q (q (w 0x4443c80790016 0x378c1c840cd8072 0x2e6c4bf8d2881bb 0x3741ca857b0b7a) (w 0x327426287931b62 0x13944a0893f1f1e 0x5c01c8391019a 0xf5a066c3910372)) (q (w 0x3341658f27002e 0x22200bc01110f2 0xe4401c80170aba 0x19416d81b8802f) (w 0x23dc26d8ea119e6 0x2474335807909ca 0x2d643278b0b0f56 0x158c310855d0612))) (q (q (w 0x21e400b851f1b62 0x2c43d856502f6 0x5c1b98c310a2e 0xe600a800b0686) (w 0xc1419684351b21 0x541b98039045e 0x131a00ac0170016 0xc14196845708aa)) (q (w 0x32461840398b5e 0x16c4231832c80cb 0xbd463c4089860a 0xe4032808903be) (w 0x15946a78e6f026a 0x112201cc563002e 0x19c151408989ca 0x1941b781351b8a)))) (q (q (q (w 0xe400a8343002e 0x4d4029842e819b 0x19c0798e6f0126 0xdbc05f4053802e) (w 0xd0c02982a309ca 0x5c2ec8039002a 0x188446185b080a7 0xbd42d840bf845e)) (q (w 0x371403585cb1c02 0x2b1405f8035026a 0x5c2ec8053031a 0x3cc15140bf819a) (w 0x2fc066867081bb 0x136a05fc0bf0cfa 0xe400a8afb1b0e 0x139405f85af060a))) (q (q (w 0x195c22a8c9c819b 0xc14066813f1b9e 0x372066c0bf0b5e 0x37600b813f0cae) (w 0x33406e89a700a5 0xd0c05f85af060a 0x15942b18039002a 0xe647885d8802b)) (q (w 0x10fc1c78457098d 0x2bbc2d8803900a7 0x12c006813300ca 0xbec2b185651cda) (w 0x3e7a00ac017002a 0xe626184c709de 0x540138aed0a8e 0x19600a80390606))))) (q (q (q (q (w 0x2fe23284570b61 0xc1a01cc03900ca 0x159401c85630096 0x158c4c74039802a) (w 0xe600a85650072 0x121200ec1df0039 0x13bc22d806587ca 0xd42d784c3098e)) (q (w 0x9c04481e101c2 0x12c01c81df001a 0x3362b2855d0ac6 0x117426284ef00c9) (w 0xd404480cd08c2 0x3402580e1004e 0x16bc2b181e103be 0x12e01c85650aba))) (q (q (w 0x158c032cd4f0255 0x540ef8ac50096 0x16432740cd8072 0x22403e867710f6) (w 0x9c43c80cd1cde 0x77c28f8115158a 0x158c01c801d10d2 0x12c18083090aca)) (q (w 0x75442e4059802a 0x19dc43d80171036 0xe400e886900fa 0x39ba00ec4e5002a) (w 0x158c025801d00ca 0x7600880150aca 0x50c24281370069 0x116c02585af03c2)))) (q (q (q (w 0x16ac03584bf1542 0x3641f383e50986 0x3cc01c81df003a 0x157400b80590ac6) (w 0x296a00ec0150aca 0x36fa00ac01d002a 0x159400a856301c2 0x13c4024015803a)) (q (w 0x3c00a884e803b 0x228200ac01110f2 0x126c3594039873e 0x363c3d8824b10ba) (w 0x21e400a88691e4e 0x201400b881b0022 0x33aa024c0150092 0x1bd440285f900a2))) (q (q (w 0x63c7938d8f0f62 0x5c07480151036 0x124008887902da 0x21e2024c4930722) (w 0x166027804b80da 0x5c40d824b0349 0x201402487ed02d2 0x196008887900b2)) (q (w 0x2b0443d834d0389 0x5a4150806509e6 0x206c40287ed0496 0x1640248391002e) (w 0x12600888790b0a 0x540248f270171 0x206c2ba88048093 0x16600b887b09ca))))))) (q (q (q (q (q (q (w 0x76007801d10f1 0x92c3a687bd13d1 0x21a424a887b003a 0x7600b881b130e) (w 0x21a424a84f90fa9 0x2fd432f8309100a 0x5c40d801d0cf2 0x21e411b804f130e)) (q (w 0x21d40248873001e 0x16200ec84f002a 0x5942418ab501d2 0x21e479384e5002e) (w 0x7600e801507b6 0x5c55a887b1e26 0x4443c800f0092 0x1634334404f802a))) (q (q (w 0x5c55a887b1e32 0x13c00a8f270092 0x37ea02cc01110f2 0x168c2b781030292) (w 0x1de41cc864d18da 0x327402b87651286 0x147c3df87bd088e 0x3eac4d586690ef6)) (q (w 0x7440d834d19ee 0x12400b8ab510f6 0x13c27280151e4e 0x15e02c801110f2) (w 0xa9c37f8b5b0511 0x175c0c38f23080e 0x21e479380171036 0x15c795804f0022)))) (q (q (q (w 0x5455a887b0092 0x46c01c4059803a 0x15a40d4837d01f6 0x76c01340398ad6) (w 0x2f3c1d9826106de 0x32cc03a84410dc6 0x192c28f8aa9193a 0xa2401c88d10f66)) (q (w 0x95c47b8de300fa 0x1ef434e817f1066 0x3c9c20386ff0e26 0xefc43c804f09ca) (w 0x17742ef8f190022 0x206c02c82a710fa 0x12402b8f2b002e 0x7400a8ab510f6))) (q (q (w 0xe60248872803b 0x24aa027c0cb03a5 0x15e01c8015002e 0x95c1cd852918e5) (w 0x2bfc1d283b50fda 0x3c9c4ba89430e9a 0x1dbc6cf857880b3 0x21a424d887500b2)) (q (w 0x206c1e280570016 0x5401c8049002e 0x210202bc01110f2 0x5c02b892b1bae) (w 0xa2a02bc0150072 0xd34420899d12ca 0x5479380171036 0x74008887900f2))))) (q (q (q (q (w 0x363c57182b480b3 0x21a46eb83ad0936 0x5c02c887b0016 0x1e400a8f270092) (w 0x59400e801110f2 0xa043c1404980ae 0xeb424d8d8f0f56 0x5c40d800b10d2)) (q (w 0x74008887900f2 0x1647d8887a80b3 0x206c02b8049078a 0x21e47938039002e) (w 0x7442e80150022 0x54c1e840158722 0x250c7938650802f 0x147c55d83110dfe))) (q (q (w 0x20bc13f80ad07ce 0xf437f401d802a 0x12604f8039900a 0x217400e87d5025a) (w 0x69c13f8015105e 0x1fb200ec9a70172 0x15e2728ac10b26 0x139426180bb07cd)) (q (w 0x7402b885c80b3 0x12f47c083c2803b 0x139403d83e70bf2 0x21e400a846c80af) (w 0x9fc1f3851f0022 0x13941a9869d1286 0x19600a882f04a6 0x194035c12d02bd)))) (q (q (q (w 0x54417887b04fe 0x19403587a880cb 0x19613f8015105e 0x14841cc89230fd9) (w 0x44a035c015105e 0x21ec00e867d00ae 0xb6c02c85db0a3e 0x132c14e806b1036)) (q (w 0x4443c803d0dfe 0x24fa02bc015105e 0x54417805708fa 0x740324057900a) (w 0x15c26582cb1036 0x19f4032881a803b 0x101a02cc01d127e 0x19643c8f771e4e))) (q (q (w 0x2a4035cf7710e9 0x19f443d805900ca 0x4402b801d127e 0x21e4007884f10e6) (w 0x514402401d8022 0x2c434885d0fda 0x201202bc015105e 0x1d9c02440598ea6)) (q (w 0x13cc00a882f166e 0x62024c00f109e 0xb5c06886430b22 0x54417803d100a) (w 0x1f54007884f09e6 0x8346cd80a480cb 0x344039826b0032 0x6630184f3002a)))))) (q (q (q (q (q (w 0x2d3c03c867d0105 0x1bfc04f8019100a 0x54417804900ca 0x3c42784f30ae6) (w 0x213a024c7d510f2 0x1f5443c800f02ca 0x3a1400c812c80cb 0x20bc2c2849c8033)) (q (w 0x3c42784f3002a 0x19402488730032 0x1f5443c800f109e 0x11bc40240198022) (w 0x1ef4380803d017a 0x21e403c8b070f7e 0x54417887b0022 0xf642e8019015a))) (q (q (w 0x21e403c823d010d 0x126c00c80ad002a 0x217401e800b10d2 0x12944ee403d8022) (w 0x14bc3a4870901ee 0x16fc2e087bf0f7a 0x26745838d5f0c92 0x210443d83c5068e)) (q (w 0x21cc31f86970cfa 0xc442c9885d007a 0x213c03c8015105e 0x1260088879001e) (w 0xb3c16a80390575 0xf442e8015105e 0xe6024801110f2 0x164c560809510f5)))) (q (q (q (w 0x54007884f09ca 0xf605c82cf0072 0x21e400780e3109d 0xe6008803d0072) (w 0x20bc10f8b3902bd 0x1aa01ec039002a 0x2dc1e2881b1d02 0xd1c420801d10ba)) (q (w 0x20bc43d815f0372 0xe43f68019002a 0x3c427803d10e6 0x217201ec01110f2) (w 0x21a433e849b127e 0x3c427803d0016 0x6b201ec01110f2 0x2102024c905011a))) (q (q (w 0x1902032c4ef0146 0x1240be80650cfa 0x21e403c811f1036 0x2b458f88050022) (w 0x6401c87ed057e 0xe4400a882f007a 0x12659c885d10e6 0xe44024867d127d)) (q (w 0x21e44a0838c8093 0x3e4a032c0110b0a 0xe4032801d09d2 0x21043a489dc80cb) (w 0x21cc58381b90f7e 0x3c03c806d109e 0x2174008887902be 0xf4024887b00ca))))) (q (q (q (q (w 0xf601c8015105e 0x1c0405e82cb00b1 0xe43f680ad0dea 0x54417803d0032) (w 0x3b6c417404990ba 0xe402b4059802a 0x1e402487bf00b2 0x21a02bc01110f2)) (q (w 0x21a402b849b0596 0x1243df80590016 0x2b400a885d00f2 0x4443c803d0032) (w 0x375c7e2801c8093 0x12e008804a803b 0xb6c2af841511ed 0xf400c80ad0096))) (q (q (w 0x21e4007884f0092 0x5ba025c0390022 0x106c2f081390b7e 0x10dc4fd823f06f6) (w 0x206c6cf82530e22 0x12c439815f0596 0x12400e887b068e 0x21e40078311109e)) (q (w 0xafc00a882f0022 0xf400c80390fda 0x460058868801f 0x244a00ac25317c1) (w 0xa5414d829d02fa 0x7600788768033 0x7431689bd1d1d 0xcb46cd40399e6a)))) (q (q (q (w 0x118418b8d231b4a 0xc5c6e4403d9c36 0x16c5f54049801e 0x2562025c4b10966) (w 0x222c14a829b053a 0xc1a02bc00f0baa 0x1e71582ff000e 0x34fc0f380210261)) (q (w 0x68c2bf8c4c80b3 0x16e1b0829b02b2 0x7202bc0571101 0x1ec44b580658c56) (w 0x313402b8f271b1e 0xb1c14d8199053a 0x15e02d8361052a 0x16669f805903ad))) (q (q (w 0x15c02c815b000d 0x3132003c00b06c2 0xd8400580970462 0x2202bc0070066) (w 0xbfc1838567020e 0xa6c0cd822d033e 0x2c003802f00ae 0x3c9c6c7400786c2)) (q (w 0x377404c882080af 0x88c2f34059801e 0xf601e8e2080b7 0x9f403a8b450ad5) (w 0x25d44a1864b1b1e 0x744dd86290f36 0x2bbc2d986150016 0x26dc36a406b8b8e)))))))) (q (q (q (q (q (w 0x16cc035887710f2 0x2012035c00f0c2a 0x9b2036c82f0952 0x208a03ccc090612) (w 0x1e444087f50232 0x10e473b836b003a 0x138c01a827d090a 0x3d9426d8aa300fa)) (q (w 0x166433b83430016 0x2a8c1b54079801e 0x184c2b2807880f7 0x17ac338855d0c2a) (w 0x138414683c880f3 0x1ec2f586770aba 0x16ea03dc5eb0cee 0x11e42d7861b123e))) (q (q (w 0x2a32041c06b0bd6 0x9c08b881b0a3e 0x121417a81df0916 0x201445e80830b62) (w 0x16ac75081411dba 0x138403e85631dea 0x159446c8c4d11de 0x1ac30a807900f6)) (q (w 0x17ac33b83430aba 0x7f42dd4079801e 0x11ec2cc85b10c36 0x1ac2f583d508fe) (w 0x186a03dc00f0aba 0x363454281fd137e 0x23bc2ae806b0b62 0x1e7a041c5eb0cee)))) (q (q (q (w 0x20c6c3802508a6 0xd409a806b0016 0x17ac33b807900f6 0x20c7b285988107) (w 0x1e403d8035026a 0x3c2ae85eb0cee 0xb8413b803880f3 0xc6475085ab04fa)) (q (w 0x114c30d85991eca 0xe3c21f8e6108ae 0xd9c1148e830ac6 0x157430a800b06c6) (w 0xcc03585eb0aca 0x17ac33b800f00f2 0x9dc0998e188073 0x39dc6a78e6f052a))) (q (q (w 0x159400582c70ac6 0x1ee2f58c4c80f3 0x1b643c806d1369 0x250c4a985011051) (w 0x21e416389b504fa 0x2c434806d00f2 0x1e601e803880db 0x1bb41bc81550481)) (q (w 0x11c18882530556 0x1704417837f1036 0x1a6443989bb0daa 0x1e643d289431172) (w 0x2c43486290f36 0xe400e806d034e 0x179a036c6150aba 0x624525891308ea))))) (q (q (q (q (w 0x23743a681550942 0x18ac3cc88b90f42 0x1ff46bc87fe8107 0x15b462f88ef0742) (w 0x9541b28dfb0cee 0x11c35187870106 0xc8419283230b7e 0x2c43486630b36)) (q (w 0x20a043c94312ea 0x92c02386a30f0e 0x14a429388050b82 0x198c2cd80870c9e) (w 0x2c43489431b1e 0x3c57c881b10e6 0x185457c88791266 0x7401c81a70aba))) (q (q (w 0x3c2f5806d00f6 0x9840c080348107 0x23642b284e31af2 0x2261fd8ecc810f) (w 0x1e1c34585e70705 0xc8c2df80470d46 0x2892046c64f0c96 0x15b404680eb067e)) (q (w 0x1f467081890316 0x3c4006815d1cde 0x25d401b80271d22 0x1e8446e879b1286) (w 0x1e9434c87991172 0xbec26b408d8c56 0x117405f8095890a 0xd0c234808d08ae)))) (q (q (q (w 0x147c0c08677006a 0x2c43486630b36 0x16401c821b11b2 0x22440d801d00f2) (w 0x158c6a78615010e 0x17ac03585650106 0x19da03cc06d00f6 0x116c0f08035012a)) (q (w 0x131c1db8a671f3e 0x353c043808900f2 0x159446c86150ac6 0x1b404185eb00d6) (w 0x12141fb80a680f3 0x186a03dc43108ce 0x3a4413b8ebf0376 0x9c0348087865a))) (q (q (w 0x17ac035856500f6 0xe403680830436 0x1a600586150a82 0x16ac1dc8467010d) (w 0x136c26e83d508fe 0x18542a0856500d2 0x1b404180390016 0x13f201cc5eb00d6)) (q (w 0x11ec26d84e11d42 0x3c2b28039091a 0x17ac03687770ac6 0xe403c88728073) (w 0x31dc1db40398aba 0x5dc2188093098e 0x1d8c2d8856500a6 0x12603985450092))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,30830043577578349324943378),(3,1148556459149582519),(4,981891931754954907),(5,2089179),(6,873801142919995547),(7,249),(8,2089050),(10,369327608795947030),(11,128654538793125),(12,7010586989212931514438),(13,1270046982769172501),(14,120),(15,224855228514332),(21,258938084672289295428763177134649706772803397490016277),(22,222656339492894),(27,13020446739),(28,17114685655),(29,1878069770197835800),(30,968391030021103769),(33,113945944359015529247596568),(34,10404224894390134603803),(35,1824166764683681836),(36,343044175176411136592875197106403830726809),(37,841827035144225535294028587026),(38,1040432681140420761),(39,23576193511987594215571486),(42,14353287334229588009006),(43,208922914226301),(44,12215058489),(45,906280312266833334951769391174),(48,6896702644716395833221429242036242),(49,10182981076687983411221),(50,3080248),(51,959373384130699413),(53,17114702059),(55,959377233696596121),(59,972895730703859909),(64,1747438440150294556),(68,65289853472991965953147028),(69,23576045938027306682605586),(71,6247675488370231849950621540261913),(72,873787398823288983),(78,129207046168727),(79,1396242340805787816),(85,1144014372990345268),(90,4464440851152175808532),(96,58639949758828816805052564),(97,8707903644818099069097),(98,1040449723973427353),(100,140203773485214),(103,1153060608600088757),(109,8633950029289935356063),(112,873801142920011931),(115,1139542112129949884),(117,1441218405373247533),(119,1139532216055324835),(122,886396200846194710691126198302),(124,102770500975310554949681181),(126,792373506936298732229614698525),(127,563016481055899684),(130,116558635663509),(133,10805772437),(134,12684894363),(135,1878069771271569461),(141,210015244001311),(144,2629753),(146,14094852773211485650975),(148,572023680311025726),(158,713090034922088892780396118040),(159,1153060608600088763),(166,1878047777616207907),(171,544983389372342325),(179,1396218151280508966),(183,6490564214786541294169268628471833),(188,15385413319316709457988),(193,12175328522440708546626),(194,69825900961833),(201,1751961284318208030),(202,118210789040287),(208,628938225347540868999192871007),(215,139653681111143),(216,139653682085999),(217,13355929156956256428111),(222,7158160952250988773529),(224,102262970982492),(225,1058463023440797845),(229,167680623869980),(236,128655343722617),(238,107605835413450544845873187),(241,1058449279075770522),(242,8117526769666905809044),(245,1765453939111026734),(246,1414215499306721333),(247,1144017671995867295),(248,66527634530349),(249,1369127825113989160),(252,1148547110213738655),(256,71939794188730202729193658),(257,15906177189),(258,544964695325745172),(260,8458710699116307488826641302667292),(261,115463853326510728799494191),(263,109416420715180136038219818),(264,102767992808157904785596489),(266,1441184869865873447),(267,36573142359167619555549221),(269,1058448728917385385),(275,8388976681),(282,14363033683),(284,1032473125813915479506268995614),(289,208922712449116),(290,626468692387845065625224626329),(307,74961260002882452911833237),(309,959367338091905177),(310,8670938102376452030651),(316,216059135631419),(318,138553096568925),(321,540432873125027711002715342072149314912276),(322,11437819095289929547798),(323,23576488718443417216237598),(327,1040449724174786743),(332,115460311790378391894999092),(335,427445830382119131187872109894350653554741),(340,1040449723704975529),(342,1787965339506991138),(343,544980638848442409),(344,819747501359702073),(345,76473229055752567178887355),(348,15503384725),(354,59487983319429220852914862117243117609),(364,76473266012291109381177531),(366,792376528107145132633334587418),(367,5132034003921194591300463016452146),(373,118210990366873),(376,544985588395778121),(382,1720444883556589615),(390,102266796187730),(393,990910129816936596),(394,1040434880298000553),(395,959370086871015577),(398,1387139475112828948),(399,4382583775017835177302825130911325274738368546),(403,208915598319661),(405,77076031587438868806516886),(406,112162871140533),(412,210015244632111),(414,76472085190970317695426713),(418,210015244443679),(421,9408686257138436472997),(426,69293758047160790948467864244087668764),(427,1720444882952609823),(429,115463853326510728799469599),(434,218257487749171),(438,873787398487719957),(442,1387175209240772653),(443,1603347993502302285),(447,12483739711),(452,7342970121430263846237767754678306),(453,15680101798509191659587),(457,31132533399492327435911186),(459,14463967798671845343323),(462,972895730032631970),(467,1058464674117771426),(474,208922913775708),(480,127007888679061),(485,1486240109874995269),(501,544980638647115829),(502,210015244476447),(503,115463853326546462927396895),(504,99134795229276349808230408),(505,563016479579480093),(508,1720571878760570959),(514,13221437476),(516,8781713147908308115632),(517,229253677768739),(519,4827783002772374940580312335630494),(521,1139540462862434485),(523,4077244706686494667585091468992662),(529,32342123319906909152313362),(530,12544200348022960529433),(546,139650460467263),(549,121504424468540),(559,77380034150463729598718127),(571,13909308950172880388151),(579,9372022453122037629098),(584,11437945196087818256511),(587,15495837047796296826933),(592,218259165700130),(598,1603328202158407701),(608,117661972283475),(614,1747465382212231196),(615,195721459048525),(616,8560329694978141315230),(620,6936791018366443921556),(623,15503171693),(629,1071983718196240553),(643,824258248953847956),(649,14094276342698436444246),(652,116561655308396),(663,3431499767861028945948),(674,959370087005331609),(676,9371792768990950310058),(677,1540287703517159503),(679,1540281106178498585),(684,3505286745255513014302),(696,12483723315),(702,14094753694017871347743),(711,1032549597935337824152220696616),(718,812112242518231857629761880089),(734,69521167601592367714730146),(737,940872817863730640681400000556),(748,139651869827254),(754,4095654622004349616158),(756,14353287334229856444462),(759,127008358490202),(761,33551196717980477080977436),(762,1540340482491244631),(765,7859186777094421389474),(770,927844889882189994),(774,210015244501039),(778,17114833131),(784,103366643802266),(812,129206308110533),(813,227054654545955),(822,563016480049291320),(833,213859441066002),(834,208922712948861),(835,216058464321554),(836,216059135492124),(837,218257487577106),(838,220457182003228),(839,224855362748446),(840,470968576149794289299374800117282030075922),(844,3547457),(845,968378385771700377),(847,213310356422684),(849,217708402933788),(850,220457316237342),(851,222656205258780),(852,15827675751098868072515),(853,213860246470686),(855,217708537167902),(856,569517404623305290145739325593),(858,4612231004014105788445),(861,3252503),(862,3187055),(864,3514649),(866,3186971),(871,77077802713590413867303084),(872,25692736060538478311809058),(873,3252517),(880,3481897),(882,3186987),(883,3219755),(889,3416373),(896,3449143),(898,3547447),(900,3416379),(902,9371900821843076685915),(903,9150625510285588496534),(907,25233924121),(912,3252549),(913,3252551),(917,3481929),(919,3187019),(920,3219787),(924,3416411),(926,69827109437534),(930,3383639),(934,27985068082),(941,1058448729051619482),(943,828761848514101396),(945,11476992165),(953,572013783833763913),(956,3416427),(974,207266331328604),(988,4464526443738177142804),(989,1720477324451766366),(1098,100066833408057),(1101,66525956866098),(1103,1387175209643450404),(1104,215509513912350),(1105,2877989338365145890834),(1106,31132717844420014532444178),(1107,119998431797099968550330419),(1114,23892107372),(1116,3383607),(1119,382843905034723349),(1125,14228717637),(1133,102765631471777038054629427),(1134,3481959),(1136,98966247743509),(1141,23892369444),(1155,4464382312605236477972),(1158,13209409044479287640143),(1159,8120729636),(1161,544992184458739750),(1164,66525017341988),(1165,66527836299334),(1166,3383679),(1168,69827109437495),(1171,3416405),(1175,1040432131384615062),(1176,25703686200),(1178,4464526444837890195512),(1179,544968543952085028),(1185,3416445),(1188,563016480049299512),(1189,127008023011478),(1195,1540282755446382662),(1197,1139515171880214682),(1199,1860056470931521615),(1200,1612358492499927119),(1201,210015244378174),(1203,25703686199),(1205,3449209),(1206,990910679573176521),(1209,16980484252),(1210,3416421),(1211,572023680512278584),(1214,113262516822174),(1216,69827109437502),(1233,210015244501047),(1239,544986138151632964),(1241,69827109306430),(1243,3121273),(1244,139103859081404),(1247,118211527385238),(1263,8121057348),(1264,195720318197833),(1267,1441184320042999840),(1270,896368328881499156793367478314),(1275,1441185969377484837),(1281,195720251088973),(1285,131407344656581),(1288,213860850753570),(1289,1612358492768493606),(1293,1612358492768493638),(1297,544983389372350514),(1298,8121057316),(1301,66526158331940),(1314,27716632626),(1316,1414164371814653978),(1326,126038486647562444502089764),(1327,11073953860),(1331,13624737989),(1332,68727597662261),(1333,563016481123303480),(1338,12617996334815924117529),(1342,544985588529823794),(1345,210015244632123),(1346,126457663258823),(1351,127008023158985),(1358,128656686538949),(1360,13691846853),(1366,140201558532279),(1367,851282596235452572),(1377,112712626946228),(1378,139103053717676),(1383,11585127268431583174682),(1388,855786745685713044),(1394,1540300897656692806),(1397,8744810636617775857818),(1398,1139539911093215405),(1399,15906726044),(1400,563016481123041336),(1411,210015244501051),(1418,572023679438250040),(1420,1540282755714834454),(1422,1531273906789957709),(1427,195720250761257),(1431,229253677801525),(1438,38386272807148185243189276),(1439,881451695461622613919794446364),(1440,11437553315291949621270),(1443,968378385838825625),(1444,27985420365),(1445,229254281846834),(1446,118761685704857),(1449,4686017981958144327735),(1451,990910679573160136),(1455,213860716535842),(1456,1612349146650714147),(1458,873803341943267476),(1459,207263445246007),(1461,98966449619093),(1463,1630363545428926506),(1464,101561870254054912559489049),(1467,1540282755446382614),(1469,4464526443736432287763),(1470,1697925783156621341),(1473,1040449724912951449),(1496,208915598368813),(1497,195721458720809),(1498,1058463023038374052),(1500,810733705035440277),(1501,12765570287955625025562),(1503,1697978020294991980),(1505,990910129817362633),(1508,1765463285496799278),(1512,1058458075168858268),(1514,229253677752355),(1516,104466155413658),(1521,139101912670389),(1522,31133049908326391303356434),(1523,195720250826797),(1525,3136257265096450080786),(1528,66497967581803813602001044),(1536,68727597793340),(1537,208915598770235),(1538,23891517517),(1540,68727597662268),(1541,1486237360290619461),(1544,856711333598510710317392740415),(1546,7018411948854286449054533474811925),(1548,1751970081485447198),(1552,115457101651563058035015710),(1564,1531292598890307604),(1567,1139513522209980564),(1571,229253879095315),(1572,207273646833789),(1574,140203705983159),(1578,1720444882751512638),(1579,8560194574343392796825),(1580,37782953672049479398031388),(1584,1720444883825385534),(1586,1148536114761744543),(1587,1720444882751307807),(1588,1711436583984922653),(1590,25502392365),(1592,1387139475112747028),(1594,3992318001811002084079546990054010034137038866),(1602,8120844338),(1603,1720444884026613847),(1610,990909029634605204),(1612,1153060608600146101),(1615,70125372288515545213763736),(1620,1139515171880214698),(1623,23576045938032805247467550),(1626,1720501510016426046),(1628,15906439365),(1634,1711436585126027341),(1636,195721459228708),(1643,210015244574767),(1647,544986138285875268),(1652,12618144960200965808201),(1654,196825936879654),(1655,118211795427478),(1656,17114833079),(1657,126457461932231),(1658,572017632728301606),(1660,25233924137),(1661,101167216959525),(1662,14021128878653820608619),(1666,878300893853974677),(1667,1720571878760570927),(1671,959370086870974617),(1672,103912238424172),(1674,1139540462862295221),(1677,1396185707164639270),(1681,959366237774971033),(1684,810737553594581141),(1685,968374537346662553),(1693,140754603040951),(1695,8633932013241286017178),(1703,1058463023441027221),(1706,102266796671027),(1714,13208841652501574672487),(1724,118211795869897),(1726,8707709976289488486437),(1729,64685132308770366667554967),(1732,9445872505651323117724),(1739,1067454278904684692),(1741,1135028614817333413),(1748,1387141674135920659),(1753,1139541563380678826),(1756,127007486189734),(1759,16040943774),(1763,115457101723629448165965854),(1764,74961259975859206752632996),(1765,140204712829115),(1767,139101912670395),(1768,140754468700341),(1773,210018935758942),(1782,1040432681274646678),(1785,855784546662473897),(1786,1040449723100807318),(1788,1040435979809628329),(1789,22971509232241996432949276),(1790,16040911006),(1796,8523364145387923792055),(1803,140204712829109),(1804,981888635099136155),(1805,968391031027835033),(1808,990910129817165977),(1811,140754468380845),(1812,1612347497383321641),(1827,14094366414690983952478),(1830,1396215952123617302),(1834,139651869827258),(1836,206720401080441),(1840,138552223965370),(1846,986394983572717723),(1847,873787398487720084),(1850,873797844385079445),(1851,968380584794800279),(1852,959373385405841557),(1860,846777347407716521),(1864,918837140468826260),(1869,121508182917277),(1872,968380583385440407),(1873,138546586026044),(1874,8781587038872203018398),(1883,14497276099),(1885,12544200348022960726045),(1893,1040435979809579158),(1899,12483289151),(1902,74960116246193741512245396),(1903,229260388876347),(1904,544982289659494429),(1912,210019204194414),(1913,1035930177400258623),(1914,106663500800151),(1916,1720503715952541823),(1917,1720503715952058462),(1924,113811936993429),(1926,69520392793304724877361301),(1931,1697926885688533062),(1939,15704498285),(1940,208922913775676),(1945,1612415124798767214),(1965,74961518347386872703516853),(1973,873798943896707223),(1976,92369178271801),(1983,7158165462447820128407),(1984,129206911934613),(1998,1612349146651091011),(1999,1071985917353828522),(2004,16913350765),(2022,7527113854721228750996),(2023,127007888449685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ea029ce790111 0x159473c8edd0696 0x302418480490382 0x12643c800f0016) (w 0x31d45b080290bcd 0x16c7ce40298d16 0x159401b405b878e 0x1a8c3c3805b0052)) (q (w 0x1fb41608bb3008e 0x152c43c85290a4e 0x23743a2804910ba 0x1e644ba89430dc2) (w 0x166c314879b0f42 0x2c43488730cc6 0x143a014c00f10ee 0xdc06b805b0856))) (q (q (w 0x1594362872f0d7a 0x16fc34f890d0a9e 0xc8c39c88dd0e8a 0x1e643368a6b064a) (w 0xb0c604879b0f42 0x21743ea86290936 0x9da023c8790b36 0xda473c8e6f1c32)) (q (w 0xa5c14a819106c2 0x2c6440d807d058e 0x126005886914ea 0xde407a821317c9) (w 0xc4432d825b05de 0x313433b882f0686 0x2c434849b04fe 0x22941a4828880d3)))) (q (q (q (w 0x11dc12a83c717ca 0x1a440d808504ae 0x24342a780490a06 0x237445c87450d32) (w 0x1e843cc87a50e12 0x18a41618c850f36 0x217424d88790faa 0x740d38663008e)) (q (w 0xe42ae88730052 0x21a42f5861500d6 0x23ac26340478016 0x25d4751851f0093) (w 0xc240ae86290f36 0x11c03983171a46 0x1ac2f58029003a 0xa630a855d0072))) (q (q (w 0x185443c8a691009 0x1af402d40478052 0x1a8c34f80370d16 0x149c1938bd50aca) (w 0x250c331859b0a52 0x21e400588690936 0x11c42e854b100a 0x1e843cc88dd0e8a)) (q (w 0xe443986290f36 0x2c43486150aba 0x158c00788770052 0x143c09180448053) (w 0x1b14397842b0a16 0x23743a2869f121a 0xc8c1d083a90e72 0x1e843cc8311064a))))) (q (q (q (q (w 0x302466f8c850f36 0x213c42e88730c52 0x2c13e886910f2 0xa443b86630982) (w 0x166c30a855d0072 0x1574542400b801e 0xe600785988053 0x13ea022c00f09f9)) (q (w 0x3c3404047801e 0x1a600782e280b7 0x3722035c00f05c1 0x3c7ad406d801e) (w 0x1ee007870e80f3 0x99a041c00f1db9 0x3c1624085801e 0x11ec4df83e2801f))) (q (q (w 0x1474434408789c2 0x23615b88048113 0x37b2049c51510d1 0x14f45e140958136) (w 0x2561668094812f 0xcf204cc59518ad 0x947e640a38592 0x29616486b0804b)) (q (w 0x82a053c4ff0421 0x148c01540a9854a 0x2de21a88688057 0x21a205cc43d10d1) (w 0x14e443440bb8876 0x2fe2198868817b 0x21a2065c53510d1 0x37c43440cd81ca)))) (q (q (q (w 0x35e29d886881a3 0x21a206cc53710d1 0x39b443440dd8a66 0x38e28b886881bf) (w 0x3b2072c51b10d1 0x13fc21f40e989fe 0x2627f800881db 0x1a6a079c4ff0a8d)) (q (w 0xc5207acd2b0466 0x365c01385d3066e 0x3de163855d0186 0x30c07b85cf1cc1) (w 0xd47bf827706ba 0x36e409a855f0572 0x30e2b082970526 0x1e72048c0910069))) (q (q (w 0x13207bc6290a46 0x157c1648f6b1bda 0x33c443c404d8ac2 0x39d426c40fb9e4e) (w 0x11410086cf014a 0x138426e83d508fe 0x31342b285631cee 0x68a022c677155a)) (q (w 0x28414a82c70aca 0x114064866f18ca 0x8436740459a76 0xd84337847f01d2) (w 0xcac2708133155a 0x15946a78e771cde 0x4469d80450ac6 0x147c32b88da808b)))))) (q (q (q (q (q (w 0x19841388e6e814b 0x3b4011845701d2 0xa6c1168ca90b62 0x15942b18e770b7a) (w 0xbc01980110bfa 0x1f52011c3671be6 0x13c44b640338586 0x10240838aae8227)) (q (w 0x299c50580e30826 0x3c24071411588aa 0x39dc03d4117953a 0x1ea08cc55f009a) (w 0x37c0128e750572 0x35c05e855f004e 0x286a03dcd150ac2 0x1cc42d389ed070e))) (q (q (w 0xb1c3b1411f9142 0x256c082827704f6 0x7ba082c32f1952 0x5a017c02f002e) (w 0x9a00bc3050c42 0x373c17f412b817a 0x35c095412d839e 0x4c62e18c608257)) (q (w 0x4b6221812d16dd 0x3c32027c21d009d 0x1efc0984085810a 0x34407241318f62) (w 0x50605b80928273 0xd642f1818b19e9 0x158c2b280de8287 0x15942b185fa828b)))) (q (q (q (w 0x168c2ee842882a3 0x2ec04941538b4a 0x130c088866082ab 0x7aa0acc027158a) (w 0xaac40d415b8692 0x13620b2c01d02bf 0xbc004416d866a 0x5fe03a897282f7)) (q (w 0x6fc01c41818cc2 0x3dc20c3c6170c3a 0x9d403a802702ea 0xa745f1854504ee) (w 0x7920c4c01d02ca 0xb043f6418b8766 0x6f20c7c01d031b 0x39bc08680c7036e))) (q (q (w 0x5c426383b11ed6 0x9ac0398545031e 0x62429e8165053a 0x36ca063c01d0066) (w 0x139c03b410d9b7e 0x138c1d340779c36 0x157401180448313 0x116039818a8047)) (q (w 0x277a0bfc17f098d 0x19842d9817f0732 0x744250417f803a 0x177c38482f30d5e) (w 0x1e6c2a985510a12 0x39645a98921190a 0x21d4417881b04a6 0x315442e418b888a))))) (q (q (q (q (w 0x6460048566831f 0x11140cbc18f10f5 0x66e3168799123a 0x20a0d1c1b11e65) (w 0x62c43d408382ea 0x20e041827a8317 0x21ec0d889211035 0x6a600e83c1034b)) (q (w 0x20e13d81730105 0x6a60bf8ac50352 0x1e8446e83c10345 0x6ae063801d0c66) (w 0x12e40778eb71cf1 0x21ec0d88ef0835b 0x6ac1e081ad835a 0x5fc3198799123a))) (q (q (w 0x37d20d5c01d018e 0xbc2af8ef506ba 0x9ec0b9802515b2 0x5bc1878b3e836f) (w 0xd1c541844f12c6 0x20bc48783ed144a 0x21d443d87d50fda 0x1e6448e879b12ea)) (q (w 0x6420b7c7a50d32 0x5bc012802f036e 0x9ec023815d02e6 0x14fc06581ab098a) (w 0x6a4744863303d2 0x31c0bf801d158a 0x12f452f827a805f 0x5fc00e802f0732)))) (q (q (q (w 0x2b641a18196805f 0x1fdc24d82ae82df 0x63c41288671072 0x1e6448e816f088a) (w 0x5ec012416f8c66 0x10c67c417b9d22 0x21ec40d87ed105e 0x132c70d83b702f6)) (q (w 0x1cc2a2816d02de 0x74063802f015a 0x14f429f8ac50196 0x20c562402f82fe) (w 0xbe70b802e8087 0x2a84262416f9f02 0x10a0bdc53d008e 0x432021c17f02de))) (q (q (w 0x6460f7860504da 0x3a427080310051 0x39dc73781910063 0x10c13d856303fe) (w 0x14fc065816f02f6 0xbc0bf8ac50aca 0x24076810c81d3 0x77c01281ef0bb2)) (q (w 0x196470d410d95da 0x1cc2a2810d0336 0x32c00e80c701d2 0x2b14017853d0a7e) (w 0x11c02940e982fe 0x159402180230ac6 0xbc0bf8ac50b9a 0x126c287402381d2))))))) (q (q (q (q (q (q (w 0x34c2d8842110ba 0x147c0fc80250192 0x1e6c39c80730196 0x173429e80770c66) (w 0x3a4017801d018e 0x2b140118d0f03fe 0x15142ae809f02fe 0x1e6445c807302da)) (q (w 0xbc56280230c66 0x8e00e80c702fe 0xbe0498117097d 0x1982021c9731a29) (w 0x3b5c0c7405392e6 0x63c2a68c1080ef 0x247442e809f8936 0x3263cd87990e72))) (q (q (w 0x21ec06380d38c66 0x740c0851f0196 0x1e6448e807681d3 0x32c43d80e90c5a) (w 0x3a600e80c70302 0x18ac3cc891d0359 0x7407481810782 0x160c2b340e9818e)) (q (w 0x9dc0358171036a 0x131c1d783f704f6 0xb1c101410d8986 0x26e4086827b04ee) (w 0x8c074866101ce 0x436643885c81cf 0x143452282e7105d 0x43442e86650936)))) (q (q (q (w 0x1e6439c891d031e 0x21ec31680c90f36 0x32c28f801d018e 0x5cc1ce411781ce) (w 0x13141d7827b0106 0x39c562811709c6 0x63a073c02301d2 0xe6448c40e99262)) (q (w 0x13c4687815d098a 0x7406380e700e6 0x1312073ce170046 0x13c4687815d080a) (w 0x3e04073411780e6 0x20e0bf8ac50106 0x10842d881ff1769 0x1534086850b0baa))) (q (q (w 0x62442e887b0936 0x1594065851f0046 0x1e6c39c80cf0caa 0x2b143158799123a) (w 0x740bf80e70106 0x8c08b8e17018e 0xbc2614023803a 0x20e08a8092805f)) (q (w 0xbc0d283c1098e 0xcbc5f1853d0b9e 0x31c0c5801d0046 0x33e011832f003a) (w 0x2f8c073c53d0281 0x229208ac0cf0046 0x371c01f81179696 0x8545a08253159e))))) (q (q (q (q (w 0x59c40d882f0aa6 0x22e434c87bb12c6 0x1e643d28709123a 0x21ec2228e590f36) (w 0xc2400e80c7022a 0x33c2cd8023065e 0x504017403f9c2e 0x1dc43d40cf8a7a)) (q (w 0x4563cc891d00ef 0x31c02380cf0c5a 0x8c5f1832f003a 0x46c10c855882cf) (w 0x21ec335866912c6 0x247434c837906f6 0x21ea0b6c7990f4a 0xc240b6816f9dae))) (q (q (w 0x31c00e862d0996 0x5c6011832f02ce 0x64c09d81f10d3d 0xfb433586690faa) (w 0xde41bd887510f6 0x1e643d2891d0d32 0x39dc0188e6e8277 0xcbc2b285631a9e)) (q (w 0x5bc09d4031866e 0x18b4221832f0612 0xc4063801d17c6 0x8c01f816702e2) (w 0x21d465a887a8063 0x18b40b78799123a 0x2dc05f8e790ac2 0x7406384c70126)))) (q (q (q (w 0xc41d9853d065e 0x1da01fc02317c6 0x18b43cc891d012e 0xc4197801d018e) (w 0x385c01f802317c6 0x131c2e780828063 0xc4039832f019e 0x4540118be30a7a)) (q (w 0xc4710862d065e 0x740118be30a7a 0x1dc073403f818e 0x18b43cc891d007e) (w 0xc4710832f018e 0x8c5f1853d003a 0x4424d830c807f 0x8c00e803f065e))) (q (q (w 0x14f40188e2110ba 0x12201fc02317c6 0x25d401f826b02ba 0xc403986330f36) (w 0x740118be30a7a 0x2dac0714023818e 0xfe05582988063 0x392024cb570125)) (q (w 0x41c03bc4c714ce 0x22c26940838222 0x92c128881706a2 0x177405582690c46) (w 0x391c4d989770c1a 0x1d1448e879b0de6 0x68a055c62d0f32 0x18b43d088dd1f9e)))))) (q (q (q (q (q (w 0x8c01880bf811a 0x33e5338092818f 0x31e06380e7898e 0x18b43cc88b90921) (w 0x3b2c0d14107811a 0xccc6948bb91a7e 0x23745b581070602 0x31c0c783430f42)) (q (w 0x2343168799123a 0x2fe01180bf0046 0x2ac1328a7d0a25 0x15a42d986610612) (w 0x1e6c4ba803f0ada 0x24740c7810d0cca 0x8c046862d0f32 0x67c2c08ea4807f))) (q (q (w 0x158406d8f6b0536 0x373c1d8845b0346 0x2b401f8cb90cc2 0x131c023839914ce) (w 0x17541a180bf0986 0x2374063810d031e 0x18b43cc891d0f42 0x7443d8023011a)) (q (w 0x2dc0a280e4807f 0x15740f0840e8157 0x4dc533845b1f3e 0x2dac6828bb9097e) (w 0x159403380470216 0x39bc242809080cf 0x15740f082f907ca 0x11c533845b1f3e)))) (q (q (q (w 0x158c03384c3098e 0x4341a185d50aca 0x1e6448e80ab031e 0x7443d808d0c5a) (w 0x17143308dcf0666 0x376a01fc023007e 0x63c033c10d0cca 0x23406940919262)) (q (w 0x2b14198851f0046 0x21ec00e803f0196 0x20bc12682de807f 0x1c44b980cb100a) (w 0x234065802f0976 0xbc02380e70046 0xbe00e803f0196 0x24c02380b90385))) (q (q (w 0x2b0c55084c7097e 0xfc01185c50cc2 0x63a017c02f0196 0x18b43cc891d02de) (w 0xbc01f8023011a 0x3252017c87b003a 0x38c04984e716d6 0xbc01180cb0092)) (q (w 0x2d2c1028004807f 0x92c0548d1b00fe 0x694726881b0ae6 0x31c43cc88b9123a) (w 0x18ac3cd86f3100a 0x38242704005811a 0x32ba024c28f0572 0x284c66b8343001e))))) (q (q (q (q (w 0x1240d888730cd2 0x144638800504fe 0x1e6c3798875100a 0x1e6448e87a111ba) (w 0x1263ea808d0c56 0x22842d384270d0d 0x4ec332834f009e 0x58c33083091b52)) (q (w 0x15a448785b30b6e 0x1f5402484c70732 0x154c2a882e5005e 0x25d45f387790de6) (w 0x21d4046862b0f36 0x12601f8023100a 0xc4c5a68fcf0349 0x126017804909ce))) (q (q (w 0x2c427083bd07e1 0x206c002807d0152 0x20142a985511c9a 0x22e448e87a10e56) (w 0x234420862b0f32 0x39dc6fa40058faa 0xa3c2af835d06be 0x2f640508008809f)) (q (w 0x19a41ca834309c2 0x2602781b10ace 0x3934002807d19dd 0x2b1429f80ef0012) (w 0x1e6448e88b90092 0x23401f802f0c56 0xa3c0d840058046 0x19ac33383431bb6)))) (q (q (q (w 0xbc3168799123a 0x160028023011a 0x13741ee85611d41 0x1400e400989b6) (w 0x346c08b8dc6800b 0x1fc125834d0152 0x1264028e4d1036 0x6417d836d18e1)) (q (w 0x244c2f68db3195e 0xef40148cf30b3a 0x159443984e119ae 0x9fc2ae809d0ac6) (w 0x154c40287d50092 0xfc01788410aa2 0x1e6c37980050b36 0x22e448e87a10e56))) (q (q (w 0x8c046862d0f32 0x93c1ba86888033 0x244c35d8393011e 0x1dcc1cb817d0d5e) (w 0x157404e88730536 0x1f546ed89a307da 0x1bcc2658841100a 0x18343d186c10f36)) (q (w 0x1e6448e866b0686 0x158c01b808d0c5a 0xd0c16c8dcf0886 0x247400c866b0aca) (w 0xfc017862d0f32 0x8c04680050b8a 0x1abc0b184a08033 0x1e6c3cc8a5d148a)))))))) (q (q (q (q (q (q (q (w 0x21cc315824b0286 0x2d3400488051036 0x2627385510aa6 0x9141a186570565) (w 0x1e6448e85650cd6 0x139c004813f0c56 0xbc011808d0032 0x1600e8005007e)) (q (w 0x21ea004c561009d 0x2c544174005800a 0xbb42848b2e8033 0xc2c315879b0e12) (w 0x15c4417880502de 0x660468019011a 0x740118005007e 0xecc0d0400590f6))) (q (q (w 0x34402983311b9e 0xa6065802301c6 0x171416c80ab1b9d 0x199c1a185ef0362) (w 0x14a017c0cb0cd6 0x44c2618dcf00e2 0x2474017403f89e2 0x234014862d0f32)) (q (w 0x130a014c0050046 0xfc01484e30062 0xa600280230196 0xf342af80370d21) (w 0x21d40d881af0ac2 0x21ca017c22505ca 0x1c8c017855d0472 0x2b945ea895f0d5e)))) (q (q (q (w 0x217440283ed0936 0x89433287450e72 0x24740c7891d021a 0xfa4316879b0f32) (w 0xa4011808d000a 0x21cc6b28874805f 0x158c6bc80ec8063 0xde0ef80971b66)) (q (w 0x77c01b81ef1b7d 0x237401885c502b2 0x234547862b0f42 0x373c27180290046) (w 0x74002802f012e 0xd1c0f6400590f6 0x8c402882f01c6 0x1e6c00287090196))) (q (q (w 0x64011808d0c5a 0x21ec00e8023000a 0x661258c84800b 0x18a014cdcb0009) (w 0x279c06a86b7015e 0x29242518683050a 0x1d345a588b90d32 0x1e6c3cc87a50e12)) (q (w 0x241c49b862b02c6 0x20bc40d837f0616 0x144028011094e 0xa40118d55011a) (w 0x8c67880048047 0x33a442e4005803a 0xa612782ac8047 0x2c72017c69b0209))))) (q (q (q (q (w 0xa744fb4031892a 0xfe1d088a2806f 0x1261be81f306f5 0x1a7a027c30b053d) (w 0xde4770856903ea 0x96c34582790742 0x306464286af1142 0x1a643cd89750bbe)) (q (w 0x24744b186690f4a 0xc431787990cb6 0x24741f6879b124e 0x14e24a862f0f32) (w 0x18e24a85251d75 0x213a007c09b001d 0xcbc32e4071800a 0x35c05e8d8880ff))) (q (q (w 0x2f40a0408f9932 0x236c01b856a8127 0x280c34f85310b72 0x32143cd8975124e) (w 0x8d442787570c52 0x3e414e80a4806f 0x18a4642879b124e 0x191c01b80f10086)) (q (w 0x21740028235109e 0x4f204bc121065e 0xa0c07c805d04c6 0x249c379869900bb) (w 0x288c3cd87a5049e 0x25c046880500ca 0x306433286af0d9a 0x1411a884f0bbe)))) (q (q (q (w 0x25e42e85570aaa 0x41402182c90149 0xd34180881b01a2 0x1d3448e86690686) (w 0x18a43cd8799124e 0x1411a884f065e 0x17c29889348087 0x1d6401482830742)) (q (w 0x4b435286af0d56 0xa63348343069e 0x249c3798779123a 0x288c3cd8799049e) (w 0x10c046880500ca 0x8d44278647012e 0x21742ab8555000a 0x3744713812a8087))) (q (q (w 0x1abc366805c80bf 0x15542ef8c190cca 0x1a64014824f0aae 0x249c3798779123a) (w 0x1e6c3cc87a5049e 0x23440280651446 0x213c323804300be 0x155c2aa8005046a)) (q (w 0x110c298402990ba 0xdc1d08be3126a 0x96c12c86990d16 0x191c0328a230f4a) (w 0x1d5c42e8005109e 0x59402687d4806f 0x1a6407c40438586 0xdc3cd87a5124e)))))) (q (q (q (q (q (w 0x3064357804300ca 0x1554002884f0bbe 0x20bc4c0885d0aae 0x288a01bc02902de) (w 0xa401b808d0ae2 0xa642e8005109e 0x32bc3738b2703a5 0x335c0a78bc9023e)) (q (w 0x24742bb8c611506 0x1e644ba877911ba 0x3214490879b0f42 0x21cc0d886291236) (w 0x21742aa85570052 0xa643a8005046a 0xcbc4b980d115d5 0x46201bc56100f6))) (q (q (w 0x1b442b740438ac2 0xc3c2cf81d117d6 0x2b3c17982dd19f2 0x25d438487150f4a) (w 0x126437f87010e0a 0x48c09380151682 0x17742ef86650ab2 0x206c49082530556)) (q (w 0x97c01b882f0086 0x56265884f10ea 0x3143ea88e10165 0x1e8c45c86c11c9a) (w 0x474093884f0f32 0x132c2ee85df0ab2 0xd34004881a806f 0x247404680370cd2)))) (q (q (q (w 0x13c54140378f32 0x247401b882f02de 0x1e6c3cc86f30e12 0x5404688050c56) (w 0xa4002884f10ea 0x11cc78b862a802b 0xd3c0178559011a 0x4a41a1816f06a2)) (q (w 0x132c00a8873034a 0x5600288750052 0xa62dc89f70ad5 0x138201bc009105d) (w 0x34ac04d817d19da 0xa45b88dfa8087 0xbc451580611dc2 0xe8421386a9079e))) (q (q (w 0x311c395869906ca 0x25d4493874d0816 0x1e6c3d087a30f4a 0xaac31682ab092a) (w 0x1f5202ec573109e 0x1a7c0628525084a 0x12540298029105e 0xc43d2869912ea)) (q (w 0x1fb2014c79b124e 0xb040198053812a 0xa642786290052 0x206c15583eb00b9) (w 0x1adc39a87250052 0x177c60c868f0d5e 0x21742a985510cca 0xa642784950a9a))))) (q (q (q (q (w 0x1c5c67c80530fa9 0x2474541803680a7 0x248440d80530f32 0x217400288750052) (w 0x3a014c0150a9a 0xd0c657829b005e 0x3be466b817d029e 0x237448e857718c2)) (q (w 0x1e6c3d087990e9a 0x6c40d289210c52 0x217424a802910e6 0x15342a98875109e) (w 0x3e00280150aa2 0x5640d89671bb5 0x13ac056810500d1 0x1041de82950116))) (q (q (w 0x255c417834300fa 0x2c1c1a2866b16ee 0x1e643a6891d0e8a 0x9fc002884f0f36) (w 0x1411a885d0c52 0xd0c147816e8053 0x17742ef80291366 0x3c00a88750baa)) (q (w 0x3c77d800f0e7a 0x3e3148799123a 0x1ce4259801b1775 0x74007887a8037) (w 0x1254493801a801f 0xa62ae800e8037 0xc1406b80bd17a1 0x17140a2832f1a2a)))) (q (q (q (w 0x22e41ad8c20805f 0x50c3cc8a23123a 0x21cc15582530c52 0x229a01bc81b105e) (w 0x111401b40538c46 0xa4007802f109e 0x55c610402f800a 0x20141a68cd707de)) (q (w 0x2474427881b10e6 0x23431687991172 0x21ec0148005005e 0x2ec06b81388053) (w 0xd7c0ef8035004e 0x1d6c6e78301060a 0xbc05e80aa805f 0xb243ea402f828a))) (q (q (w 0x188c28f80a50096 0x12e0498412806f 0xde12d8259006d 0x73c11d8d7d0959) (w 0x1f54179837d0166 0x10c091811d024e 0x321451182351842 0x25d44d980eb006e)) (q (w 0x23743cd8709124e 0x1a643d186c10f42 0x1e6448e8cd70f4a 0x35c01386570c52) (w 0x5d43f64037817a 0xdc14e82c104ea 0x35c05e8657004e 0x201201bc08f0096))))))) (q (q (q (q (q (q (w 0x2a0c01b808d009e 0x1e643798709123a 0x171431489b30f36 0xbc417855d10e6) (w 0x1c40148005001e 0x3c014802f02de 0x1d32014c01d10f6 0x1e6c357892700a6)) (q (w 0x1574439862b0286 0x213c40d84950556 0xa400285510aa6 0x3c2e28d150a3e) (w 0x20bc43d801510f6 0x125400c4015803a 0x66427881b100a 0x2d9c40d402f803a))) (q (q (w 0x57c316884f092a 0x140178015003a 0x64406440158052 0x9dc61f82c70ec6) (w 0x345428f87b900a2 0x5400785c5065e 0xbe01484950c5a 0xde417781930101)) (q (w 0x149428186610612 0xa1c64240378a3e 0xe842ae887319ae 0x196c4b180370962) (w 0x20bc0b7866b1506 0x1a643848031005e 0x1e6448e83ed0f4a 0x3c2e2884f092a)))) (q (q (q (w 0xa4316879b124e 0x17d420c402f800a 0x4c175848f10ba 0x1d141cc88cb0b2a) (w 0x18a43cd879902f2 0xa743f687d50146 0xb0442784950586 0xa40028015005e)) (q (w 0x1a7a009c01d10f6 0x335c02a88a1063e 0x153442e800910e6 0x237437989750aa2) (w 0xfb43d286990f42 0x12545ea8799123a 0x249c018880500c6 0x213c046862d0f36))) (q (q (w 0xc74257856c8013 0x21cc1cb868902d6 0x25d441780090aba 0x18c3cc891d0de6) (w 0x1e6c4938031100a 0xbe427808d0c5a 0xd1c5248503160d 0x24743cd8709005e)) (q (w 0x2014046862d0f32 0x1b24004801a805f 0xdd444f868b0ae2 0x12c45f588bf0742) (w 0x18c0178b7b0966 0x20141f6849517aa 0x1e6c3798927109e 0x2343168799123a))))) (q (q (q (q (w 0x4c00a8029001e 0x2600e887b000a 0x25cc74d8109002d 0x3e6e8832f00fe) (w 0x1e6c00884951dbd 0x1c4004882f0c52 0x3e004867b001e 0x3c009ccf10011)) (q (w 0x3e00e80090016 0x2400280190021 0x1600e8013001e 0x55407180cd0069) (w 0x18a401d879a8013 0x2fac10b890e801f 0x1a7c5af8c8504a2 0xc9c4ba83f3099e))) (q (q (w 0x534314879b1286 0x2f92009c6330f36 0x286c5098c610442 0x5e0028878802b) (w 0x23442788050026 0x7dc2974013803a 0x66081856b180a 0x6e080810304dd)) (q (w 0xfb460c83390bd1 0x49430685e48053 0x126c2a68c8712be 0x15a017c745123a) (w 0x5c3cd89430aba 0x1b941c440318c56 0xe2a01bc69f0846 0x2b943998687085a)))) (q (q (q (w 0x4945f2868f1142 0x1ad201dc62304b6 0x247402a869f064a 0x319a021c62b0f32) (w 0xfe45a48355167a 0x1ad2025c9431762 0x23743cd804b0636 0x18ac3cc891d0f42)) (q (w 0x19340fb856a809f 0x3f44a440538b82 0x82401683250dda 0x122016c3f91a0e) (w 0x46c1a88b7d0396 0x14c3d28699005a 0x1e6c5a489751286 0x24743d088dd1a0e))) (q (q (w 0x222016c62b0f32 0x37405540498176 0x8241a8849680ab 0x24743d088dd12d6) (w 0x250c4ba80530f32 0x6a02bc62b0f36 0xca44a4802d02d2 0x15c315879b0de6)) (q (w 0x21ec402800510f2 0x21d200dc03110e6 0x18ac3cd8879021e 0x2c4028013094e) (w 0x1fd2009c0050036 0x14423401b800a 0x15e00287da8063 0x398202dc00500b5)))))) (q (q (q (q (q (w 0x146cd405d800a 0x1860028fa880bf 0x1a031c005014d 0x140794007800a) (w 0x4e009801c800b 0x19606c80dd004d 0x1a7a034c0d9004d 0x2182038c4cd198a)) (q (w 0x4a03dc85f1426 0x31a2009c01d011a 0x155c1ab407d8636 0x206291884e80ff) (w 0x60c015408b8c96 0x23612f80128057 0x12e439804b10f5 0x1e6429488dd123a))) (q (q (w 0x18ac4a4879b0f42 0x5b41a3887a811f 0x18ac41783110996 0x5c4178311011e) (w 0x15f42f98378811f 0x1a645d88b071506 0x2df42958943123a 0x19b43cd87990f4a)) (q (w 0xea049c3110c56 0xddc17e8015007e 0x23744b0825b024a 0x15f461040158cb6) (w 0x2df201dc311068e 0x1fc104803f868e 0x1a64417804f0076 0x25d44a180530f4a)))) (q (q (q (w 0x1e8446e8d070f36 0xee3158799123a 0x2ec46018c5518b1 0x1e6401f8943123a) (w 0x18ac33680930f36 0xec4188ef310be 0xee00b887b011e 0xfe41489e1104d)) (q (w 0xec0058c490c55 0x18c018403b802e 0x1e6c4a186848063 0x30a01dc03b0c5a) (w 0x13e0098199058e 0x18e1ec8b83193d 0x6744be8e7516c9 0x1fe009869b1a56))) (q (q (w 0x23e014832300e1 0x250c3268311007d 0x5a01fcf2712ea 0xf640ca403b8076) (w 0x20bc03e804a8127 0xf4009404b9286 0x5d40418026807b 0x1514135805d00be)) (q (w 0xec019801300de 0x4cc679808880bb 0x1a6c04d837109c2 0xcc00982eb01ea) (w 0x54642405f8076 0x20bc42e884f046a 0x1d1448e87a112ea 0x21ec314879b0f32))))) (q (q (q (q (w 0x5602e805f10e6 0x1e6446e891d0095 0x54314879b0f42 0x63401d4015802e) (w 0xb0400d4015802a 0x12e16087e68037 0x5402ec15f0075 0x17e1548012802b)) (q (w 0x395404d894b00fd 0xa7402f8f71168e 0x360a02fc0150076 0x395409a84d1009a) (w 0x16240278df9125e 0xec00a818d0026 0x26dc045401580be 0x117422d807880bf))) (q (q (w 0x540b2407d8026 0x33ec51240158076 0x17a03fc0131802 0x17c00840839e4e) (w 0x5400580fb00de 0x2892045c0170026 0x2c135815d01f6 0xc204ac013002a)) (q (w 0x18a43cd8927007e 0x54008800b012a 0x1512018c05d0116 0x18444a801b1a22) (w 0xec01880150016 0x3dc008403f8026 0x5400580610036 0xec018803f0096)))) (q (q (q (w 0x5400581d88037 0xec1618056802b 0x2aa00ac0150036 0xcb46048f290a3e) (w 0x1e6c4a180150612 0xd200dc0130c52 0x514180835f0092 0x25840984031802a)) (q (w 0x14ac439885d00a6 0x6c01883b510ea 0x1e8446e894312d6 0x21ec314879b12ea) (w 0x51405b8088806b 0x4c00a832d002a 0x26401a884e8077 0x4c03782eb009e))) (q (q (w 0x4c037884e806b 0x4d405c8416807f 0xc041b9812f0112 0xd4169801b0c42) (w 0x15940098015028a 0x7746fd8cc88093 0x21d463682ab069a 0xed4296852b1036)) (q (w 0x250c45c80491e4e 0x18a43cd879912ea 0x23401a81a7007e 0xc142d78088806b) (w 0x540a2803b0093 0xd601a887a8077 0x131c07183b101bd 0x1514283832d01ba))))))))) (q (q (q (q (q (q (q (w 0xc202bc01300e6 0x540a2875b0036 0xc479385188063 0xd400a805700bb) (w 0x15e7938c00806b 0x540a2801b0091 0x33246028dfa8037 0x21d4155834d03ba)) (q (w 0xed419283231036 0x1e644ba89431172 0x3c9c3148c010f36 0xd443d801b011a) (w 0x1340094035834e 0xd601a80168093 0xd4056800f007d 0x23742ea8f32807f))) (q (q (w 0x18a42d987a1030e 0xc241968c0100fa 0x1241358545007a 0x213a024c013002a) (w 0x2b4024800f801e 0xfe01f805b006a 0x217448e854d1bb5 0xf601e86290f32)) (q (w 0xf4024c0ad001d 0xd643d8035007e 0x5a01ec02900e1 0x33f443a4035806a) (w 0x1e6c4ba89430062 0xfe00982c90c52 0xe22026c01b0349 0x24841e581dd0bbe)))) (q (q (q (w 0x1ccc375834d1346 0x3014029801f0d4e 0x40c00a82e50ad2 0x206c43a80618c96) (w 0x1de448e88b900df 0x1e6c3cc89751286 0x137c578803b0c5a 0xd401f8895009a)) (q (w 0xcb422580448077 0x4c00a85450612 0x78c0bb403f8092 0x1474880210212) (w 0x147c1d983b5065a 0x4c03983131c36 0x1403380e8800b 0x1e6c3cc8943123a))) (q (q (w 0xfc44a80150c56 0x861928208800b 0xd401d80050091 0x159402b400590f6) (w 0xb242a2875f0612 0x1e201dc01300e6 0xfe0098e21019e 0xed401381450049)) (q (w 0x4c28f80d901ba 0x18a43cd8943007e 0x4c00a800500e6 0x3ca201fc00500ba) (w 0x225400d84df00de 0x22e443d803f009a 0x25d44a18779123a 0xd4314879b0f32))))) (q (q (q (q (w 0x388401188728037 0x117a011c0130a3e 0xbfc2a484870bb2 0x25241848d0f0ec6) (w 0x16c00a88410046 0x225431487990e8a 0x1401c801b0076 0x1643d8013006a)) (q (w 0x4c28f8e210121 0x2254002824310f6 0x18a43cd89430076 0x6c007801b006a) (w 0xfe40984005815a 0x89c0c28042801f 0x1f9c02588510037 0x822011c5230a4e))) (q (q (w 0xfb4010403587da 0x1400b402190a2 0x4c6888316800b 0x57407f88748077) (w 0x225457883091a1e 0x3c9c00a80070076 0x17c00980050016 0x1400580111e4e)) (q (w 0xb1c0094005802e 0xfe13d80128077 0x4a021c0750025 0x1b40094045865a) (w 0x12e10d80128093 0x37ea012c0250025 0x39e40094057811a 0x17e1e0801280bb)))) (q (q (q (w 0x4a033cd4f0025 0x2ed4009406d82a2 0x9403280768027 0x15c0ad81dc804b) (w 0x3645f840658d12 0x11401383010086 0x140258055028a 0x19c0604027802a)) (q (w 0x2742b1806d052a 0x21ea021c03b0aca 0x21cc0d3804b805a 0x217c017888280cf) (w 0x140198066805f 0x3c9c033c00b0067 0x164025887280df 0x69c00280150086))) (q (q (w 0xee01d807e8087 0x29ac315851f177d 0x10c01d81a48097 0x6cc032404380de) (w 0x21cc43a83230ad6 0x1de445c881b0c9a 0x149c29489751286 0x3964535879b0f32)) (q (w 0x5400380590022 0x69c021800b000a 0x1bc01d404380de 0x126c369858e80cb) (w 0xc8c43388250d46 0x250c017864d005a 0x1e64293852912ea 0x16472c8a6b0f36)))))) (q (q (q (q (q (w 0x69c002802700ca 0x9e2cd804300de 0x1c8400183e90755 0x12c3518057008e) (w 0x1402985690ad6 0x29ac3268103094e 0x126c03d8866805b 0x51c0a58a450032)) (q (w 0x3014029856b00ae 0x250c46e864d0206 0x1e6c3d0879912ea 0x1402c8e5914d6) (w 0x69c013803b094e 0x2c013c04300de 0x126c282820e8077 0x15c0a58149148a))) (q (q (w 0x14a4293856b00a6 0x1e644ba89430ef2 0x16472c8a6b0f36 0x1400a803b000e) (w 0x44021806f034e 0xe140154027804e 0x1a3439986cb182a 0x30e4325844f003e)) (q (w 0xc8c49389430e72 0x30244d7879b064a 0x148c00a82e50c52 0x20c008401f892a) (w 0x9e013803300ce 0xc1400481df00d1 0x1540a280450c42 0xe404386168013)))) (q (q (q (w 0x38457781891b7e 0x158c0428e6f001a 0x16c00a8565013a 0x2524184806c801b) (w 0x9c002806b1ee2 0x1fb400d887a8057 0x34015852710e6 0x2401380051ee2)) (q (w 0x1d8c0094009802a 0x1540a28045060a 0xd145d98208801b 0x14a442e87ed10f6) (w 0x27c43d401392ea 0x4c4a4885d0612 0x1e8446e8739002a 0x18ac3cd8799123a))) (q (q (w 0xbc01380051ee2 0x18ac3cc8009001a 0x166c00280271ee2 0xc40264009802a) (w 0x4e011870c801b 0x7ec00f802110b1 0x340098a6b1292 0x1e843cc88dd123a)) (q (w 0x147b8862b0f36 0x26004859b004e 0x30043cd89750031 0x129c7b8862f14d6) (w 0x247938027000a 0x213c0078872801b 0x3c9c600832310ea 0x24743d088dd12d6))))) (q (q (q (q (w 0x147b8862f0f32 0x29ac602887b004e 0x3dc4317879b12ea 0x24793800d000a) (w 0xa443e400d804e 0x2d41d5400f806a 0xdc44d80010082 0x22240b08e290942)) (q (w 0x3c3fb88830fba 0xfc2b4872100a2 0x237448e869f0d46 0xc8c0ae89750ef2) (w 0x1e6429385290612 0x2bc4512879b0f42 0x129c7b8862f14d6 0x9c002801505ca))) (q (q (w 0x600680091e4e 0x47b8801314d5 0x3c9c0138005001a 0x22d402440018012) (w 0x250c326830912ea 0x1c158862b0f36 0x3c9c0138005002a 0x29ac04080010016)) (q (w 0x2c79380070562 0x440138005002a 0x37c01240018002 0x2602f85610abe) (w 0xb2006c55d0001 0x1645358569089a 0x39643cd89751286 0x2a3c0278f27000a)))) (q (q (q (w 0x240d3800d0002 0x21ea004c001002a 0xed42948875011e 0x1e6c3cc8943123a) (w 0x3479386291802 0x147c2f740098012 0x140048f7114d6 0x54000800d1e4e)) (q (w 0x21ec593803c801f 0x1e6448e87ed10ea 0x250c326810312ea 0x29ac007862b0f36) (w 0x3c9c00280091ee2 0x5240a94009801a 0x1a7c02b872f0006 0x21ec66481f7180a))) (q (q (w 0xe0818f2710ea 0xed44ba8779034e 0x3004314879b1286 0x25f2007c00d1e4e) (w 0x37f42c1828f091a 0x161c04983d900c6 0x206c1cc80151196 0x257c60585a08027)) (q (w 0x21741a28a111832 0x301434f872f0026 0x15a40308b2702c2 0x21d443d80031992) (w 0x1e6445c891d0ef2 0x250c1da810312ea 0x2460086290f36 0x3dc40068f270002))))))) (q (q (w 0x1a7a001c005001e 0xc8c42c88530052 0x40c00185270a46 0x1e644a1891d076a) (w 0x243148c010f36 0x172001c00d1e4e 0x5742b0803f0abe 0x193443a83091992)) (q (w 0x39643cd89751286 0x540058f27000e 0x60018001000a 0xc008800b0105) (w 0xe80170002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h89 h105 h111 h112 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4053,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),Z1832,Z2850⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,Z1336,(R u71 Z2000 71),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),Z2277,Z3575⟩,⟨Z902,Z1640,(R u113 Z2636 113),Z3817⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4074,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),Z1852,(R u120 Z2911 120)⟩,⟨Z519,Z1377,(R u57 Z2081 57),Z3373⟩,⟨(R u7 Z700 7),(R u32 Z1494 32),Z2334,Z3635⟩,⟨(R Z945 u67 67),(R u50 Z1701 50),(R (R Z2721 u49 49) u61 61),Z3862⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4105 u48 48) u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1186 u8 8) u56 56),(R Z1901 u69 69),(R (R Z3101 u122 122) u123 123)⟩,⟨Z563,(R u32 Z1393 32),(R Z2165 u105 105),Z3437⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1533 u96 96),(R Z2376 u112 112),Z3712⟩,⟨Z992,Z1751,(R u50 Z2771 50),Z3884⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4127,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1274,(R u70 Z1949 70),(R (R Z3209 u122 122) u125 125)⟩,⟨Z618,(R Z1426 u96 96),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3512⟩,⟨(R u50 Z849 50),Z1573,(R u121 (R u113 Z2529 113) 121),Z3775⟩,⟨Z1045,(R Z1794 u67 67),Z2823,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),Z1836,(R u120 Z2889 120)⟩,⟨⟨Z493,Z4161,Z493,Z493⟩,(R Z1347 u59 59),(R (R (R Z2035 u8 8) u48 48) u56 56),Z3320⟩,⟨(R u70 Z668 70),Z1481,Z2289,Z3591⟩,⟨Z913,(R u1 Z1655 1),(R u120 Z2680 120),Z3830⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4079,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R Z1874 u5 5),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z525 u67 67),(R u32 Z1381 32),Z2122,Z3380⟩,⟨(R u7 Z706 7),Z1500,Z2339,Z3654⟩,⟨Z952,(R u50 Z1710 50),(R u113 Z2733 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4112,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1210 u72 72) u96 96),(R u6 Z1915 6),Z3178⟩,⟨Z575,Z1404,(R Z2169 u122 122),Z3445⟩,⟨(R u1 Z798 1),(R u32 Z1539 32),(R Z2381 u112 112),Z3719⟩,⟨Z1001,Z1763,(R u120 Z2783 120),Z4017⟩⟩,⟨⟨⟨Z453,(R (R Z4132 u48 48) u112 112),Z453,Z453⟩,(R Z1292 u58 58),Z1958,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z627 u69 69),Z1449,Z2257,Z3521⟩,⟨(R u50 Z860 50),Z1579,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3782⟩,⟨Z1057,Z1799,(R u120 Z2833 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4063,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1105,Z1841,(R u120 Z2896 120)⟩,⟨Z501,Z1365,(R (R Z2059 u72 72) u112 112),Z3331⟩,⟨(R u70 Z676 70),(R u32 Z1485 32),(R Z2302 u61 61),Z3614⟩,⟨Z926,(R u113 (R u65 Z1676 65) 113),(R u120 Z2690 120),Z3839⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4084,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z1881,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨Z529,Z1385,(R (R Z2138 u44 44) u58 58),Z3386⟩,⟨(R u71 Z723 71),Z1516,(R Z2353 u48 48),Z3663⟩,⟨(R Z976 u52 52),Z1724,(R Z2750 u125 125),Z3876⟩⟩,⟨⟨⟨Z421,Z4117,Z421,Z421⟩,(R u57 Z1226 57),(R u6 Z1925 6),(R (R Z3183 u58 58) u61 61)⟩,⟨Z579,Z1411,(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨(R u65 Z821 65),(R u32 Z1544 32),Z2396,Z3733⟩,⟨Z1022,Z1773,(R u120 Z2794 120),Z4022⟩⟩,⟨⟨⟨Z460,Z4139,Z460,Z460⟩,Z1307,(R u7 Z1974 7),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨Z633,(R Z1453 u61 61),Z2264,Z3563⟩,⟨Z873,(R Z1584 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3787⟩,⟨(R u6 Z1069 6),(R (R Z1824 u44 44) u52 52),(R u120 Z2837 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4068,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),Z1848,(R u120 Z2907 120)⟩,⟨Z507,(R Z1373 u123 123),(R u57 Z2074 57),Z3339⟩,⟨(R u7 Z688 7),Z1490,(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z933,Z1693,(R Z2697 u114 114),Z3858⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4089,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z1890,Z3097⟩,⟨(R Z553 u44 44),Z1389,Z2156,Z3417⟩,⟨(R u32 Z745 32),(R Z1528 u96 96),Z2363,Z3701⟩,⟨Z985,(R (R Z1743 u66 66) u114 114),(R u50 Z2760 50),Z3880⟩⟩,⟨⟨⟨Z433,Z4122,Z433,Z433⟩,(R u57 Z1234 57),(R u70 Z1941 70),Z3204⟩,⟨(R Z602 u5 5),Z1421,Z2205,Z3505⟩,⟨(R u113 (R u65 Z834 65) 113),Z1552,(R Z2404 u48 48),Z3746⟩,⟨Z1034,Z1780,Z2818,Z4029⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4145 u48 48) u112 112),(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1988 71),Z3291⟩,⟨(R u6 Z644 6),Z1462,(R Z2272 u112 112),Z3569⟩,⟨(R (R Z895 u66 66) u114 114),(R (R u32 Z1609 32) u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3803⟩,⟨(R u6 Z1076 6),Z1828,(R u120 Z2841 120),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4054,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),Z1833,Z2858⟩,⟨⟨Z481,Z4157,Z481,Z481⟩,(R Z1344 u59 59),(R u71 Z2003 71),Z3317⟩,⟨(R u6 Z653 6),(R Z1478 u125 125),Z2280,Z3577⟩,⟨Z903,(R u1 Z1644 1),(R Z2645 u123 123),Z3818⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4075,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),Z1860,(R u57 Z2928 57)⟩,⟨(R Z521 u67 67),Z1378,(R u57 Z2083 57),Z3375⟩,⟨(R u7 Z701 7),(R u32 Z1496 32),Z2335,Z3645⟩,⟨(R Z947 u67 67),Z1704,(R (R Z2722 u49 49) u61 61),Z3863⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4107,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u120 Z1193 120),Z1905,(R (R Z3102 u122 122) u123 123)⟩,⟨Z568,(R u32 Z1394 32),(R (R Z2166 u105 105) u122 122),Z3439⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1534,(R Z2377 u112 112),Z3713⟩,⟨Z998,Z1752,(R Z2777 u56 56),Z3886⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4129,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1275,(R u70 Z1950 70),Z3211⟩,⟨Z619,(R Z1427 u96 96),Z2251,Z3515⟩,⟨(R u50 Z854 50),Z1575,(R u121 (R u113 Z2531 113) 121),Z3776⟩,⟨Z1048,(R Z1795 u67 67),Z2824,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),Z1837,(R u120 Z2890 120)⟩,⟨⟨(R Z495 u3 3),Z4165,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1353,(R u120 Z2040 120),Z3321⟩,⟨(R u70 Z670 70),(R u32 Z1482 32),(R Z2297 u61 61),Z3593⟩,⟨Z916,(R Z1661 u49 49),Z2681,Z3833⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4080,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),(R Z1875 u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z526 u67 67),(R u32 Z1382 32),Z2124,Z3382⟩,⟨(R u71 Z714 71),Z1512,Z2346,Z3656⟩,⟨Z954,(R Z1715 u2 2),(R u113 Z2738 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4113,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R u6 Z1918 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z576,Z1405,Z2170,Z3446⟩,⟨(R u1 Z800 1),(R u32 Z1540 32),Z2393,Z3721⟩,⟨Z1002,(R Z1768 u3 3),Z2787,Z4018⟩⟩,⟨⟨⟨Z454,Z4134,Z454,Z454⟩,(R Z1293 u58 58),(R u7 Z1965 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z628 u69 69),(R Z1450 u61 61),Z2258,Z3524⟩,⟨(R u50 Z863 50),(R Z1581 u96 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3783⟩,⟨(R u6 Z1060 6),Z1803,(R u120 Z2834 120),Z4039⟩⟩⟩,⟨⟨⟨⟨Z187,Z4065,Z187,Z187⟩,(R u7 Z1113 7),Z1842,(R u120 Z2902 120)⟩,⟨Z503,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),Z3333⟩,⟨(R u70 Z677 70),Z1486,Z2311,Z3615⟩,⟨Z928,(R u65 Z1679 65),(R u120 Z2691 120),Z3840⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4085,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1883,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z550 u44 44),(R u32 Z1386 32),(R (R Z2140 u44 44) u58 58),Z3388⟩,⟨(R u71 Z726 71),Z1517,Z2360,Z3670⟩,⟨(R Z977 u52 52),Z1730,Z2753,Z3877⟩⟩,⟨⟨⟨Z424,Z4118,Z424,Z424⟩,(R u57 Z1229 57),(R u70 Z1935 70),(R (R Z3184 u58 58) u64 64)⟩,⟨Z580,Z1415,(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨(R u65 Z824 65),Z1547,Z2398,Z3735⟩,⟨(R Z1025 u5 5),Z1774,(R Z2804 u114 114),Z4023⟩⟩,⟨⟨⟨Z463,(R (R Z4141 u48 48) u112 112),Z463,Z463⟩,Z1312,(R u7 Z1976 7),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z635 6),(R Z1454 u61 61),Z2265,Z3564⟩,⟨Z876,(R Z1585 u96 96),Z2594,Z3789⟩,⟨(R u6 Z1071 6),(R (R Z1825 u44 44) u52 52),(R u120 Z2838 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4069 u48 48) u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1122 7),Z1849,(R u120 Z2908 120)⟩,⟨Z510,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),Z3341⟩,⟨(R u7 Z694 7),Z1491,(R (R Z2327 u105 105) u125 125),Z3627⟩,⟨Z935,(R u50 Z1696 50),Z2700,Z3859⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4102,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z1892,Z3098⟩,⟨Z556,Z1390,Z2158,Z3425⟩,⟨(R u32 Z751 32),(R Z1529 u96 96),Z2365,Z3707⟩,⟨Z988,(R (R Z1744 u66 66) u114 114),Z2761,Z3881⟩⟩,⟨⟨⟨Z434,Z4123,Z434,Z434⟩,(R u57 Z1235 57),(R u70 Z1944 70),(R (R Z3205 u122 122) u125 125)⟩,⟨Z612,(R Z1422 u96 96),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3508⟩,⟨(R u113 (R u65 Z837 65) 113),Z1553,(R Z2406 u48 48),Z3756⟩,⟨Z1035,Z1783,Z2819,Z4030⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4146 u48 48) u112 112),(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1991 71),(R u120 Z3292 120)⟩,⟨(R u6 Z647 6),Z1468,(R Z2274 u112 112),Z3570⟩,⟨(R (R Z896 u66 66) u114 114),(R (R u32 Z1610 32) u64 64),(R u113 Z2623 113),Z3806⟩,⟨(R u6 Z1077 6),Z1829,Z2846,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4055 u48 48) u112 112),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),Z1834,(R u120 Z2886 120)⟩,⟨⟨Z484,Z4159,Z484,Z484⟩,(R Z1345 u59 59),(R Z2005 u111 111),Z3318⟩,⟨(R u70 Z664 70),(R (R Z1479 u89 89) u125 125),Z2281,Z3579⟩,⟨Z905,(R u1 Z1647 1),(R u120 Z2678 120),Z3823⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4076,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),Z1866,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨(R Z522 u67 67),Z1379,Z2086,Z3376⟩,⟨(R u7 Z703 7),(R u32 Z1497 32),Z2336,Z3651⟩,⟨(R Z950 u67 67),(R u50 Z1705 50),(R (R Z2725 u49 49) u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4108,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u120 Z1196 120),(R u6 Z1912 6),(R Z3103 u123 123)⟩,⟨Z569,Z1395,(R (R Z2167 u105 105) u122 122),Z3441⟩,⟨Z792,(R u32 Z1535 32),(R Z2378 u112 112),Z3716⟩,⟨Z999,Z1754,(R u120 Z2781 120),Z4015⟩⟩,⟨⟨⟨Z450,Z4130,Z450,Z450⟩,Z1277,(R u70 Z1951 70),Z3231⟩,⟨Z622,Z1428,Z2252,Z3517⟩,⟨Z856,Z1576,(R u121 (R u113 Z2532 113) 121),Z3778⟩,⟨(R Z1051 u69 69),(R Z1796 u67 67),(R Z2829 u56 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4061,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),Z1838,(R u120 Z2893 120)⟩,⟨⟨(R Z496 u3 3),Z4166,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1354,(R u120 Z2043 120),Z3325⟩,⟨(R u70 Z673 70),(R u32 Z1483 32),(R Z2299 u61 61),Z3596⟩,⟨(R Z919 u3 3),(R u65 Z1670 65),Z2682,Z3835⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4081,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),(R Z1876 u5 5),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z527,Z1383,Z2126,Z3384⟩,⟨(R u71 Z717 71),Z1513,Z2348,Z3658⟩,⟨(R Z973 u52 52),Z1720,(R u113 Z2739 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4114,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R u6 Z1923 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z577,Z1409,Z2181,Z3469⟩,⟨(R u1 Z804 1),(R u32 Z1541 32),Z2394,Z3722⟩,⟨Z1003,(R Z1769 u3 3),Z2788,Z4020⟩⟩,⟨⟨⟨Z457,Z4137,Z457,Z457⟩,(R Z1294 u58 58),(R u7 Z1971 7),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z630 u69 69),(R Z1451 u61 61),Z2259,Z3550⟩,⟨(R Z866 u2 2),(R Z1582 u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3784⟩,⟨(R u6 Z1063 6),(R (R Z1820 u44 44) u52 52),(R u120 Z2835 120),(R (R Z4040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4066,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),Z1843,(R u120 Z2903 120)⟩,⟨Z504,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),Z3335⟩,⟨(R u70 Z679 70),Z1487,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3616⟩,⟨Z929,(R u113 (R u65 Z1682 65) 113),(R u120 Z2692 120),Z3841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4087,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),Z1886,Z3095⟩,⟨(R Z551 u44 44),(R u32 Z1387 32),(R (R Z2141 u44 44) u58 58),Z3390⟩,⟨(R u71 Z729 71),Z1525,Z2361,Z3689⟩,⟨Z979,(R Z1741 u66 66),(R u50 Z2758 50),Z3878⟩⟩,⟨⟨⟨Z425,Z4120,Z425,Z425⟩,(R u57 Z1231 57),(R u70 Z1938 70),Z3198⟩,⟨Z590,Z1416,(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨(R u113 (R u65 Z828 65) 113),Z1549,Z2399,Z3739⟩,⟨(R Z1027 u5 5),Z1777,Z2806,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨Z466,(R (R Z4142 u48 48) u112 112),Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1977 7),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u6 Z638 6),Z1456,Z2269,Z3566⟩,⟨Z882,(R u32 Z1589 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3792⟩,⟨(R u6 Z1073 6),Z1826,(R u120 Z2839 120),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4071,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),Z1850,(R u120 Z2909 120)⟩,⟨Z512,Z1375,(R u57 Z2078 57),Z3353⟩,⟨(R u7 Z695 7),(R u32 Z1492 32),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3629⟩,⟨Z939,Z1698,Z2703,Z3860⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4103,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1168 32),Z1895,(R (R Z3099 u122 122) u123 123)⟩,⟨Z557,Z1391,Z2161,Z3427⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1530 u96 96),Z2372,Z3708⟩,⟨Z989,Z1746,Z2762,Z3882⟩⟩,⟨⟨⟨Z437,(R (R Z4124 u48 48) u112 112),Z437,Z437⟩,Z1237,(R u70 Z1946 70),(R (R Z3206 u122 122) u125 125)⟩,⟨Z613,(R Z1423 u96 96),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3509⟩,⟨Z845,Z1571,(R u121 (R u113 Z2525 113) 121),Z3757⟩,⟨Z1037,Z1786,Z2820,Z4031⟩⟩,⟨⟨⟨Z474,Z4153,Z474,Z474⟩,(R Z1321 u122 122),(R u71 Z1994 71),(R u120 Z3295 120)⟩,⟨(R u6 Z648 6),(R Z1475 u89 89),(R Z2275 u112 112),Z3572⟩,⟨Z898,(R (R u32 Z1612 32) u64 64),(R u113 Z2632 113),Z3810⟩,⟨(R u70 Z1086 70),Z1830,Z2847,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1835,(R u120 Z2887 120)⟩,⟨⟨Z490,Z4160,Z490,Z490⟩,(R Z1346 u59 59),Z2011,Z3319⟩,⟨(R u70 Z667 70),(R (R Z1480 u89 89) u125 125),Z2283,Z3589⟩,⟨Z907,(R u1 Z1653 1),(R u120 Z2679 120),Z3824⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4078,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),Z1869,Z3052⟩,⟨(R Z524 u67 67),(R u32 Z1380 32),Z2117,Z3378⟩,⟨(R u7 Z704 7),Z1499,Z2337,Z3653⟩,⟨Z951,(R u50 Z1707 50),(R (R Z2726 u49 49) u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4111,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u120 Z1202 120),(R u6 Z1914 6),Z3158⟩,⟨Z574,Z1403,(R (R Z2168 u105 105) u122 122),Z3443⟩,⟨(R u1 Z795 1),(R u32 Z1538 32),(R Z2379 u112 112),Z3718⟩,⟨Z1000,Z1760,(R u120 Z2782 120),Z4016⟩⟩,⟨⟨⟨Z451,Z4131,Z451,Z451⟩,(R Z1291 u58 58),Z1952,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z625,Z1440,Z2253,Z3519⟩,⟨(R u50 Z858 50),Z1578,(R (R u113 Z2537 113) u114 114),Z3780⟩,⟨(R Z1053 u69 69),(R Z1798 u67 67),(R Z2830 u56 56),Z4037⟩⟩⟩,⟨⟨⟨⟨Z161,Z4062,Z161,Z161⟩,(R u70 Z1103 70),Z1839,(R u120 Z2894 120)⟩,⟨⟨(R Z500 u3 3),Z4167,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1356,(R u120 Z2049 120),Z3328⟩,⟨(R u70 Z674 70),(R u32 Z1484 32),(R Z2301 u61 61),Z3613⟩,⟨(R Z921 u3 3),(R u65 Z1673 65),Z2683,Z3837⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4082 u48 48) u112 112),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1880,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z528,Z1384,Z2135,Z3385⟩,⟨(R u71 Z720 71),Z1514,(R Z2351 u48 48),Z3661⟩,⟨(R Z975 u52 52),Z1721,(R u113 Z2745 113),Z3875⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4115 u48 48) u112 112),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),(R u6 Z1924 6),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z578,Z1410,Z2188,Z3472⟩,⟨(R u1 Z806 1),(R u32 Z1543 32),Z2395,Z3724⟩,⟨Z1004,(R Z1771 u3 3),(R u120 Z2793 120),Z4021⟩⟩,⟨⟨⟨Z459,Z4138,Z459,Z459⟩,(R Z1295 u58 58),(R u7 Z1973 7),Z3246⟩,⟨(R Z631 u69 69),(R Z1452 u61 61),Z2263,Z3555⟩,⟨Z872,(R Z1583 u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3786⟩,⟨(R u6 Z1067 6),(R (R Z1823 u44 44) u52 52),(R u120 Z2836 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4067,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),Z1846,(R u120 Z2906 120)⟩,⟨Z506,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),Z3337⟩,⟨Z682,Z1488,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3619⟩,⟨Z931,(R u113 (R u65 Z1685 65) 113),Z2693,Z3854⟩⟩,⟨⟨⟨Z368,Z4088,Z368,Z368⟩,(R u71 Z1156 71),Z1889,Z3096⟩,⟨(R Z552 u44 44),(R u32 Z1388 32),Z2154,Z3412⟩,⟨(R Z735 u111 111),Z1526,Z2362,Z3696⟩,⟨Z980,(R (R Z1742 u66 66) u114 114),(R u50 Z2759 50),Z3879⟩⟩,⟨⟨⟨Z431,Z4121,Z431,Z431⟩,(R u57 Z1232 57),(R u70 Z1940 70),Z3200⟩,⟨(R Z601 u5 5),Z1417,(R (R Z2195 u44 44) u59 59),Z3501⟩,⟨(R u65 Z830 65),Z1550,Z2401,Z3742⟩,⟨Z1032,Z1778,Z2817,Z4026⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4144 u48 48) u112 112),(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1978 7),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u6 Z642 6),Z1457,(R Z2271 u112 112),Z3568⟩,⟨(R (R Z894 u66 66) u114 114),(R u32 Z1595 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3801⟩,⟨(R u6 Z1074 6),Z1827,(R u120 Z2840 120),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4072,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),Z1851,(R u120 Z2910 120)⟩,⟨Z516,(R u32 Z1376 32),(R u57 Z2080 57),Z3372⟩,⟨(R u7 Z697 7),(R u32 Z1493 32),Z2329,Z3633⟩,⟨Z942,(R u50 Z1699 50),Z2704,Z3861⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4104,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1174 32),(R Z1900 u69 69),(R (R Z3100 u122 122) u123 123)⟩,⟨Z561,(R u32 Z1392 32),(R (R Z2164 u105 105) u122 122),Z3433⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1531 u96 96),Z2374,Z3710⟩,⟨Z990,Z1749,(R u50 Z2770 50),Z3883⟩⟩,⟨⟨⟨Z440,Z4126,Z440,Z440⟩,Z1269,(R u70 Z1947 70),(R (R Z3207 u122 122) u125 125)⟩,⟨Z616,(R Z1424 u96 96),(R (R Z2220 u105 105) u123 123),Z3510⟩,⟨Z847,Z1572,(R u121 (R u113 Z2528 113) 121),Z3763⟩,⟨Z1039,Z1789,Z2821,Z4032⟩⟩,⟨⟨⟨Z477,Z4155,Z477,Z477⟩,Z1322,(R u71 Z1997 71),(R u120 Z3301 120)⟩,⟨(R u6 Z650 6),(R (R Z1476 u89 89) u125 125),Z2276,Z3574⟩,⟨Z900,(R (R u32 Z1613 32) u64 64),(R u113 Z2633 113),Z3816⟩,⟨(R u70 Z1089 70),Z1831,Z2849,Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
