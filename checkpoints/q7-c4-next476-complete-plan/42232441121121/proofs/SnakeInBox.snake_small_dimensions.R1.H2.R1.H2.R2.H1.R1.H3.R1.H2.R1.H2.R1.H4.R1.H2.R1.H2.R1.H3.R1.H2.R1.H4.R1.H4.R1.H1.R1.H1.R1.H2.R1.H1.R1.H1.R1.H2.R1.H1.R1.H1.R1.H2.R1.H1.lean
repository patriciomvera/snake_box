import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2264998 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 138552827412566) (lf 141841429446674) (lf 141841429446674)) (lf 91277957943850287122169894) (lf 16040714443) (lf 2089087)) (node (lf 100615985488019) (lf 8120639543) (lf 14832853195) (lf 3162411)) (node (lf 4228128799) (lf 69823216705591) (lf 128108608430249) (lf 3506533)) (node (lf 22542605918217) (lf 114912455614661) (lf 140203907735759) (lf 136349643374616))) (node (node (node (lf 1679517) (lf 138553901154406) (lf 1679517) (lf 1679517)) (lf 11216124826914795126824) (lf 5839151171) (lf 141304291852528)) (node (lf 119309428007063) (lf 136351858475176) (lf 139103053766869) (lf 3473719)) (node (lf 10805821596) (lf 1441185969377509408) (lf 16040943787) (lf 3244399)) (node (lf 1400875) (lf 8560262138234951729288) (lf 1657386792661942320) (lf 102266795671606))) (node (node (lf 3422773267) (lf 3959840803) (lf 120960776315076) (lf 3227913)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 17114521807) (lf 3162439)) (node (lf 2751766563) (lf 5704851525) (lf 110016824881924623630434348) (lf 3408249)) (node (lf 1053937981860438178) (lf 1679437) (lf 2039929) (lf 1523770))) (node (node (lf 85772108734610) (lf 105015777091751) (lf 136903762043093) (lf 3277079)) (node (lf 6241394717) (lf 139100906021037) (lf 195720318058532) (lf 3408215)) (node (lf 10846928735012546469922) (lf 56630687948871) (lf 62129856897103) (lf 3408255)) (node (lf 12685025453) (lf 14832738501) (lf 2072701) (lf 139651399532616)))) (node (node (node (node (lf 13020446866) (lf 131956025983066) (lf 13020446866) (lf 13020446866)) (lf 16040468655) (lf 62127843418185) (lf 210015244632126)) (node (lf 963857191877664914) (lf 991289) (lf 120960977551514) (lf 3309867)) (node (lf 10805829787) (lf 140200551866543) (lf 136904835670185) (lf 3424615)) (node (lf 128104447402149) (lf 119310502125705) (lf 140203773452495) (lf 102265856147496))) (node (node (node (lf 148439304618014) (lf 138554169589866) (lf 148439304618014) (lf 148439304618014)) (lf 132503030833321) (lf 1744981) (lf 3195139)) (node (lf 6789122479188201341064) (lf 94902964506261946789871642) (lf 139103053717709) (lf 3391803)) (node (lf 2885984291) (lf 5570617411) (lf 7584194667) (lf 3408241)) (node (lf 10994520702001000833058) (lf 58829979623499) (lf 141303419347177) (lf 119858981978166))) (node (node (lf 10403111059) (lf 4094058517) (lf 120960574849172) (lf 3260685)) (node (lf 120409073885339) (lf 4094124077) (lf 139652608213150) (lf 3162443)) (node (lf 335909) (lf 117111747289283) (lf 139104127639757) (lf 3506553)) (node (lf 7315234859) (lf 6241787981) (lf 25233924152) (lf 136351925076026))) (node (node (lf 47830433718291) (lf 104465954168998) (lf 136903762026697) (lf 3244315)) (node (lf 10537361557) (lf 138551150198940) (lf 196819964190758) (lf 3539287)) (node (lf 127004935774371) (lf 118211393167559) (lf 61030076833871) (lf 3539327)) (node (lf 15906349229) (lf 1695823) (lf 208915598639164) (lf 126458065109076)))) (node (node (node (node (lf 110512261243017) (lf 1917034) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 132505178579145) (lf 17114718399)) (node (lf 18143619768341) (lf 3825541145) (lf 51133398294557) (lf 3391797)) (node (lf 12819095707) (lf 860289795624386718) (lf 1117020816129196200) (lf 3441003)) (node (lf 101716705222821) (lf 114912455598217) (lf 8855513644349823500462) (lf 119858042454056))) (node (node (node (lf 13825851550) (lf 139654083887216) (lf 13825851550) (lf 13825851550)) (lf 131953275011240) (lf 51132995510293) (lf 3326211)) (node (lf 7969822190145161576584) (lf 11584834533905444192282) (lf 1135028616763703452) (lf 3375425)) (node (lf 11208532131) (lf 1614019) (lf 7315742797) (lf 3359091)) (node (lf 102816082665643) (lf 12175328519692063703115) (lf 9445818464107210014928) (lf 131953610063926))) (node (node (lf 5704425491) (lf 1387139474911428628) (lf 1540278906820018198) (lf 3211535)) (node (lf 120409073868947) (lf 8389107771) (lf 1892547) (lf 3293521)) (node (lf 11544076450) (lf 116561924366530) (lf 1135039063399416012) (lf 3375485)) (node (lf 4094009381) (lf 7315628109) (lf 141303956185273) (lf 117661166649416))) (node (node (lf 47832446984211) (lf 104465886920854) (lf 1117012018962530504) (lf 3162407)) (node (lf 12684894365) (lf 4228341807) (lf 15638257831) (lf 3277149)) (node (lf 100617059360931) (lf 963883583378350274) (lf 69826438291503) (lf 109961363914776)) (node (lf 3288719399) (lf 7449731147) (lf 141304224653501) (lf 138552693194836)))) (node (node (node (node (lf 368669) (lf 2080894) (lf 368669) (lf 368669)) (lf 1450033) (lf 6107603027) (lf 141304358969585)) (node (lf 101715094462613) (lf 136901614297257) (lf 12839352759550854397980) (lf 3522869)) (node (lf 1564831) (lf 1144019320927797406) (lf 1630362445917274154) (lf 3309933)) (node (lf 8560081976655523119240) (lf 119311039013001) (lf 62129856946225) (lf 131952670539816))) (node (node (lf 5570207763) (lf 417811) (lf 12544200348022960848916) (lf 3514795)) (node (lf 50031738724379) (lf 105015911211163) (lf 17114554583) (lf 3547567)) (node (lf 1368227) (lf 1613893) (lf 7584194605) (lf 3506547)) (node (lf 102816082649251) (lf 129207314800843) (lf 9445818464106941382832) (lf 109963645616186))) (node (node (lf 10182981046451145187346) (lf 30239992635415) (lf 14564384919) (lf 3178773)) (node (lf 1286173) (lf 1024061) (lf 128658297077922) (lf 3424597)) (node (lf 56628540153895) (lf 56629748359235) (lf 62129856929895) (lf 3473789)) (node (lf 11611234469) (lf 15906480331) (lf 140754200363192) (lf 128656283091016))) (node (node (lf 100615582834835) (lf 3825655833) (lf 51133398278171) (lf 3408169)) (node (lf 14832607389) (lf 4228309023) (lf 132506789404873) (lf 3375461)) (node (lf 1035923583082487970) (lf 44535120453701) (lf 132507192090799) (lf 1245208)) (node (lf 4228243499) (lf 1712335) (lf 140754468831420) (lf 126458199326806))))) (node (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 1695943) (lf 25636626542)) (node (lf 118208171532435) (lf 66524279136297) (lf 14832853147) (lf 3195179)) (node (lf 2080595991) (lf 105015911309487) (lf 136905372803273) (lf 3539301)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 140203907735727) (lf 138548666662936))) (node (node (node (lf 1679533) (lf 139653412798566) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 5839151123) (lf 141304157634800)) (node (lf 101715094446217) (lf 136351858475160) (lf 121510733455517) (lf 3506487)) (node (lf 10805821592) (lf 1441184869865881632) (lf 15772246187) (lf 3285391)) (node (lf 58827831877675) (lf 8560262142083443769480) (lf 132507192107241) (lf 109963377180726))) (node (node (lf 5570256915) (lf 3959840787) (lf 990910679573102740) (lf 3178765)) (node (lf 120407194837147) (lf 104466155389082) (lf 17114521759) (lf 3227975)) (node (lf 303139) (lf 5704884293) (lf 139104396091627) (lf 3424633)) (node (lf 1053944578930204834) (lf 5436448843) (lf 3080313) (lf 126456320278586))) (node (node (lf 116558702747794) (lf 105015777091735) (lf 119311441764505) (lf 3424537)) (node (lf 6241361941) (lf 139100906021021) (lf 195720318058532) (lf 3424599)) (node (lf 10847144907794660253730) (lf 12027664488512367419458) (lf 62129856897071) (lf 3441023)) (node (lf 15906250925) (lf 15906480325) (lf 68726792364093) (lf 117661971955796)))) (node (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 1513254010252525640) (lf 210015244632126)) (node (lf 963870386419859607) (lf 3825541145) (lf 1810525) (lf 3440943)) (node (lf 12819112095) (lf 140200551866527) (lf 1117024664621465800) (lf 3457383)) (node (lf 101716168335497) (lf 128106595147913) (lf 140203773452463) (lf 109962437656616))) (node (node (node (lf 1433759) (lf 139653681234026) (lf 1433759) (lf 1433759)) (lf 97318457409704) (lf 51132995625029) (lf 3219847)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 139103053717661) (lf 3440955)) (node (lf 2886000675) (lf 11880072519325024026691) (lf 68727060930667) (lf 3441009)) (node (lf 10994736874783114616866) (lf 58829979607107) (lf 132507057856721) (lf 1490998))) (node (node (lf 84672462880915) (lf 3422855189) (lf 1761367) (lf 3293453)) (node (lf 102815008776339) (lf 4094124061) (lf 139652608147614) (lf 3195211)) (node (lf 368677) (lf 117111747322053) (lf 139104127639725) (lf 3539321)) (node (lf 3288703013) (lf 7315529805) (lf 25233924152) (lf 138550948364346))) (node (node (lf 30238650343447) (lf 104465954168982) (lf 119311307448473) (lf 3277083)) (node (lf 12684861595) (lf 138551150084252) (lf 196819494158374) (lf 3359067)) (node (lf 100617059377319) (lf 127007486189767) (lf 69826438324303) (lf 92369177608216)) (node (lf 8707709976289488486564) (lf 5436465223) (lf 1711436585126035516) (lf 128657088397396)))) (node (node (node (node (lf 11275534473) (lf 1966192) (lf 11275534473) (lf 11275534473)) (lf 16040452263) (lf 114912791199944) (lf 140754603065534)) (node (lf 10330428900450345598996) (lf 8120639529) (lf 68725718605901) (lf 3424565)) (node (lf 1302683) (lf 1144019321196298414) (lf 1925227) (lf 3457387)) (node (lf 128104984289417) (lf 128107668906181) (lf 9372026984762365821102) (lf 1376296))) (node (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 450611) (lf 1531274456545771588) (lf 3416479)) (node (lf 7969822190145161560200) (lf 105016045559979) (lf 1135028616763637916) (lf 3408193)) (node (lf 11476967587) (lf 13624729795) (lf 7315742765) (lf 3391859)) (node (lf 129204361732267) (lf 129206509478091) (lf 9445818464107210014896) (lf 136351656640566))) (node (node (lf 1946361877) (lf 1387141673934684180) (lf 188022327492630) (lf 3244303)) (node (lf 837756402579759250) (lf 68723570860077) (lf 1892515) (lf 3342673)) (node (lf 1368103) (lf 116561924391109) (lf 1135039063399415980) (lf 3391869)) (node (lf 7315234853) (lf 14027432139) (lf 141303956054201) (lf 119860189937736))) (node (node (lf 47832447049751) (lf 1515577) (lf 977398781112287384) (lf 3211559)) (node (lf 14832378013) (lf 4228341791) (lf 15503777959) (lf 3342685)) (node (lf 127005875298467) (lf 1035941177416278210) (lf 110621361578709332567638062) (lf 116558433779736)) (node (lf 4228259887) (lf 7449731143) (lf 141304224522429) (lf 139652204838996)))) (node (node (node (node (lf 630813) (lf 128658296356966) (lf 630813) (lf 630813)) (lf 7583703087) (lf 5704933443) (lf 141304224751857)) (node (lf 119307280507029) (lf 136901614297241) (lf 12839492372788972978204) (lf 3359031)) (node (lf 2214846489) (lf 4228358193) (lf 1630363545428901930) (lf 3342701)) (node (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 1657386792662171728) (lf 136350717116456))) (node (node (lf 1812127763) (lf 3959873587) (lf 121510599237829) (lf 3547567)) (node (lf 50031738740763) (lf 104466222637226) (lf 14698602655) (lf 3490115)) (node (lf 1400995) (lf 4899512387) (lf 68727060930605) (lf 3539315)) (node (lf 129205167055019) (lf 129207314768067) (lf 9445818463007429755056) (lf 116560715481146))) (node (node (lf 117108257235091) (lf 11437260579666835947558) (lf 14430036119) (lf 3227925)) (node (lf 1946378261) (lf 8389107741) (lf 23891640388) (lf 3473749)) (node (lf 56628003266595) (lf 56630151028807) (lf 69826572574827) (lf 3539325)) (node (lf 12684992683) (lf 14027432133) (lf 140754200232120) (lf 131954818023496))) (node (node (lf 118207768879251) (lf 8120639543) (lf 1558296054712647754) (lf 3424553)) (node (lf 8117414157133615939732) (lf 8523341879) (lf 132506789404841) (lf 3391845)) (node (lf 1035927981531652258) (lf 40136939708425) (lf 140203907735783) (lf 126454038577176)) (node (lf 4228243495) (lf 16040730831) (lf 140754468700348) (lf 128657222615126))))) (node (node (node (node (node (lf 1597587) (lf 1785946) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 16040714439) (lf 210015244632126)) (node (lf 118209782145171) (lf 466985) (lf 121510733373595) (lf 3244331)) (node (lf 4228112411) (lf 105015911309471) (lf 136905372803241) (lf 3359079)) (node (lf 10920724715757726105608) (lf 119311039013063) (lf 140203773485263) (lf 139648178307096))) (node (node (node (lf 13691617436) (lf 131957099724906) (lf 13691617436) (lf 13691617436)) (lf 132503030849709) (lf 6107586627) (lf 3162371)) (node (lf 119307280490633) (lf 136351858360472) (lf 139103053766861) (lf 3522871)) (node (lf 1335331) (lf 4765294659) (lf 1071986469458493610) (lf 3309935)) (node (lf 58827831894059) (lf 8560262142083443753096) (lf 132507192107185) (lf 116560447045686))) (node (node (lf 10134659219) (lf 3825623077) (lf 120960776315028) (lf 3195149)) (node (lf 102814874558611) (lf 1548349) (lf 139652608213198) (lf 3342663)) (node (lf 3020234789) (lf 11953868503918762827842) (lf 132507057873101) (lf 3449251)) (node (lf 3288703019) (lf 5167996997) (lf 25233924152) (lf 128655343566906))) (node (node (lf 116558702772373) (lf 101717107859607) (lf 136903762043081) (lf 3490073)) (node (lf 6241624093) (lf 103916332482716) (lf 1892455) (lf 3473751)) (node (lf 96218610196643) (lf 12027736546106405347394) (lf 69826572574799) (lf 3473791)) (node (lf 12684992677) (lf 15906611405) (lf 208915598770268) (lf 119860995244116)))) (node (node (node (node (lf 145140366901257) (lf 139652607492186) (lf 145140366901257) (lf 145140366901257)) (lf 12819226795) (lf 114912858317001) (lf 17249067247)) (node (lf 963870386419851410) (lf 8120639529) (lf 51133398294605) (lf 3309873)) (node (lf 1319071) (lf 140200551833775) (lf 1117024664621465768) (lf 3359083)) (node (lf 128105521160359) (lf 119311039013061) (lf 9372026984762366017742) (lf 116559507521576))) (node (node (node (lf 1695903) (lf 136355548954736) (lf 1695903) (lf 1695903)) (lf 131953275027628) (lf 51132995624981) (lf 3227907)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 1135028616763703500) (lf 3522875)) (node (lf 3422871587) (lf 13356277955) (lf 62129722712109) (lf 3457393)) (node (lf 10994736881380318609451) (lf 12175256455500821782594) (lf 141303419314385) (lf 126456051843126))) (node (node (lf 1220629) (lf 1387141674337452068) (lf 47834326425623) (lf 3326221)) (node (lf 120407194820755) (lf 8389107771) (lf 139652339712158) (lf 3244363)) (node (lf 95119098552483) (lf 112163609419970) (lf 139104396091597) (lf 3187075)) (node (lf 4094042157) (lf 6241755205) (lf 25233924152) (lf 139650460008506))) (node (node (lf 47830836387863) (lf 101167352037526) (lf 136903762026649) (lf 3277089)) (node (lf 14832345243) (lf 1564735) (lf 16040927463) (lf 3391835)) (node (lf 127005338443943) (lf 127008023060679) (lf 69826438324271) (lf 100065759117336)) (node (lf 1433647) (lf 7449747535) (lf 1711436585126035516) (lf 131955623329876)))) (node (node (node (node (lf 13423018121) (lf 2031736) (lf 13423018121) (lf 13423018121)) (lf 16040583343) (lf 131955422773452) (lf 141304359002361)) (node (lf 10330428896601853558792) (lf 8120639513) (lf 68725718605853) (lf 3473717)) (node (lf 12819095703) (lf 1144019321196298398) (lf 1630363545496281162) (lf 3178861)) (node (lf 6789194545579406164104) (lf 119310502109321) (lf 9372026984762097385646) (lf 126455112319016))) (node (node (node (lf 1543675923) (lf 139654620758136) (lf 1543675923) (lf 1543675923)) (lf 483379) (lf 1531274456545771540) (lf 3449251)) (node (lf 1269787) (lf 105016045559963) (lf 1135028616360984732) (lf 3440961)) (node (lf 1351843) (lf 1630403) (lf 8389533805) (lf 3424627)) (node (lf 102815948431523) (lf 129206375243971) (lf 8892402629997261095088) (lf 138550679928886))) (node (node (lf 5704458261) (lf 1387141674337337364) (lf 188022327394326) (lf 3260687)) (node (lf 981871590655615122) (lf 499757) (lf 1925315) (lf 3375445)) (node (lf 56627600613411) (lf 1630279) (lf 1080994218401956012) (lf 3416479)) (node (lf 7315365933) (lf 13758980293) (lf 136904835801273) (lf 1638472))) (node (node (lf 10256632915856673923090) (lf 466999) (lf 1117012018962432152) (lf 3227943)) (node (lf 12684861589) (lf 8523341883) (lf 1071984270166769830) (lf 3318163)) (node (lf 127005875364007) (lf 1035945575865442498) (lf 140203907735787) (lf 117657945423896)) (node (lf 7449485359) (lf 14027448523) (lf 139104127525053) (lf 119861129461846)))) (node (node (node (node (lf 147339658756124) (lf 131956831289446) (lf 147339658756124) (lf 147339658756124)) (lf 7583703085) (lf 5704933395) (lf 141304291885304)) (node (lf 101715094462601) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 2214830105) (lf 1441185969646010416) (lf 15906726091) (lf 3162479)) (node (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 1657386792662171696) (lf 138549740404776))) (node (node (lf 3422740499) (lf 3691405347) (lf 121510599237781) (lf 3383707)) (node (lf 50031738707987) (lf 104466222637210) (lf 17114554575) (lf 3178821)) (node (lf 1351717) (lf 5704818755) (lf 8389501005) (lf 3252619)) (node (lf 129205167022243) (lf 981897982156300482) (lf 679987) (lf 117660227125306))) (node (node (lf 117108525670547) (lf 11437260579666835947542) (lf 118761685827734) (lf 3277077)) (node (lf 6241361947) (lf 8389107757) (lf 23891640356) (lf 3490133)) (node (lf 56628540137507) (lf 56630687899719) (lf 62129856929839) (lf 3359103)) (node (lf 15906218155) (lf 14832771277) (lf 136904768684216) (lf 136352864600136))) (node (node (lf 100615985504407) (lf 3825655849) (lf 1558296054712647706) (lf 3457321)) (node (lf 2214846491) (lf 8523341871) (lf 136904835915977) (lf 3424613)) (node (lf 1384489) (lf 1477224663142154308) (lf 132507192058063) (lf 128653061865496)) (node (lf 7449468967) (lf 13893198023) (lf 1153060608667254972) (lf 131955757547606))))) (node (node (node (node (node (lf 1597603) (lf 126458467762266) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 1958095) (lf 25636626494)) (node (lf 819742003801809042) (lf 466969) (lf 14698504347) (lf 3260715)) (node (lf 4228112407) (lf 140200551866551) (lf 132506789159081) (lf 3408231)) (node (lf 10920724719606218129416) (lf 114912455614601) (lf 140203773485231) (lf 100066832859176))) (node (node (node (lf 385055) (lf 136355146301546) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 6107586579) (lf 3187075)) (node (lf 119309428007061) (lf 1531963) (lf 139103053766813) (lf 3359035)) (node (lf 2617548835) (lf 5033730115) (lf 1941613) (lf 3375473)) (node (lf 58827831861283) (lf 1663051) (lf 141303419363561) (lf 117659958689846))) (node (node (lf 10403094675) (lf 4094058533) (lf 118761551593620) (lf 3244301)) (node (lf 120407060603027) (lf 499771) (lf 119861130412190) (lf 3457353)) (node (lf 3020234789) (lf 117111478853827) (lf 132507057873069) (lf 3473785)) (node (lf 3020251173) (lf 5436448837) (lf 25233924152) (lf 131953878499386))) (node (node (lf 1237015) (lf 105015642742935) (lf 136903762043033) (lf 3195163)) (node (lf 10805813403) (lf 138551150198956) (lf 196819964190790) (lf 3490135)) (node (lf 100616656707747) (lf 118210990497987) (lf 69826438324327) (lf 3506559)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 208915598770236) (lf 1736788)))) (node (node (node (node (lf 145140367032329) (lf 1884262) (lf 145140367032329) (lf 145140367032329)) (lf 16040452267) (lf 132505178595529) (lf 17249067199)) (node (lf 1253401) (lf 8120639513) (lf 68725718605909) (lf 3375413)) (node (lf 10671579287) (lf 140200551833759) (lf 1080992019110232232) (lf 3391851)) (node (lf 128104447402121) (lf 128107132035269) (lf 9372026984762366017710) (lf 117659019165736))) (node (node (node (lf 1695919) (lf 138554572243056) (lf 1695919) (lf 1695919)) (lf 131953275027624) (lf 46734814781461) (lf 3293443)) (node (lf 7969822186296669536392) (lf 11584825526706189451290) (lf 995415378645057692) (lf 3350935)) (node (lf 10699336765825203077155) (lf 13624713411) (lf 8389501035) (lf 3482023)) (node (lf 96218878664867) (lf 12175328513094859710530) (lf 141303419314353) (lf 128655075131446))) (node (node (lf 1677893651) (lf 1387141674337452052) (lf 188022327492678) (lf 3162383)) (node (lf 120409073901723) (lf 4094124061) (lf 1925351) (lf 3178833)) (node (lf 11275640994) (lf 116561655931074) (lf 139104396091565) (lf 3219847)) (node (lf 7315267629) (lf 7315497029) (lf 141303956185305) (lf 116561655005256))) (node (node (lf 47832447000599) (lf 855785096552431766) (lf 136903761928345) (lf 3522851)) (node (lf 10805813397) (lf 4228341815) (lf 15638257863) (lf 3440987)) (node (lf 127005875314855) (lf 127008023109831) (lf 69826438291535) (lf 102264782405656)) (node (lf 3288719403) (lf 5302214727) (lf 141304224653533) (lf 136353669906516)))) (node (node (node (node (lf 13423149193) (lf 2064508) (lf 13423149193) (lf 13423149193)) (lf 8781505959783715651750) (lf 5839167571) (lf 141304359002353)) (node (lf 10330428900450345598984) (lf 101717107875993) (lf 68725718556701) (lf 3506485)) (node (lf 1302679) (lf 1144019321196232862) (lf 1630363545496281130) (lf 3195245)) (node (lf 8560118009301034123428) (lf 128106595131529) (lf 1974385) (lf 128654135607336))) (node (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 417827) (lf 1531270608053633044) (lf 3482023)) (node (lf 50029859676187) (lf 103916399583387) (lf 14698602703) (lf 3522881)) (node (lf 11476983971) (lf 1663171) (lf 7584194637) (lf 3473779)) (node (lf 129205167038635) (lf 129207314784459) (lf 9445818464107209818288) (lf 139650191573046))) (node (node (lf 5704491029) (lf 1499191) (lf 14564384967) (lf 3293455)) (node (lf 981886983818403986) (lf 499741) (lf 1925283) (lf 3391829)) (node (lf 56628003282983) (lf 47833655337027) (lf 1957999) (lf 3441021)) (node (lf 11879686315) (lf 14832738507) (lf 140754200363224) (lf 126457259802696))) (node (node (lf 10256777044239291965458) (lf 3825655849) (lf 1794139) (lf 3309863)) (node (lf 14832345237) (lf 4228309039) (lf 136905372803303) (lf 3514795)) (node (lf 819750800968704162) (lf 1646665) (lf 132507192090831) (lf 119856968712216)) (node (lf 3154468903) (lf 14027448519) (lf 140754468831452) (lf 1753174)))) (node (node (node (node (lf 1417373) (lf 136354877866086) (lf 1417373) (lf 1417373)) (lf 7583703081) (lf 6107619411) (lf 141304291885296)) (node (lf 119307280507017) (lf 101717040758936) (lf 121510733455565) (lf 3424567)) (node (lf 1297054836638056472) (lf 1441185969646010400) (lf 15906726059) (lf 3211631)) (node (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 13577312605488510795824) (lf 139649252048936))) (node (node (lf 5570224147) (lf 3691405331) (lf 121510330671253) (lf 3178761)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 17114554527) (lf 3342661)) (node (lf 2751766563) (lf 5167980613) (lf 8389500973) (lf 3375481)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 24830951474) (lf 119859250413626))) (node (node (lf 117108525703317) (lf 11437233557518980268054) (lf 119311441764553) (lf 3227927)) (node (lf 2214830101) (lf 8389107741) (lf 23891312676) (lf 3359063)) (node (lf 56628540203047) (lf 56630687883331) (lf 69826572574823) (lf 3383707)) (node (lf 11879686309) (lf 15906513101) (lf 1153058409375531192) (lf 138551887888456))) (node (node (lf 118209782161559) (lf 3825655833) (lf 1558295504352788506) (lf 3522857)) (node (lf 2214846487) (lf 8523341855) (lf 136904835915945) (lf 3457381)) (node (lf 26940786663461) (lf 1477220814650114056) (lf 132507192058031) (lf 131951596797976)) (node (lf 7449600047) (lf 1695947) (lf 139104060407996) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9c22e5c2810b95 0x1fc22e483989e6 0x1cc43af873e9077 0x1d5a41ec5bf0b8a) (w 0x21062f2883f8c6a 0x1942421c6510051 0x401486290e9e 0x211e0ae815f108b)) (q (w 0x179a424c3410fa9 0x213629a884b85b2 0x92427c3010c09 0x1b3a2a4c54b0a92) (w 0x214e36488518e9a 0x18f442ac73f0b85 0x2146428864e90af 0x1a6a42cc13d09b9))) (q (q (w 0x217639f885b8ebe 0x74312874d0c85 0x15c430c00110bf 0x1896312800090c7) (w 0x1912432c55909d1 0x1944315c01d0c56 0x194617185488c8b 0x217a433c4a50049)) (q (w 0x1b5242fc0010296 0x12f401848698c7a 0x1f9a436c4bf10d7 0x21a436f486f9092) (w 0x21c60ac825a90d3 0x1bfa439c06f04b9 0x21de26d88758c6e 0xaf243cc1190579)))) (q (q (q (w 0x1cbc385487b81f2 0x1de243fc6a110fb 0x1c4423488180aa 0x1d543a0488380e6) (w 0xc2443c6fb110b 0x222e18588898612 0x17da446c1b1057d 0x1564407488f87b2)) (q (w 0x224e10a80309123 0x1452386c75f0e19 0x14a428b48958a5e 0x10162028892912f) (w 0x223a44cc1ef0351 0x10642df488f87ae 0x22761a084de9137 0x1a3c44fc75f0e09))) (q (q (w 0x9dc0ac825109d6 0xb4412648a18466 0x1c8c34348a3846a 0x119422e46878cd6) (w 0x221434848a586da 0x1172453c5c9110b 0xd8422748a988be 0x1b0a456c41f1157)) (q (w 0x1d143b146c38e7a 0x137a458c6e3115f 0xdb445448b38df6 0x13e42bd84f4916b) (w 0x22e639f85cc916f 0x19d2353c63d0d4d 0x18cc45946758e7a 0x139a45dc7411167))))) (q (q (q (q (w 0x1d1439548bd86b6 0x227c39f48bf8e86 0x230e3af875c9183 0x21d434a48c58e7e) (w 0x1b5a463c4df0d2b 0x1bdc34b48c98eaa 0x1bfc39786da9197 0x1b72467c437119b)) (q (w 0x23142e346398c72 0x23462c18030918b 0x1d042e348d38986 0x1a6631d869891ab) (w 0x1c1a46bc8a70499 0x216c34748d98c66 0x237623285d691b7 0x177246fc4610bb5))) (q (q (w 0x1d543a948e188c2 0x17a4472c74111c7 0x15ec30948e78b9a 0x1a3c3af873091d3) (w 0x18dc33e48eb8b7e 0x23b616685e88cfb 0x13a2477c417086d 0x1672478c74710fa)) (q (w 0x23ce3ae863d0e4e 0x23d631e875d0c0d 0x23de22783f30c05 0x137247cc8f50d1d) (w 0x1d3c33348fb8a6a 0x23f608c83188ccf 0x23fe31a87430b89 0x1ac2480c6350e85)))) (q (q (q (w 0x1102358c69b0ebe 0x140c2eb49038696 0x241e4578604920b 0x92332c6f70cc9) (w 0x1d5437d49098a9e 0x243646286029217 0x1acc348c7550d21 0x244627b85d6921f)) (q (w 0x1d72489c2110061 0xc1c15e491590ae 0x24662af84e8922f 0x1b6248dc55f09cd) (w 0x20fc349491d907e 0x24262a68908923f 0xc5a490c91f0bd1 0x1be2491c1190422))) (q (q (w 0x1d1433d49259186 0x249e2b786028cf7 0x13aa33fc63b0cfd 0x22e645c863d0e0a) (w 0xdca494c0d10585 0x16f421b492b865a 0x24be16882ac925b 0x24c616685350bcd)) (q (w 0x1be2499c35d09cd 0x1d7c36f4935913e 0x1b8e3a286e28dbf 0x181a49bc8b1089d) (w 0x1d7c37c493985f6 0x24f634a82549277 0x179449fc8c30ea1 0x18dc37f84de9283)))))) (q (q (q (q (q (w 0xbec30246378db6 0x251646487409287 0x1b1a4a3c15304b5 0x245430346c78e5e) (w 0x252e3a085c29293 0x10dc36b894d8c66 0x253e44385c28daf 0x11724a8c2890b8d)) (q (w 0x129c433495388c6 0x200c23087f290cf 0x255e2bf85b892ab 0x1fda4acc3e106a1) (w 0x223c1de495b88ca 0x257e0b7819c92bb 0x17e44b0c4ab1211 0x7c17349638bf6))) (q (q (w 0xf541a842e785d2 0x1d3436442e9865e 0x259634a84dc8d93 0x2f41d583a910c1) (w 0x69c23e847b0172 0x233421941a38346 0x1d4a0d3c34109b6 0x210437e43a9929a)) (q (w 0x93a4b3c4db129b 0xb642f4496980aa 0x1d2431c843492d7 0x25be29785e492db) (w 0x18924b8c35d089d 0x233c26d46258c4e 0x25ce20b862780aa 0x18924bac2ed0575)))) (q (q (q (w 0x253c26d49778472 0x25ee1a084da92f3 0x105c4bec0550869 0x1d0e420874292ff) (w 0x724c0c28f0b8d 0xb1c12646438c86 0xc7a4c1c289046a 0x215c3824985858e)) (q (w 0x23be02a88ee90af 0x250a4c3c053049d 0x8cc12e49898ace 0x72e0e5831c9317) (w 0x18a2322c6450051 0x433986298e9e 0x4740298092931b 0x47629484da8127))) (q (q (w 0x179a4c7c23b0b7d 0xd0c26d49918a5e 0x56427545318a62 0x2656177825c9327) (w 0x1084312499780de 0x266e19f84da9333 0x13aa4cec56709d1 0x20fc37e499f86ba)) (q (w 0x13724d0c991107f 0x139a4d1c6350dfa 0x269e1ae89a58ace 0x233a31dc63b0d6d) (w 0x17da35bc97b0682 0x185c2fc49a98c2e 0x18cc37d84dc9357 0x20f2319c5c70e82))))) (q (q (q (q (w 0x253c26e46fb882e 0x26b620b8434907b 0x9b24a7c94f1139 0x156c30149af8532) (w 0x26ce36f868e9363 0x17da4dac4170865 0xb1412649b78916 0x26ee1a084329373)) (q (w 0x93a4dec21f0b39 0x1bc22949b39366 0x270636f873e937f 0x10ca4e1c14909bd) (w 0xd741a0844f10d2 0x1d5439949c5882e 0x1426c49c78dc2 0x1cc42df49c98006))) (q (q (w 0x284025463d8c7a 0x1bdc35140a1814e 0xb1c15646a38dce 0x272e0ae84e88e63) (w 0x22722e4c96d0b91 0x25b60a4824d0d2a 0x1d8c4e6c7450e11 0x1a7e3a2869e939f)) (q (w 0x13a446cc8d90e65 0x13a24e8c1590b7e 0x15412849d382b2 0x275e23285dc93ab) (w 0x180a4ecc52709b5 0x1c2431a89db8ec6 0x27762af86028c6b 0xb0a4efc9150c05)))) (q (q (q (w 0x24ec34d49e18a42 0x24ee0a484dc8d37 0x17e24a9c07f12a5 0x9324f1c2c50a4e) (w 0x156427349e58466 0x27a60a4824c93cf 0x180a4f5c29b0161 0x24fc2f449ed927e)) (q (w 0x27c63af872693df 0x1a64126475d8eba 0x17a40a489f38eb6 0x1d0e29a874293eb) (w 0x248412649f78b8a 0x27e629a84da9243 0x1c2e397870b09cd 0x27ee1ae844f0dca))) (q (q (w 0xa23a1c7430b85 0x220c12d46538ca6 0xb142fc49fd84ba 0xd7449b860293ff) (w 0x14a426e4a018abe 0x281617a86049407 0x232e36e88cb049d 0x25162e189450865)) (q (w 0x181a396c72f0e59 0x1cd2503c91b139e 0x22be2df8603115e 0x1b92504c33506e5) (w 0x12415e4a0b90fa 0x283e29182c2941b 0x972352c6b90d49 0x9d4508c7570d3e))))))) (q (q (q (q (q (q (w 0x2282509c23312d6 0x1c2c3b248a18292 0x198e3a286628e17 0x1b9c37b87670c05) (w 0x1bf63a286fc8ecf 0x210621988410db1 0x10ca36cc7450db1 0x8d412646378c6e)) (q (w 0x19543918660942b 0x1c7203ac02900ea 0x271c22746618e9a 0x3d4484471d8b7e) (w 0x139c49a84da942f 0x202c23487d2926b 0x286619783be9017 0x93250dc35d1269))) (q (q (w 0xcc41a64a1d8d2a 0x21de43b8736943f 0x139a327c74d0c9d 0x23661ae85bf11b2) (w 0x263e4c789c7137d 0xc24e3c0eb0911 0x287449d4a218986 0xf742fb4a1d8292)) (q (w 0x226a2d5c5ab0826 0x111243bc34110ee 0x21dc3c64a2388c2 0x2872512c78b0f22) (w 0x28a65128a27850a 0x28ae11a82330f41 0x17d450b8a231452 0xc4410385b70a4e)))) (q (q (q (w 0xc3401845f5858a 0x14142d585f5145b 0x130426184b90a06 0xa7a2d5c6190c26) (w 0x153420945f5945a 0xc4410385b30b72 0x119c23285f50532 0x130c2d585d90bae)) (q (w 0x16ae30c86130982 0x16ae2d5858111a5 0x5242fac3410c6d 0x2416232890491a7) (w 0x1efc4ddc4191375 0x1b6c16387bb0f72 0x52426e86ff0e5e 0xc345158a251452))) (q (q (w 0x17d620c85f48dff 0x130c4b186ff0061 0x168c30984b90982 0x17ec24585d70a0a) (w 0x24142d589ab0a4e 0x130401845a38c32 0x1bfc3094a258986 0x17ec2458a250b06)) (q (w 0x24142d589ab0a4e 0x168e2d184610c32 0x288411385830b71 0x26ac28283e50826) (w 0x24142d585a30bf6 0x184a2d1c4c10c32 0x28842d5c5830612 0x168e26086190b46))))) (q (q (q (q (w 0x1b7444d86f70e71 0x13d236ec4190866 0x130c37fc4571226 0x15ec48884f70c26) (w 0x168a44dc4c10c32 0x1ccc2df45a38972 0x8ec177825a8e67 0x104a517c27d1453)) (q (w 0xb343e24a3187be 0x28d630c85d69467 0xb9251bc119062d 0x113a51cc0210046) (w 0x12a40124a3b87d6 0xc142024a3d8956 0x1c264838708880b 0xd742e189c108a9))) (q (q (w 0xc540158312920f 0x8400f85548627 0x5ce0b98270862b 0x1b0251fc16f04d1) (w 0x8c2a946c18e9a 0x238c39445518aa2 0x1f922a9c59d0bce 0x27c43824a41883e)) (q (w 0x27c629a85528e0b 0x290e10c81530329 0xa2522c36708b9 0x159c301485190a2) (w 0x1d543a985e6948f 0x292649f85e68ea7 0x18a099c13302a1 0x177a525c04701d2)))) (q (q (q (w 0xaea526c50908de 0x18a40004a4f8376 0x294647186e08c53 0x9e412f86a308a9) (w 0x179a351c23300de 0x107c2274a538a56 0x7437a864a94ab 0x295e071824e8c97)) (q (w 0xa252cc1dd0381 0x6dc15d464f8c9e 0x15142a3802494b7 0x297e08982bc94bb) (w 0x1c3a530c7530e81 0x1d14349470f8eaa 0x298653085c68d27 0x21ca389c72f0e25))) (q (q (w 0xfec2dd472f84f2 0xfe42dc4a638b66 0x1d743024a65880e 0x299e01182ea8ebb) (w 0x8b2534c0f9096a 0xf5450c4a6b83ae 0x7160e288989433 0x2932099c1d90265)) (q (w 0x156449941d9853a 0x24e14380929133 0x2526c5c71029 0x18bc000462d8c5a) (w 0x631880008c5f 0x72318c6490039 0x193400e46478c8e 0x192632a8028803b)))))) (q (q (q (q (q (w 0x4ba014c6570051 0x1a2c100412f8cde 0xcae35d832a8403 0x16fa326c7370b7d) (w 0x1ce42df46558e6a 0x16fe39d85be8caf 0xcaa337c6f70dcd 0x1ae4356432b8dee)) (q (w 0x4be35c812e8d17 0x1aa2356c75f0dd5 0x1d5437646a98eaa 0x1aee3aa87328d73) (w 0x19c232ac7450ca9 0x1d3434046718e9a 0x1a0e3a786828d03 0x1c5a365c74f0d95))) (q (q (w 0x1cf432046e78e9e 0x196e39e865a8c83 0x18b232fc73d0cbd 0x1c8c318462d8e7a) (w 0x192639186488c63 0x18ba368c6f50da1 0x1bd4014462f8dea 0x635780008053)) (q (w 0x29aa00ec6af0039 0x51c26e42038406 0x1ac6358831c8d5f 0xbbc13e815904b6) (w 0x9f418e46eb8476 0xa144f446ed85de 0x13f42ee46f5846a 0x110238bc4690def)))) (q (q (q (w 0xeec1db8481069a 0x1cce0a488a28e47 0x34a226c44d04bd 0x247c2f347358042) (w 0xb4429a87330e6f 0x1cee042826a8e73 0x1cf622380f70881 0x1d1639e84b30881)) (q (w 0x13543a6c4d70011 0xa4413e876c8e9f 0x1e1c13f876a8eab 0x224440847558eaa) (w 0x224608b808c8ebf 0x222535c3470739 0xb42624a6d822e 0xac26644c58992))) (q (q (w 0x29be20385950993 0x2092538c3010c0d 0x1e82539c5350a5e 0x14bc26d4a759272) (w 0x29e608980d294ef 0x20aa53dc5590a29 0x29fe26d8a7d8a5e 0x29d4540c2f50c0d)) (q (w 0x2a0e201837494eb 0x1eba542c1170115 0x1bc22a4a878a5e 0xe341c985b49513) (w 0x1f1417782ac9517 0x2419a845c951b 0xfe420183a2951f 0x111c196845c9523))))) (q (q (q (q (w 0x2a560d985249527 0x1bd254bc23b04b5 0x9ec3c346f5858e 0x2a0254cc5c5051a) (w 0x114a54dc73f1186 0x199c4214a9d883e 0xbd447c86f4953f 0x2a8631686cc91f3)) (q (w 0x26da551c3430865 0x436249b78a4e 0x1a6437a46c586ca 0x1d82552c2350b7e) (w 0x2aa65388aa78d76 0x1762555c7611501 0x2a7c05f4aad8536 0x2abe11a86ba953f))) (q (q (w 0x2152375c21f0dd5 0x11bc2ed48558c7a 0x13dc4074ab18536 0x2ad627e85d69567) (w 0x191a55bc2ef0f6d 0x2f44304ab98cb6 0x2aee14d85da817b 0x13dc2ec4abd88da)) (q (w 0x1bd44428950957f 0x22be2b388ae9583 0x30402c865b0cd1 0x87c142831c8cb7) (w 0x2b1631d87689587 0xaaa563c0f9095d 0x1bbe35586ef0346 0x2672564c6c90c85)))) (q (q (q (w 0x5141264acb82b2 0x2b3603f826a828b 0x1102567c21f0639 0xb1c1274ad188c6) (w 0x55c0aa884495a7 0x2b5e21286ba95ab 0x1c6a56cc4610bad 0x18b238dc541003a)) (q (w 0x23e440c4adb884e 0x10743124add8f26 0x1a4c37a441b8836 0x2b8646d86f495bf) (w 0x10be128842f09bd 0x2b8e407855f1025 0x271a551c48d1545 0xf8c1a68025065e))) (q (q (w 0x1284222844908d2 0x11c53c49c783d2 0x3d4012888f0912 0x17ec2fb81e9138e) (w 0xffc50c49c78942 0x2b9e2a485f895cb 0x2852574c14909c5 0x93a575c149114e)) (q (w 0x105c32a4aed80ae 0x2bc620b845295df 0x6aa579c46f1569 0x1fea343c0c10d0e) (w 0x119455a4af58ab6 0x1aae48086aa956b 0x172620e80510b91 0x7d60fa81fd0305)))))))) (q (q (q (q (q (q (q (w 0xc257bc55b104d 0x119c55d4af9896e 0x2bf620b880295f7 0x19040aa800d0309) (w 0x2c063b0860695ff 0x2042581c137037d 0x2042582c8130ab6 0x1d7c4094b078ace)) (q (w 0x2c2e47c87929613 0x1932586c3f3089d 0x14421a4b0f90fa 0xa34575441d883a) (w 0x108c01d845295d7 0xd421184529623 0x2c4e41f85e6806b 0x1264378c6310de1))) (q (q (w 0x2c5647a87508933 0x41e0838101012d 0x179a58bc3d30825 0x17407d4b198a7e) (w 0x2c7629f86ae9637 0xb4c2f381c90555 0x8d416789868393 0x4fe09f8250930f)) (q (w 0xb3e11a82cf14ad 0x5642e2885d152d 0x3a4023806090bb 0x2c7e0b8826894af) (w 0x1222590c0670129 0x295c2444b238226 0x2c9e089804a964b 0xd32594c6810355)))) (q (q (q (w 0x2b0a595c32d0706 0x2cb617a8ac3858e 0x27ae03f846713d5 0x113a37bc46f0ded) (w 0x107c35d4b2f882e 0x2cce210844e9663 0x15bc1ad870b124d 0x2cd648f824e8e17)) (q (w 0x1a7259bc91f11d9 0x1a4c1274b3991c6 0x2cf625084449677 0x2cca59fc45f0881) (w 0xd741be435786ae 0x2d0e1688aea9683 0x2d1619783d50699 0x2a5a0aac15509d1))) (q (q (w 0x14ec2f34b4782b2 0x13dc2ee42d385a6 0x2b3e1638ace8a77 0x1b4e205801d0da5) (w 0x4725a4c55b0c09 0x1cb42cd4b4b8682 0x2d3e43a864c969b 0x2d4608e89251361)) (q (w 0x180c4d8855f1035 0x280e0a48a0296a7 0x25a25aac1e905c9 0x18e432b4969850e) (w 0x1a2e345875a96af 0x2d663a886ad08f5 0x1d625adc2850e71 0x71c0d54b5d969a))))) (q (q (q (q (w 0xa1c02c41c78252 0x2604442824e96bf 0x106423e488580aa 0x1174201892a9303) (w 0x2d861a58b3e9257 0x14f429f833b10c1 0x13c11b84dd09be 0x1bf412a824d00a6)) (q (w 0x2d8e16c82870d26 0x13e0278239049d 0x2d960b782990335 0x13445b3c4d30011) (w 0x2dae471884a96d3 0x180c29a8b6d8ec2 0x8dc35d4b6f8abe 0xb7616e8b1896e3))) (q (q (w 0x195242fc14310bd 0x2d3c26d4b19846e 0x2dd61e2834496e7 0x280a5bbc3070575) (w 0x242c3944b4f969e 0x156c26d8b79937a 0x8cc508884a96f7 0x5244d14a1185f6)) (q (w 0x7dc09581a896fb 0x166c45f85c496ff 0x2e0616686ea917f 0x287611982d91439) (w 0x2e0e15e81db0585 0x1e125c2c0ed0581 0x1aec34e4b8780de 0x1d5c37e84da9713)))) (q (q (q (w 0x2e3619683749717 0xb8c5c7c3e30049 0x12842fd85f705c2 0xf8c2fb4b91938e) (w 0xb8c51e80251727 0xd844224b9585c2 0x282c2754b9786be 0x2e6e0a584dc9733)) (q (w 0x12225cec10d0241 0x21a44be4b9f87fe 0x18f43a84869937e 0xd0c19e886092fb) (w 0x52c0a180571743 0x14242ee4ba3883a 0x268c35a831c974b 0x26fa35ac149043e))) (q (q (w 0x26ce20b80551366 0x93a376c21f0dd9 0xb6412747378e6e 0x2ea614e85da974f) (w 0x52444e4bab88ce 0x46408982be975b 0xa340a48632975f 0x2ec617d825a8c67)) (q (w 0x2ece0a582d50499 0x22125dac2cd0bcd 0x23c42e24bb7851e 0x2ee619383ac91e3) (w 0xd7438e4bbb87e2 0xbb405a82bc977b 0x11225dfc60708fa 0xf342f24bc18942)))))) (q (q (q (q (q (w 0x3402a83449787 0x193a006c6bd0c7e 0xd743514bc58ad6 0x106443446a382b2) (w 0x154465897e978f 0x1a4c3ab896a9197 0x13fc2ee4bc9849e 0x9d417789849797)) (q (w 0x27064e08970930b 0x972576c2d715d9 0x8cc13a82f900e6 0x2f3e0e082c0979b) (w 0x25aa5e8c2d90639 0x2f425e9c48f162a 0x93412d817f82fe 0x1da4349869f0c76))) (q (q (w 0xbec11982750ec6 0xc241614bd585b2 0x85418c4bd78376 0x2f6e0dd82c297b3) (w 0x13d25eec61505d5 0xb540d64bdf82da 0x72c126412f825e 0xb540a241ad85aa)) (q (w 0x10642478434828b 0x2f8624785e88397 0x9325f1c1f10639 0x2f8a5f2c12d024e) (w 0x84c0bc4be383f6 0x2fa6108817897cf 0x181a5f5c2070459 0x13fc5b241018202)))) (q (q (q (w 0x2fb617f864496cb 0x18125f7c3070c25 0x14c12a4bf18ace 0x52c12a4bf385be) (w 0x233c5d642d585aa 0x1d5c42548cf8682 0x2fd60878088975b 0x228a5fbc6170c25)) (q (w 0x1544674b37966e 0x9425fcc417119f 0x21825fdc143046e 0x51e0a381418282) (w 0x7d60ab81f509d1 0x210c0c181cf0c55 0x1abc0a04ad595aa 0x7d456a414189ba))) (q (q (w 0xcaa0a3c1470282 0xcae455835f0762 0xec61a1833d10bd 0x18222f6c2d90bd9) (w 0x8cc46b46af85fe 0xa0447f485f84f6 0x3ac06948d78ec6 0x2b560f0822c91ff)) (q (w 0x2aa5fec3d50779 0x11ac0304bff88d6 0x2d365a687469803 0x2262601c3e30699) (w 0x2e8c4d64c0590ae 0x287613b8a1c9747 0x301e07c80ed057d 0x298616c827514c1))))) (q (q (q (q (w 0x1ef2599c3251665 0x9c25a3c7f9168e 0x3d40304c0994da 0x303613a825a9817) (w 0x8cc38e4c0f8466 0x1714443811c9823 0x305608b80869827 0x2afc3d64c17916a)) (q (w 0x306e29e899a9833 0x17ec2fb82e31211 0x41406e8a9e983b 0x1aea23fc47f08f6) (w 0x19ac31680bf0482 0x36c0ff86490ca6 0x181c1f88105006e 0x192635c847b1302))) (q (q (w 0x9254fc42515b5 0x110256dc3e501f2 0x4c1cf4c1f88c2 0x308e44f84e69843) (w 0x2fa61368be904d5 0x30963b4863b0639 0x1452226c5bd0899 0xa642ec4c278a52)) (q (w 0x1bd2615c5051853 0x1e824b2c14912ca 0x19dc0b04c2d859a 0xcd41ba4c2f8052) (w 0x2c4022808c86eb 0x8dc09f4c318166 0x30ce5538606827f 0x1a744394c35883e)))) (q (q (q (w 0xcc460148738d76 0x30e648586e0986f 0xd4261dc0d10911 0x1d644264c3d8662) (w 0x11a40324c3f90ea 0x105c4fd4c4188de 0x2106295884093f7 0x11d2621c53512cd)) (q (w 0x27042e14c4580b6 0x311e29784dc9383 0x170a624c0d10581 0x14a449a48bb9176) (w 0x9aa626c5591897 0xc720c6c271031a 0x149c2cc85ff058a 0x73e0e7831c8b33))) (q (q (w 0xa3c44280551259 0x24b6294883c910b 0x23da627c21f0645 0x114a47bc6df1186) (w 0x15412a4c5180da 0x31565be875698a7 0x4dc1614c579096 0x251620b894498b3)) (q (w 0x24e262dc29b0bb9 0x125c2f44c5d97aa 0x107c4b84c5f85b6 0xb64119824e98c3) (w 0x3196070831e98c7 0x542633c5430bed 0x4c60cf819d0262 0x1d762ad875d1379))))))) (q (q (q (q (q (q (w 0xbec0ac870909d1 0x31ae14985c498d3 0x882636c2ff0c0d 0x11b429d41cd839a) (w 0x31c62e9826a98df 0x1cba639c00500c1 0x4f441e472f8466 0x18140fd84e898eb)) (q (w 0x1aec37041fb8ae2 0x26364c6816098ef 0x88212fc23304bd 0x7ce18f832303e6) (w 0x9a2110c5351439 0x11ac222416782ce 0x2ba434a8a1498f3 0x1cda574c2770292))) (q (q (w 0x11344df4c7b85b2 0x1bb616686ec889b 0x31f602a8279049d 0x9a263fc2d10e6d) (w 0x1b9c4214c81860e 0x279613a89e48dcf 0x2c0a5fac04917e9 0xc9c5ba4b038416)) (q (w 0x516142814496eb 0x28424d9c2791365 0xa1435a4a1184ea 0x12b401084b08d6b) (w 0x1634017858e895b 0x14ce2998b9a8963 0x2dea2c6c2331365 0x84c018458f8a52)))) (q (q (q (w 0xb6429a8a269367 0xd42513c7fd0f1e 0x2dee1d083a307b6 0x184a641c2150b21) (w 0x2b3a642c30d0b0e 0x27f2567c6f5121e 0x16fc1b0835f0d4a 0x5e2643c4170e3a)) (q (w 0x322614c82c3026e 0x50c2ac812f0499 0x220c316868909d2 0x2bc4329802900e2) (w 0x1b8417782f705f2 0xd841af869910fa 0x16fc32686bb190e 0x9d411984171822))) (q (q (w 0x321e07a82ea825f 0x279a645c16b04d1 0xf4c20a4b0f961e 0x123c40243f587ea) (w 0x139c4074c8d8fce 0x324602480d2991f 0x12d2649c5350f8d 0xa143c344b5803e)) (q (w 0x1ccc3c34c9584ea 0x325e0a487888e67 0x1f1c3c482210f41 0x326e4be85e49933) (w 0x69a64ec2751329 0x159c6344c9f882e 0x328e49f8a809943 0xd7449ac5671269))))) (q (q (q (q (w 0x329e0198624994b 0x25ba654c3391885 0x1d8430549ed93da 0x24fc5da460b8d76) (w 0x145a656ca051957 0x20c0044caf8342 0x32ce02e804a9963 0x190c5f1812b1651)) (q (w 0xaac1e880dd0a56 0x2ed41698a97055a 0x238c166823b11da 0x1cfc42d87410d52) (w 0x24c2169c74b0c76 0x43c6484b2991c6 0x32d604282709923 0x32de1fe83330779))) (q (q (w 0x1152593c117164d 0x282e1ae88991416 0x135c65cc20d037d 0x15d429286131977) (w 0xbbc14089fc997b 0x32ee65d8524997f 0x2462660c49f0911 0x932384c55f0e12)) (q (w 0x1a6412d81830636 0x1be4381885b0cfe 0x9dc0ac814909be 0xc6e08c8a5e8307) (w 0x4a33fc045010d 0x13f41cf839b08de 0xa0416985c494bf 0x1eac0ac880e85a7)))) (q (q (q (w 0x331617d88309987 0x331e1f183e50891 0x332630989b304e1 0x18a431582370289) (w 0x333625f80309997 0x13a667c4d10011 0x7940a84cd1850e 0x335611a885499a7)) (q (w 0x9266bc0f30889 0x149266cc4a3093e 0xdac27a4cdb8a86 0x13740ea824c99bb) (w 0x16c63c4cdf8296 0x15dc2bc803099c3 0xb840da82ba99c7 0x339606a80250222))) (q (q (w 0x30720e7c1d5039d 0xb8451e41d58c2e 0x185c0ea896319cf 0x33ae170802499d3) (w 0x162c3094ced85c6 0xb4e17782d299df 0x18d62b386351339 0x267623485031469)) (q (w 0x33c614a82810ed9 0x11a4679c2990bb9 0xb8452d4cf58a12 0xa6c14c801299ef) (w 0xc74487824c99f3 0x33f63b1860699f7 0x288c60f80f5171d 0x16bc2d481ea971f)))))) (q (q (q (q (q (w 0x34060b7826c99ff 0x16ac30985810061 0x2f162b68bc49a07 0x2ba682c4170e39) (w 0x9a2683c01708e2 0xdc2684c175061a 0x140427a43f787ee 0x66c0ef822c9a17)) (q (w 0x87c2a94d0d833a 0x32be65782ba9a1f 0x16e42d881e30455 0x15f42bf80309a23) (w 0x101c08c88929a27 0x345610385b69127 0xc2590cb2104e1 0x34661818d17860a))) (q (q (w 0x337268dccb516d1 0x4ec52c4cdd8b12 0x112404d84409a3b 0x347e0b5826e8137) (w 0x1cf40304d21944a 0x5ac1384d23888e 0x349e2c18bf69a4b 0xab2694c0cf0061)) (q (w 0xb445da868b8d16 0xc40ba8cb49a57 0x346e0ba8d1a9a5b 0xb0c18d81db0381) (w 0x14a45bc4d2f8226 0x1e41524d319406 0x342e1b68d0a9a67 0x1fd205ec0b90179)))) (q (q (q (w 0x34d64da84330832 0x134453c8a7049d 0x28642444d378892 0x1a742264d39973e) (w 0x100c504444d8dc2 0xa140c24d3b88ba 0x14a45b941858292 0x43c024808c9a7b)) (q (w 0x350617180249a7f 0x304a6a1c2811825 0x351641788290512 0x1ecc3c0872f0ffd) (w 0x1cbe34e87410b86 0x142a6a2cd451065 0x4743fd4d4789a6 0x2d444144d498ffa))) (q (q (w 0x20526a5c82f106e 0x21d43a38d4d8b86 0x353e6a58a7309b6 0xad46a786210bf9) (w 0x17da6a7c4d70912 0xba46a74d518c42 0x20d26a7c4bd0672 0x1d1c2e188271692)) (q (w 0x354e37c88751186 0x181c6aac92509b5 0x16726acc8311aaf 0x240439685c315ee) (w 0x29fc30387630eca 0x2bde0f582191aa6 0x2bdc09e8d5309c5 0x29cc6ac8a7305da))))) (q (q (q (q (w 0xd2c0128d4b05da 0x12f419c84d71a8e 0xad42ff80c90572 0x206257bcd4f173e) (w 0x351e53982ed1aae 0xb418c861f1575 0x14a44b94abb805e 0x200441487f10f06)) (q (w 0x17fc55d8d47105e 0x12dc26b8489056a 0xce4174834f0726 0x2aee57b84bd000e) (w 0x351e40e835d0fb5 0x352e017822f03d5 0x8863cf82210f6d 0x1ed40c1c2330305))) (q (q (w 0x352a6a7c8210f3a 0x351c49a4d4b826a 0x20c440e88250ffa 0x35545a9493594e6) (w 0x205c53989351032 0xd2c6a58024926b 0x12dc26b89350a12 0x32415c84bd0672)) (q (w 0x134c5cf82b50bfe 0x18ca49acaf71576 0x2aee41a879f14fa 0x24042e18a77104d) (w 0x2bde30387630dfa 0x1e7c6a5c1491175 0x352c3ca4d53906a 0x2aec41b4d4b903e)))) (q (q (q (w 0x1d8c4808d4c9577 0x22cc3974d598c0e 0x221e4438a7e9167 0x356e41a88370b86) (w 0x230c4088bf1101d 0x2fc44928a769abb 0x2496413881f1066 0x29dc4194d5f9292)) (q (w 0xce426b85c3104e 0x1d8c37e89010bfe 0x12f46ad82ed0c0e 0xad42ff84d70672) (w 0x30e422a4d61973e 0x200c411835d14fe 0x1e5a61cc7e1106e 0x137c53b8d638292))) (q (q (w 0x20a44d388209acb 0x27346b287df1002 0x30e430387630dfa 0x16dc2e8826d00ce) (w 0xb417683190456 0x13dc2828503005e 0x33f437e8d649873 0x17fc09c8c389acb)) (q (w 0x101c26b8b9f056a 0x8c1ed84bd096e 0xce46b08503069a 0xc5a49ac935000e) (w 0x24d4017802d097a 0x1ef420b87ba926b 0x1fb4477877e9873 0x330e66187929ac3))))))))) (q (q (q (q (q (q (q (q (w 0x359e3f684170ff9 0x2bc05880ef00c5 0x1e5456187c29ad3 0x2ba61688ae89ad7) (w 0x20bc3cc87b10a5e 0x20a26b6c8250f8e 0x8d44974d6f823a 0x35c653984da925f)) (q (w 0x35c46b7cd6f105d 0x11126b9c90b1ae3 0x4f445d4d758726 0x208c4cf87e09aef) (w 0x2b743e5499f9006 0x35ee07480d29af3 0x1f343e18b6f0f8d 0xc5a6becd7915ba))) (q (q (w 0x36060168d7f805e 0x360e00180d30911 0x360a492c9251069 0xd4417481190042) (w 0x157c4074d83800e 0x361e57186049b0b 0x31a26c4cc6b0f3d 0x1fb43f4878d0ab6)) (q (w 0x21926c5c7eb0f4a 0x29fc0ac86f9113e 0x208c41588310f6e 0x36226c6c79f106e) (w 0x2a62443c837110e 0x221c30387631202 0x221e17684d7124a 0x20ac4188d430f6d)))) (q (q (q (w 0x9cc6bb81949533 0x181c3b189010b8a 0x249444385071532 0x1222443c4d705da) (w 0x171254cc5ff056a 0x2a644434d4399e2 0xc0c10383091226 0x20ba443c1190062)) (q (w 0x362653988290a52 0x181c3b186fd1ae1 0x14242818a991b1a 0xc2418184d3110e) (w 0x135c1cb81190062 0xbb419c82e9069e 0x221e6c18935000e 0x35ec0108d750699))) (q (q (w 0x1c0018d3901a6 0x221e26b802b110e 0x2a66131861f0bb5 0x282a6b8c45706e1) (w 0x1a8c3fe4a0b80de 0x1e643ed87b10efe 0x14ac2a94d75903a 0x1e0c50587b48aa7)) (q (w 0x20a44108801105e 0x221c0184d838fbe 0x2982443c9350232 0x249457b87b714fa) (w 0x235c3034a618672 0x249453088370f6a 0xc2417684d30672 0x24d408c80310606))))) (q (q (q (q (w 0x221c69c82b50bfe 0x1e7c53e8a1c94c3 0x28766a78d650f6e 0x355c4188c3f14fd) (w 0x14a46aa4a7f94e6 0x20dc414882f0c0e 0x28742828a7f94fe 0xbb419c8a6109a6)) (q (w 0x34e415a85ff0606 0x24d408c80310612 0xd3a443c4d7110e 0xd4a49ac383065a) (w 0x1cd250ec38f07b6 0xd4e1a78353000a 0x1cd63e586f50f39 0x20b2530c9151b0d))) (q (q (w 0x11642664af796de 0x2a66015802f1532 0x187261fca730bcd 0x28742db85030c1e) (w 0xac1a98207042a 0x170c6b98740943b 0xce46abc8151aab 0x35ce19880089acb)) (q (w 0xd4c6b284fd1392 0x363617484890056 0x36326bdc0471af5 0xba44438489143a) (w 0x363630785f6943b 0x117464880eb0bfd 0xe4c0178935099a 0x122450e8d8d06a6)))) (q (q (q (w 0x356a1a9c02b05d2 0xd746824a1d9ab2 0x46443583169ab3 0x1eca1a9c3531b1b) (w 0x35ca6c7c28904ea 0x221c2448d9181a2 0xd4e1a98d9385d2 0x226cac15910c9)) (q (w 0x36662448d9781a2 0x141c0a782e703d5 0xf6c2094d9b8b5e 0x304c3e34d9d871e) (w 0x34aa6cfc7c50f92 0x367c6a28da194e6 0x2d419c8a2b1b1e 0x1e2416c86b49a8b))) (q (q (w 0x2592539ca731b42 0x20a43ce8da18a52 0x28ac5398da38f96 0x35144e484ff1ada) (w 0xcc405a83390012 0xbb4103830d0b6e 0x18443078d9d0062 0x221c69c8111097a)) (q (w 0x16dc2e7861c94e7 0x159c4104d459b3a 0x14bc3194d6d9052 0x1f143e587c90f12) (w 0x1240444da595ba 0x288c6bd8d388113 0x367426685b70c3a 0xc5c10a8207005e)))))) (q (q (q (q (q (w 0x369e1a9811914e6 0x2253fc33914fd 0xd1c4548da9810a 0x369c53f4dab8706) (w 0x3292539ca7305da 0x1f743ff881f0a5e 0x3296413883314ff 0x181c3b189011499)) (q (w 0x84413682731032 0x173c30783170626 0x35ec0758b3d1922 0x29cc2ff8d390bee) (w 0xd4e1a9811905da 0x287617683391439 0xd4c4438d911a71 0x2936017831086a7))) (q (q (w 0x1dba398c2350e61 0x29ce61c87bd137e 0x36463e2852b0f8d 0x2fc41ae89cf1349) (w 0x209c3ee87ff103e 0x7ac0124bf1906a 0xab26d3c05d05ce 0x1e4a6d6c7c9046a)) (q (w 0x203c40887ab1b2a 0x2d1c3c74d959026 0x157c3e34b478f4e 0x8d46954daf8f86) (w 0xc41ff8c3a9a57 0x85454a8cba9b63 0x30f40118cba9b67 0x4646d98031080e)))) (q (q (q (w 0x14244594db585d2 0x17dc6d3813d029e 0x834176830d0c1e 0x207a459cce1040e) (w 0x20d457bc83315ee 0x22a445984cc9b4f 0xe4c1c18445008a 0xcc45a283b70012)) (q (w 0x46419c802f1b66 0x22ce44383531b6a 0x46418b811910d6 0xae424448b39166) (w 0x13f42ca4db58a4a 0x364c45945958a06 0x88611088309b27 0x111433f88a90999))) (q (q (w 0x2d141c9838319c2 0xc241818d731b6a 0xd4c443802f042a 0x35ce6c981191166) (w 0x224e5a288931b69 0x221c44983470011 0x22cc6b98db106a6 0x35ba1a9cd930232)) (q (w 0x221e48588e30bca 0x20ca449cd8912cd 0x22ce3f88801128a 0x1ffa6b9c23b16e5) (w 0x1d1c2e187ef136a 0x364e38088750c72 0x30f26bfcd7f0999 0x20b26dbc35307c2))))) (q (q (q (q (w 0x221a6dcc8331886 0x36e44a588879b12 0xc410385b71b73 0x12f4308860f0232) (w 0x20bc375879c9b77 0x36f63e587b51042 0x4d40f582c51126 0xd3428484fd09b2)) (q (w 0xc342db83310672 0x36ec018820d040e 0x183c30884bd1b3a 0xf8424583390232) (w 0xd4c6db84a119b2 0x345610a8d149127 0xd4c6db84a11439 0x140c50f4a1d9126))) (q (q (w 0x36761a983e1143a 0xc46ce8a990625 0xf8459584b708ba 0x224c6db84a10876) (w 0x35fc50e811906a6 0xc2189c8930232 0x21743ce48939b66 0x1f2c3da88211066)) (q (w 0x2876025800890bb 0x1f0254cc2c71b79 0x325c45d4d7f95ba 0x12046d98d8c9b3b) (w 0x203a189c31306a6 0x20ba5a0c7d51682 0x1f7c40088211132 0x1bc3b748999052)))) (q (q (q (w 0x105c4004d8d8f7a 0x36442f24db78fe2 0x2b743e64d9191da 0x36f64ac83529b77) (w 0x14946dfc3b90061 0xc2c184886a9b83 0xb026e2c3131b87 0x357c6ad4dc79b2e)) (q (w 0x338c1dc85249abf 0x357c0db8dc98062 0x28726afc2ed060a 0x357c47e4dcb89ae) (w 0xc4c19c861d1a2a 0x37146de8cd90942 0xf841a684f9071e 0x133c6dc48fd86a6))) (q (q (w 0x128447e83390a1a 0x23f61a98dbd0916 0x2bda6afc5070699 0x1284176881914c2) (w 0x20c44fc883694c3 0xd342808a6093f3 0x37141f088fd1abe 0x23f619883531b7a)) (q (w 0x2514413811d1059 0x1faa530cd931a92 0x364c53087ed023a 0x2bde2f2881694c3) (w 0x364e2e1874111c6 0x1ff25e7c303179d 0x81c0f54d619ac2 0x140c1a64db9841a))))))) (q (q (q (q (q (q (w 0x37164b38d4e9b7b 0x1d846c38967106d 0x221e6c482ed110e 0x362444383071b89) (w 0xd34250850909fa 0xc4c245833906a2 0xd4c1f088fd1b7a 0x21ae185886a910f)) (q (w 0x149410a84070b29 0x8844f78d868b2b 0xc0c01842219a9e 0xb1468c822092cf) (w 0x16541dc84850582 0x142427e81b71b86 0xd441a684a119b2 0xc4c24582ed0672))) (q (q (w 0xd4c1f088fd1b7a 0x2092110c331110e 0x206a189c81d0ace 0xc4e189855f0ab6) (w 0xd4e2f4896f1465 0x12160e184f1042d 0x12f406980030062 0x8c66085af097e)) (q (w 0xd341a786130042 0x165627c857b168a 0x85a069c9c901a5 0x4e42c186130b5e) (w 0x12f426c813b0062 0x16561108595097e 0x1ed414182ef10b9 0xa0e3e588330f3a)))) (q (q (q (w 0x2492412c4a112b1 0x21763e487b30602 0x2592443c2f50f89 0x209c3cd88330a5e) (w 0x2a1c26d479b8f92 0x249653b87c491fb 0x20a43da8567109d 0x2492519c7cb1042)) (q (w 0x2042180c8fd0602 0x180c6b6892594ee 0x1d0439f890b1186 0x181a543cca50b86) (w 0x242c4618a330602 0x21742e187410e7e 0x2a1c25b80311a4a 0x32440898da509f6))) (q (q (w 0xd3c6ad80211982 0xc0619c8b45069a 0x21760188b1f0011 0x28ce25b84bb0e76) (w 0x88418085071b49 0x5d413843018b2a 0x2a1e51c85fe8b2b 0x32961808825069a)) (q (w 0x35ea6b6c9c914f1 0x34e459e8da58226 0x29e427c89c89b8b 0xd4417484890042) (w 0x209465283931b8a 0xbbc3da43018602 0xac615782b1059a 0x1f7a652ca2b0f82))))) (q (q (q (q (w 0x3736400882112e2 0x170c3a086a91949 0x2d46488271102a 0x8401181a11606) (w 0x2d141a685250912 0x329611083010aea 0x17c02e82a510b9 0x21760108351088a)) (q (w 0x12241058c9104e1 0x373e17480310a4a 0x35ec24485231b35 0x366e1a58445004a) (w 0x12f426b885d1b9e 0x184c65283930a0e 0x88418084bf0aea 0x374602e800890bb))) (q (q (w 0x374e0108351088a 0x1aa451582b11b39 0x20543aa85c70e82 0x149424481a1016a) (w 0x30c46cd833905d2 0x135c6e98b9d0542 0x21741c984b9072e 0x15d43098ca50a0e)) (q (w 0xac61108301097e 0xc2399c9950e65 0x336425f8481152a 0xac425e857512b2) (w 0x369424442b18602 0x2656042874c90bb 0x37440124ca588ba 0x2b746ce87c89b37)))) (q (q (q (w 0x226cec2b10672 0x34ce13882691a66 0x111401782271a89 0xc6718525037e) (w 0x122442e8b2314f2 0x8401183d5069e 0xc046ce8d5f0a0e 0x8946e043d58562)) (q (w 0x187467185b703ae 0x33408b804a8c3b 0xe3c30e84d70012 0x256421f8cd9069a) (w 0xac418083d507c2 0xe3e02280088563 0x15d45fb43d588ba 0x2fde17d87a08c3b))) (q (q (w 0x884158861d1afd 0x2a1c6af43018602 0xac615888250602 0x1112180c6230c25) (w 0x35926a2cd391b4a 0xa5c0444d9d8562 0x2260b5826904e2 0x1f026d2cbb50f89)) (q (w 0x20fc5da4dc185ea 0x2240184dd389b6 0xac4267850c9bab 0x24c440e4dd79b3a) (w 0x23b43e34dd98f86 0x170c3a088e30e86 0x376e2c38a948e87 0x88443685870601)))))) (q (q (q (q (q (w 0x6fa6eec2b11b3a 0x13346efc525005e 0x29e4001845d14de 0x8c2448b231922) (w 0x25641a882e90042 0x378e26b83d49bc3 0x24343a0890b13f1 0x12c03d8cf10b8a)) (q (w 0x2a540048dab0aae 0x3364240848309ae 0x378419c8de3088a 0x12dc01883930706) (w 0x180c4fc4dab899e 0x1d0439f890b1186 0x37746d58da69bc7 0xac46ce84cf0a16))) (q (q (w 0x1f0c53887ac9b57 0x1ec453887c69bcb 0x27e46f2cde50abe 0x1cfc6f1890b1186) (w 0x122c3a149f98e82 0x1d0e6d38817088a 0xee43a1843f10b9 0x37746f08dab099a)) (q (w 0x133c28583930706 0x27e23a1c2b11b3a 0x1d0c08b85c3031a 0x375c2678ddd1b4e) (w 0x367415882210672 0x8c426984848e87 0xc401185010b16 0xd32242c351069e)))) (q (q (q (w 0x17fc59e83931472 0x12f450c885d090a 0x1d0c41282b10442 0x20941588d50890b) (w 0x1faa242c4850e86 0x16343c049f99826 0x8406984889b3b 0xe4c6e2835105d2)) (q (w 0x209415884850a16 0x121626780d38e86 0x29cc11d82ef0551 0x1b7c3a086a90f56) (w 0x2ac40a85c30e7e 0x17fc0d082c50242 0xc42c385251b9e 0x378405a84bd0972))) (q (q (w 0x84244885d1922 0x29ce412835105d2 0x1d043488cf1049d 0x246708cf10b9a) (w 0x93c348872e9b4f 0x246c78ce105de 0x28ac6d387c90f66 0x12e426b838f031a)) (q (w 0x17dc162804d0c42 0xe0c53985ff167a 0x142c2868393072e 0x20941588221090a) (w 0xe3a069c0d30e86 0x6360c6838389ae 0x17dc31084bf01a5 0x34e3a188250562))))) (q (q (q (q (w 0xac63d5823b0d75 0x203a242c2ef0f49 0x1f3a397c81110ca 0x1d0e3f487e312e2) (w 0x29ce3d189710f59 0x1ef43d382ef168d 0x36ae15080a89b4f 0x1eb43d78c050f4d)) (q (w 0x6aa6e7c7a30f62 0x7e615782ad03f2 0x1f9c3fb88ef0ef1 0x1e4c6278812855f) (w 0x313e66a87c091df 0x26fe3fc89bf0ef5 0x375e40789330fa9 0x28626eec1050181))) (q (q (w 0x1f026f1c489097a 0x37943014de7940a 0x2bf657e87f29bcb 0x1f326f4c2f50f85) (w 0x1240044ab7956e 0x37b658587c49bd7 0xdca6f7cb0b0f8d 0x159c40743738806)) (q (w 0x230c6f8c6031022 0xbd43dc4df38e7e 0x159c46089329beb 0x9a404c82709183) (w 0x2b165628a049bef 0x23b2517c159145d 0x2d6c3c94ca39946 0x231c37a4b5b902e)))) (q (q (q (w 0x37e63ce88c78292 0x14243e08b5b1025 0x2d6e069834f0a06 0x1dbc3d08a0b0f89) (w 0x161c0184a0b8f7a 0x1f0c50587c69bf7 0x12f44684a0b8f72 0x37f630c8613097e)) (q (w 0x1e626ffc5351ba5 0x24f26ffcdff118e 0x1f1c47d82d9050a 0x1346ff8789192e) (w 0xe4c6fe8339088a 0x1bd43ca493d8a12 0x310c37a87989bff 0x38064b587570d26))) (q (q (w 0x1f1c649894d11f5 0x24f42458e01192e 0x8845ad8dfd0672 0x1f2a49ec0d30a12) (w 0xce4284893d1bf2 0x173c309493d81a6 0x11144e48587129b 0x12f442e8a790062)) (q (w 0x841f08cc1097e 0x2ba26fccb45069a 0x24f46fc4ae98a6a 0x24f611080d316b6) (w 0x18544e389590bed 0x13b44a64b5b81a6 0xd3c1f0885d088a 0x24f427e8b45069a)))))))) (q (q (q (q (q (q (q (w 0x13b6069822116b6 0x1ebc40d86eb0f2d 0x28640168d7a927b 0x1ff24a6c85d1a72) (w 0x2b0c3c34a199a8e 0x37846b64ac38f62 0xba44ac84ed0912 0xe4c1a88021126a)) (q (w 0x34c1a784fd0a06 0x1e7c57487b685d3 0x24d63e688371062 0x31a2574c17504d1) (w 0x13b46be4b5b8abe 0x11126b6c0d30a12 0x6fc2924d7b90ba 0xc6ef89c8837f))) (q (q (w 0x2c8c5378a79099a 0xf846bd84610912 0x2d141a680210046 0x34c17484ed1ada) (w 0x132601784c894df 0x27240178577037d 0x2c8c53c84cd0006 0xf846bd84610912)) (q (w 0x36f45a280210046 0xba42768a6f0a06 0x156c69841bf81a6 0x2b746f68def0f12) (w 0x9ac6488cc08aef 0x29be5a280210442 0x1e8416c82fb0d69 0x37bc3c487cb1926)))) (q (q (q (w 0xce4537893515ba 0xd341f08d7b0baa 0x13f427b84ff168a 0x13b406982e9037e) (w 0x135c08b8be8837f 0x1e82174ca33099a 0x24d63c487c30306 0x21741ff82e915ba)) (q (w 0x2cf46a2850909fa 0x174451c8351069a 0x20942fb85ff0b9e 0xce406984ed037e) (w 0x373c3d940d38442 0xa4e149890c837f 0x1e343f58ca10f49 0x32843d342e98fd2))) (q (q (w 0x13b63fc878f0ff6 0xa4a412c1fb0c89 0x268453b4a338ace 0x1f7c46085c29343) (w 0x20dc41088011052 0x6f416148c19066 0x29be53987a6837b 0x1eb2529c2d914a5)) (q (w 0x33143d84c9185f6 0x33160a4879c9927 0x1eda0c4c189042d 0x1e1a6b6c79f0306) (w 0x35f611987b11406 0x23ce4d8855b11e5 0x34c69c80d116cd 0x1ebc0a4885e9bbf))))) (q (q (q (q (w 0x377a6f0c8270f2e 0xbec3d74ddf899e 0x37be5728d989bdb 0x26844194df981a6) (w 0x304c3be4dfd904e 0x23246b089f9110a 0x1ffa442c5c50e82 0x22143f787b31b3a)) (q (w 0x375469f8d8f0156 0x94090834b00c6 0xaec1628d6505c2 0x12e425e80310372) (w 0x14342858393072e 0xc6ef82210672 0x378c06480cf1bf2 0x26846f040ab81a6))) (q (q (w 0x89410b81711a9e 0x6e415d82c505d6 0x32419c886d0b06 0x349c01848859bc6) (w 0x377c11084bd110a 0x34c6f180cf1bf2 0x89c10b48858156 0xc42c181b902ca)) (q (w 0x33c0558885097a 0x37e406982211bc6 0x221618986028157 0x27e60558d511ac9) (w 0x377c55d8df31a99 0x268441b4abb8156 0x14bc4084d659056 0xbaa6f9c5e71b3b)))) (q (q (q (w 0x2b942448e018192 0x2aec6af802301a6 0x242c4924e0393f2 0x209a492c5c30e82) (w 0x356c460892514fe 0xaec0dc8031096e 0xce455d85071c06 0x377c0558df90442)) (q (w 0x34c5728b2313f2 0x5242b387969183 0x20544ef88bb1a96 0x377c05583391aa6) (w 0x2f8c01f898c924b 0x241c1ab89711106 0x1334401899f07d2 0x1d1c43e87e11046))) (q (q (w 0x1d2c31d873f0dbe 0x59410b499f8b8a 0x20d4144899e94ff 0x150417f86e6933f) (w 0x180c0ff880f0ace 0x23d445d84db03a6 0x1d0439f890b1186 0x30bc31a46e78b86)) (q (w 0x2fc417e82ff05f6 0x267c3738827103e 0x29fc01883e9096e 0xb1415b85a70b5e) (w 0xd3c1e085ff172a 0x24940be85071abe 0x122459188c10bc2 0x34c110833915ca)))))) (q (q (q (q (q (w 0x377c0558df9024a 0x36c2055c9f90b2e 0x49625f80d117ae 0x36642d3c487141d) (w 0x1b9e069822109ae 0x4ec15d40ab8156 0x34c1108ae51b32 0x299c6de48c18dce)) (q (w 0x230457284890192 0x23d637380d30156 0x1bf44718c3f1add 0xc4c30187630ec2) (w 0x134c19c88f51aca 0x230437382c51bde 0x18642d548f581a6 0x267e533834c924b))) (q (q (w 0x37dc6a78b8b187d 0xe4c28484451816 0x36241628339133e 0x267c5338350933f) (w 0x12f40188139124a 0x8846f784d311ea 0x3245918c3b0156 0x23043738ae50912)) (q (w 0x14a450c48f581a6 0x1bf44e689a509b6 0x267e18986030ec6 0x200c418835d1899) (w 0x2044407899f0fc2 0x1eba4cfc3390696 0x2bc427482590a52 0x273432a84db1ac2)))) (q (q (q (w 0x1d8c37e86d90dc6 0x362c27684170c06 0x2bc4078d6d0626 0xd3c03183970a12) (w 0x9419c808d133e 0x9d418e406385c2 0x23ca046c7b11926 0x1da431d808d0a52)) (q (w 0x206440883130c06 0x12dc01882170432 0x4e4258826900c6 0x174430d800909a6) (w 0x23d42fb86150b9e 0x122459180c9056e 0x34c1108ae51876 0x230416286e70156))) (q (q (w 0x2366c7890c80c7 0x16da055c9390f5d 0x25c212cc3f9080e 0x206c3fd834f882e) (w 0x5ac10b44ed8fd6 0x2ac4d88c928dcf 0x8140f5481b8c0e 0x23d6037825e9183)) (q (w 0x33aa276c4ed0fb1 0x1e324cfc5ff0692 0xa9413549f98292 0x180c2b380aa941f) (w 0x1fac5fc877c9433 0x2aee3ec87970ff6 0x164a5f8cdd70fed 0x12ec0184c2f880e))))) (q (q (q (q (w 0xcc40314c3f896e 0x31360da82c280c7 0x33ae2418b8319b1 0x88406983e106a2) (w 0x205a031c33100c6 0x34e3a088e306a6 0x2302110c2e11119 0x33bc018488d8416)) (q (w 0x1f02460c4bd097e 0x1e8a6a5c8171946 0x1ee43c587d7145e 0x356e6b186369aa7) (w 0x2bda2bbc5771b75 0x1faa57bc8750eb2 0x2cda6afc78d1a62 0x1f1c3bf81490516))) (q (q (w 0x287a6b0c799105e 0x36742f24d6387c2 0x1e340ac87a49acb 0x1fe44e987a69adf) (w 0x5c6d54d8b8f1e 0x375e17a8ab69b57 0x209a446c88d02f1 0xbaa4d2c81f134a)) (q (w 0x8c25a4ddf83ca 0x11246008440896b 0x18126f7ccd91803 0x85c69449419282) (w 0x120c15e4d298586 0x37e61df8c3a9bef 0x1812701ccd9173d 0x157c6484e058626)))) (q (q (q (w 0x324e30386031926 0x381e16882350555 0x343a704c0790011 0x1c4c3b24d0f859a) (w 0x40c01d88469c17 0xee11d8731193a 0x295a706c0e50931 0x383e220844908d6)) (q (w 0xc7a708c2d704a9 0x193c325810105ae 0x73c2a087150e32 0x337c11c8146839f) (w 0x193c38a85410032 0xbfc0e74019851a 0x1a44149856f0032 0x1d2c31d873f1186))) (q (q (w 0x1d1c43e867d03ea 0x137c19e8633079e 0xa342e287411216 0x25dc12840198292) (w 0x1c643258057027e 0x4fe14685410e2a 0x3941f78ac91771 0x264444a83cd03a2)) (q (w 0x1bf44f68c4714ee 0x1d8438788e30ec6 0x28cc3c941478c06 0x14f426d41cf901e) (w 0x73c40842938686 0x150662f8bec839f 0x1c5619c89d900c5 0x136a38cc3b707cd))))))) (q (q (q (q (q (q (w 0x238c485853d1786 0xb6c63285e8912b 0x1d2c31d874111c6 0x276626a800892ef) (w 0x136a4f6c1b70049 0xd0c4598a3387a2 0x15c427448b38fe2 0x22542a04ac982ae)) (q (w 0x181c00c854191c6 0x1cfc4618513124e 0x1d1c43e8ac90e82 0xaec06489ec9787) (w 0x2c7400c49ed857a 0x1d0448585131786 0x73c3f38c6b0b2e 0x137c19e813e8033))) (q (q (w 0x4fe662893b19be 0x350200cc0190f25 0xf9a5e1c9ed19ee 0xf9a5f6c3b70822) (w 0x150c1db8411094a 0x31ae1f584e698cb 0x1f0200cc019101d 0x384e4718d4191da)) (q (w 0x10441a5849f07cd 0xaea208c545076e 0x33642f481b7058a 0x38c12a45458916) (w 0x18ac16d85e90292 0x238c4858895163a 0xbfc42188170d22 0x15bc2b888c30c0e)))) (q (q (q (w 0xa244ef87410e7e 0x11222b8c79312a2 0x151416c8255009a 0x1a44461860705da) (w 0x17143a0873f11c6 0x2b743e18149051a 0x18c2b887951042 0x1e222a2c1cf0032)) (q (w 0x315c4104b1d8c66 0x151429385710f2a 0x941708d7e8a8b 0x18c2ff844901ea) (w 0x10442a284a10a86 0x205428881cf0032 0x15bc1b084e68033 0x15160dd8030839f))) (q (q (w 0x12dc161856f8976 0x273c4d2457181a2 0x209c2b381470c06 0xea44b54147903e) (w 0x269616687c08753 0x141c3ea4e158bce 0x14fc2a04e178032 0x230c4bd81fb0c0e)) (q (w 0x1d1c39f890b10fa 0x1f9c38585c30e82 0x150640b880f1c2e 0x205270bc16b0061) (w 0x30ec4ec45418a82 0x45c65982ea9c33 0xaf42648cd91b62 0x2406885711706))))) (q (q (q (q (w 0x135430382ed09ae 0x352a2b8c9150a82 0x13540c64cb38916 0x29d438a8cb30892) (w 0x1d04485860705da 0x15c42a080190b86 0x180a00cc815122a 0x203c0c6c915160e)) (q (w 0x3840f945418032 0x15040a3883281c3 0x1f0200cc4770032 0x8d43de4147846a) (w 0x150654087c083e7 0x170c2b8c73f1186 0x32ce12586d68e2b 0x352e17081b70581))) (q (q (w 0x170c39f88c30a82 0x17f22a0c8670906 0x16b42fb45fd99da 0xbb45e183b707ce) (w 0x230c2a180630c0e 0x1c542a085c30e7e 0x203c0c688150032 0x10bc35d4019902a)) (q (w 0x2a52217c90b0d22 0x23522a0ca5d0af2 0xa360a4828d085e 0x285c0758d390891) (w 0x258c63385f71212 0x6c415d45798942 0x2336466893a8e2b 0xaf270dc2350c79)))) (q (q (q (w 0x10bc3834e1d841a 0x8cc0a482771596 0x6600c88189597 0x1aec12182410c49) (w 0xcaa215c33d0856 0x1b24215862514ee 0x242c14984970c86 0xcae35d82410486)) (q (w 0x10ae2db8b170a49 0x381a58bc03900b1 0x71c01c81f91bba 0xb44451824f0286) (w 0x2dbc4004ddd846a 0x2dbc4094e1f8ffa 0x388600c880f102e 0x126a711c27b1315))) (q (q (w 0x137a24dc01d0de6 0x388440c46f38496 0x1dfc14a890c9c43 0x230c6f342958626) (w 0x2b9a712c5c50e7e 0x188443384a703ca 0x3892713c0191c42 0x129c5734e2584e6)) (q (w 0x38a600c8e210c42 0x2a6e3e38a9b0b85 0x215c48c4e2b9b0a 0x28143e1485782a6) (w 0x245454d8e2b10ae 0x379a42bc011032a 0x171439f88c31c56 0xb840f0885704e6)))))) (q (q (q (q (q (w 0x14344338e271c52 0x215e71080190a16 0x1e8248ac5490bfd 0x17ea4a1ca051286) (w 0x215c71080190c42 0x389e1db8cec9bcf 0x18842fb86511535 0x379c42b8e210032)) (q (w 0x37a66f489489c53 0x3882712c55f1c49 0x6431088570bee 0x24647128a4290af) (w 0x1d1c396887d0b3a 0x31d42e1855f0022 0x37a400c850b0a1a 0x38a442b85270ca2))) (q (q (w 0x388242bce211bce 0x129c2fd4a438bf2 0x38843108a430a92 0x12942fb4a438032) (w 0x71c4f24c7599da 0x18bc33b868902c2 0xaac021812b03ee 0x246448d83291b5a)) (q (w 0x1a4c4e686550d52 0x8d450287630ec2 0x7de2af87c905ea 0x18840fb865118e9) (w 0x207c4168a43058a 0x14340be851310ae 0x20420fbce210032 0x7dc0c643298a52)))) (q (q (q (w 0x1f020c6c815101e 0x105c1768aaf1786 0x5ea0fbc7f71b0e 0x65209bc20b026e) (w 0x54c10c86fd10b2 0x221431a88f30ec6 0x33b42fc48578a52 0x2140464859894a)) (q (w 0x120c26b80090096 0x13540c684a700ca 0x188442c8a9b0abe 0x23600c8e210942) (w 0x129425081f70fcd 0x170c39f88c30e82 0x35447108019011a 0x23640780191c42))) (q (q (w 0x170c39f88c316a5 0x23600c808d1026 0x52c1e383eb0da5 0x137426d859b1236) (w 0x1d1c485872d10fa 0x170c0fbc55f0e82 0xf1c00c8812878f 0x234293854901b2)) (q (w 0x6428583771c42 0xa0417c89fc878f 0x193c0b083630472 0x1b3c33886c10c4a) (w 0x7c41f5840b064a 0x166c48d89190286 0x6c26e84db0b3a 0x242c396887d10b6))))) (q (q (q (q (w 0x1d043a3873f03ee 0x149c0be82950b86 0xddc04683c70626 0x64285818d0a1a) (w 0xec426d4019901e 0x19442fd401b89ba 0x6362a484a7011b 0x47a00cc0191029)) (q (w 0x2a841d6411f81fe 0xa5602883b083ef 0x167200cc0191031 0x1cb42b184e903e2) (w 0x17c63c41f190fa 0xf1e0dd886c86c7 0x22338c3b71979 0x21ac30946c180f6))) (q (q (w 0x16b430946cf8b56 0x941db87191b6a 0x1f02369c0630aea 0xcae20b880f0656) (w 0xa0c2e28e130e81 0xcac11d81c890d7 0x1d2443587c10f56 0x1fdc39f86df0d52)) (q (w 0xa0c2e2874111c6 0x27f6338802490d7 0x290e2408ddb0061 0x14941dc888b0b4d) (w 0x6454dc575036e 0x33fc0d9886c9543 0x2a8417384d7029e 0x36e40184b538032)))) (q (q (q (w 0x2d4c25e8613097e 0x15d426b814f05ce 0x26a25a9c0191542 0x184c25f88930902) (w 0x2a845a98617097a 0x37da449c0190aea 0x184a5a9c0190c1e 0x2d4c3674bc39116)) (q (w 0x2d4e00c857514d2 0x12f430785450585 0x12f45e18019097e 0x15d45a986d30192) (w 0x17f22a2c8930032 0x151430b8c6510ce 0x224c28880630032 0x17f64b582828a8b))) (q (q (w 0x32ec2928b031a66 0x642ba8025076e 0x238c449854509aa 0x2c0e24589510e82) (w 0x4546e4830d0bf9 0x238c0048cb90096 0x122c26a89510e82 0x2bc439987ba8bfb)) (q (w 0x34cc03382831456 0xc4292820b0096 0x12e425f84810fee 0x3b407b85fd097a) (w 0xa242ba80091606 0x135439f86df10b6 0x25443a086911126 0x17f626b80190a8a)))))))))) (q (q (q (q (q (w 0x179c35d853f1bb9 0x1aa434888e3059a 0x22cc09f47338f82 0x90439987f10f3a) (w 0x1c7c33386830c52 0x13ac1f9857306be 0x54c3e08dff09d2 0x242c2898477042e)) (q (w 0x7b43a3887d0d22 0xa244a887410fee 0x12e430780310a46 0x31c25e8489097e) (w 0x1d3406c86010066 0x13542ba85970b5e 0x224c0318bed004a 0x6428885450bfa))) (q (q (w 0x2a5c4358d6e827f 0xc343e087ab1bfe 0x184c25f82ed0062 0x11dc09f84b9097a) (w 0x216c14480190aea 0x1d0434885450e7e 0x219c4d4413f92a2 0x4fe00c8893027e)) (q (w 0x151653483c70575 0x1b4c06483c70585 0x1b3c54d860f0a8a 0x18721e3c0190aea) (w 0xf1e00c83c71b86 0x1516410834f0fe1 0x179c29f832b0fcd 0x15144b587c1059a)))) (q (q (q (w 0x1b7c3ea84b90fee 0x1d0439f874911c6 0x6423b86170b86 0xcae1e3813f0a0e) (w 0x10ac20981b30ce1 0x12fc01882270b6e 0xf1c09f8507097a 0x4fe00c85750656)) (q (w 0x129411484130b6d 0x8c4fe432b90ce 0x4943a743c78042 0x4fc00c8aa119b2) (w 0x120c0db82c28a8b 0x4944ec45fd99b2 0x4fc30784d70bfa 0x290c66c41258032))) (q (q (w 0x33fa2fec4bf097a 0x11ac091461d8366 0x31c02e844301f6 0x2430e802501f7) (w 0x17f426a80310822 0x12f425f84d7029e 0xb9c09f80630a0e 0x19c600c8617024a)) (q (w 0x16bc30e81b30311 0x16be02e84488313 0xc40048189004a 0x135c2fe84d50e32) (w 0x144425e84bf0c1e 0x16b409282e70ce2 0x18c00c85750c2e 0x89c0184125827e))))) (q (q (q (w 0x144420985b70313 0x15d46dc86128b5b 0x3ec4fe461d85ce 0xb9c26a80090c3a) (w 0x141c01884d7029e 0xf1c2ba80630b5a 0x4942fe84bf097a 0x15e42a28019027e)) (q (w 0xc207dc13f024a 0x2dac3a04125990a 0x50c19f8860827f 0x8d466f84210846) (w 0x200441e84db0512 0x4fc3e587df1b9a 0x1cfc48586910dbe 0xa0a1e3c5c30e82))) (q (w 0x141c58e8bb5024a 0x238c25e84bf078e 0x150c29385c30e82 0x36400c85a90972) (w 0x1e3c0fb14ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224854557343762),(6,117268608732015344549535753),(12,1144050660432199899),(13,1603340846676279314),(14,224855228514332),(20,222656339492894),(26,188022326992915),(29,6369444169503699293313738526351399),(39,1387141674337247251),(49,129758010237125),(58,23576045938027306682605586),(68,64684541936385620895318171),(70,9445872506752915439803),(73,153933574250518),(77,990909029164458135),(80,977382834300985491),(85,1720503712730833002),(94,27505866598602031528951835),(105,1697995613688774748),(112,6491123774565774360724352868352029),(125,614091105974102074569623560313),(128,210015244001311),(131,10330460438842279403528),(142,195720653922372),(143,1297054836503805975),(146,9445881512850712092830),(151,508963388580864055),(152,8560118009301235474568),(153,1400997),(155,126456052408487),(159,25301065836),(160,107598382784731776127565842),(162,169328146489385),(163,1523763),(170,1612349146650714147),(179,855785096552456355),(185,1040435979809480854),(191,96718677534442727338729509),(193,56629412683817),(194,162730472685576),(196,1085480771773603998),(198,9445872506752915431611),(209,104576031414278396456689707),(211,486439342995816521),(214,11807303349947962114093),(222,1058450378587398298),(223,614090803668837666171980791862),(226,1342104578082299938),(227,1342130966160039973),(228,114859537981652103437107245),(229,1531292598890307604),(230,11216124833512066236456),(231,1612358492499927119),(234,1148557009375428795),(236,1153058407294771353),(248,1914091971288031279),(249,117660227125299),(250,108209781791902498289950756),(251,27203708975719462916603922),(252,6369414459848786694579663816376346),(253,1720571878760570927),(256,126941269622481847776002086),(257,16107577515),(272,9334908288042316177562),(300,1153054011597381808),(303,1396146674501730326),(321,76171477256712379035877500),(326,66526158143529),(329,195721459048525),(330,382843903960907797),(343,1531341535278465092),(344,229260388876347),(359,1387159816480686109),(361,563016481458577463),(362,169328549142548),(366,25502392365),(371,16912982202),(372,70730646904592900950057044),(384,9408974521053518610622),(393,1080992568865448047),(394,131957302050973),(397,12617998495),(404,15704399981),(405,42540427911506070535218066239725830313),(423,1540287703248707657),(425,1711496513744511068),(427,188022327418947),(433,990909029500035225),(441,126457260597442),(442,126458200178887),(449,129205636620437),(455,106663500767381),(468,8389599324),(472,382843903960907794),(483,614091105937199577572943806585),(490,7969961822627082551445),(506,16107839691),(507,963885232645791938),(514,1076469725167837367),(520,8892389109851255054537),(525,213860716535842),(526,186923151433747),(533,5192893617573557370555400063418538),(535,1878047777616183332),(550,125731495293176623191605273),(575,7017939052736485233372188291481618),(578,954863182198333499),(588,3431499767861028945948),(589,4575211414528438140956),(598,138553297944788),(600,1144046262788374758),(602,138553297895597),(610,17047437526),(612,17047404719),(630,103371791689222866775638122),(664,195720251088973),(665,23891632173),(669,1121528813870317752),(672,8892389100502855819420),(676,139104127639708),(680,138554573168874),(681,4612194985665601437744),(695,8670956121173209342123),(696,25301565567),(699,1144046262452437160),(700,1153060609002791125),(710,391859900852396057),(711,572019282264227881),(714,1040435979809579158),(716,792358097817810361451045961784),(721,1148557009912471767),(723,1058466322579964091),(725,1153061708514156719),(727,990909029164490899),(735,28991701042),(740,544986138151419923),(741,25233924151),(758,208915598770268),(762,414381199202000932),(773,572017631319015474),(786,213859441066002),(787,486435494503677977),(788,216058464321554),(789,216059135492124),(790,218257487577106),(791,222655534088210),(792,220457182003228),(793,8121057321),(794,69826169856038),(795,414377900465750052),(796,3514709),(797,3547457),(798,27716632626),(800,3252489),(801,213310356422684),(802,2878034374362090684444),(803,217708402933788),(804,69293757475227655877804570514475728917),(805,222656205258780),(806,28454830130),(807,213860246470686),(808,1139541013624758459),(809,217708537167902),(810,28253503538),(811,28723265586),(813,222854595620511116751668420626),(815,3252503),(816,3187055),(817,3449113),(818,3514649),(819,3219739),(823,3514711),(826,3252519),(829,3449129),(830,3481897),(831,819742003801809045),(832,3186987),(833,3219755),(835,17614096474918247351157474233877225490),(837,14056698240332883968026),(840,3416373),(841,3449141),(842,2924853),(844,3547445),(845,2924855),(847,3449143),(849,3800421132487614603289),(850,3547447),(851,3383611),(852,3416379),(853,3088699),(854,3383643),(855,210015244632095),(856,1400653572999675952),(858,508966135682007081),(859,486435494503718932),(860,3416411),(861,27985068082),(864,968380583385440407),(865,3252551),(866,30830486416546752907984914),(867,3481929),(868,3187019),(869,3219787),(872,3318097),(875,544982289659494420),(876,3449173),(878,414381199201959986),(879,3383639),(881,3449175),(883,71938096854073946102120617),(885,4169428064409286533161),(886,11806479219253901189161),(887,8518876980510760177323818441203762),(888,191869879681052),(889,195717633564693),(890,20670013481),(891,1121523314298650777),(893,544983389372350514),(894,3449189),(895,589329584920751820728394309790),(898,3023207),(900,572019281995743270),(901,69825901224009),(902,3383659),(903,3416427),(905,3481963),(906,855787295844196525),(907,1121523315104096440),(909,37480832969676653955743772),(910,47834259308594),(913,8670956121723435049160),(918,3481969),(919,1612417324895051814),(920,172627486793754),(922,1387247236178837628),(923,4612172440176251256852),(924,563012079788163113),(925,968378385838825619),(926,118761551593629),(929,103371644043211582743412818),(930,9298140916629932441796),(934,15772172434),(935,1925266),(937,229256563884092),(938,100066833662009),(942,4685981960860928032809),(943,128658296414319),(947,23019380846),(973,9298276034512545972344),(1029,8043757814362546061384),(1037,14094456518576549838975),(1042,7748766872050261587590893558546460),(1052,1040440928081731734),(1053,972895730301067417),(1054,8121057316),(1055,3121509),(1056,37783101309053563436679236),(1057,215509513912350),(1058,2877989338365145890834),(1059,31132717844420014532444178),(1060,13422469189),(1061,25502392428),(1062,25502392433),(1063,1720444884026351671),(1064,185272944148510),(1065,2761035),(1066,8120844338),(1067,39881586526902765572582671150568267879),(1068,9445872506202220093627),(1069,3383607),(1070,990912328102264981),(1071,66524480462884),(1072,2804202360970796040210),(1073,25692477869171840758489106),(1074,1612350796187099174),(1075,139103053766828),(1076,3394592769464886288409),(1078,17114554542),(1079,14228717637),(1080,93695551328666912121307177),(1081,26297162121900239830269977),(1082,3481957),(1083,486438793239928882),(1084,103366643671194),(1085,995399983804162202),(1086,3481959),(1087,2941239),(1088,10201243669),(1089,31133049939862585220587543),(1090,1720507014756221055),(1091,1053944575909773375),(1092,1148531167496462494),(1093,140201558532283),(1094,584377218714082317750443999394),(1095,140754468577483),(1096,117659959222418),(1098,27985420365),(1099,1630365194897940522),(1100,886441239310459122617369034876),(1101,1148554810352263383),(1102,195718774595620),(1103,3383655),(1104,463909248217456660),(1105,1387177408666730532),(1106,1121523315238314134),(1107,544968544019169300),(1108,968391031363518614),(1109,1540287703248683087),(1110,1540287703517159503),(1111,572015983461023794),(1112,3137879),(1114,1040449725718405270),(1115,9408924972109151125670),(1116,544992184458739750),(1117,8120729636),(1118,1612349146651025481),(1119,4464621033075992297528),(1120,1153061707843330238),(1121,3383679),(1122,25703686200),(1123,4563886121),(1124,3416405),(1125,27808503967444253914054681),(1126,22885007401),(1127,382851053202513945),(1128,1148550412171329694),(1129,414377900465791017),(1130,27918278712),(1131,25703686199),(1132,4058747614811979849778),(1133,2548021),(1134,1153058409375523017),(1135,1153058408234655928),(1136,1121523864994226360),(1137,3416445),(1138,3121529),(1139,563016480049299512),(1140,1153061708514517182),(1141,20737310770),(1142,208915598639163),(1143,11806997163447685677088),(1144,544996034964029478),(1145,572019282331656240),(1146,11437373169657520111641),(1147,1860056470931521615),(1148,8523309097),(1149,195721459277860),(1150,13135135722857952739382),(1151,851282594758877330),(1152,3449209),(1153,990910679573176521),(1154,1153058409979502793),(1155,544992185599729686),(1156,139104396091548),(1157,3416421),(1158,69827109437496),(1159,2629941),(1160,1153058409979633880),(1161,113262516822174),(1162,1139539913106489500),(1163,1148521271623344282),(1164,1612358493171146790),(1165,1612358493171146822),(1166,3121493),(1167,3121461),(1168,4612100382582213328932),(1169,139650796044455),(1170,1148554810351902895),(1171,210015244574799),(1172,986392784549527699),(1173,8486475169636829143190),(1174,66528037658660),(1175,1414199006632304666),(1176,208915598811195),(1177,1612349146651091017),(1178,8486340043503917629498),(1179,210562315862086),(1180,25636626487),(1181,23891640361),(1182,579425458335557319527531774011),(1183,3137917),(1184,4686036005156035461182),(1185,1720477324451766382),(1186,544986138285875268),(1187,11437733460926311882802),(1188,8523817022),(1189,3407993),(1190,8634067138823836876949),(1191,66526158331940),(1192,3080313),(1193,968391031162069145),(1194,9372067505057135509588),(1195,77380144830941916288123055),(1196,121510263562434),(1197,136903761928278),(1198,9445872496305608679618),(1199,70126220762173494508462216),(1200,1139543212782493909),(1201,1153060609002741948),(1202,7248240681),(1203,927846539149631646),(1204,1387155418501234713),(1205,25502392412),(1206,3136275288292529160233),(1207,208915598762076),(1208,1540287703248683081),(1209,486436594216632345),(1210,103366643761215),(1211,1697925783156621341),(1212,8121057348),(1213,195720318197833),(1214,25569148978),(1215,1531274456680013849),(1216,1558296054712672282),(1217,169332911333412),(1218,175925820317728),(1219,1387141124581466137),(1220,1720444883825385527),(1221,1396149973103861782),(1222,19949268479188917723349010),(1223,391858251517845529),(1224,208915598762044),(1225,1612345296145539113),(1226,1058464122952671383),(1227,93694961019345754533543961),(1228,1751948089373245458),(1229,195720318132297),(1230,1148554810352115913),(1231,626468994619286449688080244892),(1232,68726657941564),(1233,28253716516),(1234,12483272765),(1235,13208440772759500021833),(1236,1148557009375559900),(1237,1148557009375559868),(1238,1531274456680013844),(1239,1121496923871953046),(1240,210015244656747),(1241,131405465313438),(1242,1531274456680013892),(1243,140754467790941),(1244,1387212592837443620),(1245,1531274456948449353),(1246,1657386792662171689),(1247,103371644043178590817894455),(1248,544992185599803465),(1249,23891312681),(1250,463921344993206345),(1251,9445872513348911407290),(1252,15705358483),(1253,1612349146650828835),(1254,3449191),(1255,3137895),(1256,4058747612061388652585),(1257,1612349146650828841),(1258,11363577186163091603481),(1259,1121523864994128056),(1260,15771910290),(1261,28186763374),(1262,210015244656743),(1263,8523817070),(1264,1076489516310028442),(1265,140754467790909),(1266,169328817659940),(1267,1612350796187099206),(1268,1387141674337452073),(1269,9187446923243293974664),(1270,8670956115124821655739),(1271,210564866080828),(1272,563012083210747952),(1273,1715904447135498276),(1274,4612100382582213328937),(1275,563016481458847800),(1276,116559507521573),(1277,495452589698752585),(1279,140754468831293),(1280,4685981958110806949961),(1281,195720653922345),(1282,210015244632123),(1283,572019281995808830),(1284,126457663258823),(1285,4868357730335917194842910603018298),(1286,855787295843999891),(1287,9150440845105727471766),(1288,572025879400996886),(1289,563000535117389846),(1290,1387141674538827812),(1291,1139543212782231701),(1292,1720503712730832999),(1293,4058770141606545268804),(1294,873787398487720084),(1295,13691846853),(1296,140202162634926),(1297,1121517267924459668),(1298,17114521774),(1299,8855401018068208107570),(1300,1396148323836420134),(1301,12483739699),(1302,1148531167496429726),(1303,1396172513293557801),(1304,130306155331784),(1305,195719311499332),(1306,1148554810352271576),(1307,139650796044462),(1308,13758865594),(1309,1540278906820108367),(1310,139103053717676),(1311,1040435979876753577),(1312,981901272838471763),(1314,972895730502492310),(1315,210015244607591),(1316,210564866211900),(1317,14228349077),(1318,932350138709885086),(1319,1058450378654703791),(1320,3121495),(1321,208915598811243),(1322,188022595969094),(1323,10403119253),(1324,1067481766225600674),(1325,1058450378654703789),(1326,132507057873052),(1327,75264155603631956639121576),(1328,74962256307222364193259588),(1329,9445818463007429746864),(1330,1153054011328946352),(1331,138552223965340),(1332,138553297895613),(1333,65289853509024612403929224),(1334,117657945956498),(1335,103371644043204984465670198),(1336,210015244214327),(1337,103371643980144687702491190),(1338,210019204644991),(1339,195721459228740),(1340,102265051635858),(1341,13355951675504417628234),(1342,1144042956669296749),(1343,71938096822548198619160739),(1344,25636626491),(1345,126458200121538),(1346,117659959230615),(1347,1139540462862442682),(1348,1540278906014588953),(1349,72846562344929316084162736),(1350,777497073694332478412865028122),(1351,972895727884877970),(1352,1044953874698936456),(1353,7969961830873486770324),(1354,8781713157803979694253),(1355,11437260581316170539046),(1356,623994323835348579803559067707),(1358,188022595969046),(1359,218259165700130),(1361,1531273906789957709),(1362,5503410217),(1363,25703366706),(1364,572002236612665394),(1365,27918327867),(1366,1153058409375260825),(1367,27985068091),(1368,1153058407294886041),(1369,136905372803174),(1370,1153058409308414153),(1371,1144016572148334655),(1372,152287461081116),(1373,70730056608792437849260138),(1374,1153058408100192409),(1375,1153058409979633848),(1376,8120655913),(1377,96722920826073209880666166),(1378,176480139984955),(1379,995415378645057725),(1380,1612358492499599401),(1381,4685954936512908288041),(1382,968378385838825625),(1383,508940846713208873),(1384,990910129817288857),(1385,1387141124581638164),(1386,131954080358574),(1387,229254281846834),(1388,1153058409375523029),(1389,130306960498860),(1390,17047027771),(1391,28253315113),(1392,20871340073),(1393,131956831412335),(1394,15705137349),(1395,1153060608599883932),(1396,1040435979876753583),(1397,66524480495657),(1398,1387155418232799261),(1399,231453036814386),(1400,188022327517206),(1401,1153058409308299417),(1402,8634040066642900017238),(1403,196279737876572),(1404,120410953072798),(1405,1153058408234410137),(1406,1144031967324389459),(1407,8052849504285466541877236003528728),(1408,27918327870),(1410,131957099847791),(1411,128651384184935),(1412,131957100691567),(1413,11275329595),(1414,1540292101295194191),(1415,4169446102448839639090),(1416,188022327042067),(1417,196271215050812),(1418,25569517630),(1419,10182981076687983411221),(1420,28253503523),(1421,66498779238544706291056787),(1423,855785096552505507),(1424,693303852728500608133150965768),(1425,120960977551519),(1426,990912328101986453),(1427,10671521939),(1428,229256563925051),(1429,128106796474565),(1430,1441221707330707497),(1431,188022327517254),(1432,229254282010674),(1433,188022327386179),(1434,1715904447135498260),(1435,563000534916071460),(1436,3121463),(1437,1896048432230318100),(1438,1139531116745236628),(1439,990910129817329860),(1440,12102100050224762978372),(1441,68727597391913),(1442,13624737989),(1443,6288116494234483464275679225823288),(1444,1720444884228071486),(1445,1603343596932210761),(1446,1697919189308506192),(1447,508965587268288553),(1448,69826572542020),(1450,130304812990620),(1451,22884794418),(1452,1715922041670615114),(1453,572019281995685929),(1454,1715933587817988176),(1455,10182981062394332225554),(1456,990910129817362633),(1457,1896084167498956825),(1458,9187518980837935972488),(1459,15503736978),(1460,1892498),(1462,25703719020),(1463,69827377897575),(1464,27985068067),(1465,59379131383858),(1466,1459212463790161989),(1467,1148521271623344298),(1468,1607847196761096233),(1469,70125667485961969869537416),(1470,28253716521),(1471,1342104577746755623),(1472,4612194981814089474089),(1473,104466155413658),(1474,995398884292640925),(1475,9371630605862884007959),(1476,20871528498),(1477,25569361988),(1478,1035945575865442501),(1479,75264377018611734270156972),(1480,9445872513348911407301),(1481,1153060607593390277),(1482,9445872493556225515707),(1483,31133049908326391303356434),(1484,188573156950054),(1485,23891640365),(1486,1319068),(1487,120960977592474),(1488,3136257265096450080786),(1489,12544200349122673811493),(1490,1121515067961442473),(1491,1387177408465354772),(1492,1153058408301404313),(1493,1153058408234295449),(1494,28186746988),(1495,103366643761311),(1496,11437553313642615029798),(1497,169328549183533),(1498,208915598770235),(1499,544982288182951961),(1500,12175256455500821782597),(1501,12175351037690066329669),(1502,463918595878494258),(1503,945890769034245210116815806546),(1504,1139531116543770772),(1506,1751970081485447198),(1507,3394610784963108724761),(1508,4612100382582213328916),(1509,1121523315305283753),(1510,170430141227039),(1511,579413671530262612657850040474),(1512,1441220604396503088),(1513,572025878260391998),(1514,1724948484660322345),(1515,1148547110146531482),(1516,1144045709810909342),(1517,1058450378587496602),(1518,9482775008693571649692),(1519,8781695141206178521257),(1520,1711436583985127484),(1521,1441184869865873447),(1522,1387141674337361955),(1523,1076486766054400162),(1524,8486331036854419472534),(1525,131954214576300),(1527,1153061708312830135),(1528,1612415124798767214),(1529,11363757330147246841881),(1530,117658147291287),(1531,837769594772381754),(1532,391859901724696601),(1533,169328549060628),(1534,981897982089142466),(1535,64382716206256697879199880),(1536,8117526769666905833618),(1537,130305551278274),(1538,4464621031426389368905),(1539,995399983804268701),(1540,7896062248093343744146),(1541,103914050592914),(1542,1396149973036711974),(1543,170428463505446),(1544,47834259308599),(1545,544997684500004920),(1546,100065759912082),(1547,69823399142073763710042258),(1548,77380440019353652018593846),(1549,195721458982985),(1550,1153060609002799291),(1551,1121517267924459716),(1552,70125372288515545213763736),(1553,227056533954630),(1554,1724912746170351664),(1555,1630365194897940554),(1556,1153058409375260841),(1557,1153058409979240617),(1558,837769594638147638),(1559,1144046262788374702),(1560,534854781291855223646099546248),(1561,69824491798578),(1562,572007186294095922),(1563,15906439365),(1564,963886880972759098),(1565,990912328102273171),(1566,14228750533),(1567,14698602670),(1568,1121515617717026965),(1569,68727060791364),(1570,74961407666922430445822099),(1571,195721459228708),(1572,986391685037899923),(1573,4169459615448154292292),(1574,855786745148760218),(1575,12483240018),(1576,1540278906819698713),(1577,11363577188362517512217),(1578,25569361961),(1579,8389492777),(1580,855786744746107034),(1581,1121523865061089433),(1582,69827377422377),(1583,208915598581789),(1584,1540287703517159497),(1585,1387177408465395732),(1587,1153060609002922204),(1588,572017632728244265),(1589,1612349146651041871),(1590,25636626463),(1591,9187564043225441697945),(1592,9482747969503688581270),(1593,107212853936277),(1595,23019012146),(1597,563009330807717908),(1598,11363577188362450518041),(1599,4612172439626495442964),(1600,1148520721666203814),(1601,8855513644349823500479),(1602,1153061708111470767),(1603,138551150084245),(1604,5050889501158213557734320394002586),(1605,855785096552505513),(1606,119860995530845),(1607,196828017311814),(1608,1035927978377003071),(1609,14094456518576281403519),(1610,12215189561),(1611,102265856147493),(1612,8855274924978109128762),(1613,563009333223899186),(1614,1396148323769270294),(1615,486439343130058825),(1616,572015983460802601),(1617,69827377725499),(1618,8670942610373790417079),(1619,213864877146146),(1620,108310284869724),(1621,210564866211899),(1622,572025879535648827),(1623,109414797284651491606233195),(1624,968380583385489559),(1625,4464494916890578542629),(1626,968378385771577491),(1627,119860459299015),(1631,6287846589754574833312758975881266),(1632,986405430141468826),(1633,126456052383783),(1634,138549740404773),(1635,130306423758996),(1636,77380661222659848177696918),(1637,118788325313796579814244370),(1638,140202431070382),(1639,15503474834),(1640,169328817414163),(1641,12684927138),(1642,8120844347),(1643,972894628306198676),(1644,121510733455532),(1645,9335137999664885350570),(1646,9408884439712907468966),(1648,990909029500002451),(1649,132507192090782),(1650,626463553862685261213461602450),(1651,1139532216055341243),(1652,1148557009375371451),(1653,995415928467865787),(1654,139101912670395),(1655,1153061707843092655),(1656,100065759666233),(1657,1121523865061089449),(1658,1121513418693992617),(1659,1139539911093215405),(1660,136901614297225),(1661,2287666511907308044324),(1662,28186763326),(1664,1040432681274646678),(1665,9445881516148173267102),(1666,47834460635186),(1667,5030567484122876373856105905963156),(1668,1148544910922014895),(1669,8781690628810659405990),(1670,72544109294885952004866184),(1671,4612194985665668538409),(1672,77380144857964063808143528),(1673,132507192058014),(1674,9445818463005819003055),(1675,927846539149631662),(1676,113262516986039),(1677,1040449724174753967),(1678,130307832791211),(1679,7010591510958125162646),(1680,77076953956169401547169942),(1681,972894630654967954),(1682,855784546259771542),(1683,1148557009375183023),(1684,589325654989379256912983703718),(1685,563009331210444826),(1686,69823399110542519071654035),(1687,8633932013241286017183),(1688,62129789820969),(1689,74960559008592153927794850),(1690,12544767872495180750916),(1691,66498779274552056322916402),(1692,1053963273782206618),(1693,1035946675981058198),(1694,508965587268436018),(1695,117659959255191),(1696,208919692550236),(1697,206720401080441),(1698,70730278001255318868762810),(1699,8855473093253559672903),(1700,13135162773048992120900),(1701,1139539910891774106),(1702,3080440),(1703,9298194941130742661188),(1705,93700237423229859704143944),(1706,1135039063197163588),(1707,1135043461647253572),(1708,463918596079820850),(1709,70728359030896716870729796),(1710,1860115304400543806),(1711,8634031081983633637460),(1712,76171181910638918460375132),(1713,14832697541),(1714,208922913775708),(1715,1080981572541087827),(1716,65289816507423682427240584),(1717,96722551909206137622020158),(1718,9371765736944066945092),(1719,7822239234750920949799),(1720,977394382260461762),(1721,486433844296638519),(1722,594280739987717656669121085552),(1723,11073953860),(1724,1144052856300830844),(1725,8117553799512148492474),(1726,13135162744458602962995),(1727,17047175336),(1728,139651869827258),(1729,5111761502069724842976655652880508),(1730,126452360945775),(1731,1720507014486941758),(1732,138554573144173),(1733,108207347321653604620550230),(1734,7896044216645155479575),(1735,16644489273),(1736,14020606488585171869788),(1737,138546586157148),(1738,13208949749344904855720),(1739,986394983572717723),(1740,8117553791814291906722),(1741,7859231816388424515733),(1742,15704498285),(1743,74962256307206961366515768),(1744,62129588101161),(1745,9298212957728275398769),(1746,14020579440595034800234),(1747,767592345487607844760214749240),(1748,968380584794800279),(1749,614078712491900883347575062676),(1751,8855473085557985108026),(1752,8117553783566612283539),(1753,8707921659766834151599),(1755,1135024768069632083),(1756,8707723493685574607012),(1757,139650460352638),(1758,9187564044324349452482),(1759,1058466322579832990),(1760,12483289151),(1761,140202430947515),(1762,626468390156403674417825620154),(1763,8080547705979137245346),(1765,1058452575395954836),(1767,594281949503896141948328550454),(1768,959373384130732181),(1769,68726725050427),(1770,64685132263725575039074459),(1771,1144016572147818555),(1772,14020606486386148614246),(1773,9408902456310104449197),(1775,138551150026908),(1776,9150639002939575582780),(1777,9408893440865653530778),(1778,14094393462680987287679),(1781,106663500800151),(1782,1053942376886517823),(1783,66196547842207636369146002),(1784,210022426263679),(1785,208922913775676),(1786,900822188578897983),(1788,579422437386238531228627591315),(1789,1148549312391266462),(1790,9298276034508115968060),(1791,1387235140342431803),(1792,9298145405384407744667),(1793,986405430275440794),(1794,14094393464882962882622),(1795,1414199006632304682),(1796,873798943896707223),(1797,3137899),(1798,3431499767861029085228),(1799,990909029500354715),(1800,1387139473971847188),(1802,208919692550252),(1803,927842139895029918),(1804,8670960626971591532706),(1805,27716632635),(1806,846779546028302490),(1807,9298239994716450775126),(1809,1396182409099534358),(1811,9335110967619613073595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264998,get4 s2264998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b22a2c8890c25 0x3ec2d483c70b56 0x36745da40fb8032 0x238c40b83c78f82) (w 0x3ec2e185a98e82 0x17f600c86170b5b 0x18762e18d9d027d 0x160c338c30d0c25)) (q (w 0x1b4e19b83be8d9f 0xcae433854f0655 0x1ef43dc8c3912e1 0x108c43047198f86) (w 0xcfc3a185330286 0x20f426d897b01b2 0xd5c4d485271212 0x1b7c3a0890b0fee))) (q (q (w 0x260a19fc5c30e7e 0x1f3c3e889451746 0x1d0434888c9067e 0x170c39f86df0e32) (w 0x127429986f0867f 0x136c4bd80d9079a 0x17844d485271212 0x12762e187411216)) (q (w 0x1f44378c4171c35 0x127419f471f8f9e 0x1cfc36f87190e3e 0x13b4468832b0b86) (w 0x144425c84bd097e 0x1cfc36f80fb08ee 0x17f42d685790b86 0x1bd43c6432b8032)))) (q (q (q (w 0x1f8c146878e867f 0x1bec19f428d846a 0x1f041448235051a 0x170c3a086910af2) (w 0x16b419585070972 0xefa146c0190bfa 0x211c275432b800a 0x145c5dd8518867f)) (q (w 0xaec32181a10d92 0xf3416280e503a2 0x29dc4c8852f188e 0x204440b849d92de) (w 0x1d0448588e30e1e 0x185c30785c309db 0xa3407d801908ee 0xa342d5803081f7))) (q (q (w 0x6407d84bf097a 0xa361838d0281f7 0x184a2d6c8831319 0x3ec40a45fd8b06) (w 0x336c2408c6681f7 0x1c3c24e4719841a 0x349a24ec90b11c6 0x21fc4c9471f8612)) (q (w 0x2c2399c35d145e 0x32fa085c10b022a 0xb1c45341158476 0xd841af8114907b) (w 0x1ef460287c4908f 0x1f163e187c70f72 0x2186016802b0b21 0x28ca435cdb90621))))) (q (q (q (q (w 0x3f43434883879a 0x7be18e831f03de 0x2932343cba31259 0xc542ff4889805a) (w 0x22ce01083be9127 0x25163d88a2f0f31 0x1e3a200c401077d 0x27c2378c78d0de2)) (q (w 0x1a2a4c6c21b0ac6 0x8ec1668bb505de 0xa524d4c7b30d17 0x38c24d429580ae) (w 0x1e7439987b48937 0x1f82399c7cb0fbe 0x10da4f8c7d90ace 0x14043449b8936))) (q (q (w 0x232424d89b493fb 0x28ce163896c8937 0x2d8c3ab4a43846a 0xa1411a896c949b) (w 0xd046b94a9b8f1e 0x14e429b849a9543 0xd044998a1b0e0e 0xd043f0449b882e)) (q (w 0x2dbc40c49338fe6 0x15644154a1b9026 0x36cc1384b038626 0x8440bd4b1d911a) (w 0x2d8e1a08b7296a7 0x105c5b5c1470ca9 0x289e11a8a2696df 0x381a54cca990f95)))) (q (q (q (w 0xfcc0d5865305e6 0x58427584e910ca 0x18b431486850ce6 0x52c32a84210846) (w 0x1a9c47d82350286 0x1d4437e89cd03e2 0x5f45da87570eb2 0xbbc01d41ab8a6a)) (q (w 0xbce3588c0e8077 0x1ac66c5887f168d 0x20643c98b5b0f55 0x1d76294875c90ff) (w 0x234a5a3cb4b0fa9 0x234e3f0879f15fa 0x10ca5b9c9650f15 0x126c3fb4b5796ae))) (q (q (w 0x2145f44ba38faa 0x1e3c69887fa9777 0x207457089449787 0x33ea4a2c7990f8e) (w 0x37fa570c21f0292 0x2d5a5f6cd6b121e 0x2b2c3d54c058682 0x1f9c40c87931022)) (q (w 0x204465087aa9597 0x1772632c8190f26 0x31e62338c75853a 0x105c5408aaf0ec1) (w 0x32ee59d8cfc9973 0x203a65ec28700aa 0x1d8a50dc8171436 0x2fe43eb4aef95de)))))) (q (q (q (q (q (w 0x32fe3fc87950ef6 0x265e11d827f132d 0x337e16682351979 0x337a67fc29d0bb1) (w 0xa742ef4cdf85ea 0x266621189988bbf 0x1a7c31d825d1585 0x2b0e5da87570eb6)) (q (w 0xb640ac821f05e5 0x2b0c3e387a10f12 0x2b0e70d868e85e7 0x298e2dd8a630825) (w 0x298a565cacb101d 0x219c48485f903c2 0x1fda6a8c4a5094e 0x35ce3f38d6b882e))) (q (q (w 0x119c2ee4d8b8caa 0x2bbe57787f69b5b 0x1eda6dac235140a 0x1f343c28afd131e) (w 0x26fc3d64dc99006 0x373619b84d8937f 0x210a6eec15f09d1 0x2f8c2744de78ac2)) (q (w 0x56c2744de98ac6 0x190c42186250ac6 0x7a456d415b8c56 0xcbe1978bfc95b7) (w 0x35c25dcc3c51771 0x12842204bfd8806 0x375e1538dd69ae3 0x2c0a5c7c1e9171d)))) (q (q (q (w 0x7c2a04b0389ca 0xd8e25183628a83 0x32726fbc17515f1 0x8d463f4c9d8466) (w 0x253621f894c98ff 0x35c2697c02b1a5d 0xac0444dc59b8a 0x383e2508e0e8113)) (q (w 0x206a06bcce501ad 0x3514220481b8c02 0x35161428ae099cb 0x2c0a5c7cadb171d) (w 0x13546e54b038b2e 0x34be08c8d2e9b97 0x3712709c30d1a35 0xc5dd4dc58942))) (q (q (w 0x35e00180d69777 0x32f26a2c2c71a89 0x10643244cbd85b2 0x2e6e29c8b9a8c93) (w 0x1d5a02bc0570869 0x362e11a83c71b16 0x18f434789690ef1 0x14142d94e21846a)) (q (w 0x1bd410385270f26 0x1d4434780311096 0x184c6b582350c7a 0x12fc3f386190aea) (w 0x20626c5cd8b097a 0x19543b18e259502 0x362c3f387f7082e 0x10526c5c7c1046a))))) (q (q (q (q (w 0x1d4442643df87be 0x35ac11a863d1026 0x6a6b5cd8b0fce 0x35ac3e0441d883a) (w 0x140c2378a349ad7 0x186c2828cfe9b17 0x38861638e2099ff 0x8d44b486f50ed5)) (q (w 0x25943784e29858e 0x3882378c5f70a4e 0x1f7a710c7f7082e 0x2dca6acc8011ab2) (w 0x1bc429386f912f6 0x23442db46f18bee 0x104c48489ab03c2 0x1bc425284a710ce))) (q (q (w 0x12f425f8d590c32 0x1bc66b582350fce 0x23463e882c71535 0x362c6ac8cff0de1) (w 0x35ac3f382351c42 0x37245778a748de3 0x205c56e861b1856 0x32e441b497b846a)) (q (w 0x2b744bd8cff1002 0x1f043f38d6b0de2 0x25ee2848c288de3 0x176a487c90f0de9) (w 0x2a6e14c897b08e6 0x1de4163858d0f55 0x1db6143876c95df 0x2a6c20b8ac31c51)))) (q (q (q (w 0x205c3fb861515de 0x136a54dcd6b0fce 0x122c485863b0b32 0xd3c4e286e10dd2) (w 0x2e8c17782750682 0x16660ec87ab0faa 0x14a430985871279 0x1e1c6a2896505da)) (q (w 0x4bc16382350062 0x205c30a88130b32 0x1aec3708af0825f 0x5ac13780670b33) (w 0x143c20b8031061a 0x205c30a8ab1155a 0x11dc11a812f0536 0x1ba6216824e825f))) (q (q (w 0x12fc54d812f0fed 0x1bc43f38d6b097a 0x204c2af8db4825f 0x1bc43f3812f1032) (w 0x1bd446d8a2e825f 0x4be09787c08de3 0x1e122fec6190bf9 0x4bc407493d92fe)) (q (w 0x16e451885b2825f 0x206450087d49463 0x177e28285de9537 0x205238cc7191a4d) (w 0xa5c68f412f825e 0x309c29883ac95df 0x1cce3998800875b 0x1de2614c30d0bf9))))))) (q (q (q (q (q (q (w 0x2e043c74cb9931e 0x183c64580309703 0x35164bd82991a3f 0x67c0cd820502f5) (w 0x2aa611d8aa882f7 0x4bc6acc92510d9 0x8cc3d54d6b8b82 0x38861198c9a9b6b)) (q (w 0x2642424c8490865 0xb644088a47127e 0x11bc28185dc9c57 0x38be14a824c9c5b) (w 0x30ce11982fb1865 0x1de414d8e2d1091 0x25ac3ab86d912fe 0xa640bc4849882e))) (q (q (w 0x1eac718c26b04e2 0x105c71581bd1866 0x20643fb87e7101e 0x9ac64482709c67) (w 0x46471988169913 0x13242668113022e 0x38ce2e0812f1ad6 0x122c6d8874f1c55)) (q (w 0x203c61987ab1092 0xbc01685c1025e 0x206471987e7082e 0x212640b87f71ad6) (w 0x129c67689090bf1 0x35ae30d8c1d094a 0x21262e0812f1092 0x18b427385610ca5)))) (q (q (q (w 0x19542108423172e 0x273434f8233179a 0x38ce119897c9c57 0x1f3c25e84bf1a89) (w 0x32040a984eb06ba 0x50c71587a50532 0x27345be88fb0f1a 0x21344c687570dfa)) (q (w 0x1fb429a82d90fc6 0x38d62e0812f0fd2 0x11bc63ac50918e9 0xec424b89ac9c6f) (w 0x105c32a82950472 0x136c47d86d90fee 0x14d45d685350dfa 0xec64248e351026))) (q (q (w 0x125e3a780d117ad 0x212450d83b1102d 0x216642c85f68763 0x1de4119806f0b31) (w 0x105c4bd81d90f56 0xf0c0fb45998fee 0x29ec2cf836106be 0x227c386872913ce)) (q (w 0x1be448582370472 0x1e4c10f8a03169e 0x204420b8ba30b32 0x203c3fb88130ebe) (w 0x11dc3f386150bc2 0x21640c685271092 0xec42e0812f0c2a 0xf0e5bc893a83ef))))) (q (q (q (q (w 0xbfc11c82d719f5 0x1afc3278625003a 0x55419283450d7a 0x137c0fa891b039e) (w 0xa1437e867b139a 0xf0c29c8537043e 0x2124409401d8abe 0x1541438094839f)) (q (w 0x1774033846f0ef2 0x18fc14c89af001e 0xd7c0a986250f56 0x246c48c82390466) (w 0x198c4e686551632 0x276c284817d082e 0x11dc2af8ba30936 0x3470840958bc2))) (q (q (w 0x8e419e86250c86 0x195458c84df030e 0xa1437e867b0d26 0xbf4428400d8292) (w 0x1abc6c389270816 0x3439587630b42 0x87c1e185370a72 0x157c24d80950f26)) (q (w 0xec42f084771032 0x1f9c20b884903ee 0x363fb880f039e 0x1e946b782331761) (w 0x139a04ac78d050a 0x354460e418786be 0x7d65c181c0839f 0x26f20fbc49710d9)))) (q (q (q (w 0x21fc40943b18e0a 0x1d743c643c3901e 0x126e3f687f30fd6 0x122229cc313191d) (w 0x59a2ccc2b71b9a 0x282422e459f860e 0x18fe233807f096e 0x30ea33dc91304d9)) (q (w 0x1abe2f98ced076e 0xb020c6c18d10b1 0x34435784b70ade 0x34622b7c18d0e9e) (w 0x1abe14d8acd096e 0x15be006856f1435 0x37b2382c1e905d5 0x38146488e05148e))) (q (q (w 0xaf407a80648e1b 0x1abc04283030096 0x1454408484981a2 0xc4c38687610e1e) (w 0x1ebc29487b090a3 0x262e13a898a90ff 0x2144161887f05da 0x1d8c34f83a7090e)) (q (w 0x262c3d544878e1a 0x2cc0c98a7f05da 0x122452580c90242 0x17bc6dc8b8290a3) (w 0x214443384830be6 0x117434f8067090e 0x1c340188a090ec6 0x4d409d84b70976)))))) (q (q (q (q (q (w 0x4d640c84b109b2 0xf9e2ff83e719d9 0x120c2f981b10581 0xbec4c5448790ce) (w 0x1d8c34f88518f56 0x19c525c70d13b7 0x2ea409a8007151e 0x36b428488190c7e)) (q (w 0x4d62b7800d053a 0x1ebc3d88d310f0d 0x4d435783c28c7f 0xc0c6454135801a) (w 0x1ec614c8c3f0f5f 0x17c46574a7f801a 0x4ec2cc4b198a4e 0x17fc1708231042e))) (q (q (w 0x180c3b0870f1632 0x117424382651022 0x143c50485d70bba 0x3461f8303096e) (w 0x34c43ca42658626 0xc4c4088635103a 0x1666181826902a6 0x28261d0833116f5)) (q (w 0x2a3e547813904e1 0xf7c1ce83e31879 0x166450485d110b2 0x30fc25b801304ca) (w 0x2c0c6984265801a 0x208c418879f1056 0xf8e6af87ec87bf 0x2a3c22d826507bd)))) (q (q (q (w 0x3453f8c3f0606 0x99609a856f0962 0x1c343b189cd0a71 0x11741aa83df9032) (w 0x4d413284bb010e 0x204a09ac56f001a 0x99640887e7168e 0x1f5440883410b1d)) (q (w 0x1ec41f188130f26 0x4d423288190626 0x12c62b7800d1392 0x1d8c29cc6fd04c9) (w 0x34232870d0b1f 0x272409a88190962 0x19209aca1b0ade 0x294c40840f781ee))) (q (q (w 0x15be40988170963 0x20843ce8ca10f69 0x135465245999052 0x1d8c4e684e706aa) (w 0x204c407855f0c06 0x9b2386c00d1032 0x1c3422cc4591c2e 0x3425d84b70532)) (q (w 0x2e92386c1351afe 0x215c40847b18532 0x5440c880f1026 0xd5422e807f10af) (w 0x22143b189cd09ce 0x3440c8313101e 0x215a442c2990e1a 0x1c34006888508ce))))) (q (q (q (q (w 0x11943d8470d8532 0x35a2386c00d0e1a 0x4d46bf48579776 0x1aa401d470d8e1a) (w 0x1d8438583590d3e 0xbd43848a070ec6 0x204c3d587d51502 0x1c3440c87c1101e)) (q (w 0x142463c403b826a 0x1de416389688e13 0x1a4c442c7c10fce 0x20646f289698ec6) (w 0x3401d8a2b0e12 0x1e8201dc70d026a 0x105209ac78918d2 0x2c661d183a107b6))) (q (q (w 0xee386803b0785 0x1de417d82331979 0xf0e3f388170f56 0x1c3650c8c910c0d) (w 0x73a50cc61b1855 0x31e41e141cf8c36 0x73e28281cf001a 0x1a4435d86e90bd1)) (q (w 0xbec13a8b0111c6 0xea374c23305b2 0x73e40c8a7f039e 0x291600480871489) (w 0x24143d8861b0785 0x14140e7846518f2 0x73e40c800d0076 0x353a0c6c61b0319)))) (q (q (q (w 0x29fe3f887df0682 0x2d1e3d58c5d0f25 0x340e786af14fe 0x2253fc03b031a) (w 0x12dc25d80311092 0x212600684d509ae 0xec53f818d0786 0x166437487aa831b)) (q (w 0x35ac0c6800d0d5e 0x1abc17481cf0076 0x16660c681cf001a 0x54c18186631641) (w 0x291c31a80310ec6 0x15400584b70976 0x1e4c3ea88110522 0x73c006880f0ef2))) (q (q (w 0x37cc0a48a4c8017 0x1e343e787f105b2 0x35ac0e7800b0ee6 0xf0c2cc818d0076) (w 0x206401d8d6b0b32 0x16c4104822a8017 0x116c547418d8b76 0x28244e483691a32)) (q (w 0x140c2ee8cf91092 0x3400584650076 0x2bb40a2871a8b33 0x1a7448586911276) (w 0x8cc0ac83431762 0x20843ce87b51a9e 0x16ee2898b470fe2 0x208c3cf88a10f6d)))))))) (q (q (q (q (q (q (q (w 0x12c1aa804d0b76 0x24068807b08ba 0x9cc2cb84d709aa 0x16640e7829f1ad6) (w 0x119401d85030bba 0xb02005c00d0016 0x2c56545bb9c3a 0x1772005c599039e)) (q (w 0x12dc282829908b2 0x2c6bf41cf8976 0x73e006803b039e 0x219c24085410061) (w 0x12dc01d861b18ce 0x206222cc00d0976 0x141463c43c38786 0x1e845ea8a748b33))) (q (q (w 0x35e46dd8add0f12 0x12221e1c3c30b32 0x242407586638da6 0x1abe2fd85f71472) (w 0x36ec56e81350f85 0x17e40f085b70aae 0x354420989090a0a 0x1abc25284a710ce)) (q (w 0xf0c30d8459120a 0x2c25b803b039e 0x28bc3c9400b801a 0x1a7c01dc7c10f56) (w 0x89c0b5819c826b 0xa6c33d8acc839f 0x11945d243c380fe 0x3425c800a88b3)))) (q (q (q (w 0x8cc13a8bc8801b 0x1abe1198c7c8cf7 0x2792369ce1f0ff1 0x27ec65f471b8d1e) (w 0x228628785d69093 0xaec0cc80c91bbd 0xbc10789b30586 0x79c0a849e58056)) (q (w 0x75c0f082ba93f7 0x2fe43c14a4d8456 0x20043f887df0f3a 0x2a3e14f85d894ff) (w 0x2b2e1388bf50585 0x85a524ca490c0d 0x1d744144acd8342 0x2c8641b882f0f3a))) (q (q (w 0xaec16181e11c01 0xa643d74b479a52 0x27c64f887d68f5f 0x30425bcc7af0061) (w 0x9d43b64b7b86ba 0xca619488128edb 0x20625d1c299147d 0x156c3f54bad960a)) (q (w 0x1e7c46787849777 0x325eac7f30fc2 0x8542c94bd796d2 0xe261c481988b27) (w 0x18120dac1b50581 0x17943a888c3175a 0x2fe66c48819102e 0x356c608c5290f31))))) (q (q (q (q (w 0x22741a0814909b6 0x10d436d88750faa 0x2bd45e14c3d8936 0x126c61e8d67082e) (w 0x126c02688d315eb 0x99c0b7804b14be 0x299a52fc2ed09ea 0x2d3c3c54a678042)) (q (w 0x1ed417d8b20987b 0x24f44014b21906e 0x2eec3f6493d8fe6 0x1e6446787da9777) (w 0x30fe3f68d670efe 0x1ff2469c8d30fe5 0x2d2c3f04bc39786 0x1fcc418882b18bb))) (q (q (w 0x1d4437e88c31036 0x7d41614c698eae 0x2c8463485e683eb 0x31a649c87aa9643) (w 0x180a5eacafd17a9 0xac0fa49ef93de 0x16362c6877898fb 0x83c645c9290011)) (q (w 0x82c4944c2f985e 0x30bc01884f50012 0x244c2c984f4985f 0x297c18c4593985e) (w 0x36c40fa848b12b2 0xfe4203800901a2 0x13442c9802f096e 0x164e00684cf09a6)))) (q (q (q (w 0x1d84387851b1021 0x20424acc8191036 0x1bf4349824f1afa 0x25665d6895894bf) (w 0x297e40d8a5f0ec5 0x1e7c35ac5290d69 0xbb452f88311056 0xe9c4ac81a11252)) (q (w 0x19461d83c3053a 0x3d430f848704e6 0x175c2ee82c5009a 0x116c22b85bb0096) (w 0x2401884cd01a2 0x134c26885930806 0x2c821e1c00d099e 0xc640fa44579b12))) (q (q (w 0x121e4338a6888b7 0xbec3028e0b0a35 0x20645d6863f1022 0x133c2438c3b074e) (w 0x6840688b8309fe 0xe9e0068b691252 0x18243b1869f1315 0x19c40c8bad0c7e)) (q (w 0xbb444785cf08ba 0xb8424383a71876 0x13fc267845719da 0x3427e8b6909de) (w 0x116c26485bb058a 0x2da406884cf09a6 0x2bd21d3c00d0786 0x1e45ea849b1102)))))) (q (q (q (q (q (w 0x296442c85d104da 0x2fe443382e11892 0xbb424584ff09e2 0x34426984c903ea) (w 0x3426784fd16d2 0x2da41d384c91b62 0x32d222bc00d0786 0xe9c22b84b712ce)) (q (w 0x341e184f116d2 0x177404e8012874f 0xdb42328a0908ba 0x299c5348df8813b) (w 0xbc22bc5bb0787 0x13445b480d108b6 0x35ac00684cf09a6 0x2b6c2da4487874e))) (q (q (w 0x5bc1158bcf0937 0x36c427a81f5096a 0x100c1fc840701a2 0x12d626684c90012) (w 0x2da401883031a59 0x134c26884b5096e 0x35ac00684f7099e 0x31f21d3c487074e)) (q (w 0xe9c243c0cf0232 0xe9e00684d3099e 0x15ba25acccf0019 0x146e3ea8b4b107e) (w 0x125c67786150785 0x34401885bb0612 0x3426984b5000a 0x31f21e1c3a7097a)))) (q (q (q (w 0x12fc1e144b58616 0x2d8c3dc43c3874e 0x24ea2b7c7bb1872 0x1eac4e987071216) (w 0x164e6c48793101e 0x112231fc55100c5 0x2443bc483f9bc6 0x261433d82ef1426)) (q (w 0x25ac3ad863b0f56 0x19ee5058d83059a 0x216623485090bad 0x17ec5c88c0b0891) (w 0x13441f49598942 0x9d43458c7f016a 0x360c33d848b0f56 0x19ee6c484b91416))) (q (q (w 0x279460580630891 0x33ac15d8209042a 0x30242c980150cf6 0x27244ac85510972) (w 0x155c10a89b3041e 0x30242c988590056 0x26cc4e489590972 0x8560158557042a)) (q (w 0x9322c9cc0b057d 0x18fc223495985b2 0x10524b3c5d7167a 0x18c6f7839d0046) (w 0x2ea41ba85510a1e 0x16c2ed80a30bae 0x28e236896700be 0x11b40518b911ae1))))) (q (q (q (q (w 0xa7a051c4b9042a 0x11a42eb85db0a12 0xc2418689c70cf6 0x122c16c8bc8842b) (w 0x1344a68a990882 0x176c4b382731456 0x271c10a846d1752 0x28c3098309061a)) (q (w 0x85661b80628147 0x22ca1cecdff0f85 0x112442e8061066e 0x19ee3998820866f) (w 0x1a7c01dc03b101d 0xcdc245896b0eae 0x8544e485790cf6 0x4d43ab47338a0a))) (q (q (w 0x81c3998a30826b 0x30a42c184b90bfa 0x1cce051899d0b56 0x1f0a459c13512d5) (w 0x149c459879512ca 0x122c24f84131a2a 0x19ec399846d19ca 0x12e41038a310a0a)) (q (w 0x16ac2c18c290bfa 0x28e0518579133a 0x1cce30984bf0621 0x2ea2051c0a31999) (w 0x12f405148b388da 0x1ee4351876e8147 0x2ed43de87a10f12 0x11b433d880f026a)))) (q (q (q (w 0x151c66c8c370882 0x834103842b0a4e 0x12e425e85790e66 0x28c4ce85750c26) (w 0x184c25f84bd145a 0x4d66ac80a30aea 0x4d428281891461 0x12f44ce8575097e)) (q (w 0x30dc29241358146 0x12fc6fd4189968a 0x17622a3c613097a 0x228233dc29f0a1e) (w 0x196a33dc67b08da 0xbcc06d80370206 0x23c29a8d2b18fe 0x2514139829f17da))) (q (q (w 0x19ec23485db1932 0x28ac214847705da 0x151c09a89c71532 0xbce05181f70146) (w 0xbcc2a3cc8510d9 0x37ec30942f38146 0x1d5c3498ba68cb7 0x1cce2f6867b9456)) (q (w 0x122c02688a1902e 0x149c61b8441088e 0x176c39182730a4a 0x135450e4945938e) (w 0x385221ec483087a 0xd34224804d0cf6 0x6640a8802309aa 0xbcc05182730baa))))))) (q (q (q (q (q (q (w 0x1db41284967802a 0x13426e87030d32 0x5440f380630892 0x259c2ec8195027a) (w 0x1c0e00a8a2b05e6 0x1c0c4b3c5351025 0x135c09a8945087a 0x2224489820d040e)) (q (w 0x12fc18884b9150a 0x216440b80a30c22 0xbcc45989c705e6 0x28c25e84bf0cb6) (w 0xbce3498958826b 0x28a21eca2b0eae 0x151c09a465b83ee 0x265a051c0a30cb6))) (q (q (w 0x1d4c34e41359672 0x1f043bc8997059a 0x38aa2a3c7f70f56 0x2a2232dc9a30286) (w 0x1d5c47186e3089a 0x1c0e02d8446889b 0x1d4e0d98223042d 0xb643ab898d0cb5)) (q (w 0x1fdc3d5884d0a6a 0x28c30c8813101e 0x251659a85ec8cb7 0x256609080ef19ad) (w 0x185440b84b90cb5 0x2df43c9465b8146 0x36244c5c84b0eae 0x12f425f8d1e9367)))) (q (q (q (w 0x18544d9829913a7 0x26ce05186190cb6 0x1daa4f2c9d30a1d 0x1d4c66c4a0b850a) (w 0x1c8c0188d7b02d6 0x12f425f860f0c1a 0x11b414d85dd0a1e 0x28c32d81f70c32)) (q (w 0x11541ae8b729427 0x1b8c3498dff144e 0x149c2f287570f82 0x11242458cd9111a) (w 0x2fa41348067008a 0xb9c0a784d50012 0x12245fa8be8944f 0x274c5138b450876))) (q (q (w 0x18644f285dd0c1e 0x135c051861503ee 0x27964d98a130cb6 0x31fc2f68c550f11) (w 0x11458e85270bdb 0x242238031009a 0x336424f84d5143e 0x12fc3918d7b0916)) (q (w 0x174c0a782e7097a 0x7dc4f282730532 0x26cc26b80a30c2a 0x28c30a88170cb6) (w 0xb9c44682689367 0x110458f8cd9029e 0x177467a855100c6 0x11a4691488d88d2))))) (q (q (q (q (w 0x22324f2c9c91366 0x12fc307803119d6 0x17740318441097a 0x154432d89b308d2) (w 0x223605186190c2a 0x2b2a509cbf504e1 0xc1c26c813b0272 0x1e744b287ca944f)) (q (w 0x122c6b08c43145b 0xd1c513894d088a 0x223414d89e50672 0x28c30c86151b12) (w 0x196c4d98cf508d2 0x111c02d89d8911b 0x2402d80b293cb 0xe5e4f28347072e))) (q (q (w 0x111c691804504d5 0x35846548a2c944f 0x149c28e8d7b0916 0x25641cb8a2700c6) (w 0x11a42ee84bf0c1e 0x33d444684d703ee 0x185430c865b1366 0x1454143978146)) (q (w 0x26cc2348d230742 0x33e405185d10536 0x2c62446c65b072e 0x2b3c3e54a27971a) (w 0x12f45134a598f3a 0xe5c2e88cf9111a 0x28c30c89b308d2 0x33aa051c4b90cb6)))) (q (q (q (w 0xa142f64397860e 0x1341cb8a2d0f26 0x18c22084470916 0x177430a8d890aa2) (w 0x11b455e853b1796 0x2fd40fa43978146 0xc1c269826b1a12 0x114278826c8bdb)) (q (w 0x196e501879289e3 0x177422384f11a45 0xc3467744f18146 0x173c4d9c031111b) (w 0xc2501c4bf097a 0x280c2ec860f15d2 0xe5c27884bd097e 0x2cf431f44f18146))) (q (q (w 0x9aa29dc53b0bba 0x2fd450185d90c1e 0x253429d843b1a72 0x28c1cb85ed09e2) (w 0x12f425f89b2872f 0xc342ca44f18ba6 0x12f425f80310a77 0x28c2238d23008a)) (q (w 0x13c614d80a309e2 0x134450f849f1b31 0x2d1405184d30b2b 0xc42e9888c8bdb) (w 0x12fc50f849f1af6 0x13c45a285ed097a 0x28c26783970146 0x8cc16c8944872f)))))) (q (q (q (q (q (w 0x5c5ce8c3089e3 0x11b45e5873d097e 0x2ff24a2c3970146 0x5b44d9c4f509a2) (w 0x2f2c2ec860d0062 0x183c6754a0389fe 0x28b65b480a2944f 0x1743098b8317b9)) (q (w 0x12c2dd858b0612 0x28c51680d10062 0xe5c54284bf097a 0x19ec529405d928a) (w 0x204c3aa88171022 0x19ee66c8449009a 0x13d4105820503d6 0x18542e782e70aa2))) (q (q (w 0x28b6051858b072e 0xb9c2a8886b0cf5 0xdc451689c719de 0x53c66780050062) (w 0x12f425f84d3072e 0x151c40b467b8146 0x17433d45479b12 0x251425e84bf1406)) (q (w 0x35c42a3467b8146 0x251402e83970cf6 0x19ee30c8abe80bb 0x151a435c4d106e1) (w 0x19ec02e49458c2a 0x30ec667405d8146 0x28c2698b450876 0x177430a863e8877)))) (q (q (q (w 0x19ec21d8a038bb6 0x251221dc05d0146 0x271c31f49458cf6 0x11b421d89450bb2) (w 0x28c33d83971406 0x162c436405d80ba 0x28c2e9843b8a8a 0x230231fc4bf097a)) (q (w 0x18fc2208a271b86 0x1eaa31fc0a300ba 0x9cc1cb881709e2 0x122c6b88d8900ba) (w 0x13c62208447009a 0x26ca460c05b199d 0x184c25f83110422 0x174c4e38546928b))) (q (q (w 0x18fc02e839708da 0x16c5b444f189e2 0x15ec4a28a348a8f 0x13c44d9c61909ee) (w 0x13c61cb80a30c7e 0x154231fc49f143d 0x271e2e880631722 0x16562698b450b29)) (q (w 0x25122f6c5ed09e1 0x35ec2e980310b16 0x28c25e84bf0c7e 0x271c2f68b45072e) (w 0x17b44d9805d09e2 0x28a02ec3970146 0x133c02e4397899e 0x110202ec4b90146))))) (q (q (q (q (w 0x333c0688ceb1a72 0x11a427e85d70c1e 0xe5c05184d300ba 0xe9467c88a0872f) (w 0x122c24f804d082a 0x9cc2348441088e 0x13c65c58d90882b 0x1ed43e582ef14b1)) (q (w 0x2a1463a84f1105e 0x362438b82730096 0x11a4222848b0672 0x35846218da289e3) (w 0xce42788cf50536 0x253422284830916 0x13f438b8d89082a 0x10541a38b6708d2))) (q (q (w 0x36241cb8717097a 0x13f42eb8615133a 0x133c02e80a308d2 0x10ea02ec4b90146) (w 0x28e25e84bf0c46 0xe5e40a86330f25 0x128426988c10891 0x105602e84750146)) (q (w 0x35c2051c05d0145 0xafa051c0a3082a 0x6c411284130936 0x6c666c849f0906) (w 0x20ca15fc2d9114d 0x11d220ac8270a5e 0x10ee22484411182 0x1514018860f0362)))) (q (q (q (w 0x12fc26980a30af6 0x28e2ca805d097a 0x11020d8c4a10c45 0x34441f849b988a) (w 0x33bc0d884d10012 0xc402e84d30612 0x28c10a84bf097a 0x6c653383be8147)) (q (w 0x240688c3b0b76 0x28c268886d03aa 0x33aa051c4bd09a6 0x28c43681d58612) (w 0x1ed4662885e8147 0x28e26780a289e3 0x11222a2c7310f95 0x8546728009188a))) (q (q (w 0x134c051805d09a2 0x14a45a685c2842b 0x36246c988148b2b 0x8542f6c48b0942) (w 0x28a43d5463f80ba 0x173439f885b0e2f 0x2a413988151b3e 0x34fc19c80c7173a)) (q (w 0x5d45e0883f002e 0x13d402d815302da 0x18fc269858b0012 0x11d425e84d106e2) (w 0x2a602e80a31b8a 0x2a427a89130601 0x13441b8886d0b16 0x18fc02e84bd097e))))))))) (q (q (q (q (q (q (q (q (w 0x18fe43584f48153 0x21ae2c5883f82da 0x2a602e85ed0151 0x1e22450c6170af1) (w 0x1cd2460cbb518ae 0x1cd634888e306a6 0x251624580d31a99 0x228402e80a3042a)) (q (w 0xf6c2da42158152 0x81421d834d1806 0x134c268837109ea 0x15ec10a803100ba) (w 0x251405484bf097a 0x2a4450805d0146 0x20bc61388288147 0x81626883be8153))) (q (q (w 0x1e6c10ac7351295 0x28e26780a28877 0x28a319c6330f39 0x2e542fd40a38972) (w 0x4ec0bd83968f3b 0x4f42ff82bb0a4e 0x8cc1278251058a 0x373c14487410d22)) (q (w 0x9ac40a850b0b86 0x142e22084750136 0x2264119827b057d 0x6fc2e1874710fa) (w 0x294135850b102a 0x13423a809b014e 0x370c25c84490882 0x18c2052c0a300ba)))) (q (q (q (w 0x23c02c865d0296 0xd406f844508ea 0x217c19188a7009a 0x363c6e78d490466) (w 0x375448586df0c76 0x8c43a0873f0e96 0x205469485c30432 0x12f42148b950c1a)) (q (w 0x34e419c84b9097e 0x4e450f83c10046 0x13640dc82bb058a 0x370c43680a50662) (w 0x37f206fc05d0146 0xb1406f8d8912f2 0xcc426c81b90576 0x370c43680a50672))) (q (q (w 0x1742f6805d0146 0xb1c1448d36814b 0x20543e280df846a 0x29425c80a300ba) (w 0x23fc4498a78837f 0xc545aa42319392 0x34e41188d5684f7 0x28c02e81bf0672)) (q (w 0x1742f680a5097e 0x6fe1698820814b 0xc40dc888b0575 0x16b215fc0090463) (w 0x13ac2b481270846 0x308c623897108aa 0x1bf437189cd16fa 0x37f43ab87510676))))) (q (q (q (q (w 0x209c41982d91096 0x1f7440f841506ba 0x49e01881ed0ffe 0x205a191c289049d) (w 0x49c05288a10c3a 0x12f425c80a300ba 0x29605288a1097e 0x1cd446085e30645)) (q (w 0x1a444718a2b0506 0xa0e06f87ca824f 0xbbc2a286ab12a1 0xcfa191c7b50f96) (w 0x308c01f807307da 0x241c1ab897106fa 0x1d1c43e86c706ba 0x1fdc2e1873f0dbe))) (q (q (w 0x54c138403f8f56 0xd74483806709d6 0x1fdc2e1874710fa 0x2f0419c880f007e) (w 0xcfe3ea84a110ba 0x2f041bec05b0e99 0x7dc19f83bb168a 0x29405184b90c1e)) (q (w 0xfb423a872287db 0x12e4051805d067e 0xcfe05281f70c1e 0x3d42448b451781) (w 0x17dc2fd854901d6 0xcfe05284a1067e 0x1eb21f6c4970061 0x1f0c01881bf190a)))) (q (q (q (w 0xdf422441bf903a 0x1e8a285c0a509aa 0x1ee401882d3190a 0x1102169c7db0fbe) (w 0x17425c850b08ea 0xce4092803e8a17 0x188c0fb81bf05a6 0x28c05284bd097e)) (q (w 0xfe02e833f0972 0x142c2458d41102d 0x170c3a088e3007e 0x205419f80a503ee) (w 0x126c224403f80ba 0x49626a84d70012 0x104c29281d70b69 0x336424f848114ba))) (q (q (w 0x12e409241d78946 0x28c02e80fb03ae 0x29425e803f0aea 0xb3c0e98498824b) (w 0x2d044c182890792 0x238c3fb87c112d6 0x1d1c36387410d22 0x11dc2e1813f0b86)) (q (w 0x12e421481f7102e 0x29401f80a31142 0x17440a81250672 0x28e2de82ac807f) (w 0x882052c9990d75 0x141a38def1c1e 0xf647078488824b 0x30ec15f41d78696)))))) (q (q (q (q (q (w 0x4940eb83bf19da 0xc2425f84bd007e 0x65a110c551062a 0x35f412742bf8a02) (w 0x242c3488811057e 0x33c41518d430e82 0x544101820b04e2 0x3384494804d071e)) (q (w 0x4945e080031392 0xb84171834b1bde 0x1742ff82c519da 0x4961108309007e) (w 0x17409283090601 0x16c2358442824b 0x12f409280308443 0xd2c6004125897e))) (q (q (w 0x143461042d38042 0x110423583368603 0xcde25e803f024a 0x23fc18a85ff1aa9) (w 0xcdc19c8d3914f2 0x230219bc125097e 0x1d0415f833f91c6 0x350c1518913040e)) (q (w 0x188c141888d19de 0x54454384d91b12 0x21741df802307b2 0xc25f84bd0892) (w 0x17401f8ce1000a 0x54c47a876a8507 0x183c5758217033e 0xb140f081e503b6)))) (q (q (q (w 0x149c43f85ff0bee 0x242c42d8d4909b6 0xa8c3a0873f1b3e 0xa921e4cd4319e2) (w 0xf24186826b0112 0x355425c8bf500ba 0x31c1c98395004a 0xd2c4a68d39088a)) (q (w 0xcdc67082830672 0x2082044c125007e 0x386c3e541259bb2 0xcce1998a828507) (w 0x12fc25e80890061 0xcde6c48d928113 0x22604484a10916 0x17ec0eb81e90aa9))) (q (q (w 0x164a0ebc4a10bee 0x1104224846b14ae 0x224107803f0c22 0x14546d280a883d3) (w 0x2a638788e31b12 0x1b2405483ef1771 0x139c19283450d7a 0xf34471887d024a)) (q (w 0x170c6aa87410e8e 0x11dc0f480a9866e 0x75c2ab83770852 0x2242c5803f0c1a) (w 0x49419c8d54824b 0x22401f860d03ae 0x49449480a8824b 0x155c1bb842908ee))))) (q (q (q (q (w 0xfc30681d70c22 0x496044820f0b16 0x10a423b8ceb0151 0x155c09281d706ee) (w 0x162c01f860d0c22 0x12fc25e80310112 0x1c52044c05d102a 0x37c3e040a98612)) (q (w 0x7dc092c81501bf 0x75e044805d0942 0x12fc25e83ed0111 0x7de267808883d3) (w 0x31fa192c30d1a49 0x1ecc3c082790a6a 0x37c41687c91066 0xc043a68045064a))) (q (q (w 0x1104235805d03ae 0xfd41dd804d007e 0x7a4224885d0666 0x21b404484b903ee) (w 0x7de3118c8481bf 0xfc23584d713c9 0x363c39943018112 0x2a14025804d102e)) (q (w 0x135426b800903ee 0x2244368ddb0a4e 0x336424581e90972 0x75c06f84810906) (w 0x222025c30100ba 0x11ac38140df8e9e 0x1f246e9883283af 0x1e1c4cb876a83d3)))) (q (q (q (w 0x216c50a8da70292 0x170c3a0873f0d22 0x20cc29a81e883ef 0x7dc49a41e9905a) (w 0x17fc1628cd302f6 0x205414489790a4e 0x14dc55c41f78546 0xaa202cc77f00b2)) (q (w 0x3c04b810701fa 0x1a043278641038e 0x14dc2b086430c8e 0x164409800f83a6) (w 0x1660e98235049e 0x18a429b81870ff9 0x13a40b086730c56 0x137c0e9814300b2))) (q (q (w 0x1aa4348890b12f2 0x21f43a486650e82 0x203c3e085c30e8e 0x942ff80d9058a) (w 0x122413987530a3a 0x37544e9816b00ce 0xddc214817d064a 0xcc1a583390a26)) (q (w 0xc3412b849703da 0x12e42508ce1190a 0x12fc0188587099e 0x12c04480df097a) (w 0x3c3cc4059807e 0x137c0a482350ed6 0x1d04354890b12f2 0x170c3a486650512))))))) (q (q (q (q (q (q (w 0x5244c3876a801f 0x13a43e084df001e 0x14742ff82c5073a 0x54c0338bf50912) (w 0xa241528d3304d6 0x242c348887d00b2 0xddc2e187410e8e 0xc1a383390a26)) (q (w 0x1284670849703da 0x22402584cf007e 0xc4186805d0972 0x205406f84bd097e) (w 0x13459e400f80ba 0xb140fb8395049e 0x149c34885ff00c6 0xa246a189790e82))) (q (q (w 0x205451584a10672 0x128467084cf001e 0xc025803f00ba 0x12fc01884970972) (w 0x3e04484bd01be 0x204c4bc8535102d 0x125c007805d03d2 0x22425e84bf0062)) (q (w 0x1b9a007c04b0672 0xa1c63f404b844e 0x1124074866280b3 0x12f401f8c0105a6) (w 0x378424e84f08113 0x252a04bc9510e82 0xc9450740d9824e 0x3a64cb878081bf)))) (q (q (q (w 0xe8207ec1d50111 0x13406c801106ea 0x73a06cc46b088e 0x350a083c2970022) (w 0x122c06c80d381a6 0x41c536832481b3 0x2da4245821501b2 0x228425e80fd102a)) (q (w 0x2da402e80fb0972 0x21b401f800f0112 0xa841c88c308113 0x8940b881650b6a) (w 0xbac5ce8b4700c6 0x8c406481b90e0a 0x12e4450805d0612 0x3c2c184bf097a))) (q (q (w 0xa82031c03f08d6 0x22440568bff0022 0x18c6bd40ad88d6 0xd1c0048ae508d6) (w 0x18e0448d39007e 0x1ecc3c0844d1321 0x353c04b88270ffe 0x54c0b881650eaa)) (q (w 0x6e41628b4709a6 0x228423b83090462 0x160c19c84bf097a 0x25e02e84b9001e) (w 0x29dc47e85e31519 0x238c354835312f2 0xc8c6a187411216 0x5c413840d99456))))) (q (q (q (q (w 0x10544d440fd861a 0x3f406c87c91066 0x12e40318a6d012e 0x3c19c805d1142) (w 0x2d401f83470012 0x85a031c0891a72 0x313204bc30d02e2 0x5340cb40d98612)) (q (w 0x41e112850702ca 0x1f243ff80e90f65 0x1cd434e87411a86 0x2e7405682a3020e) (w 0x8940d7809701b2 0x128c66c8483087e 0x160c00480630916 0x17400788a10972))) (q (q (w 0xc401f8089068e 0x350a031c4bf097a 0xd4a044c8150b52 0x1ffc3d98781026a) (w 0x25e06987c91066 0x30ec18481b10579 0x1400788a101a2 0x22429d89c8815b)) (q (w 0x3c4508449008a 0x88425e84bf0062 0x22602e803f00c6 0x222069c30d01bd) (w 0x18c25f8031015a 0x4cc1c44089897a 0xe3c1528217088e 0x13e46848175116e)))) (q (q (q (w 0x25c4e4830d01a6 0x228401f805d03ae 0x75424585830972 0x33641128003000a) (w 0x12fc03180310112 0x1d02044c00f097a 0x3666a18633067e 0x3643e489a91065)) (q (w 0x85c4e480d302da 0x16e429381dd0c1e 0x35ec1c683931516 0x2284572858319c2) (w 0x12405a80ad00ba 0x34e40638025044a 0xc401f80890696 0x3c25e84bf00c6))) (q (q (w 0x34e27c80fa815b 0x460b680110331 0x13d40f383810b69 0x10ec112816d0022) (w 0x160c02e80d309b2 0x3364044848b007e 0x12fc018800503aa 0x22840318003097a)) (q (w 0x16d206cc0ad001e 0x13d410b838103ba 0x160c18689c902ea 0x3c66c8225007e) (w 0x228406c809681bf 0x37c0ea848b0972 0x12fc0188089015a 0x3c0698063097a)))))) (q (q (q (q (q (w 0x2dda031c05d007e 0x5bc66e40898382 0x12f41f68062812f 0x17409240ad897e) (w 0x31c58d40d9815a 0x12042a0886c818f 0x3c03180d919b2 0xd8c09180c681b3)) (q (w 0x89426b80250012 0x33843a640df8822 0x6cc6bb81ea81d3 0xce42088a5d004a) (w 0x36445080ad05ce 0x3ee01f800f00c6 0x37c07d80c70e99 0x48c45080ad05ce))) (q (q (w 0x18c06c834701d2 0x205425f803f001e 0x12042a0403f80ba 0x3c436803f19b2) (w 0x2d2c3e8400f80c6 0x1d044858264807f 0x1fda02ec8150b86 0x203c3f387d5069e)) (q (w 0x176007805c80c7 0x17da056c1dd0385 0x2042063c5fb04f6 0x1a1c3fb40d98cb6) (w 0x232453087e71022 0x3c25c85c30e82 0x2da465386bc81bf 0x24b40a18b33068a)))) (q (q (q (w 0x1fac1448c131106 0x1d0448583770fc6 0x3a62e1873f0dbe 0x5b4227835509e9) (w 0x1fdc06c84170a02 0x1cfc36f87411216 0x41e2808bde81f7 0x17406f80fb01d1)) (q (w 0x3c25c85c30b16 0x102a06fc8151026 0x22ac1d6859510a6 0xcf4298880f0ebe) (w 0x1b7c3878417023a 0x170c3a0890b0e7e 0x204c40887e70fee 0x1741bb800f08ee))) (q (q (w 0x17640a84b901be 0x1f0206fc00f0fcd 0x13fc43540e98e2e 0x105c2948b6281f7) (w 0x105c5158c3d1456 0x47446887bc823b 0x3ec28d8615111a 0xd5468287f681f7)) (q (w 0x35142c58a2b020e 0x1a944a384f4823b 0x9d438e85bf06aa 0x36843c3412385de) (w 0x49e20b8122824b 0x49c3c782c70d69 0x496515812505de 0x49e370890b01b1))))) (q (q (q (q (w 0x200209ac41708a1 0x4d20a6c78f0e72 0x9cc033814d024e 0x18541aa8d0904e2) (w 0x5d4186888d09ea 0x13f43e0811d024a 0xf0c06f858b01f6 0x3425c84bd097e)) (q (w 0x204c408805d001e 0x1dac4c7878680bb 0x47627d886a81f7 0x48407380f10579) (w 0x49600b84711862 0x2aec53f852f072d 0x34ca092c2a1024a 0x349c092817509a2))) (q (q (w 0x2b043c641258612 0x253a093c7ef0f76 0x4d63e487b9192e 0x341c244832b1121) (w 0x39c077802101e6 0x12fc25e8c310242 0x5c25c800f08e2 0x1bec4c7878081cf)) (q (w 0x234437d87b3082e 0x28ac15080e70eaa 0x3c09381350972 0x238c1e3828281cf) (w 0x1fdc3a0873f082e 0xc34693879b12a2 0x474092812701ce 0x17425f84bd09a6)))) (q (q (q (w 0x115a073c00f0972 0x3c18480d11a4e 0x183c2d940ef800a 0x4cc0a8821703ce) (w 0x2b42da411d8b06 0xa8c1c3830d0096 0x4740088199057e 0x160c113816d020e)) (q (w 0xa2437d401189a6 0x28ac09387c90f7a 0x1aec4a587b2815b 0x1e3a08ec4170246) (w 0x2b408e87ff1582 0x2b609385831456 0x2b40ba830d1a65 0x333c00280ef0022))) (q (q (w 0x3c07380d309a6 0x4602e84bd0972 0x1b7c056cb2f0fed 0xc2427640d38e7e) (w 0x17438f84770b86 0x386c3e040e7902a 0x39c3f384170e7e 0x4bc14485c7001e)) (q (w 0x4425c800f01ce 0x255a008c4b90fee 0x244427a8a31070a 0x186427b8211040e) (w 0x160c008800d0bfa 0x4625e800f00ba 0x185c38c405d899e 0x34c2e140e78b0e)))))))) (q (q (q (q (q (q (w 0x1584210811481df 0x1cc5cb8c23089e 0x2a5c12e815d00e2 0x173439f885b0dbe) (w 0x1e9424282810476 0x2e5c11e86fa823b 0x114c140807100e6 0x1f0c3de87a1089e)) (q (w 0x3bc09740719872 0x3c25c8011092e 0x203c42387aa80e7 0x1cfc36f807110b6) (w 0x4424b812f0b86 0x1fdc00784b903da 0x1d2038c0730972 0x2bbc01a88ef01fe))) (q (q (w 0xb1c44288a7176e 0x203c0a383610512 0x18ec3a0869103da 0x2bc403382570e96) (w 0xd62e1873f0dbe 0x2b2039c03313b1 0xd43e040ad8972 0x1b7c038830d015a)) (q (w 0x125c09785c30e7e 0x3c25c805d01be 0x39c25c87f70022 0x4743dd40358022) (w 0x1eaa038c7e30fda 0xd7c3e080ad822a 0x34c42d87f706c2 0x6fc03885c30e7e)))) (q (q (q (w 0x1c60f68623190a 0x2a5c0958b1103dd 0x18ec0e482ab055a 0x238c354885b0dbe) (w 0x25dc3a0873f0e96 0x121414085cb0476 0x1fc43dd87a5059a 0x216c05640e78fc6)) (q (w 0xd841af85c30e7e 0x1fdc3e0880f01de 0x1c82056c51301ce 0x1bec2b982410c5a) (w 0x9c4139815309d2 0x144c0f6860104d6 0x19c07e8073061a 0x1b7c1b0835f15e2))) (q (q (w 0x1d1c39f80d310fa 0x37c40787c10b2e 0x12fc0388477015a 0x1740978035097a) (w 0x3c25c8011092e 0x4424b812f0b86 0x1fdc00784b900ba 0x133c00640358972)) (q (w 0x4401a800f00bb 0x3e25e84bf0062 0x18aa008c4cf1021 0xac43e040358592) (w 0x1eaa038c5c30e82 0x1672039c7c105de 0x1492056c21d0a5a 0x158c6ee40d3836e))))) (q (q (q (q (w 0x1a44717843281bf 0x1cc12e40e79192 0x30443cb40ef8f56 0x1fdc65c87aa81fb) (w 0x456007881881ff 0x232a08ec69f19f9 0x48e14382d9091e 0x18ec126817f1761)) (q (w 0x33f43ad86930d3e 0x49616c82fb12d6 0x49e53a893f12d5 0x2032095c1490c6d) (w 0x2a7c24c41358832 0x91c16f86bb0c8e 0x238c4b789911106 0x242c62381430a66))) (q (q (w 0x5963698802829b 0x5ae20c84170fe9 0x12ba00cc00f0031 0x3c266417187ca) (w 0x5fe08b8175898e 0x340427f809f1a19 0x17620cbcbcb02de 0xb6465d41af89fe)) (q (w 0x189416b86428363 0x1aec5b882550472 0xe2c00b41b38d22 0x6fe3078d208373) (w 0x20620e1cc8d102d 0x73e409880f13ba 0x7561ac835b1089 0x10a42368b8712a9)))) (q (q (q (w 0x52429a89a283af 0x7a6236870283cf 0x2a44203818b1a15 0x1140418b3d0996) (w 0x1172041cc17116a 0x348c022800506e6 0x186c56c4045888e 0x12a41a641ed8a0a)) (q (w 0x19fc0438445000a 0x7de23081ef822e 0xa64108c0451256 0x2b642ed88b309fe) (w 0x24aa10ac46110b2 0x1284592421788c2 0x8450f421d967a 0x2b4a042c08500c2))) (q (q (w 0x8963e08221850e 0x21422284a9143d 0x142427f821703ee 0x2734647408588c2) (w 0x281a0fbca750ec6 0x1dec3bf876f1bae 0xc4c0fb42318f0a 0x1184042804483ef)) (q (w 0x22042c4ff0a12 0x7a41ef84d7066a 0x8c30a83551656 0x8f62458c1e83d3) (w 0x1d3c120ca4b1031 0x7a422e806700f6 0x90203dc61508c2 0x941a4800909ae)))))) (q (q (q (q (w 0x85c02f805b00ce 0x1ec51e8c1f1446 0x63c137407b8c2a 0x2e7426589eb0232) (w 0x85c201873d1ae2 0x21403d807f12a6 0x118428485d109fe 0x1ee10a861503da)) (q (w 0x3792042c4610421 0xc64506881913b6 0x132c222802f0be6 0x118408b867f010e) (w 0x8540f680670c2a 0x31e423085dd0532 0x45c33f41e980f6 0x31e40f48b3d0423))) (q (q (w 0x118403d85dd0532 0x27b42dd831883d3 0x28ac110424199da 0x8c46f287630d26) (w 0x1f1c48d87c28443 0x37943b189cd0442 0x2b9412082219032 0x87425d804d14ae)) (q (w 0xd2c30a8461167a 0xd541104231810a 0xaf2120c0851152 0x134120825d99da) (w 0x44c08c834b1b96 0x18541aa82310996 0x90604288a906d2 0x208c4158b031895)))) (q (q (q (w 0x9740fb83391062 0x132c08c81130482 0x22a41aa83690462 0x18540f6834b03d2) (w 0x177414c8085042a 0x21603d8c7908c2 0xd5426c8d4b0441 0x295c001800507aa)) (q (w 0x111c6918a3d009a 0x18540f68085183e 0x177414c8c79042a 0x542042c46100f6) (w 0x8401180610006 0x7bc22e4021943e 0x8b4279819883d3 0xd3401184cb0056))) (q (w 0x840f4832d06de 0x307c5118b45043a 0x214041801503da 0x185423085dd0532) (w 0x8603d8c79042a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224854557343762),(5,1144051209986597076),(6,136904634491092),(7,2089179),(8,1892458),(12,136355080093915),(13,1603340846676279314),(14,8539208914063286560323427423821860),(16,9335174018564957577385),(20,222656339492894),(26,1769956439092584476),(29,1396242340805787816),(31,107602294052947599299362901),(34,69521204589672051368296600),(37,72846562137745039782396073),(39,1387141674337247251),(43,1531274456545771549),(44,563009331008839700),(46,136904970035412),(49,1540357530760937672),(56,102266796187730),(57,12483739711),(58,23576045938027306682605586),(61,9335174025711783157929),(65,2832539044521010777936149599114265140839915672),(66,9335174024062515716265),(68,631420149132809441467375648930),(70,9445872506752915439803),(73,153933574250518),(74,93699573259368513571446868),(75,77077581330128137985908905),(77,990909029164458135),(78,75264192600710593008705704),(80,977382834300985491),(81,11584929111147557642266),(82,1878214905463980066),(84,1148521271623278765),(85,1720503712730833002),(86,1657386792662163501),(94,27505866598602031528951835),(99,9445872508402115772602),(105,8781713157803979792557),(107,9335034398176925941915),(108,195728774594673),(111,1612350795918270511),(112,6491123774565774360724352868352029),(115,1032469801194174106426063339541),(116,1396218151280508966),(119,11437819095289929547798),(123,121510263193749),(125,55012323583069371478007848),(126,1080992564704550952),(127,963870386016632891),(128,210015244001311),(131,8781690621113876734121),(133,7969853728537095381128),(138,1794174),(142,20871897150),(143,1297054836503805975),(145,4612095893827939090457),(146,38388006873144859419885609),(147,837769594772889692),(149,414377900465750057),(151,8486488679886760657016),(152,8560118009301235474568),(153,1400997),(154,1144034160575946835),(155,126456052408487),(159,25301065836),(160,107598382784731776127565842),(162,169328146489385),(163,1523763),(166,229256563875924),(170,1612349146650714147),(173,59485244978699422901676454855594704914),(178,9372081028507381710934),(179,855785096552456355),(181,119861129420883),(184,1067474622353146012),(185,1040435979809480854),(186,14362984606),(189,574473698252265855907775398024),(191,14362984599),(193,56629412683817),(194,162730472685576),(195,1612349146651091011),(196,1071985917353828522),(198,77380144848956864553386152),(203,616566683636520779652487520409),(209,104576031414278396456689707),(211,486439342995816521),(213,51081728073699898599890998),(214,11807303349947962114093),(215,1153058409308160169),(216,4686035978764266389524),(217,1032466778547511616732488040468),(218,846779545894019226),(220,128106460676233),(222,1058450378587398298),(223,77682892718092603582914710),(225,138553096568925),(226,1342104578082299938),(227,1342130966160039973),(228,114859537981652103437107245),(229,1531292598890307604),(230,11216124833512066236456),(231,210023768522982),(234,31132533399492327435911186),(235,76775977001475885534470167),(236,1153058407294771353),(243,231455587180585),(246,9335174030109829669033),(248,1914091971288031279),(249,117660227125299),(250,8633932013241286017178),(252,6369414459848786694579663816376346),(253,1720571878760570927),(256,126941269622481847776002086),(257,16107577515),(258,1053969320223801547),(264,100065759912085),(266,9445872513348642971817),(267,75264118741675603815604374),(274,1387210943167143956),(286,1121514519011033181),(300,1153054011597381808),(303,1396146674501730326),(306,1603413424444440776),(326,9445881516147971907742),(329,195721459048525),(330,46733874995221),(343,1531341535278465092),(359,1387159816480686109),(362,169328549142548),(366,25502392365),(372,70730646904592900950057044),(377,1896084166358220836),(394,131957302050973),(397,12617998495),(402,1148518522038853782),(404,16108044397),(405,1053955576194228371),(407,119860593516741),(423,1540287703248707657),(427,188022327418947),(441,126457260597442),(446,1058463023440797845),(449,129205636620437),(455,106663500767381),(462,1387235141550932070),(467,1144051209248342203),(468,8389599324),(472,1616854396015837225),(481,136903896236219),(483,208922914275453),(490,7969961822627082551445),(497,8855491114252897206356),(499,76473265944734366996922555),(507,963885232645791938),(512,1076488967493869762),(514,1076469725167837367),(525,213860716535842),(526,13135613063734309330972),(533,5192893617573557370555400063418538),(535,1878047777616183332),(542,14057256753761316438052),(556,1121514518205628585),(557,628944269017322669823413698714),(575,7017939052736485233372188291481618),(579,1053962721878622367),(588,3431499767861028945948),(598,138553297944788),(600,208922913775729),(602,9408893422719886155930),(610,17047437526),(612,17047404719),(665,23891632173),(668,1896147400223523016),(675,127007888449685),(676,139104127639708),(681,4612194985665601437744),(695,64685353669692101000380466),(696,25301565567),(699,1144046262452437160),(700,1153060609002791125),(710,684594977820868663),(711,1725010614383444168),(716,1121528812796190873),(719,9408681751889541669027),(721,1148557009912471767),(723,1058466322579964091),(725,1153061708514156719),(727,990909029164490899),(733,103366643802266),(735,28991701042),(740,544986138151419923),(751,9445854494552153727129),(762,414381199202000932),(773,572017631319015474),(786,213859441066002),(787,486435494503677977),(788,216058464321554),(789,216059135492124),(790,218257487577106),(791,222655534088210),(792,220457182003228),(794,69826169856038),(796,3514709),(797,3547457),(798,27716632626),(799,71939646596769812619788454),(801,213310356422684),(802,2878034374362090684444),(803,217708402933788),(804,8458710629300250961646065736499221),(805,222656205258780),(806,28454830130),(808,1139541013624758459),(809,217708537167902),(810,28253503538),(811,28723265586),(815,3252503),(816,3187055),(818,3514649),(819,3219739),(823,3514711),(824,1153061708312797359),(826,3252519),(829,1148554810352263352),(830,3481897),(831,819742003801809045),(833,3219755),(837,563009331009085466),(840,3416373),(841,3449141),(842,2924853),(844,3547445),(845,2924855),(847,3449143),(849,3800421132487614603289),(851,3383611),(852,3416379),(854,3383643),(855,1387155418501275673),(856,4665484103398464323853827831218232),(859,486435494503718932),(860,3416411),(861,27985068082),(864,968380583385440407),(865,3252551),(866,30830486416546752907984914),(867,3481929),(869,3219787),(871,1153061708514123951),(872,3318097),(875,544982289659494420),(876,3449173),(878,414381199201959986),(879,3383639),(881,3449175),(884,69827377668151),(885,4169428064409286533161),(886,11806479219253901189161),(887,8518876980510760177323818441203762),(888,56628808704041),(889,195717633564693),(890,20670013481),(891,1121523314298650777),(894,3449189),(895,589329584920751820728394309790),(898,138554371448988),(900,1121514518205505689),(901,69825901224009),(902,1720503715952509055),(903,3416427),(905,3481963),(906,855787295844196525),(909,226503422304292),(910,47834259308594),(918,3481969),(919,1612417324895051814),(920,172627486793754),(923,4612172440176251256852),(924,563012079788163113),(925,968378385838825619),(926,118761551593629),(929,103371644043211582743412818),(930,9298140916629932441796),(938,100066833662009),(942,572019282264178729),(943,128658296414319),(947,23019380846),(950,12215058489),(974,9445872497405590020283),(983,1121499123834806441),(984,1121515067961434281),(1029,8043757814362546061384),(1037,1720507014755827839),(1042,7748766872050261587590893558546460),(1052,1040440928081731734),(1053,972895730301067417),(1054,544967994263355412),(1055,589329584920738304981307089065),(1056,37783101309053563436679236),(1057,215509513912350),(1058,2877989338365145890834),(1060,4665484107629188111613372104613961),(1061,25502392428),(1062,25502392433),(1063,1720444884026351671),(1064,170436517158934),(1066,8120844338),(1067,38219686411669016857175189368389943432),(1068,1153058408100339881),(1069,3383607),(1070,990912328102264981),(1071,66524480462884),(1072,1080995317913796767),(1073,25692477869171840758489106),(1074,1612350796187099174),(1075,139103053766828),(1076,3394592769464886288409),(1079,14228717637),(1080,93695551328666912121307177),(1081,26297162121900239830269977),(1082,3481957),(1083,486438793239928882),(1084,103366643671194),(1085,995399983804162202),(1086,3481959),(1088,10201243669),(1089,23891517517),(1090,1387225245946150962),(1091,1053944575909773375),(1092,113812272791734),(1093,140201558532283),(1095,140754468577483),(1097,9335133493865227976861),(1098,27985420365),(1099,1630365194897940522),(1101,1148554810352263383),(1102,195718774595620),(1103,3383655),(1105,1387177408666730532),(1106,1121523315238314134),(1107,544968544019169300),(1110,1540287703517159503),(1111,572015983461023794),(1112,3137879),(1113,1153058408100077721),(1114,1040449725718405270),(1115,9408924972109151125670),(1116,544992184458739750),(1117,8120729636),(1118,1612349146651025481),(1119,4464621033075992297528),(1121,3383679),(1122,25703686200),(1123,4563886121),(1124,3416405),(1126,22885007401),(1127,382851053202513945),(1128,7896107275837910982715),(1129,76774685706865583722578012),(1130,27918278712),(1131,25703686199),(1132,4058747614811979849778),(1133,2548021),(1134,1153058409375523017),(1135,1153058408234655928),(1136,1121523864994226360),(1137,3416445),(1138,3121529),(1139,563016480049299512),(1140,1153061708514517182),(1141,20737310770),(1142,208915598639163),(1144,544996034964029478),(1145,572019282331656240),(1147,1860056470931521615),(1148,8523309097),(1149,195721459277860),(1152,3449209),(1153,990910679573176521),(1154,1153058409979502793),(1156,139104396091548),(1157,3416421),(1158,69827109437496),(1159,21542428713),(1160,1153058409979633880),(1161,113262516822174),(1162,1139539913106489500),(1163,1148521271623344282),(1164,1612358493171146790),(1165,1612358493171146822),(1166,3121493),(1167,3121461),(1168,4612100382582213328932),(1169,139650796044455),(1170,1148554810351902895),(1171,210015244574799),(1174,66528037658660),(1175,1414199006632304666),(1176,208915598811195),(1177,1144030867007455301),(1179,210562315862086),(1180,25636626487),(1181,23891640361),(1182,102768066577119802993655900),(1184,4686036005156035461182),(1185,1720477324451766382),(1188,8523817022),(1189,3407993),(1190,8634062631925674623125),(1193,968391031162069145),(1195,77380144830941916288123055),(1196,118761551306910),(1197,136903761928278),(1198,9445872496305608679618),(1199,70126220762173494508462216),(1200,1139543212782493909),(1201,1153060609002741948),(1202,7248240681),(1203,16107151469),(1204,1724995217998938162),(1205,25502392412),(1206,3136275288292529160233),(1208,1540287703248683081),(1209,486436594216632345),(1210,103366643761215),(1211,1697925783156621341),(1213,1153058407294886057),(1214,25569148978),(1215,1531274456680013849),(1216,1558296054712672282),(1217,169332911333412),(1218,175925820317728),(1220,1720444883825385527),(1221,11275313260),(1222,563012082740985903),(1223,391858251517845529),(1224,208915598762044),(1225,1612345296145539113),(1226,1058464122952671383),(1227,1396163717200535577),(1229,195720318132297),(1230,1148554810352115913),(1231,626468994619286449688080244892),(1232,68726657941564),(1234,12483272765),(1235,13208440772759500021833),(1237,1148557009375559868),(1238,1531274456680013844),(1239,1121496923871953046),(1240,210015244656747),(1242,1531274456680013892),(1243,140754467790941),(1244,1387212592837443620),(1245,1531274456948449353),(1246,1657386792662171689),(1247,103371644043195086847918162),(1248,544992185599803465),(1249,23891312681),(1250,463921344993206345),(1253,1612349146650828835),(1254,3449191),(1255,3137895),(1256,4058747612061388652585),(1258,11363577186163091603481),(1259,1121523864994128056),(1260,15771910290),(1262,210015244656743),(1263,8523817070),(1264,1076489516310028442),(1265,140754467790909),(1266,8670942609274144309401),(1267,1612350796187099206),(1268,1387141674337452073),(1269,9187446923243293974664),(1271,572025879535517756),(1272,9371999958214516793416),(1273,1715904447135498276),(1274,4612100382582213328937),(1275,563016481458847800),(1276,116559507521573),(1277,15906152610),(1278,878301993499820183),(1279,140754468831293),(1280,4685981958110806949961),(1282,210015244632123),(1284,8560262144282467025032),(1285,92369177747480),(1288,572025879400996886),(1289,7896062248093343768728),(1290,1387141674538827812),(1291,1139543212782231701),(1292,1139547611097129129),(1293,139654890127590),(1294,873787398487720084),(1295,13691846853),(1296,140202162634926),(1297,1121517267924459668),(1298,17114521774),(1301,12483739699),(1303,1396172513293557801),(1304,77380144857964063674138800),(1305,3136275287742773346345),(1306,1148554810352271576),(1307,139650796044462),(1308,13758865594),(1309,1540278906820108367),(1310,139103053717676),(1311,1040435979876753577),(1312,981901272838471763),(1313,382846104460787753),(1314,534855084150499426909029597330),(1315,210015244607591),(1316,572025879401054268),(1318,855786745417285800),(1319,1058450378654703791),(1320,3121495),(1322,188022595969094),(1323,10403119253),(1325,1058450378654703789),(1326,132507057873052),(1329,77380144848956864285180080),(1330,1153054011328946352),(1331,16913113277),(1333,65289853509024612403929224),(1335,103371644043204984465670198),(1336,210015244214327),(1337,103371643980144687702491190),(1338,210019204644991),(1339,195721459228740),(1341,13355951675504417628234),(1342,1144042956669296749),(1344,25636626491),(1346,117659959230615),(1347,1139540462862442682),(1351,9445854489602069692568),(1352,1044953874698936456),(1353,7969961830873486770324),(1354,8781713157803979694253),(1357,9371846771499246215250),(1358,188022595969046),(1359,218259165700130),(1360,3984879570974465810487),(1361,1531273906789957709),(1362,5503410217),(1363,25703366706),(1364,69824491774007),(1365,27918327867),(1366,1153058409375260825),(1367,27985068091),(1368,1153058407294886041),(1369,136905372803174),(1370,1153058409308414153),(1371,1144016572148334655),(1374,1153058408100192409),(1377,20737310779),(1378,176480139984955),(1379,995415378645057725),(1380,1612358492499599401),(1382,8781505959783715618859),(1384,990910129817288857),(1385,1387141124581638164),(1386,131954080358574),(1387,229254281846834),(1388,1153058409375523029),(1389,15906611389),(1390,17047027771),(1391,28253315113),(1392,4169243416824362975273),(1393,131956831412335),(1394,15705137349),(1395,1153060608599883932),(1398,1387155418232799261),(1400,188022327517206),(1401,1153058409308299417),(1403,196279737876572),(1404,120410953072798),(1405,1153058408234410137),(1406,1144031967324389459),(1407,8052849504285466541877236003528728),(1408,27918327870),(1410,131957099847791),(1411,128651384184935),(1412,131957100691567),(1413,11275329595),(1414,1540292101295194191),(1415,4169446102448839639090),(1417,196271215050812),(1418,25569517630),(1419,10182981076687983411221),(1420,72544109439018734414512264),(1423,855785096552505507),(1425,120960977551519),(1427,10671521939),(1428,229256563925051),(1430,1441221707330707497),(1431,188022327517254),(1432,229254282010674),(1433,188022327386179),(1435,563000534916071460),(1437,1896048432230318100),(1438,1139531116745236628),(1439,990910129817329860),(1441,68727597391913),(1442,13624737989),(1444,1720444884228071486),(1445,1603343596932210761),(1447,508965587268288553),(1448,69826572542020),(1449,1035932929870848162),(1451,414377900465750066),(1452,1715922041670615114),(1453,572019281995685929),(1454,1715933587817988176),(1455,10182981062394332225554),(1456,990910129817362633),(1458,9187518980837935972488),(1460,1892498),(1461,28254355538),(1462,25703719020),(1463,231459680608341),(1464,27985068067),(1466,1459212463790161989),(1467,1148521271623344298),(1468,9187406393047214530718),(1469,463918595878494263),(1471,1342104577746755623),(1472,529889116310761553898064273463),(1473,104466155413658),(1474,995398884292640925),(1476,20871528498),(1477,25569361988),(1479,1121526613773295805),(1481,1153060607593390277),(1483,31133049908326391303356434),(1484,188573156950054),(1485,23891681325),(1487,120960977592474),(1488,3136257265096450080786),(1489,1121523313560445097),(1490,1121515067961442473),(1491,1387177408465354772),(1492,1153058408301404313),(1493,1153058408234295449),(1494,139654084771951),(1495,103366643761311),(1496,11437553313642615029798),(1497,169328549183533),(1498,208915598770235),(1501,8855491114250145751124),(1502,463918595878494258),(1503,945890769034245210116815806546),(1504,1139531116543770772),(1505,8855491115352408834134),(1506,1751970081485447198),(1507,3394610784963108724761),(1508,4612100382582213328916),(1509,1121523315305283753),(1510,170430141227039),(1511,579413671530262612657850040474),(1512,1441220604396503088),(1513,572025878260391998),(1515,136903896236178),(1516,1144045709810909342),(1517,1058450378587496602),(1520,1711436583985127484),(1521,1441184869865873447),(1522,1387141674337361955),(1523,1076486766054400162),(1524,8486331036854419472534),(1525,131954214576300),(1527,1153061708312830135),(1528,1612415124798767214),(1529,11363757330147246841881),(1530,117658147291287),(1531,837769594772381754),(1533,169328549060628),(1534,119310435016898),(1537,130305551278274),(1538,414377900465791026),(1539,995399983804268701),(1541,103914050592914),(1542,1396149973036711974),(1543,170428463505446),(1545,544997684500004920),(1546,100065759912082),(1548,77380440019353652018593846),(1549,195721458982985),(1550,1153060609002799291),(1551,1121517267924459716),(1554,1724912746170351664),(1555,1630365194897940554),(1556,1148554810351870127),(1557,1153058409979240617),(1558,837769594638147638),(1561,8523497527),(1562,572007186294095922),(1563,15906439365),(1565,990912328102273171),(1567,72543445338214381611319408),(1568,1121515617717026965),(1569,68727060791364),(1575,12483240018),(1576,1540278906819698713),(1577,11363577188362517512217),(1579,8389492777),(1580,855786744746107034),(1581,1121523865061089433),(1582,107603769792480643291897941),(1583,208915598581789),(1584,1540287703517159497),(1585,1387177408465395732),(1586,1144042960427745383),(1587,1153060609002922204),(1588,25637077119),(1589,1612349146651041871),(1590,25636626463),(1591,9187564043225441697945),(1592,9482747969503688581270),(1593,107212853936277),(1595,23019012146),(1596,1121523864993865881),(1597,563009330807717908),(1598,8633932013240480686234),(1599,563009331009093652),(1600,1148520721666203814),(1601,8855513644349823500479),(1602,1153061708111470767),(1603,138551150084245),(1604,616563659809352239834249511062),(1605,8080547707078648873122),(1606,119860995530845),(1608,1035927978377003071),(1609,14094456518576281403519),(1610,12215189561),(1613,563009333223899186),(1614,170428262178838),(1615,486439343130058825),(1617,69827377725499),(1618,8670942610373790417079),(1621,210564866211899),(1622,572025879535648827),(1624,968380583385489559),(1625,4464494916890578542629),(1626,968378385771577491),(1627,119860459299015),(1631,69521130735117019885912149),(1632,986405430141468826),(1633,126456052383783),(1635,130306423758996),(1636,77380661222659848177696918),(1637,118788325313796579814244370),(1640,169328817414163),(1641,12684927138),(1642,8120844347),(1644,121510733455532),(1645,9335137999664885350570),(1646,9408884439712907468966),(1647,572025877857525785),(1649,132507192090782),(1651,1139532216055341243),(1652,1148557009375371451),(1653,995415928467865787),(1654,139101912670395),(1655,1153061707843092655),(1657,1121523865061089449),(1658,1121513418693992617),(1659,1139539911093215405),(1660,136901614297225),(1662,28186763326),(1663,1139547611097014425),(1664,1040432681274646678),(1665,9445881516148173267102),(1669,8781690628810659405990),(1670,72544109294885952004866184),(1671,4612194985665668538409),(1672,77380144857964063808143528),(1673,132507192058014),(1674,9445818463005819003055),(1675,927846539149631662),(1677,1040449724174753967),(1678,130307832791211),(1686,69823399110542519071654035),(1687,128655411134623),(1688,62129789820969),(1690,12544767872495180750916),(1691,66498779274552056322916402),(1693,1035946675981058198),(1694,508965587268436018),(1695,117659959255191),(1699,8855473093253559672903),(1705,93700237423229859704143944),(1710,1860115304400543806),(1713,14832697541),(1714,208922913775708),(1715,1080981572541087827),(1718,9371765736944066945092),(1720,1139531116745236676),(1721,14363033683),(1722,594280739987717656669121085552),(1725,8117553799512148492474),(1727,17047175336),(1728,139651869827258),(1730,126452360945775),(1731,1720507014486941758),(1732,138554573144173),(1733,1148554810352017561),(1734,7896044216645155479575),(1735,16644489273),(1736,14020606488585171869788),(1738,13208949749344904855720),(1739,986394983572717723),(1741,7859231816388424515733),(1742,15704498285),(1748,968380584794800279),(1749,614078712491900883347575062676),(1750,1121523864993988761),(1751,8855473085557985108026),(1753,8707921659766834151599),(1754,1490995),(1755,1135024768069632083),(1756,8707723493685574607012),(1758,9187564044324349452482),(1759,1058466322579832990),(1760,12483289151),(1763,8080547705979137245346),(1764,76774685706857888080920702),(1768,959373384130732181),(1771,139650191056955),(1779,14462756321575989264414),(1780,108210667280679872017924143),(1781,106663500800151),(1784,210022426263679),(1786,900822188578897983),(1787,8523382168581989261470),(1789,1148549312391266462),(1791,1387235140342431803),(1793,986405430275440794),(1795,1414199006632304682),(1796,873798943896707223),(1798,3431499767861029085228),(1801,1148544913002389679),(1804,8670960626971591532706),(1808,563009333223899191),(1809,1396182409099534358),(1810,25637666875),(1811,9335110967619613073595),(1812,1387201054408089659),(1814,1121528811856789657),(1816,75264118629069118711808150),(1817,25569148983),(1819,136902687924377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c1128ad30edd 0x28ac40c881b0ec6 0xf541b784cb0636 0x134c50f8447009a) (w 0x12842f984cf09a2 0x21404180210952 0x177463c82730532 0x7b410a861500f6)) (q (w 0x28ac5d3402188c2 0x29d43b18693102e 0x20e6da824e80f7 0x13404182d9102d) (w 0x8423085dd04e6 0x21663488188107 0x20e041868f1186 0xd340028c151525))) (q (q (w 0x20c222844707c2 0x122c093408388c2 0x118403d804d088a 0x3c4084812080f7) (w 0x2e0c64382bc81e3 0x7a663f87b88213 0x17aa0f6c7631271 0xbc11541ef859a)) (q (w 0x8560b58a4083ef 0x8763c2898f0f99 0x20da110c3410fbd 0x375c5fb422594fa) (w 0x5ac3f14231956e 0xaec118416b842a 0x30b43da421585da 0x2bf4007816a8483)))) (q (q (q (w 0x1e9c55087d084bb 0x9ee20b87e684df 0x4207fc0ff0f81 0x21bc21940118a5e) (w 0x2062141c7e70503 0x265c3e042a194e2 0xd2151c7ab0ef2 0x7c25940358596)) (q (w 0xaae2878ad88553 0x10645f082490d75 0x874401424991c6 0x1924301421d8f6e) (w 0xf8451142b1867a 0x141430f42bf888e 0x2d3a164c5db0bba 0x6c2165c233083e))) (q (q (w 0x6c617d82750466 0x2802169c23318ed 0x1d9c54e42e7883e 0x78e0f1822c8603) (w 0xc4e0a18a9f0d75 0xdb427e8a911631 0x185440c432388c2 0x1d8c37180628667)) (q (w 0xcde267880e866b 0x184a19fc02f0631 0x1e421a2c889080e 0x38a44fc43498dea) (w 0x18f434782c7049a 0x30944a1424d84ba 0x9063db82410462 0x181a1a9c41f11b1))))) (q (q (q (q (w 0xc21adc60303fe 0x25e186830f012e 0x181a187c0f90965 0x22c454e4363926e) (w 0xeac23f43758c0e 0xdb408380308703 0x2a421c4c4c10986 0x1f8a1c5c5dd19f2)) (q (w 0x1dd43c787d1119e 0x28ac4b48a74871b 0x30e06184888727 0x1df21b1c41f06c5) (w 0x72a1cbc7850ab6 0x28bc3e643a1923a 0xeae41187b70f3e 0x23721d6c4a30019))) (q (q (w 0x8cc32b43c98a12 0xf3614086390f56 0xf341efc4191009 0x59c39d89d8879b) (w 0x13046778a2087db 0xa021fac4c11116 0xf7c30387630db2 0xf241fa881905f6)) (q (w 0xf7e1e187e70916 0x20143fb8bc70ef1 0x21a43bc44118786 0xf7c20844158fee) (w 0x1f9c24581af053a 0x242c464841c87bf 0x149c4ff80e68823 0x122c0b5841481cf)))) (q (q (q (w 0x301220ec7e70786 0x20143ea84190466 0xf0c245841d0792 0x27143ea441d8fce) (w 0x26b2210c80f0fee 0x39e464841101ce 0x10740ec8bab0841 0xf7e3f3848b07be)) (q (w 0x1f540d789c5101d 0x1fdc4bd82990823 0xf7c3f3848b0f56 0xfb418381ce883b) (w 0x1b6c461887504ca 0xa6414081af0daa 0x122c40287ab0832 0x10743f383c907be))) (q (q (w 0x28641e642818786 0x10421e6c7e70792 0x1fdc20a829d03b2 0xf340b587e70f56) (w 0x12b424582811432 0xbec61a41d98786 0x1eac3fb88190466 0x12b40ec8615100a)) (q (w 0x2a6c3fb43cd8786 0xa740cb43df901e 0x76430d8812832f 0x65c1ef83c3095a) (w 0x186c1e687af1c6e 0x5ac25681d90c2a 0x44418c41978786 0x2eb21e6c2c10576)))))) (q (q (q (q (q (w 0x230c0e78603099e 0x1fdc3bc897f0daa 0x122c0cb88190fce 0x12b40ec86150c36) (w 0x1ab45df41978786 0x122c21a86d51186 0x76430a88190be6 0xf0c4028419095a)) (q (w 0xf7e3f3877900aa 0x195444e824b0871 0x73c3b186fd0db2 0x119c3ea8bcb10de) (w 0x122c1ef829d0e12 0x76430a81970c36 0xf0c4028419095a 0x8ec60241978fce))) (q (q (w 0x37a40b041cf8f56 0x91c0968233048a 0x191c5d0867509be 0x4b424684911736) (w 0x225c0d181c483b3 0x1b341d7852911e6 0x1041f7862d0d0a 0x1ae4387898108f6)) (q (w 0x1954301812d0ec2 0x106448c855f1236 0x10619e8343139a 0x33b430d84a91839) (w 0x68e1818bda825b 0x314a0e2c3e1088d 0x1064467424585b2 0x92e1e187e7100a)))) (q (q (q (w 0x21c21efccab0c09 0xfb6119893b0d36 0xb419f43ef84ee 0x1584635859a867f) (w 0xa6430f85d88823 0x2d642f2441d8a02 0xcf42de81b28843 0x137c16a8251079e)) (q (w 0x52448586911276 0x2bfc5d041b3850a 0x140c30f43cf8c8e 0x31e221cc5dd0bb6) (w 0x101c0ba443b89fe 0x185430988610887 0x17dc56385f8889b 0x13046428a2088a3))) (q (q (w 0x17ec0b885f888af 0x6340cb82e482e3 0x3e401184a907ba 0x2c9c5b443dd8c36) (w 0x3c0058d1308e3 0x298c2348c4108a2 0xf7401281e10b66 0x17dc2fc80f90bae)) (q (w 0x27a43c343dd8c36 0x4d609a87f28907 0x134426980a10011 0x1f9a050c5d70bb2) (w 0x121640287d510ee 0x242407680a1053d 0x28630d85d907ba 0x12363c989650f81))))) (q (q (q (q (w 0xaf4160813b179d 0x126e293848c892f 0x184a040c0810011 0x125c24d449d8232) (w 0x2b6c48480ed0142 0x2861ee85430a9e 0x2b743dc81a70f75 0x1f541258778834f)) (q (w 0x12120d3c1a70f26 0x24f20d3c1a70b7a 0x1dda125c79f119a 0x2e5c628810308fa) (w 0x8e43fb844f08a6 0x1ab431e8ac9046e 0x24ec37c889f0dbe 0x92c0b5880f0f26))) (q (q (w 0x149c55681a708ca 0x153c51e88670916 0x40e1ee861b0bae 0x175c2ec846f053d) (w 0xd044f841a78c36 0x8cc17d860b16ae 0x5ac46982e90f56 0x40c0d38a8f08ce)) (q (w 0x153c51e88670916 0x150c050861b0bae 0x3b415e41a787ba 0xbb4177856f0497) (w 0xd3c1ce4497947a 0x1b8434c826f1aa6 0x1aec2df856f0d3a 0x180412e81190496)))) (q (q (q (w 0x1fa41f7878c8497 0x28f411984970496 0x327c3d1424b8b46 0xc412587a50f4e) (w 0x11cc14d8a310b06 0x2b6c24589090a4e 0x17641ee854f147a 0x29942d180a10bae)) (q (w 0x932050c61b034e 0xa7c48b87c1046a 0x9cc48480ed15b6 0x362c2a78a3d0c02) (w 0xf740d385a30142 0x2212050c61b0bb2 0x974125c5bf0d32 0x28ac67f86010b46))) (q (q (w 0x65c30d85d90532 0xf742a78a3d0142 0x5ac1c9821c849b 0x1f9c43786dc843b) (w 0x874232826f900a 0x65c14c8a2b049a 0x17642eb80a119fe 0x28f4433848b0c36)) (q (w 0x9ba050c3dd0a9e 0x122c0cb82991456 0x40c6968b68849b 0xa7c017802b040e) (w 0x2841ee854f0456 0x186c2eb84670bb2 0x153c51e8867049a 0x186c2ec890507ba))))))) (q (q (q (q (q (q (w 0x30ac67f821c8207 0x186c08181a7032e 0xf742a78a3d10ce 0x65c61583448207) (w 0x127410381750456 0x169408185a30c26 0x153c30d8a3d0142 0x28ac12540a187ba)) (q (w 0x18042d1825d0207 0x87650f8448834f 0x285c2a681a7133a 0x307461583dd0bf6) (w 0x69e30d8cff0142 0x17ec50b854d0439 0x40c1ee861b0142 0x28460e8c2b19fe))) (q (q (w 0x28ac31e41038c36 0x92c34788848497 0x175c515810308d2 0x28460e8c2b19fe) (w 0xffc10241038c36 0x4d2005c00b0912 0x28ac4b442058c0e 0x1534075800b040a)) (q (w 0x69c11881030a86 0x24242fd8c2b19fe 0x186c0508c1d07ba 0x2c42c821c8017) (w 0x2842fd8a170a9a 0x1e3a005c61b07ba 0x40e3cb878b134e 0x126a0d3c2350f11)))) (q (q (q (w 0x2c1ee80a1183a 0x23e43db400b8c36 0x4b44b140a18f0e 0x2a9407d412d8c36) (w 0x1d5417786b1083e 0xd4c3d140fb8f82 0xa7c07d8c190f4e 0x1a8c40340fb9456)) (q (w 0x1fd43c887770f52 0x12742ab80fb1016 0x4b46bf834502ea 0x13dc282861b0b82) (w 0x140c239800b0a06 0xa7c30d85db0016 0x3207dc00b0a0a 0x2c27b861b0af2))) (q (q (w 0x1eec552878c840b 0x1ee4552878a843b 0x1ef4552878e8497 0x1e5413a8a32849b) (w 0x2342137ca2b0f5a 0x5ac515826f177a 0x92e0b5821d0496 0x1ef43dc8bbd0f85)) (q (w 0x140c2828a2b0496 0x8140b5800b09ee 0x141409587948497 0x4ae005834109ee) (w 0x4ac4b881830f1d 0x34d436a86df14de 0x5ac27b85050682 0x122c0058503040a))))) (q (q (q (q (w 0x4ae30d824b183a 0x39c0288679079d 0x5240a28aed04a2 0x9dc0c188eb0686) (w 0x1e2c3d187d70466 0x13dc282812b0fa2 0x8140b580fb011e 0x3074245800b0a06)) (q (w 0x2e62073c61b0496 0x1e943a1815906ba 0x1f8c3e7878d0fd2 0x140c282816b01ce) (w 0x39e00584f7040a 0x3ee43e8a2b0c99 0x3ec20f83490f7d 0x2dea07dc7070d22))) (q (q (w 0xd744c98791083e 0x814073812d01f6 0x2a9207dc00b0a0a 0x1e843d4812b883e) (w 0x81428280fb0f0e 0x3ee073812d0016 0x201c1ce841f11d5 0x13dc102850501f6)) (q (w 0x39c0968a2b0016 0x1e3c37887f881f7 0x141407d87bd0f4e 0x39c096800b09ee) (w 0x354c20f8b8881f7 0x28ac07d87d10fa6 0x13dc28280e7025a 0x39e102800b0a06)))) (q (q (q (w 0x149c34889b90bf1 0xbec5d883ed0d3a 0x8cc0a4827702b2 0x1e2c3d187d70fc2) (w 0x6141bd84de81f7 0x242c0ac89930292 0x1a8443e867d0d3a 0x2c2828793028b)) (q (w 0x120c4f1893a8307 0x3ec64a81830f0e 0x13dc28180e70b46 0x242c30d800b0a0a) (w 0x1e920c2c69d0d22 0x28ac0a4812d113a 0x3ec0c181850f0e 0x13dc28180e70b46))) (q (q (w 0x242c30d800b0a0a 0x4b43c641838d3a 0x2b7461987890832 0x81400585050f22) (w 0x8cc2d182fb10e2 0x4b44998d6c830b 0x168c28181850756 0x141464a84f701ce)) (q (w 0x17d404a41858016 0x186c60e812d0916 0x1e1c0a482050f52 0x1e82125c00b0a0a) (w 0x6143db824b0142 0x141427b850301f6 0x168c0c1861b0016 0x2acc00540a181ce)))))) (q (q (q (q (q (w 0x3ee47c87c281cf 0x1e52050c0a101cd 0x60e3c5878f12e2 0x6163fb841f1009) (w 0x28e450f424b840a 0x114096825192c6 0x2c27b8503157a 0x28412584610c36)) (q (w 0x1dcc20c87768497 0x1e4420c878c84df 0x1f4c20c87ce869f 0x201c20c87e886f7) (w 0xe7612587e68727 0xe7444e869513a9 0xd3c2de828b0292 0x2c281837b0a0a))) (q (q (w 0x186c0b58afb04de 0x2ec2137c2050496 0x1ea40ac827d028a 0xe4c137839d0832) (w 0x168c09a834f06f6 0x14142de824b02d6 0x814005850309ee 0x5145d88d6c826b)) (q (w 0x1e4c119827502b2 0x1eac00585050682 0x6040d340e781ce 0x2ef4275837f113a) (w 0x1b84485835d0682 0x25c4372887d0d8e 0x1e520acccbf028b 0x1414126814501f6)))) (q (q (q (w 0x3ee00584f7026a 0x1b7c43a89c30305 0xd0421986d50db6 0x186c07d8c1d0916) (w 0x13dc09a85030a0a 0x26ea07dc8190016 0x1c0460e86390916 0x52455284df0ede)) (q (w 0x3ec57d8341119e 0x1e4c09a861b01ce 0x1dda0c0c00b0a0a 0x14140c08791119e) (w 0x2bec09a82050016 0x1f5430d80e701f6 0x1f52073c00b0a06 0x340a07dc00b0a06))) (q (q (w 0xa6c183826b022e 0x1f0c1428a428303 0x51612681450f2a 0x60e2fc8a3908a1) (w 0x2c27b85050289 0x3ec07385a3026a 0x5140c080a0828b 0x21220a2c0e70c36)) (q (w 0xa7c18386130aae 0x186c239838d0bb6 0x2c28184f70a0a 0x39c2d18429026a) (w 0xe320c0c14501f6 0x140c27b850502b2 0x168c21481350016 0x39c0c0814501f6))))) (q (q (q (q (w 0x19bc11a865681cf 0x4d407d824d12e2 0x37fa07dc00b0a0a 0x13dc28280fb1586) (w 0x3ee3e081350016 0x3ec096c12d0fcd 0x39c09640fb81ce 0x11841288044825b)) (q (w 0x140c27b8505043a 0x2bec07381350016 0x4b430d80a101f6 0x28630a83f48017) (w 0x22073c3330791 0x34341038b1f196a 0xa6422c8015033a 0x3a207dcc790016))) (q (q (w 0x8cc13a888511b6 0x45c522412d8f56 0x11941b3829908ba 0x4d6003800508b2) (w 0x37ea0a2c3290919 0xa1c50541598b0a 0x32341d0896a8303 0x21340f38756834f)) (q (w 0x8cc142812483cf 0xb8c02480d4824b 0x33241078b770586 0x184c20388610b22) (w 0xa740d74205860e 0x133408c81f4843b 0x3c0688b9f0992 0x92e19c8b5081a3)))) (q (q (q (w 0x93608a84a10882 0x224a125c24b0229 0x342030c0611816 0x2f0403084a10006) (w 0x934230846d0496 0x2c40984a10016 0x2a1c50f40d19022 0x253459e8469186e)) (q (w 0xcaa125c4a101a2 0x18451c824d973e 0x2c250885d14ae 0x35c423680d11782) (w 0x93403042518496 0x35c4236800b14ae 0x217412885ff07b2 0x1284068824b1782))) (q (q (w 0x3c1d3857680c3 0x2f5a068c00b00c2 0x3c264424b80c2 0x3c1d380c6849b) (w 0x2a1a128c00b00c2 0x54c096426f87b2 0xe9c2bb84ff09ea 0x2c030800d001e)) (q (w 0x15dc27f84f502de 0x9bc20083bf07fa 0x92c002800b001a 0x4b60078061074e) (w 0x206c3b1827b0ca9 0x9be5158dc90fee 0x2064452858f1035 0x3400783a704de)))))))) (q (q (q (q (q (q (q (w 0xe2a137c00b00c2 0x9340ba8a3718e2 0x9ee00784fd114a 0x11cc2bb82991795) (w 0x37dc4d785768517 0x124137827b0516 0xe9c09684891646 0x2c030800d001e)) (q (w 0x1e2a024c2510496 0x2042096c7d90eba 0x38dc2bb424b9692 0x2c030800f074e) (w 0x8ec4998d3c84a3 0x20c43e6825d0f6e 0x2a9c125426f9056 0x28ac13dc2311026))) (q (q (w 0x94400783a704de 0xa2e00580610092 0x1fec01fc417007d 0x1d8c37e87e7082e) (w 0x9bc1458d670496 0x18400783a70462 0xa2e02482510016 0x8c462e8b4b0259)) (q (w 0x230c5a48818825b 0x1f9a195c2310df2 0x2044409832b025a 0x2c006843b04a2) (w 0x1841d380490516 0x13bc6d6412d801e 0x34145c4671076 0x248c136432b8536)))) (q (q (q (w 0x3c5b4807904d6 0x3400783a70536 0x126096804900c2 0x1bf43f3803f04f5) (w 0x28ac1188b490ec6 0x9bc00788111026 0x3c1d38d7f0876 0x9440058061001a)) (q (w 0x35cc0a38b56807f 0xcac3f387d50682 0x18400783a7007e 0xfe02482510916) (w 0x204c17a89690495 0x3c0058061074e 0x1841d387c1007e 0x36040bf403f801e))) (q (q (w 0x134451f8d0101f6 0xfc515829902de 0xe9c06884ff022a 0xfe030800d001e) (w 0x1d444618bad1285 0x20646c488170bce 0x1244d288168093 0xb643b689f28093)) (q (w 0x14e43ab40619096 0x187c40b8ab5078e 0xfc006800f074e 0x36dc110862680f3) (w 0x3466c487f10f06 0x1544b980590f79 0x3ee14381e880b3 0x15407d834100b1))))) (q (q (q (q (w 0xe5c656876e80b3 0x2eec65640fb8f0a 0x1dfa08ac7f30f76 0x34408a805901f6) (w 0xfc6c4800f074e 0x1074024405980f2 0x3c1d3803f00b2 0x2dbc3fb4049801a)) (q (w 0x205c1e387570fce 0x16601f800f074e 0x2d944af81df02a1 0x1164269801500f3) (w 0x542068c4ff0532 0x124114800d09a6 0x1a7c60687aa81f7 0x54c40b83c70eae))) (q (q (w 0xfc07d819b022b 0x3441188a2b09fe 0x3c1d3800d00b2 0x28ac01f811481f7) (w 0x3402c80d10462 0xf1a08ac00f074e 0x9cc09e8817087a 0x13fc01f819d0332)) (q (w 0xe9c006805901a2 0x4b600a8115001e 0xf1c3a888c31285 0x2f420f4c819102e) (w 0x205c1e3875b0c76 0x4b410c80fb04e6 0x344118803f002a 0x3c1d3800d00b2)))) (q (q (q (w 0x342c25d8d1281f7 0x3402c811501f6 0x187c0d740498092 0xa74006803f001e) (w 0x1f468040598092 0x344c0f4807d853a 0xe9c01f855700b2 0x166024800d001e)) (q (w 0x1eac3e58db71551 0x29d43b088e3078e 0x12ec1d3803f1032 0xf1c6db40fb801e) (w 0x1d8c3b0865511c6 0x28ac25b881914ea 0x3c1d3803f0062 0x10ec1b840fb81f6))) (q (q (w 0xbc0b684f509a2 0xc5c51f411589fe 0x16408a80fb00fa 0xa74006800f074e) (w 0x12414e86f70092 0xa745e54049801a 0x49c40c405988da 0x7d44a684410916)) (q (w 0x205c066811908e2 0xfc0078bcb0532 0x31ea03ecb6909a6 0x42451588110a5e) (w 0x336223804d14ae 0xd3424f8c3b1af5 0x1f418c80cd168a 0x3c40b84d116d2)))))) (q (q (q (q (q (w 0xa64139803f00b2 0x20a066c0491796 0xa6402c84ff001e 0xbc41f40fb9796) (w 0x13fc02480fb019a 0x5b468584c8819b 0xc207dc0cd001e 0x103c30f407d80fa)) (q (w 0xdac27a818b0746 0x3c06680fb00fa 0x2f2c01f84ff0bae 0x89442540cd8092) (w 0x15fc2be807c81f7 0x3c2eb80cd0c3e 0x1f602484ff007e 0x66c269822902a1))) (q (q (w 0x2ec40eb40cd833a 0x3ea08ac23304be 0x1a7434f88e303da 0x1eac01f800f022a) (w 0x5bc01f88170eda 0x1f4024805902a6 0x13fc14c807881f7 0x6bc066861e80f3)) (q (w 0x122c6c840cd89fe 0x1d8402688e30892 0x204c40c824b18f6 0x287c1e682151456) (w 0x1db4011822303c2 0x80c6c4800f102e 0xbc104863e822b 0x18208ac115045a)))) (q (q (q (w 0x334c12683cd1456 0x4540cc813d0266 0x205c26980151b12 0x8c5314115801e) (w 0x4b60c889fb02a2 0x9041ef8d8d1421 0xfdc2d841518eda 0x8540a8855709ea)) (q (w 0x86400784d1079a 0x295c660415194ce 0x89c0a883d9198e 0x16ba0a8c0150332) (w 0x6460128b69143e 0x6641148cd902a2 0x33640c84151802a 0x6be68984f48323))) (q (q (w 0x75e2688b2317fa 0x49c3b185e31675 0x2d14224804d14ea 0x299c1e68a2b03ae) (w 0x205c3b681510322 0x8a40e08cd9001e 0x540cc822709a6 0x4540968819022a)) (q (w 0x134c03c80cd0ba6 0x13fc01f800f01f6 0x1f4234801508c2 0x138a024c04900b2) (w 0x1184164407d9626 0x3c01f8a1a819b 0x2c1c40c40fb8092 0x10e2093c80f022b))))) (q (q (q (q (w 0x3ec287412d88d2 0x64614d828a82a3 0x175a0ebc2f319f9 0x8cc4fa41e98c2a) (w 0x18f438d41ed85b2 0x482104c2330292 0x2c4057810b00be 0x12ac57340af84d6)) (q (w 0x28f42fb40b18bf6 0x42e05882e10ca2 0x20ec05781b91b59 0x303a057c07f0536) (w 0x9f40f6411d823a 0x6e623685dc8243 0x1fc14d801710ad 0x9b409c8be883db))) (q (q (w 0x1fe45c087bc842b 0x1dc210cc7a71002 0x29cc229897100de 0x2a046d74221937e) (w 0xac0ba42238c06 0xc0434225805e 0xe00180d4810f 0x22002c00501a9)) (q (w 0x11c00440338066 0x16e02d8008808f 0x22065c0cb0011 0x32c63e4009818a) (w 0x3561438244818b 0x221200cc1510031 0x2c2264151828e 0x88622582208463)))) (q (q (q (w 0x812120c6011925 0x6440f64205801e 0x91630a861283db 0x93626884d3071d) (w 0x10ba0b1c67702c5 0x9240e542518b7a 0x225441241cb9192 0x50c1288b708493)) (q (w 0x16643b6807a84a3 0xa64164407b8016 0x9b630c8c2a84bf 0x7b2137cda9042d) (w 0x11b463941ed88ce 0x15602a81a684f7 0x179a13ec2d917c1 0x238c35d88fb048e))) (q (q (w 0x239462f42479216 0x43c00242878b86 0x43c00140059bd6 0x186456e4005800a) (w 0xa2e51a8adc821f 0xbce2308cf300f5 0xc5e27d816f09e9 0x1aba195ce131449)) (q (w 0x25c2199c23311d6 0x166404143418b7a 0xa6c02240838a0a 0x2494512436788c2) (w 0x13ac0fe84e686d7 0x1e7c057810283fb 0x27342368c570f2a 0x14146ce884b0eae))))))) (q (q (q (q (q (q (w 0x31bc2ee8e2d0c32 0x1eac236829b157a 0x179419c823c8207 0x8f648588e309b6) (w 0x21ca1b8cb0b0f81 0x158c6f3437b883e 0xbec58a884a86ff 0x27f41a684468717)) (q (w 0xc24512438d8cfe 0x24621cec613072f 0x4221d0c9dd139e 0x2f1430143a794ae) (w 0x33c43c43ab98da 0x12241ff8030877f 0x9921dfc3bf0b76 0x2eb442743c788ca))) (q (q (w 0x169a1e4c7ab1032 0x12245cf80310232 0x135426b8d970346 0xf3e0f38792879b) (w 0x13fc1ecc813102e 0x1a4c37743dd9612 0xb1c37a8235083e 0x259429488090ffa)) (q (w 0x31c24588110f26 0x1f0451282ed007e 0x18543388245060e 0x1c72063c3dd0aae) (w 0x20243fe8d47083e 0x1f0401f82350ebe 0xc1c30a8671144a 0x25ec27f8557048a)))) (q (q (q (w 0x2eb41ee8615018e 0x9e41198872818f 0xb2c3d54279883e 0xb2e40287931022) (w 0x31c27f87f7007e 0x512063c81307ba 0x31c30a839d09fe 0x31e1ee8557175a)) (q (w 0x2c220a2c4190fcd 0xf3c40940c7818e 0xf7e40b829d07bb 0x119c1ef81e91759) (w 0x130437f43df818e 0x7a430a8245093a 0x2c240638557175a 0x4c191834c87db))) (q (q (w 0x288c223816d07c2 0x118427983d5144a 0x358c223416d89a6 0x31fa1f7c4611446) (w 0x4243e088171b12 0xfbc02680470c1e 0x134c0b684f506da 0x31c2ab84d115b2)) (q (w 0x2eb41ef82731612 0x70c57b416d87da 0xf7c06c881287bf 0x2eb4007816d1b12) (w 0xe2413243f587da 0x155c6c483df07ea 0xfb4007816d1612 0xf1c2ee416d975a))))) (q (q (q (q (w 0x2bdc063816d11c2 0x3c30a81c31b12 0x5b447085d9175a 0x77c5f5416d818e) (w 0x5bc14c895f04d2 0xa6c0dc438996ca 0x98420184f4878f 0xc3408c85d90062)) (q (w 0xf62186c2450c2a 0xc341e380150712 0x155c0638b09175a 0x1f9c437884087b3) (w 0x204c0e188171022 0x2c1412e8bad001e 0x155c186816d07b2 0x9765d68b09018e))) (q (q (w 0x1eac40282790ef1 0x5dc10e82798fee 0xbc20184f509a6 0x1854176811902ea) (w 0x6121ecc00f048a 0x6160b68bad001e 0x1eac1efce330961 0x205c409825d030a)) (q (w 0x5b45d6825d07b2 0x6162ab80c71612 0xe7c1408b9306a1 0x134c0bb818b068a) (w 0x100c66e84d107f2 0x4642ec8175005e 0x7a4122861508d2 0x5b40c28817175a)))) (q (q (q (w 0x5de2ab80c71612 0x5dc5d6830d102d 0x5de58480c70aae 0x1e4c0bb81e71025) (w 0x201420f83de8317 0x2e8a12ec00f0f56 0x2eb412e8097812e 0x6145848813018e)) (q (w 0x5b43fb818b02ee 0x1b40348844818f 0x5b602d844480d3 0x118422e81170719) (w 0x26604c821682ef 0x110402f8549133d 0x11c2234185888a 0x6dc26a82c109ae))) (q (q (w 0x345a0c5ca3d05c2 0x295c20781090346 0x1f9a12ec447074a 0xcf41d74281882a) (w 0x210c3658c43078a 0x181c1ad8565020a 0x17943a888c30c06 0xefa186c47d0a6a)) (q (w 0xd466cb84891c4e 0x7960f280f50049 0x28721c6c05b088d 0x3e407a80c30776) (w 0x23604685f68187 0x309c28c855d0351 0x191c344862d064e 0x69410043a58c96)))))) (q (q (q (q (q (w 0x86c5f182f10aba 0x6963a5863b1202 0x80622384d50699 0x21e45a8117010d) (w 0x86e1a38c73088d 0x1aea178c4691749 0x213440943af88f2 0x17440243bf91c6)) (q (w 0x238c168842917c2 0xa9c0dc82a280bb 0xf1654087630d3e 0x228c32181290149) (w 0x72434883c504e6 0x212c1e88e07046a 0x1aa417a892f01ba 0x1912052c8e312d6))) (q (q (w 0x1154385877700da 0x1f541ae8c6103fa 0x2941e38cf5101e 0x2a043b186e3139a) (w 0x3741e881c90fee 0xbd46ce84cf125e 0x238c4b5884b0d52 0x1b61df8505046a)) (q (w 0xa9c036850505e5 0xebc1a4406d877e 0x24bc0368691046a 0x238c4b586a905ea) (w 0x1b423b849880db 0x24bc06e83d10392 0x1aa417a8d9d00ba 0x8d4471896b1096)))) (q (q (q (w 0x341d787e480db 0x367402e84cf00da 0x212c17a896b125e 0x17635488e3046a) (w 0x2062036c1c311d9 0x296007805d80ba 0x29447185e100d9 0xffc60f817480db)) (q (w 0x381c0d085250312 0x15d430982ed0232 0x122c4b38619133a 0x1b429382d10bd2) (w 0x238c5da8d9d0d52 0xc4c4c1405d80ba 0x12543238691046a 0x17a416e83d1102a))) (q (q (w 0x17447182d1176a 0x6860078805014b 0x18c20e1c1c71c0d 0x2ed41e8865d05ba) (w 0x2d7c47182d10bd2 0x2854557842d0072 0x94c47185e901c6 0xe6348823505a2)) (q (w 0x93c21680a50931 0xf4435d81d30d22 0x238c16885e9176a 0x70a052c2350072) (w 0x10c0608027020a 0x1aa411a899103f2 0x192c34486310cd6 0x74c16885e907a2))))) (q (q (q (q (w 0x11e401c88e3176a 0x24bc09480dd0d76 0x1aa411a82f51c0e 0x238c16885e90072) (w 0x17a414482ce804f 0x20d434888e305a2 0xe60d0802700ba 0x20d401c82890149)) (q (w 0x9e0d0805d004e 0x192a01cc3391341 0x17a42f282db0a7a 0x1254249864a8087) (w 0xd1c22040438086 0x27ac0868958814b 0x156445f40c188da 0x255c10388e8820b))) (q (q (w 0x1b3c512410d89f2 0x1ab44d8830c8253 0x10842f287511186 0x70e24784190a6a) (w 0x71e26884d31961 0x8aa0e4c5070735 0xc020e9c5b71a2a 0x1fe4403877b00de)) (q (w 0x5f45ad8d7484a7 0x1d8c0b58654859f 0x92168c8190482 0x2e0c1db81bd0186) (w 0x312061c0cf057a 0x46406782c30276 0x33ac0618b22818b 0x314061c119022e)))) (q (q (q (w 0x6f618281f4818b 0x30c0628007090d 0x30e0de8030800f 0x63453181f70825) (w 0x1eac0378850818b 0x1c520c6c7790fee 0x33d400a41bd9b72 0x284c48b407980f2)) (q (w 0x8c15441f7860e 0x5d4641849c8553 0xbce11886150016 0x2fa2186cbaf0995) (w 0x84410b43139b52 0xd1e0898c888423 0xc1c614828d022e 0x307c39e84b2822f))) (q (q (w 0xa740dc428d88c2 0x1e626980788373 0x84660f82111445 0x288c10b83310705) (w 0xc141a34217983e 0xda46d484cb0056 0x13542678ca509ae 0xc540b8434788d2)) (q (w 0x143c55643498bf2 0x43468843839562 0x672086c4f90af6 0x1a320cdc19b03be) (w 0xbd461a419d8c96 0xe6e609881283bf 0x128467680d70369 0xe3406bc4a9147a))))))))) (q (q (q (q (q (q (q (q (w 0xa7415141b58956 0xec46ca43af8076 0x7ba1d8c8130f26 0x133c57143bf96ba) (w 0x58e3178162878b 0x1d8c1e8c69f0319 0x34267804887b3 0xfb6028886287bf)) (q (w 0x210a1fac0eb0009 0x13541be43f78d06 0x162c512437d87de 0xff650f828c87df) (w 0xff423083e10089 0x85e6c4800f042e 0x4a1fec61911d1 0x2894191860d020e))) (q (q (w 0x316a083c36d0c32 0xef4292432388de 0x14940d18dbe8803 0x100e52e81b71b2e) (w 0x105e636835b1085 0x10d220ec4cf018d 0x23243b189b50562 0xdc2158c6e10dc6)) (q (w 0x180a1b8c3c307be 0x31cc60143df8ec2 0xa0614087aa8843 0x203c3ea82e70fed) (w 0x213429a8b8a885b 0x1fda217c42910de 0x1d454e4439938a 0xbec17e86e1161a)))) (q (q (q (w 0x72c4f7805105fe 0x201464681a717a6 0x2aaa028c2d90852 0xf0c0e5c7c100da) (w 0x10a43fb8d7300a2 0x1eac12f81ec85fb 0x206417e84670dd2 0xbf604784290bc2)) (q (w 0x1f0401d806d0d39 0x119c2ef81ed06d6 0x25b2036c6191136 0xa143ea87ab0466) (w 0x13dc556821d0f26 0xb643ea8439101e 0x1b40078c8d0c32 0x10a4217881305fa))) (q (q (w 0x3c02a880480db 0x69c40242fd8852 0x21bc21b41a78852 0xf0c66f87c0885f) (w 0x220417e8819034e 0x1b6214806d0ef2 0x3c1e181cb1031 0x15402841a78852)) (q (w 0x20142148d730fee 0x98413c4051834e 0x19ec45b861305da 0x72e30c857b15e6) (w 0xe1408680970501 0x18644888af30396 0x1b428180511032 0x10a40d38c8d1ae6))))) (q (q (q (q (w 0x201402a877880a3 0x1560288429001a 0x38dc3d581250f25 0x1b428180550646) (w 0x10a4028800d191a 0x35cc20a87aa80ab 0x51c091410d8852 0x362c3bc810d022e)) (q (w 0x323440287f700da 0x18642148051001a 0x330a028c0551032 0x4744408e37013a) (w 0x1eac17d84290362 0x1442328a351032 0x35202ac06d0a06 0x9f43ab86930292))) (q (q (w 0x275c14d8779100a 0x178402a825f0f26 0x1442328503146a 0xdb450440d580da) (w 0x15467c80d5001a 0x140c028846513ae 0xdc2028c06d0852 0x15600788190852)) (q (w 0x204c29a8e210f55 0x3234402841900a2 0xf3a06ac42900aa 0x204c03680d5012e) (w 0x70c40c40d580a2 0x2014028881301aa 0x2dc329405580aa 0x18b400d841108fa)))) (q (q (q (w 0x1c1c39486fd0d5a 0x263411b8239067a 0x310c12387570ea2 0x14d442682d91936) (w 0x323420c80511026 0x3440788050852 0x14621480550037 0x1b402884fd0035)) (q (w 0x36c05f401b8852 0x6440684037806e 0x15630c811680a3 0x5d2036c5ab1449) (w 0x2de30c8345093a 0x1112068c1e70f1d 0x336206ac1b1009a 0xf3426a83ad0806))) (q (q (w 0x43600384d719c6 0x17412f876114e9 0x20642f082a715ba 0x12cc076887a80bb) (w 0x111c675811787c2 0xc3208ec3a7088a 0xf5422341239b8e 0x6642da83870722)) (q (w 0x48c2848cd3171e 0xc467182270376 0x4745a9833f0232 0x175c30f825f09ae) (w 0x1eaa08ec1350a12 0x4746ce81238716 0x187c12f881900f6 0x4962f085090bae)))))) (q (q (q (q (q (w 0xe9c17683d90c0d 0x1d5a0c8c5e1088a 0x644245896b07a2 0x2064092805d0f82) (w 0x1e9a092c5e104be 0x93c3d687a30682 0x844222804d18c6 0x1b8c471896b0916)) (q (w 0x2143b187610d26 0x49400d82d90fce 0xb2412f82730fce 0x2fa042c5e10036) (w 0x111a05fcbc90472 0x45e1d38445022e 0x2a7c23e8037017d 0xb6420b86530cce))) (q (q (w 0x1ab430382ff06b6 0x3205fc96b0ea2 0x4843ca41258206 0x6c3f488b30206) (w 0x4862c38a248207 0x57e0af82f704b5 0x9c20c8c36d116d 0x17e20cccd2f18b2)) (q (w 0x150c1ff85250566 0xc2c18480310b02 0x6c628281b8834f 0x27bc06d83f1017d) (w 0x16f411b847d08f6 0xb644908b3704aa 0xfb205fc96b123e 0xcf448581b31736)))) (q (q (q (w 0x13541a840db8686 0xd2c6cd41b98942 0xb020e1c441088a 0x22fa0e5ca5703ca) (w 0x1cfc36f8b0d1476 0x5fc089819883cb 0x66618385810886 0x68c15d83f504e1)) (q (w 0x12107c20f0426 0x84e15d82c305c6 0x19b2113c9270491 0x108c35d42498c62) (w 0x6160c2805a849f 0x1b5a052c0a50385 0x92408f41c38de6 0x92608984b4823f))) (q (q (w 0x6ba06bc4ab01ad 0x11ac05241af86de 0x185c0d3861284b7 0x6dc51e41a78aea) (w 0x9f62ff825f8576 0xb5c0498cd100ed 0x2e5c11c824e80ef 0x93e1448bb28127)) (q (w 0x2920c2c1850889 0x8cc61a4281947a 0xbf64e68bf085ef 0x1854102430d8ec6) (w 0xfc26282058016 0x110413d84488683 0x163c301427b8662 0x205c00580c70852))))) (q (q (q (q (w 0x34c43c943438036 0x14404e43459022 0xd14409409d89fa 0x2c1a8c0c7068b) (w 0x1fda1b6c01b102e 0xa6468080670602 0x10a41a1809d06da 0x205c00580c7100a)) (q (w 0x18ec0ec43438036 0x10411c86fd139a 0x2d4445787630ed2 0x2c4098a470c6a) (w 0x203c40887e70832 0x1060be88051032 0xdbe40b801b0fcd 0x1f8a1b8c927082d))) (q (q (w 0x19c40c83750686 0x2e8c6808c8105da 0x2014267805102de 0x8121c2c2990786) (w 0x32921c3c615011a 0x361a1b9c4d506e6 0xa6413582ed066a 0xdcc21688128717)) (q (w 0x206400588050f62 0xe141c383c30082 0x4c21c8c36f032e 0x34341338cf7045a) (w 0xa64239838b013e 0x173c40c800b0f5e 0xf0c020808d0722 0xdbc0cb8385070e)))) (q (q (q (w 0xecc1ca83e6813f 0x33b456a8131081a 0x204a1c5c5ff05c2 0x1d8c4e6880f1232) (w 0x9ac0a982ed1b0e 0x20640058299135e 0xdbc0cb8385070e 0xf3e1ba87f6875b)) (q (w 0xed404043d19032 0xe641c583e70062 0x4c46768651072a 0x59c67b82bd045a) (w 0xa6440283d105da 0xe442e7800b0f5e 0xf0c1c38041011a 0x2fd40338197070a))) (q (q (w 0xdbc04f8e37075a 0xb8456a8130813f 0x7c0f181308717 0x541c589150bfe) (w 0x173c04f845918f2 0xe1c020808d0722 0xdbc0058197070a 0x1061e182990f5e)) (q (w 0x27e26b84d50625 0x133c1a180c707c5 0x206400580410786 0x16ec68e41318c2a) (w 0x27c18a80050582 0x17642f88131042a 0x4c600580410786 0x2c06380410689))))))) (q (q (q (q (q (q (w 0x133c2e9837283c7 0x2e12189c1e3011a 0x2b6c1a481710a3e 0xf0c09883130bde) (w 0x2f9c29241318016 0x287415a82b704e2 0x1144171888f00ca 0x27c2e98da90bf2)) (q (w 0x133c1b984d709aa 0x27e02081ed0786 0x133c04f850f0261 0x27e005804103c6) (w 0x135428f80090581 0x132c30a8c848263 0x32c64441718062 0xda40b8802b060a))) (q (q (w 0x135c26a8da9194a 0x27c232809d0786 0xae005804106a2 0x1e343f181490039) (w 0x9a40dd8178803b 0x27602083c30426 0x9c4292820f02f1 0x12bc15a82b7111e)) (q (w 0x2874076854915ce 0xac4229409f811a 0x184c40c87e70fee 0x5ac40282130a42) (w 0x27c033848b0056 0x1354005838301ee 0x2341e1804109ae 0x176c1ba895a82e3)))) (q (q (q (w 0xbb418382631032 0x5c403383c3100a 0xe0c04680f7013e 0x2c020850f0786) (w 0xf3a04fc4d509ae 0x27407bc06705da 0x18542e88819042a 0x10440284d7013e)) (q (w 0x27626783c30056 0xf0c04fc5210425 0x1b64157417184e2 0x18241cf87630672) (w 0x1014018881907f6 0x5c41768305060e 0x155c26b84cf02f2 0x27419180130056))) (q (q (w 0xc0c10741718082 0x5c61e1817103c7 0xc1c40c83350c11 0x27c13841ed85da) (w 0x78c0bc817103da 0x135c26780410aae 0x203a04fc3c30056 0xa6c0a98c3f0742)) (q (w 0xc04033826b04e2 0x206457188050fee 0x2c02083c3048a 0xd8c6c28d4682e3) (w 0xc1c0f688190fee 0xf0c402817105da 0x36c15741718016 0x204c00e879302aa))))) (q (q (q (q (w 0x1b644e6880f15c6 0x206430387630ec2 0xddc00582ed060e 0x6cc1ef401d8082) (w 0x1f9c3c98ae31102 0xc8c00e82451032 0x274267809f02e2 0xd44015800b0082)) (q (w 0x761b780410016 0xae18383fd00a9 0x1e4020c4cf06a1 0x178400e861f157a) (w 0x9840d7803080ab 0x7447083050606 0xf1c230811709ee 0x332a04ec01d09ee))) (q (q (w 0x105c23f8493064e 0x15b405f84e117e6 0x13c20f86070ad6 0x1fdc40882d90292) (w 0x27430187930ef2 0xf1c03c8181054e 0x1bf400e805509ee 0x1ab446187570d26)) (q (w 0x442f0884b0ea2 0x4626788051032 0x24176851f0585 0x135440c84d70c0e) (w 0x297442587511186 0x9bc146404f8a4e 0x135400885e1068e 0x34c1154055803a)))) (q (q (q (w 0x103c1d185b5196e 0xc141818ce30062 0x11a41e38cf9022e 0xd346de812d19ea) (w 0x742f0804f09aa 0xa6c67c825c813b 0x7409684690a06 0xb040238448813f)) (q (w 0x3140f082a9036e 0xa642ea85d314c6 0x2fe00e874509aa 0x8a428281cb033d) (w 0xe3c0128be9036e 0x31600e84d51ba2 0x3e450e80f70579 0x31422484b301da))) (q (q (w 0x1d1405f846d002a 0x201402a809d013e 0x135c26a88190022 0x13e00e85e1009e) (w 0x7402ac4610989 0xe3402284c4813b 0x1354008809f013a 0x27600e85e109ae)) (q (w 0x2741a5826f0989 0x7426a84d7009e 0x49c301404f8022 0x13c6ce8b6d1032) (w 0x442f08a1b0022 0x13e26a89948023 0x205c00584d706a1 0x84262409d8022)))))) (q (q (q (q (q (w 0x740088817013a 0x7ac0de822e813b 0x27e170854b036e 0x136410d80af0681) (w 0x53c140801f013e 0x740058cf508d2 0xcc40228340815f 0xbf205fc01d09b2)) (q (w 0x361c0c487630aae 0x245471882ed0566 0x37441c781a3018b 0x28f4222844114ae) (w 0x2fc26a809f06e6 0x20640a7850f078e 0x274057801d0016 0x31204fc011102e))) (q (q (w 0x11142208dd1071e 0x1ebc01080af0016 0x62a05fc01d09aa 0x206405f84a9143e) (w 0x4440b809d015e 0x841a0801d013e 0x4440b801d013e 0x1e202ac01d00aa)) (q (w 0x11b40b6407980b2 0x1e40058040813b 0x4440b801d00aa 0x5fc0b98d2e8023) (w 0x42c1f785890886 0x7430a8245070e 0xac1a84041860e 0x8940fa40558022)))) (q (q (q (w 0x5e453381f680f3 0x11242348225143e 0x133c1d381171446 0x13540208307013a) (w 0x135c00e801100aa 0x3e4175404180aa 0x44c076800280ab 0x35c1548055122e)) (q (w 0xe0208011003a 0x82c0bc84cf0381 0x245c076800504e2 0xaa402a830716ee) (w 0x15600180410022 0x92417080a90061 0x91451e810b080e 0x10400180550c2a))) (q (q (w 0xe0088307003a 0x7430a810b0409 0x4418380031746 0x1b8c54e87f68083) (w 0x201424585e90eae 0x14d403e4055858a 0x173c0cf813d1026 0x15422484450672)) (q (w 0x56410182c50c26 0xe3c1618917002a 0x13c6f58e090102 0x742cf8cf509aa) (w 0xc14c826b00ce 0x205c008802b060e 0x3ac044402b8082 0xac0fa8005003e))))) (q (q (q (q (w 0xa643d7859f04d6 0xe00883070006 0x3ec57c812517e9 0x2e8c0b3826b03ea) (w 0x205c00e800704ae 0x1ebc14c8003007e 0x141427f8018800b 0x2fd40cd8e028023)) (q (w 0x9ec6cb401984ce 0x26bc09c8b9f0192 0x2de41e380150032 0xc00888e1000e) (w 0x1400e8cf50532 0x7c245896a803f 0x646808d5d0ea2 0x441e388e1002a))) (q (q (w 0xa645bc800505da 0x206400e800719ea 0xc01f8817001e 0xfc40b8d9d1316) (w 0x43450d40058006 0x141e684cf0942 0xe00e8003001e 0x1608e829f0259)) (q (w 0x16ec56d84811529 0x1184002401199b2 0x3c00181750422 0x133c26b81b9000e) (w 0x4424483bb013a 0xc19f831917b2 0x1626b8007001e 0xafa008c15917b1)))) (q (q (q (w 0x71404e401988c2 0x7600c808b08da 0x4200fc05b04f1 0x132a015c0030232) (w 0xc19f80050232 0x15630a810a8083 0x374404e808b1439 0xacc292870515b6)) (q (w 0x154185802b0006 0x27413c405b8082 0x74c621881280fb 0x11b41c68ba90672) (w 0x122c00f8a1d0116 0xb040db851f00fa 0xc1ce83f900b6 0xc24018802b05da))) (q (q (w 0x10402a88170616 0x7e020860f000a 0x1f2015c3970081 0x106001810b0be6) (w 0x10453383ff0779 0x7c29182c10056 0x135c26a800505da 0x206417b8164800b)) (q (w 0xcbc1eb8448803f 0x297429283ff077a 0x133c4458a1a8057 0x2408880110056) (w 0x135426b8d97008e 0xae00180050572 0x111422484690311 0xecc66385248083)))))))) (q (q (q (q (q (q (w 0x246cb802b0966 0xc08880110082 0xae426b84d5008e 0xcfc200402b800a) (w 0xac02a85490952 0x11c00480110082 0x44426a84d71b2e 0x1600180050572)) (q (w 0x9467b84b30081 0x140208c07000a 0xf941eb85248023 0xb0a008c0410022) (w 0x44015c4d5008e 0x322a008c00509ae 0x135c008804189aa 0xffc70c4011800a))) (q (q (w 0x6dc0038cd90062 0xb4c11040078376 0x204c0ca80d1083e 0x184c30c85d3045a) (w 0x205c02ac015098a 0x27422285ff08d2 0x147c00388050f56 0xadc09981bb026e)) (q (w 0x6dc00480250032 0xc26a80470022 0x16e00284d7099e 0x111c234846d00a9) (w 0x16c51e83e1102e 0x11c01280190266 0x6ec0db87ab0012 0x4dc26a8007100a)))) (q (q (q (w 0xc00284d7099e 0x7450e40558022 0x1354001802d0212 0x15415e80f9004a) (w 0x135c00881b7147a 0x154084402d800a 0x4400281b7147a 0x107c63b845280b7)) (q (w 0x287400c817e80fb 0x3e4012802d00b6 0x135c26a8011036e 0xb60028055057a) (w 0x1354016809d1509 0x16e23084d70006 0x15402d81091439 0x16e00284d709aa))) (q (q (w 0x91440c83d90481 0x133c230805b0016 0x1354016809d0006 0x131202dc00509ae) (w 0x2941088007048a 0x27400881b700b6 0x133c001802d09aa 0x287c533800509ae)) (q (w 0xb402d8441014a 0x440db8055057a 0x12ca003c00509ae 0x6dc01184d70082) (w 0x460028a5b05c2 0x6dc008802b1445 0x11a008c4d7000a 0x9400c89e109aa))))) (q (q (q (q (w 0x135c00380050022 0x135400489e08023 0x1c00284d70022 0x1c00289e08023) (w 0x206417d801e8047 0x5ec1678792803f 0x42c2e985cf04a6 0x155c3d58cd3003e)) (q (w 0xaec00184cf19c6 0x201440c80050a42 0x365c00380cb02b2 0x111423480150022) (w 0x135404e8023008e 0x33b4259401189ae 0x12a44f78816803f 0x122c1628819003e))) (q (q (w 0x14840ac82bb0022 0x13540048d970196 0x155c00284d70046 0x4c42a44005800e) (w 0x1e4a003c4d70ca2 0x260b587ab0412 0x22008c4e505a1 0x4430a85f9058a)) (q (w 0xc00587ab0466 0xcdc00283c3000e 0xc61987aa8013 0x20641e1816b0023) (w 0x240cb808d0c2a 0x47c18f4009800a 0x12441198275035a 0x18ec3f388510d5e)))) (q (q (q (w 0x1d8c3b486930d3e 0xf14302401f85f6 0xf0440c82fb003e 0x2341628ced0c2a) (w 0xc3d5848b0bfe 0x2c00283c3100a 0x4841ce401f800e 0xd3c61940238c2a)) (q (w 0xbec13a831d043e 0x1eac3b4863b1026 0x902015c3c30006 0x2c015802d899e) (w 0x2401188190006 0x2142015c2c5000a 0xc0328a1d00ce 0x1c2469d40418d3e))) (q (q (w 0x26043f3404788ce 0xf0c4028041016a 0x1063b086b90ec6 0x902023c6c1008d) (w 0x135426780470082 0x135c00582e30056 0x8c40c8003003e 0xe4a00fc0050012)) (q (w 0x8cc32a8419012a 0x1d8c34f8805099e 0x7c2ff8197005a 0xc3d580070016) (w 0xf0c00480231032 0x143f34007800a 0x1600388170036 0x38dc03388a50319)))))) (q (q (q (w 0x1bf434f826510a2 0x31c17d86050ec6 0xc3d580050016 0x20643f3801b102e) (w 0x1c00280d8800f 0x205c00588130dfa 0x18143b187e70036 0x206400280c705f6)) (q (w 0x205c00580030f56 0x1fda003c7e70036 0xf0c00188130596 0x205c05080050016) (w 0x2600387e70036 0x17ec162858d0fed 0x18540048197043a 0x6c40b80070142))) (q (q (w 0x1e00187ab0fce 0x1de4119806f00f9 0x201400187ab0fee 0xfc003802100b2) (w 0x107c32a4009800a 0x212c3ab82330fee 0x205c00288051b3a 0x12400187ab0012)) (q (w 0xcb40bb401f800a 0x118400c8447069a 0x8c0268c628047 0x367442587570d26) (w 0x1db400287ab020e 0x2440b80590006 0x1c27f801f15b2 0x57)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224854557343762),(1,16711639223),(2,16712032443),(3,136904701542587),(4,1139547610426073257),(5,16980582641),(6,136904634491092),(7,2089179),(8,136901748056146),(12,1121514519011106964),(13,16711131221),(14,5050847415730607919254520334573716),(15,1121523315171090601),(16,1139547609352544425),(17,75263565330339045240406164),(19,27985420347),(20,222656339492894),(21,1148554809680814249),(25,13020446739),(26,216059135631419),(27,1270046982769172501),(28,108310284820540),(29,1396242340805787816),(31,139104932937947),(33,1824166764683681836),(34,69521204589672051368296600),(36,1121524965579645097),(37,72846562137745039782396073),(39,129207046168727),(40,1121523315238166697),(43,1531274456545771549),(44,1121523315103834265),(46,1144051209046302779),(48,6715299458700362006564),(49,1540357530760937672),(52,26297014565956549695709207),(54,1153061708514386107),(56,102266796187730),(57,12483739711),(58,23576045938027306682605586),(59,762655699263944317619381968921),(60,8634040101282482765978),(61,5050916743395823443886682949017725),(65,628948804481543224874180722857),(66,76775977060024332844204157),(67,69823399142073763710132376),(73,126034317115956478962057246),(75,77078208523943437877567657),(76,5050889508714959228579277362634901),(77,990909029164458135),(81,11584929111147557642266),(84,1148521271623278765),(85,1720503712730833002),(86,1657386792662163501),(88,1153060608600088764),(91,77078208564479683687039158),(94,27505866598602031528951835),(96,9187446939737511895176),(97,70729761348287922366070938),(99,136905305702511),(102,76776087826056621218791593),(106,8117540287058226946103),(108,195728774594673),(111,1612350795918270511),(112,6491123774565774360724352868352029),(115,9335174015815238623358),(116,1396218151280508966),(119,11437819095289929547798),(120,12684894363),(125,1121528264315855017),(126,1080992564704550952),(127,963872587053727826),(128,210015244001311),(129,5192913425520806491827335263469660),(130,36574175493950781434495032),(133,1153060608600088763),(135,1157562009606488123),(138,139653681111143),(139,76170370389032405623595160),(145,100064081977452),(147,139653682085999),(148,1153061708514386103),(149,50033618018345),(151,8486488679886760657016),(154,9187446933141247565976),(159,25301065836),(160,107598382784731776127565842),(162,14227824723),(163,1523763),(166,229256563875924),(168,169339019280536),(173,59485244978699422901676454855594704914),(175,11437445227251558137903),(177,30830043577578349324943378),(179,855785096552456355),(181,119861130461267),(193,9445872506202018709690),(194,626468692387845065625224626329),(195,1612349146651091011),(196,1071985917353828522),(200,9408924972110090674342),(203,1121517817478733993),(204,77077913407565106056224951),(206,167680623869980),(208,229265288175675),(209,1058448729051619482),(210,113945427944757607512080431),(211,1148557009375551675),(213,51081728073699898599890998),(215,72846340961481334323462302),(216,1121528812661973145),(218,626464460999888941689175761049),(223,77682892718092603582914710),(225,13134626762770860245043),(227,127008022716567),(228,72845750562080487003160745),(230,11216124833512066236456),(231,6715029220730742579259),(234,31132533399492327435911186),(235,4686035978764266389540),(236,3992318005798888957432471946939860179340288018),(239,572007186294071346),(242,933443363796670667058848587832),(243,8389533737),(244,1148557009912398040),(247,1711436585126035515),(248,1914091971288031279),(249,117660227125299),(250,8633932013241286017178),(252,6369414459848786694579663816376346),(253,1720571878760570927),(254,196819494158383),(256,8670942609274681491604),(264,616563660916283001540808458392),(267,42374254149430997269522604341696069741),(268,623991300930503732871916560470),(270,1153058409308037273),(272,103371643980144692064608338),(273,1720507014487425151),(274,1753263),(275,8458710699116307488826641302667292),(280,77078356174458872433131710),(286,15385706071992776499308),(291,1878069771674419282),(293,1720503709039730750),(294,15503384725),(295,169332911259693),(296,229253879103523),(300,1153054011597381808),(301,8117526769665295270041),(303,76473229055752567178887355),(306,1603413424444440776),(310,1148554810351870121),(318,76473266012291109381177531),(320,9335025395928023793826),(321,1531340434961039442),(323,68727597604893),(325,9187564043775398707259),(329,195721459048525),(330,46733874995221),(336,210023767040055),(337,1396218151281295447),(341,633900564601858812921152864424),(356,9372081033454244266153),(360,628946083992634233686370730034),(362,169328549142548),(366,25502392365),(371,4685981958111075426377),(372,70730646904592900950057044),(376,1121513418694000809),(377,77078356174458872433131726),(390,1725005115483029614),(391,1135028616763637949),(394,131957302050973),(395,8892402627246200119465),(397,12617998495),(402,1148518522038853782),(404,16108044397),(405,140203236450487),(409,382851052330213401),(418,131957100183662),(420,77380587588830132275151036),(424,136905305702568),(425,4058747617011338649650),(427,188022327418947),(429,25636626479),(433,572007186294161470),(435,616563660731806546457364209847),(437,1148554810352132283),(438,136904902508629),(440,215529915670631),(442,572007186294095894),(445,27506272408955606100492313),(446,9187537012831584583833),(447,1765473183786131486),(448,57491281260855075239060178954967433234),(449,77380440014875341226311833),(452,75264487753128166135505032),(461,1080930438203605048),(466,492747644837724536366595159594154544300050),(468,8389599324),(469,213880648228971),(471,93700938534612649689661527),(472,72544183289032227681058924),(479,37783101322573158881558587),(481,136903896236219),(483,1121523864859762841),(484,14094456518576549838907),(494,16107503741),(507,164382223220766),(525,213860716535842),(526,136905305677935),(528,8744657519176167129237),(533,5192893617573557370555400063418538),(535,12544740843200365346836),(541,1121523315238051993),(545,16040771742),(555,1153061708111732919),(556,1121514518205628585),(557,628944269017322669823413698714),(578,981901280421969970),(588,3431499767861028945948),(590,140754603065503),(610,17047437526),(665,23891632173),(675,127007888449685),(676,139104127639708),(681,4612194985665601437744),(696,25301565567),(733,103366643802266),(740,544986138151419923),(786,213859441066002),(788,216058464321554),(789,216059135492124),(790,218257487577106),(796,3514709),(797,3547457),(801,213310356422684),(803,217708402933788),(806,28454830130),(809,217708537167902),(810,28253503538),(815,3252503),(816,3187055),(818,3514649),(829,1148554810352263352),(837,563009331009085466),(840,3416373),(841,3449141),(847,3449143),(851,3383611),(852,3416379),(859,486435494503718932),(860,3416411),(861,27985068082),(865,3252551),(866,30830486416546752907984914),(872,3318097),(876,3449173),(879,3383639),(881,3449175),(885,4169428064409286533161),(886,11806479219253901189161),(890,20670013481),(894,3449189),(901,69825901224009),(902,1720503715952509055),(903,3416427),(905,3481963),(910,47834259308594),(918,3481969),(919,1612417324895051814),(920,172627486793754),(923,4612172440176251256852),(924,563012079788163113),(926,118761551593629),(942,572019282264178729),(974,9445872497405590020283),(1037,1720507014755827839),(1052,1040440928081731734),(1053,972895730301067417),(1054,544967994263355412),(1057,215509513912350),(1061,25502392428),(1066,8120844338),(1068,1153058408100339881),(1069,3383607),(1071,66524480462884),(1074,1612350796187099174),(1079,14228717637),(1083,486438793239928882),(1086,3481959),(1088,10201243669),(1089,23891517517),(1091,1053944575909773375),(1092,113812272791734),(1093,140201558532283),(1098,27985420365),(1099,1630365194897940522),(1101,1148554810352263383),(1107,544968544019169300),(1110,1540287703517159503),(1113,1153058408100077721),(1114,1040449725718405270),(1116,544992184458739750),(1117,8120729636),(1118,1612349146651025481),(1121,3383679),(1122,25703686200),(1123,4563886121),(1124,3416405),(1130,27918278712),(1131,25703686199),(1135,1153058408234655928),(1136,1121523864994226360),(1137,3416445),(1139,563016480049299512),(1140,1153061708514517182),(1144,544996034964029478),(1147,1860056470931521615),(1149,195721459277860),(1152,3449209),(1153,990910679573176521),(1156,139104396091548),(1157,3416421),(1158,69827109437496),(1159,21542428713),(1161,113262516822174),(1164,1612358493171146790),(1171,210015244574799),(1174,66528037658660),(1176,208915598811195),(1180,25636626487),(1184,4686036005156035461182),(1188,8523817022),(1189,3407993),(1193,968391031162069145),(1198,9445872496305608679618),(1200,1139543212782493909),(1201,1153060609002741948),(1208,1540287703248683081),(1210,103366643761215),(1211,1697925783156621341),(1213,1153058407294886057),(1214,25569148978),(1216,1558296054712672282),(1217,169332911333412),(1218,175925820317728),(1220,1720444883825385527),(1229,195720318132297),(1230,1148554810352115913),(1231,626468994619286449688080244892),(1237,1148557009375559868),(1240,210015244656747),(1242,1531274456680013892),(1243,140754467790941),(1246,1657386792662171689),(1248,544992185599803465),(1253,1612349146650828835),(1254,3449191),(1256,4058747612061388652585),(1263,8523817070),(1266,8670942609274144309401),(1267,1612350796187099206),(1275,563016481458847800),(1282,210015244632123),(1293,139654890127590),(1295,13691846853),(1297,1121517267924459668),(1298,17114521774),(1301,12483739699),(1306,1148554810352271576),(1308,13758865594),(1310,139103053717676),(1316,572025879401054268),(1318,855786745417285800),(1319,1058450378654703791),(1320,3121495),(1322,188022595969094),(1323,10403119253),(1326,132507057873052),(1331,16913113277),(1333,65289853509024612403929224),(1336,210015244214327),(1339,195721459228740),(1341,13355951675504417628234),(1344,25636626491),(1358,188022595969046),(1359,218259165700130),(1361,1531273906789957709),(1362,5503410217),(1368,1153058407294886041),(1374,1153058408100192409),(1378,176480139984955),(1382,8781505959783715618859),(1384,990910129817288857),(1387,229254281846834),(1388,1153058409375523029),(1389,15906611389),(1390,17047027771),(1391,28253315113),(1392,4169243416824362975273),(1393,131956831412335),(1394,15705137349),(1400,188022327517206),(1408,27918327870),(1415,4169446102448839639090),(1419,10182981076687983411221),(1428,229256563925051),(1430,1441221707330707497),(1431,188022327517254),(1432,229254282010674),(1433,188022327386179),(1439,990910129817329860),(1441,68727597391913),(1456,990910129817362633),(1461,28254355538),(1464,27985068067),(1466,1459212463790161989),(1471,1342104577746755623),(1485,23891681325),(1488,3136257265096450080786),(1493,1153058408234295449),(1494,139654084771951),(1503,945890769034245210116815806546),(1505,8855491115352408834134),(1509,1121523315305283753),(1510,170430141227039),(1522,1387141674337361955),(1527,1153061708312830135),(1528,1612415124798767214),(1533,169328549060628),(1534,119310435016898),(1549,195721458982985),(1551,1121517267924459716),(1575,12483240018),(1586,1144042960427745383),(1587,1153060609002922204),(1588,25637077119),(1590,25636626463),(1591,9187564043225441697945),(1596,1121523864993865881),(1599,563009331009093652),(1608,1035927978377003071),(1614,170428262178838),(1617,69827377725499),(1625,4464494916890578542629),(1633,126456052383783),(1642,8120844347),(1645,9335137999664885350570),(1651,1139532216055341243),(1652,1148557009375371451),(1654,139101912670395),(1658,1121513418693992617),(1659,1139539911093215405),(1662,28186763326),(1664,1040432681274646678),(1671,4612194985665668538409),(1674,9445818463005819003055),(1677,1040449724174753967),(1691,66498779274552056322916402),(1695,117659959255191),(1714,208922913775708),(1721,14363033683),(1727,17047175336),(1731,1720507014486941758),(1732,138554573144173),(1735,16644489273),(1739,986394983572717723),(1742,15704498285),(1748,968380584794800279),(1749,614078712491900883347575062676),(1753,8707921659766834151599),(1754,1490995),(1760,12483289151),(1780,108210667280679872017924143),(1781,106663500800151),(1784,210022426263679),(1786,900822188578897983),(1798,3431499767861029085228),(1809,1396182409099534358),(1810,25637666875),(1819,136902687924377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2264998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b6400180830c3d 0x16ea016c00709fe 0x7422d8a23061e 0x71c024824d1bd6) (w 0xb404388b5026a 0xc004801f0056 0x260038059000a 0x1400ec0c7068a)) (q (w 0x1eac1198060803f 0x243c981490006 0xae00f800b102e 0x28d440c82fb03ad) (w 0x52413b802b08da 0xc3d587930466 0x205c27b8009000e 0x72003c01f0016))) (q (q (w 0x1c6ce88170016 0x48c40c4007800a 0x1d844c440098006 0x106440c82330d76) (w 0xc3d583c3100a 0x10641998778803b 0x2eac2fd82c5100a 0xc3d5801d0c2a)) (q (w 0x6c40b81970786 0x144088007101e 0x222c08b401f8fce 0x8423084c11c6e) (w 0x183c566402b803e 0x63c0c985170c1a 0xa740598811144a 0xac0118c791166)))) (q (q (q (w 0x6422284b301e6 0x2439b8713009a 0x212c13a82d90eb2 0x1eac1198d9d08c2) (w 0x7c01088170006 0x2600280fb018e 0x240d8836b0109 0x8440b8461000e)) (q (w 0x31c1a28009803e 0x241744019800a 0x1c001836b1032 0x6400588170036) (w 0x122c06a4009800a 0x20643d582fb1282 0x146ce800306d6 0x2c40b800908c2))) (q (q (w 0x1d84055401f8032 0x36740018567047a 0x7c004800b102e 0x1400c836b1032) (w 0x367411e8b00803f 0x324400588170012 0x20640038003003e 0x26002801906d6)) (q (w 0xfc402841f0021 0x1c4074011800a 0x31c00183b08033 0x3f200fc007000a) (w 0x2f0c20f823313a2 0x7c6c4803f100a 0x6400180090f56 0x216200fc005018e))))) (q (q (q (q (w 0x443ec88190c2a 0x2429487fb06a6 0x3ec40280c70032 0xc3d58233003e) (w 0x4640980051b12 0x2f344e583f70351 0x7c41b08517015a 0x1c44395869d0e0e)) (q (w 0x195435d864d161e 0x1eac15388110466 0x204c00880c70006 0x3ec402841f0032) (w 0x243fb8005003e 0x140018c648023 0x12540a0401f8032 0x35943c9823f0676))) (q (q (w 0x238c35d8a771836 0x13aa015cd9d1216 0x204401587071986 0x7c0078805083e) (w 0x1c00187ab06ba 0x2c40b80050032 0x26743ea401f8022 0x64001801f18ca)) (q (w 0x48a00fc011000a 0x205c0028d9d0006 0x882015c0110016 0x267420f884b14a2) (w 0xac40c800f100a 0x146ce80070006 0x7c0d8800b102e 0x4600487f70022)))) (q (q (q (w 0x443f3800506d9 0xae00887e6803f 0x2dfc34486d10815 0x225c2cd80ad10ca) (w 0x1aec388872b0e0e 0xf0411988770caa 0x18541f4834919da 0x1eac153801d05e6)) (q (w 0x240b580070006 0x441e18813100a 0x6c40b800b018e 0x204200ec0050056) (w 0xb42002c01d000a 0x149c2fb82330c2a 0x2c0cb8019000a 0x7c015801b102e))) (q (q (w 0x243d580110786 0x1a72001c0070006 0x1e01d8005804e 0x5f412b80030f82) (w 0x2c30a82aa8013 0x2224179401182fa 0x2440b80110462 0x2972004c2570006)) (q (w 0x81c0c4842b0e7a 0x184c2308a25041a 0x18642ba80b70982 0xdf414f40118006) (w 0x66008850f11c2 0x86416286150161 0x4400c87fd0dd6 0x95c00187c10012)))))) (q (q (q (q (q (w 0x14143c9400982fa 0x2f2008c461146a 0x279c05682ad06b2 0x273439686a71396) (w 0x10243ab87590ea2 0xbbc11d83bf03de 0x307a00cc52b059a 0x204c00c848b0072)) (q (w 0x1f0440b82cd1022 0x31c00788050006 0x26410840198022 0x762308445183e) (w 0x64010850f03d1 0x1fdc3ea801108c2 0x10fc02240098012 0x11841be82110046))) (q (q (w 0x95c00487f70023 0xce446387928013 0x6600187c106ce 0x2430c80110205) (w 0x74538848b1032 0x112c00c87ab053e 0x2c40b80270ec2 0x237a004c0030f82)) (q (w 0xc3e08009021e 0x2c40b801b0fce 0x4600181828013 0x20143fb812b0f25) (w 0x6600187c1001e 0x1f0440b897d1261 0x201420f8003028e 0xe0a00ec7f7001e)))) (q (q (q (w 0x7e30a800b09ca 0xc3e086f50f25 0x136c4db89b48047 0x22cc71b87e710de) (w 0x242c46486910046 0x18a011c6150fee 0xea015c8b31c6e 0x1a74370802b003e)) (q (w 0x139400186150046 0x2af4003401f8ef2 0x6c3f380030f82 0xc01387c0800f) (w 0xae28183dc8047 0x17430c801d1025 0xf1c01580170182 0x1c011869d0076))) (q (q (w 0x11b427280030f82 0x1de440b801b0fce 0x1fdc03f81be800f 0x1cc434580730356) (w 0xa745cd8143017a 0x1a9c00788051166 0xcec60d88fb0ea2 0x24c43ab86fd09b6)) (q (w 0x16440780030f82 0x1f9c71b87d50a6a 0x6c416488130036 0x6c3f3846d053a) (w 0xa2a00bc779102e 0x1f04376881309ee 0x6c3f3846d0006 0x1ce4409401d8f26))))) (q (q (q (q (w 0x743d5829b18de 0x1c359880f050a 0x1f9c00b87930046 0xc3e088170036) (w 0x185456e40078ef2 0x5e00187c1157a 0x1f04163814715c1 0x2c40982850006)) (q (w 0x760398793000e 0xc3bc8007002e 0x2cb42af8ac4802f 0xae0018d7e8047) (w 0x51c3bc8ab10909 0x3c00885270006 0x5c003802b0c2a 0x1d8a008c003003a))) (q (q (w 0x10645718a0516d6 0x1f9c30a88051032 0x10ec0108bab001a 0x2c3bc80030f82) (w 0x361a00bc011000e 0x206417a8ae3061a 0xc3e0880f003e 0x1de40088e370016)) (q (w 0x99200bc017000e 0x16400586fd099e 0x1de40088e37002e 0x1074502401d800e) (w 0x185440c801d0ec6 0x2c0088017043a 0xc3e08779000e 0xdd40338d00800f)))) (q (q (q (w 0x1d8c34f82a30532 0x133c01f824b100a 0x1c047800b1026 0x206400187c105ea) (w 0x9c3b040118fee 0x206400888171502 0xe22008c0030f82 0x3fc27f8097002a)) (q (w 0x107c003808f0006 0x443fb800f100a 0x5413680fe802b 0x107c003808f0006) (w 0x1fdc008800f100a 0x1cc1bd87f68023 0x1c3d5827f0476 0xc3e0800f100a))) (q (q (w 0x546c38818802b 0x1cc151869f0ec6 0x1fdc003808f0006 0x33d40a840158022) (w 0x1c04782e70faa 0x54409880f0fee 0xbd46c387630d26 0x4400187c11032)) (q (w 0x4bc67a8bf0802f 0x542e08017100a 0x361c3b189cd15c6 0xc3e0881905ea) (w 0x2ca437040178022 0x1f9c67a87d512e2 0x1fdc00187c10036 0xd740a3871c803b))))))) (q (q (q (q (q (q (w 0x205c30a897b0faa 0x3c402841f003a 0xc4098015002e 0x563fb8011101e) (w 0x1aa406e80a312e1 0x1d8c3b084990dc6 0x328c1b1853d0a7e 0xd7417a8a491502)) (q (w 0xbc430c87d51032 0x1fdc008880f0bb2 0xc3e082cd0a0a 0x2c40b801b0fce) (w 0x141d74017802a 0x1fdc00187c10532 0x5400588170022 0x24464e4005802e))) (q (q (w 0x204c29a898518fe 0xa643d58273000e 0x1f0401386b30d3a 0x1ec40c40118006) (w 0x11840088505146a 0x14001801b0fce 0xa843d540118532 0x1a3c46187c10532)) (q (w 0x4440b802102a2 0x1c0478003000a 0x39c20c842e802b 0x54300800f100a) (w 0x54444086970c72 0x4440b80210fce 0x14003808f0006 0x122c22b81ce8023)))) (q (q (q (w 0x149c29485f71022 0x204c30a80030f82 0x1f5401087e70016 0x1ada00ac60101ce) (w 0x1f9c3ea80151102 0x1804047802101ce 0x136c19c8044802b 0x85c2f387570dfa)) (q (w 0x23841788bcb0a0a 0x6c16687e708c2 0x23c00187c1102e 0x5e0088005000e) (w 0x5c01081450029 0x3c4028005000e 0x5e01080cc802b 0xa0c48c824303b1))) (q (q (w 0x1b644e686550c76 0x10643b187690dfa 0x345718805140a 0x204c00187c1101e) (w 0x1f9c00d88170016 0x1d8426783c8801b 0x1f0411d800b0d76 0x3402887ab0006)) (q (w 0x1f9c00d881708b2 0x20640be8011002e 0xfa00ec005002a 0x7420c8805099e) (w 0x6c40b8459001a 0x5440c80170fce 0x160be80050022 0x1d72006c1e7102d))))) (q (q (q (q (w 0x1f0430a881905ea 0x154a008c8110006 0x31c0088817059a 0x1f042ec84cf1022) (w 0x1e4c409821f0006 0x185446f4011800a 0x281420f88190fee 0xfc4618805090a)) (q (w 0x343c4de88170e4e 0x1f0440880c70a52 0x133c40985bd0006 0x143c9801109fa) (w 0x4433d8adc8023 0x4600280030f82 0x1fda00ac0050055 0x201430c841f11be))) (q (q (w 0x6c3f38015001e 0x3200ac00b102e 0x1fdc3f388df0c2a 0x3c402841f0832) (w 0x143c980151026 0xd408d8842802f 0xc840ab83eb0796 0x13a44de85a1063a)) (q (w 0x2734396863b09ce 0x28143b187650ed2 0x5c40c82f515c6 0x1f0400a8813043e) (w 0x143c982910006 0x46008880f000e 0x440028aa50f25 0x1e4a008c0030f82)))) (q (q (q (w 0xc3e0800515be 0xc71287c0802b 0x5c0028018802f 0x2200ac0150ec6) (w 0x5456e899d1136 0x2c40b801b0fce 0x2600280030f82 0x1c047832b053d)) (q (w 0x2cb2005c011000a 0x1f040058819121e 0x1e4c00488130006 0x115c1a8400b800a) (w 0x203c01188190c2a 0x204c3c980030f82 0x1c047829f0012 0x340058011000a))) (q (q (w 0x143c980091026 0x1f0456e80050032 0x2012001c0050006 0xc40a4005801e) (w 0x6ec181804a800f 0x2e6ce884a8013 0x336a006c1fd0ae5 0x76c12c84d512ba)) (q (w 0x3c07c82e503c2 0x319c2a181a70aea 0x462a189ab0c2e 0x56512860f149d) (w 0x205a00bc13f0b85 0x149c00380170022 0x660d087c0802f 0xef41e9860f1a29)))))) (q (q (q (q (q (w 0x3c1848db309aa 0x6e512802f002e 0x205c3e08b430f25 0x760088003102a) (w 0x149426a8a670779 0x6c00e81bb0576 0x15d40078a25005e 0x289200bc0170022)) (q (w 0x2600b85750012 0x1c40b80191295 0xfcc2b940178022 0x2a7c0ae89cb1172) (w 0x1d1c43e86bb02be 0x662e2873f10b6 0x6200ac2c50029 0x8cc02186470e4a))) (q (q (w 0x17a424a84930a7e 0x212c3008513002a 0x203c007880511c6 0x23540018d8f0f56) (w 0x442cb8d8f102e 0x240368007099e 0x61a004c003002e 0x205a006c35f001a)) (q (w 0x3200ac0110752 0x190c019862d0cc2 0xb745b884d70c8e 0x180428984950926) (w 0x3c402841f11c6 0x543fb88ad102e 0x1d1c39f887d0dbe 0x203c2cb85c30e82)))) (q (q (q (w 0x201400884cf0012 0x13540018815001e 0x3600185108013 0x11d2007c0030ffd) (w 0xc31040118006 0x5e00182a4802b 0x2d82001c0031b55 0xedc40240198952)) (q (w 0x7625b88048037 0x201200fc3b91009 0x12844024021894a 0x9e06788048047) (w 0x2012015c0c91009 0x365c402402d894e 0xd62448804805f 0x132a01cc4770989))) (q (q (w 0x5bc0d7403b88ee 0x185c094403f89f6 0xa042a5827c8083 0x117c26b888b19da) (w 0x20e2021c4c10032 0x4a022c83b00fe 0x36a41988a6b0392 0x2a7c323401388ba)) (q (w 0x7401780c2808f 0x762698d1b09a2 0x134c268802f00f1 0x12e23589028093) (w 0x14630b819917dd 0x1566d483251449 0x1dd202cc0b50581 0xd202dc00f051e))))) (q (q (q (q (w 0x135c017405d8056 0x3d42ff406189aa 0x15540128a3d088a 0x1961cd881080c7) (w 0x1b62fb8ce70bf1 0x17ea037c5611179 0x2a45124079802a 0x221c4d887c680f7)) (q (w 0x231403ec6071502 0x279c1bc810480ff 0x20443ea8813101e 0x49c5f8408180ca) (w 0x21650f84468107 0x1e603c89090bfd 0x230c3fb841f177d 0x17343a0873f0d72))) (q (q (w 0x2262b885c6810f 0x1e12045cae50069 0x2062046c76f1502 0xc5421040959b82) (w 0x26652b808a812f 0x1cfc461807d1031 0x20f43de407d8b86 0x1a202dc1f300b6)) (q (w 0x37d41ab835b17f6 0x2343038a9d11ee 0x230c3a08691083e 0xa242e3873f0dbe) (w 0x1f0411a81de811b 0x2c2007c819001e 0x25e04b854901ea 0x17da007c07d001d)))) (q (q (q (w 0x542228441012e 0x295c160407d8022 0x33b403681dd010a 0x12a451e8011002a) (w 0x23402d408580fa 0x3c100804d000e 0x1f401184a9010a 0x206a007c8190022)) (q (w 0x206430382ed04d6 0x3c22080a70136 0x543ce84490216 0xa242e3873f1186) (w 0x181c0ee8974801f 0x1cfc51e8adb1186 0x1c14485c7001e 0x3e00a881900da))) (q (q (w 0x136003828900fd 0xa2446284cf0445 0x2064007804d000e 0x110402f8010801f) (w 0xae015808b0892 0x4452b808b0881 0x16e0b484f4809b 0x1d1c43e85470105)) (q (w 0x13602682890b8e 0xc38684fb00b5 0x59a001c8c31a7e 0x342da405b852e) (w 0xc269805b149a 0xbc5fe82250886 0xf6c07882b5004e 0x1124008808b133e)))))))) (q (q (q (q (q (q (q (w 0x1e4676804d088a 0x1cfc007802b1212 0x206401c82890b8e 0x18401a4003800e) (w 0x33b401c800d8036 0x3c00185430bfe 0x122c14480868007 0xc0118a3d05c2)) (q (w 0x181a001c819000e 0x3e39f88c3012a 0xc008c2890b8e 0x31a2001c819000e) (w 0x5a00dc1271a36 0x37ac018826b007e 0x134c0fa84d10226 0x31a40938bad0036))) (q (q (w 0x230c303860305da 0xa2400185c70e7e 0x31a417680448037 0x1cfc09388c30c0e) (w 0x6c23185c5121a 0x6e00380030512 0x1dc11b824f0c55 0x194c45c865f03aa)) (q (w 0x9c4385837102a6 0x31b4267804f101e 0x1f543bc8c691272 0x19943a086910896) (w 0x181c176835b0e92 0xa242e3873f1186 0x33b41e084d50066 0x181c26b82ed04fa)))) (q (q (q (w 0xc2e3873f1186 0x6c08580150a86 0x17cc12f40278512 0x135c303818505da) (w 0x42c2e2873f1186 0xc144802708c6 0x22440c80070036 0xe40c80070512)) (q (w 0x33b200dc4cf0091 0x150c13e8027801a 0xbb400d812715c6 0x6e01186070c06) (w 0x542a180270bfd 0x1e200ac0230216 0x12c2228ced00be 0x230c00d402788d6))) (q (q (w 0x6e14485c70e7e 0x117c59f80990889 0x8c00a80270036 0xcc1c040158006) (w 0x454269836509a2 0x7fc1538811024e 0x133c049880e8037 0x23dc32986c30036)) (q (w 0x31b420f8a5516e2 0x7fc36f86b90fee 0x230c30388c30c06 0xddc2e387410e7e) (w 0x6e00a82890006 0x6dc4a980131759 0xec140836907f2 0xbb415d831b0276))))) (q (q (q (q (w 0x117c303860318d2 0xc462801919da 0xe00d80150512 0x17cc23e81b700b1) (w 0x4e085848b147a 0x3c40c8003000d 0x206400382890b8e 0x3e11988548007)) (q (w 0x36200ac005083e 0x133c183827102de 0x19c40780150f56 0x204c20f8a9d1382) (w 0x242c00287f70faa 0x17143a0873f0dbe 0x560018ce90512 0x1a00dc5371335))) (q (q (w 0x8e43624015802a 0xca442a8b3303ca 0x1b7c227881300ca 0x171c3a08b710e7e) (w 0xddc67484e5099e 0x8e00287f7083e 0x158c12d80690ef1 0x1cbc478801319ee)) (q (w 0xc1c13881530272 0xd7c59882330f56 0x19c011880f115a 0x107c54e844f16e2) (w 0x33a400287f71026 0x1d1c43e87410d72 0xa242e3873f0dbe 0x4e00380150006)))) (q (q (q (w 0xe9416b8053114d 0x1aec49684270286 0x204403283290ef2 0x1d04348824f0e1e) (w 0x1d04485801b0b8a 0xa9c6da88130b8a 0x6d200ac7d5000a 0x19419c8ad109a2)) (q (w 0x33a4009801508c6 0xcac26780030512 0x2fea00ac0030026 0x194c0ad8a9f00a6) (w 0x1ac7114023884e 0x6c35d802305f2 0x8cc06f806f15ae 0x2e6c3d58779101e))) (q (q (w 0x1440986911216 0x1cfc42d874710fa 0x543ea85c50e82 0x6e0018ce90512) (w 0x5a011c3290101 0x13c26a826b00aa 0x6c011830709ae 0x543a3887d0026)) (q (w 0xc67482890b8a 0x12a450f89e48037 0x9e23184d7030a 0x17143a3887d0045) (w 0xc674801b004e 0x5600a82890026 0x117c674807b00c5 0x54021801919da)))))) (q (q (q (q (q (w 0x4e00380030026 0xc002841f189d 0x1aea00ac7f70026 0x2f940b14019828e) (w 0x204c37a82c7034a 0x216c3e0881101d2 0x10943a086910e7e 0xa242e38071084e)) (q (w 0x345200dc4e5000a 0xd342098d3712c2 0x28e4489819109a2 0x130424e8311058a) (w 0x185c474857b12c6 0xc1958a2b0512 0x54195801b0026 0x5626780130006))) (q (q (w 0x2e432c8091162d 0x109c31280ef130a 0x2b5c42d863b0e62 0x1cfc3a586a90d76) (w 0x217c2e281430e82 0x1eac03982c7114e 0xc00284290f82 0x6e0098a2b0512)) (q (w 0x1afc1bb8b7514f5 0x8c40980650652 0x1fdc0a180410002 0x2cc443e8983084e) (w 0x1a443878ad70d76 0x203c2e287410e8e 0x140a387c11022 0xdfc47840018852)))) (q (q (q (w 0x19cc0fc81610176 0x109c54f86290d0a 0x2b5c6f48cd50286 0x93c16386f51306) (w 0x51c3e0880f1026 0x21f43a086a90d22 0x17143a5863b0e8e 0x1400085130012)) (q (w 0x5414480130006 0x6003801b04ae 0xc7a001c4191545 0x15a009c321039a) (w 0x190a00ac4190922 0x6e00a80030a66 0x2042011c0010fcd 0x204c39f88c31362))) (q (q (w 0x133c00385c31032 0x206457189de804f 0x31a2013c007004e 0x5a015c7ab11ae) (w 0x9ac03a8317011e 0xbb4033803d06aa 0x31b43038af1165e 0x1cfc35d88c30dbe)) (q (w 0x43f380270e82 0x35cc3fb85c304ae 0x7404a40178002 0x15b400b894905da) (w 0xac40885570ad6 0x1cfc4618df113be 0x242c00d40178b86 0x230c1d587411192))))) (q (q (q (q (w 0x5c40880230e7e 0xdc4c040178b86 0x206200dc6b9086a 0x6a00bc007002e) (w 0x206200dc4191192 0xb402e401d8056 0x6dc0188025003e 0x33b415e82c1060a)) (q (w 0x84006401f8346 0x740088061003e 0x360038819002e 0x1f9c3d58419001d) (w 0xb5421884de801f 0x203c1b8862b0296 0x230c348890b099e 0x232400180150e7e))) (q (q (w 0x1f9c14485c70e82 0x18b4334801a8007 0x10cc14a833d1306 0x2dc400185c9086a) (w 0x23243f38c6d0832 0x1cfc46187410d22 0x3400b82890b8e 0xe00388190002)) (q (w 0xc000800f0009 0x8e45d081c28003 0x544858b7110aa 0x2e6c2e387411192) (w 0x1d0448584191026 0x14400c400d8b8e 0x1420c80090082 0xc002800d0006)))) (q (q (q (w 0xa242e387410002 0x22ea000c0070046 0x215411c8ba11966 0xa1c14986430836) (w 0x1d0447182dd1216 0x17343a082510b86 0x1600088168007 0x1c14487e70006)) (q (w 0x38c07282548007 0x238c267800a801b 0x162e280050e82 0x14fc2f381d109b9) (w 0x1a3407088e68017 0x7ec113802905b6 0x674009400f924e 0x3c08082ff12ee))) (q (q (w 0x238c005874b0c76 0x7ec3a088951216 0x1cfc461874710fa 0x11c706400f8b8a) (w 0x179c441814301ca 0x14d44fb824711f6 0x1d0447182dd1216 0xbfc67e40118b8a)) (q (w 0x1d1c43e8901044e 0x242c005873f1186 0x2e2e2874111c6 0x239c00781490019) (w 0x17143a0869105be 0x440b85970016 0x286c002880f1032 0x2042002c001000a))))))) (q (w 0x17143a08817029a 0x1400480030852 0x4440940058002 0x205c00280030852) (w 0x1c14480070002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h89 h90 h105 h111 h112 h114 h122 h123 h125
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u111 Z2382 111)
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
  have u26 := (R (R (R Z4055 u48 48) u90 90) u112 112)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2264998 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4130,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1132,(R u71 Z2000 71),Z3211⟩,⟨Z512,(R u32 Z1382 32),(R u111 Z2304 111),Z3517⟩,⟨(R u7 Z694 7),Z1547,Z2683,Z3782⟩,⟨Z954,Z1826,Z2840,Z4029⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4156,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1186 u8 8),(R u57 Z2078 57),(R (R Z3315 u96 96) u112 112)⟩,⟨Z563,(R (R Z1423 u90 90) u96 96),Z2361,Z3577⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R u32 Z1612 32) u64 64),(R u113 Z2739 113),Z3821⟩,⟨Z1004,Z1849,(R (R Z2884 u52 52) u64 64),Z4063⟩⟩,⟨⟨(R u1 Z385 1),(R u57 Z1234 57),(R (R Z2164 u105 105) u122 122),Z3353⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),(R u111 Z2425 111),Z3642⟩,⟨(R u50 Z849 50),(R u50 Z1707 50),Z2777,Z3859⟩,⟨(R Z1053 u69 69),Z1905,Z3052,(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1353,Z2252,Z3427⟩,⟨(R u6 Z648 6),Z1516,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3718⟩,⟨(R Z919 u3 3),Z1763,Z2812,Z3882⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z3158,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4136,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1146 71),Z2023,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R Z522 u67 67),(R u32 (R u26 Z1388 26) 32),(R (R Z2327 u105 105) u125 125),Z3524⟩,⟨(R u71 Z714 71),Z1575,Z2693,Z3787⟩,⟨Z981,Z1834,Z2849,Z4034⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4160,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1202,Z2117,Z3319⟩,⟨Z574,Z1449,Z2372,Z3591⟩,⟨(R u1 Z798 1),(R u1 Z1655 1),(R u50 Z2754 50),Z3827⟩,⟨(R Z1025 u5 5),Z1860,Z2896,Z4068⟩⟩,⟨⟨(R u65 Z405 65),(R u26 Z1275 26),(R (R Z2168 u105 105) u122 122),Z3376⟩,⟨Z616,(R u32 Z1483 32),(R (R u111 Z2431 111) u112 112),Z3661⟩,⟨(R u50 (R u26 Z860 26) 50),Z1724,Z2787,Z3863⟩,⟨(R u6 Z1067 6),(R u6 Z1920 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4087⟩⟩,⟨⟨Z478,(R (R Z1370 u89 89) u123 123),Z2263,Z3445⟩,⟨(R u70 Z664 70),(R (R Z1530 u90 90) u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3724⟩,⟨Z928,Z1777,Z2818,Z3886⟩,⟨(R u70 Z1103 70),Z1958,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4117⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4142 u48 48) u112 112),Z187,Z187⟩,(R u71 Z1153 71),Z2049,(R u111 Z3257 111)⟩,⟨Z528,(R u32 Z1392 32),Z2336,Z3564⟩,⟨(R u71 Z726 71),(R Z1581 u96 96),(R Z2697 u114 114),Z3805⟩,⟨Z988,Z1838,Z2855,Z4039⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4164,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1215 u72 72) u96 96),Z2135,Z3327⟩,⟨Z578,(R Z1454 u61 61),(R Z2378 u112 112),Z3614⟩,⟨(R u65 Z821 65),(R u113 (R u65 Z1676 65) 113),(R u50 Z2759 50),Z3833⟩,⟨Z1032,(R Z1876 u5 5),Z2906,Z4073⟩⟩,⟨⟨(R u26 Z431 26),(R (R u26 Z1293 26) u58 58),(R (R Z2192 u44 44) u47 47),Z3384⟩,⟨Z625,(R u26 Z1488 26),(R u121 (R u113 Z2528 113) 121),Z3694⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z1744 u66 66) u114 114),(R Z2800 u114 114),Z3873⟩,⟨(R u6 Z1074 6),(R u6 Z1925 6),Z3096,Z4103⟩⟩,⟨⟨Z490,(R (R Z1374 u89 89) u123 123),(R Z2270 u112 112),Z3498⟩,⟨(R u70 Z673 70),(R u32 Z1536 32),(R u113 Z2624 113),Z3746⟩,⟨Z935,(R Z1794 u67 67),Z2824,Z4020⟩,⟨(R u7 Z1116 7),(R u7 Z1974 7),Z3199,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4146 u48 48) u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,(R u57 Z2070 57),Z3295⟩,⟨Z556,Z1410,(R Z2351 u48 48),Z3570⟩,⟨(R u111 (R u71 Z732 71) 111),(R Z1585 u96 96),(R (R Z2725 u49 49) u61 61),Z3816⟩,⟨Z1000,Z1843,Z2863,Z4044⟩⟩,⟨⟨(R u1 Z377 1),(R u57 (R u26 Z1226 26) 57),(R Z2142 u58 58),Z3337⟩,⟨Z590,Z1468,(R u111 Z2420 111),Z3620⟩,⟨(R u113 (R u65 Z834 65) 113),Z1693,(R u50 Z2766 50),Z3840⟩,⟨Z1041,Z1892,Z2910,Z4078⟩⟩,⟨⟨(R Z443 u2 2),Z1336,(R u111 Z2203 111),Z3412⟩,⟨Z633,(R u32 (R u26 Z1494 26) 32),(R (R u113 Z2537 113) u114 114),Z3710⟩,⟨Z907,Z1749,Z2807,Z3877⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),(R (R Z3100 u122 122) u123 123),Z4108⟩⟩,⟨⟨Z503,(R u26 Z1378 26),Z2283,Z3509⟩,⟨(R u70 Z679 70),(R u32 Z1540 32),Z2679,Z3775⟩,⟨(R Z947 u67 67),Z1800,Z2836,(R (R Z4024 u48 48) u112 112)⟩,⟨(R u7 Z1124 7),(R u111 (R u71 Z1993 71) 111),(R (R Z3206 u122 122) u125 125),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),(R u111 (R u71 Z2002 71) 111),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z513,Z1384,(R u111 Z2306 111),Z3519⟩,⟨(R u7 Z697 7),Z1571,Z2690,Z3783⟩,⟨(R Z973 u52 52),Z1828,Z2841,Z4030⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4157,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,(R u57 Z2080 57),(R (R Z3316 u96 96) u112 112)⟩,⟨Z567,(R (R Z1424 u90 90) u96 96),Z2362,Z3578⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R u32 Z1613 32) u64 64),(R u113 Z2745 113),Z3823⟩,⟨Z1013,Z1850,Z2886,Z4065⟩⟩,⟨⟨(R u1 Z386 1),(R u57 Z1235 57),(R Z2165 u105 105),Z3372⟩,⟨Z610,(R (R Z1480 u89 89) u125 125),(R u111 Z2427 111),Z3645⟩,⟨(R u50 (R u26 Z854 26) 50),(R u50 Z1710 50),Z2781,Z3860⟩,⟨(R Z1055 u69 69),(R u6 Z1909 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4084⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),Z1354,Z2253,Z3434⟩,⟨(R u6 Z651 6),Z1517,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3719⟩,⟨(R Z921 u3 3),(R Z1768 u3 3),Z2813,Z3883⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z3178,Z4113⟩⟩⟩,⟨⟨⟨⟨Z161,Z4137,Z161,Z161⟩,(R u71 Z1148 71),(R (R Z2033 u8 8) u48 48),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R Z525 u67 67),(R u26 Z1389 26),Z2329,Z3539⟩,⟨(R u71 Z720 71),Z1576,(R Z2694 u114 114),Z3789⟩,⟨Z985,Z1835,Z2850,Z4036⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4161,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1210 u72 72) u96 96),Z2122,Z3320⟩,⟨Z575,(R Z1450 u61 61),Z2374,Z3593⟩,⟨(R u1 Z804 1),(R Z1661 u49 49),Z2755,Z3828⟩,⟨(R Z1027 u5 5),Z1869,Z2897,(R (R Z4069 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u26 Z1277 26),Z2170,Z3378⟩,⟨Z618,(R u32 Z1484 32),(R (R u111 Z2432 111) u112 112),Z3663⟩,⟨(R u50 (R u26 Z863 26) 50),Z1730,Z2788,Z3864⟩,⟨(R u6 Z1069 6),(R u6 Z1921 6),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4088⟩⟩,⟨⟨Z480,(R (R Z1371 u89 89) u123 123),Z2264,Z3446⟩,⟨(R u70 Z667 70),(R (R Z1533 u90 90) u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3733⟩,⟨Z929,Z1778,Z2820,Z4015⟩,⟨Z1105,(R u7 Z1965 7),(R (R Z3182 u61 61) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4143 u48 48) u112 112),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),(R (R Z2059 u72 72) u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z550 u44 44),(R u32 Z1393 32),Z2337,Z3566⟩,⟨(R u111 (R u71 Z727 71) 111),(R Z1582 u96 96),Z2700,Z3806⟩,⟨Z996,Z1839,Z2856,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨⟨Z368,Z4165,Z368,Z368⟩,(R u57 (R u26 Z1220 26) 57),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨Z579,Z1456,(R Z2379 u112 112),Z3615⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R u50 Z2760 50),Z3835⟩,⟨Z1034,Z1881,Z2907,Z4074⟩⟩,⟨⟨(R u26 Z433 26),(R (R u26 Z1294 26) u58 58),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3385⟩,⟨(R Z627 u69 69),Z1490,(R u121 (R u113 Z2529 113) 121),Z3696⟩,⟨Z898,(R (R Z1745 u66 66) u114 114),(R Z2801 u114 114),Z3874⟩,⟨(R u6 Z1076 6),(R u70 Z1935 70),Z3097,Z4104⟩⟩,⟨⟨Z493,Z1375,(R Z2271 u112 112),Z3500⟩,⟨(R u70 Z674 70),(R u32 Z1537 32),(R u113 Z2636 113),Z3749⟩,⟨Z939,(R Z1795 u67 67),Z2830,Z4021⟩,⟨(R u7 Z1118 7),(R u7 Z1977 7),Z3200,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4153,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1172 32),(R u57 Z2072 57),Z3301⟩,⟨Z557,Z1411,(R Z2353 u48 48),Z3572⟩,⟨(R u32 Z745 32),(R u32 Z1589 32),(R (R Z2726 u49 49) u61 61),Z3817⟩,⟨Z1001,Z1846,(R (R Z2880 u52 52) u64 64),Z4045⟩⟩,⟨⟨(R u1 Z379 1),(R u57 Z1229 57),Z2154,Z3339⟩,⟨Z596,(R (R Z1476 u89 89) u125 125),(R u111 Z2421 111),Z3629⟩,⟨(R u113 (R u65 Z837 65) 113),(R u50 Z1696 50),Z2768,Z3841⟩,⟨Z1045,Z1895,Z2911,Z4079⟩⟩,⟨⟨Z451,(R Z1344 u59 59),(R u111 Z2214 111),Z3415⟩,⟨(R u6 Z638 6),(R u32 Z1497 32),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨Z911,Z1752,Z2808,Z3879⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),(R (R Z3101 u122 122) u123 123),Z4109⟩⟩,⟨⟨Z504,(R u26 Z1379 26),(R (R Z2297 u47 47) u61 61),Z3510⟩,⟨Z682,(R u32 Z1541 32),Z2680,Z3776⟩,⟨(R Z950 u67 67),Z1803,Z2837,Z4026⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),(R (R Z3207 u122 122) u125 125),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4132 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z516,(R u32 (R u26 Z1386 26) 32),Z2311,Z3521⟩,⟨(R u7 Z700 7),Z1572,Z2691,Z3784⟩,⟨(R Z975 u52 52),Z1830,Z2846,Z4031⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4158,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1193,(R u57 Z2081 57),Z3317⟩,⟨Z568,(R (R Z1427 u90 90) u96 96),Z2363,Z3579⟩,⟨Z792,(R u1 Z1644 1),(R Z2750 u125 125),Z3824⟩,⟨Z1019,Z1851,Z2889,Z4066⟩⟩,⟨⟨(R u65 Z396 65),(R u26 Z1271 26),(R (R Z2166 u105 105) u122 122),Z3373⟩,⟨Z612,Z1481,(R (R u111 Z2429 111) u112 112),Z3651⟩,⟨(R u26 Z856 26),(R Z1715 u2 2),Z2782,Z3861⟩,⟨(R u6 Z1060 6),(R u6 Z1912 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4085⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z1356,Z2257,Z3437⟩,⟨(R u6 Z653 6),(R (R Z1528 u90 90) u96 96),Z2594,Z3721⟩,⟨Z925,(R Z1769 u3 3),Z2814,Z3884⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4139,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),Z2038,(R u111 Z3245 111)⟩,⟨(R Z526 u67 67),(R u26 Z1390 26),Z2334,Z3550⟩,⟨(R u111 (R u71 Z721 71) 111),Z1578,(R Z2695 u114 114),Z3801⟩,⟨Z986,Z1836,Z2853,Z4037⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4162,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1213 u72 72) u96 96),Z2124,Z3321⟩,⟨Z576,(R Z1451 u61 61),(R Z2376 u112 112),Z3596⟩,⟨(R u1 Z806 1),(R u65 Z1670 65),Z2757,Z3829⟩,⟨(R Z1028 u5 5),(R Z1874 u5 5),Z2902,Z4071⟩⟩,⟨⟨Z421,(R (R u26 Z1291 26) u58 58),Z2185,Z3380⟩,⟨Z619,(R u32 Z1485 32),(R (R u111 Z2433 111) u112 112),Z3665⟩,⟨Z872,(R (R Z1742 u66 66) u114 114),Z2793,Z3866⟩,⟨(R u6 Z1071 6),(R u6 Z1923 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4089⟩⟩,⟨⟨Z481,(R (R Z1372 u89 89) u123 123),Z2265,Z3472⟩,⟨(R u70 Z668 70),Z1534,(R u113 Z2621 113),Z3735⟩,⟨Z931,Z1780,Z2821,Z4017⟩,⟨Z1110,(R u7 Z1968 7),(R (R Z3184 u58 58) u64 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4144 u48 48) u112 112),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),(R (R Z2061 u72 72) u112 112),Z3291⟩,⟨(R Z551 u44 44),(R u32 Z1394 32),Z2339,Z3568⟩,⟨(R u71 Z729 71),(R Z1583 u96 96),(R (R Z2721 u49 49) u61 61),Z3810⟩,⟨Z998,Z1840,Z2857,Z4042⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4166,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u26 Z1223 26) 57),(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨Z580,Z1457,(R Z2381 u112 112),Z3616⟩,⟨(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z1682 65) 113),(R u50 Z2764 50),Z3837⟩,⟨Z1035,Z1884,Z2908,Z4075⟩⟩,⟨⟨(R u26 Z437 26),(R (R u26 Z1295 26) u58 58),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3386⟩,⟨(R Z628 u69 69),(R u32 (R u26 Z1492 26) 32),(R u121 (R u113 Z2531 113) 121),Z3707⟩,⟨Z902,Z1746,(R Z2802 u114 114),Z3875⟩,⟨(R u6 Z1077 6),(R u70 Z1938 70),Z3098,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R Z495 u3 3),(R u32 (R u26 Z1376 26) 32),(R Z2274 u112 112),Z3501⟩,⟨(R u70 Z676 70),(R u32 Z1538 32),(R Z2645 u123 123),Z3756⟩,⟨Z942,(R Z1798 u67 67),Z2834,Z4022⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z3204,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4154,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u32 Z1178 32),(R u57 Z2074 57),(R (R Z3313 u96 96) u112 112)⟩,⟨Z561,Z1421,Z2354,Z3574⟩,⟨(R u32 Z751 32),(R (R u32 Z1609 32) u64 64),(R u113 Z2732 113),Z3818⟩,⟨Z1002,Z1847,(R (R Z2881 u52 52) u64 64),Z4046⟩⟩,⟨⟨(R u1 Z382 1),(R u57 Z1231 57),Z2156,Z3341⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),(R u111 Z2422 111),Z3632⟩,⟨Z845,(R u50 Z1701 50),(R u50 Z2770 50),Z3854⟩,⟨Z1048,(R Z1900 u69 69),(R u57 Z2928 57),Z4080⟩⟩,⟨⟨Z454,(R Z1345 u59 59),(R (R Z2220 u105 105) u123 123),Z3417⟩,⟨(R u6 Z642 6),(R u26 Z1499 26),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3713⟩,⟨Z913,Z1754,Z2810,Z3880⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),(R (R Z3102 u122 122) u123 123),Z4110⟩⟩,⟨⟨Z506,(R u32 Z1380 32),(R (R Z2299 u47 47) u61 61),Z3512⟩,⟨(R u7 Z688 7),(R u32 Z1543 32),Z2681,Z3778⟩,⟨Z951,(R (R Z1820 u44 44) u52 52),Z2838,Z4027⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),(R Z3208 u125 125),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4134,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u111 (R u71 Z2004 71) 111),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z521 u67 67),(R u32 (R u26 Z1387 26) 32),(R u111 Z2317 111),Z3522⟩,⟨(R u7 Z703 7),Z1573,Z2692,Z3786⟩,⟨(R Z977 u52 52),Z1832,Z2847,Z4033⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4159,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1196,(R u57 Z2083 57),Z3318⟩,⟨Z569,Z1428,Z2365,Z3589⟩,⟨(R u1 Z795 1),(R u1 Z1647 1),Z2753,Z3826⟩,⟨Z1022,Z1852,Z2890,Z4067⟩⟩,⟨⟨(R u65 Z399 65),(R u26 Z1274 26),(R (R Z2167 u105 105) u122 122),Z3375⟩,⟨Z613,(R u32 (R u26 Z1482 26) 32),(R (R u111 Z2430 111) u112 112),Z3656⟩,⟨(R u50 Z858 50),Z1721,Z2783,Z3862⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4086⟩⟩,⟨⟨Z474,Z1365,Z2259,Z3443⟩,⟨(R u70 Z661 70),(R (R Z1529 u90 90) u96 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3722⟩,⟨Z926,Z1774,Z2817,Z3885⟩,⟨(R u70 Z1102 70),Z1952,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4115 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4141 u48 48) u112 112),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1152 71),Z2043,(R u111 Z3247 111)⟩,⟨Z527,(R u26 Z1391 26),Z2335,Z3563⟩,⟨(R u71 Z723 71),Z1579,(R Z2696 u114 114),Z3803⟩,⟨Z987,Z1837,Z2854,Z4038⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4163,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1214 u72 72) u96 96),Z2126,Z3325⟩,⟨Z577,(R Z1453 u61 61),(R Z2377 u112 112),Z3613⟩,⟨(R Z814 u49 49),(R u65 Z1673 65),(R u50 Z2758 50),Z3830⟩,⟨Z1031,(R Z1875 u5 5),Z2903,Z4072⟩⟩,⟨⟨(R u26 Z424 26),(R (R u26 Z1292 26) u58 58),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3382⟩,⟨Z622,(R u26 Z1487 26),(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R (R Z1743 u66 66) u114 114),Z2794,Z3868⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),Z3095,Z4102⟩⟩,⟨⟨Z484,(R Z1373 u123 123),Z2269,Z3486⟩,⟨(R u70 Z670 70),(R u32 Z1535 32),(R u113 Z2623 113),Z3737⟩,⟨Z933,Z1789,Z2823,Z4018⟩,⟨(R u7 Z1113 7),(R u7 Z1971 7),Z3198,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4145 u48 48) u112 112),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1158,(R u57 Z2067 57),Z3292⟩,⟨(R Z552 u44 44),Z1409,Z2348,Z3569⟩,⟨(R u111 (R u71 Z730 71) 111),(R Z1584 u96 96),(R (R Z2722 u49 49) u61 61),Z3811⟩,⟨Z999,Z1841,Z2859,Z4043⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4167,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2141 u44 44) u58 58),Z3335⟩,⟨Z584,Z1462,(R u111 Z2419 111),Z3619⟩,⟨(R u65 Z830 65),(R u113 (R u65 Z1685 65) 113),(R u50 Z2765 50),Z3839⟩,⟨Z1039,Z1886,Z2909,Z4076⟩⟩,⟨⟨(R u26 Z440 26),Z1322,(R u111 Z2201 111),Z3388⟩,⟨(R Z631 u69 69),(R u32 (R u26 Z1493 26) 32),(R u121 (R u113 Z2532 113) 121),Z3708⟩,⟨Z905,Z1748,Z2806,Z3876⟩,⟨(R u70 Z1086 70),(R u70 Z1940 70),(R (R Z3099 u122 122) u123 123),Z4107⟩⟩,⟨⟨(R Z500 u3 3),(R u26 Z1377 26),Z2276,Z3505⟩,⟨(R u70 Z677 70),(R u32 Z1539 32),Z2678,Z3763⟩,⟨(R Z945 u67 67),Z1799,Z2835,Z4023⟩,⟨(R u7 Z1122 7),(R u71 Z1991 71),(R (R Z3205 u122 122) u125 125),(R (R Z4124 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4155,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1181 32),(R u57 Z2076 57),(R (R Z3314 u96 96) u112 112)⟩,⟨Z562,(R (R Z1422 u90 90) u96 96),Z2360,Z3575⟩,⟨(R (R Z761 u8 8) u48 48),(R (R u32 Z1610 32) u64 64),(R u113 Z2733 113),Z3820⟩,⟨Z1003,Z1848,(R Z2882 u52 52),Z4047⟩⟩,⟨⟨(R u1 Z383 1),(R u57 Z1232 57),Z2161,Z3351⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),(R u111 Z2424 111),Z3641⟩,⟨(R u26 Z847 26),(R u50 Z1705 50),(R u50 Z2771 50),Z3858⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4081⟩⟩,⟨⟨Z460,(R Z1346 u59 59),Z2251,Z3425⟩,⟨(R u6 Z644 6),(R u26 Z1500 26),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨Z916,Z1760,Z2811,Z3881⟩,⟨(R u70 Z1095 70),(R u70 Z1947 70),(R Z3103 u123 123),Z4111⟩⟩,⟨⟨Z510,(R u32 Z1381 32),(R (R Z2302 u47 47) u61 61),Z3515⟩,⟨(R u7 Z691 7),(R u32 Z1544 32),Z2682,Z3780⟩,⟨Z952,(R (R Z1823 u44 44) u52 52),Z2839,Z4028⟩,⟨(R u7 Z1130 7),(R u111 (R u71 Z1999 71) 111),(R (R Z3209 u122 122) u125 125),Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
