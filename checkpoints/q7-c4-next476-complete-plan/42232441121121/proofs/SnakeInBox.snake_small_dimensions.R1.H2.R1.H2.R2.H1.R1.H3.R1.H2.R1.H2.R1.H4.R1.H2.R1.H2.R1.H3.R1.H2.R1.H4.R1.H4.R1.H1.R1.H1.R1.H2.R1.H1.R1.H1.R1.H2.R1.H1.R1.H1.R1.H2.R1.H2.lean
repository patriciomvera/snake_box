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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 128657222615126) (lf 548883) (lf 548883)) (lf 4228259887) (lf 1513254010252525640) (lf 208915598639164)) (node (lf 100615985504407) (lf 66524279136297) (lf 14832853195) (lf 3244315)) (node (lf 2214846491) (lf 140200551866551) (lf 136904835915945) (lf 3318163)) (node (lf 26940786663461) (lf 114912455614601) (lf 69826438291535) (lf 126454038577176))) (node (node (node (lf 1679517) (lf 128658296356966) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 6107586627) (lf 25636626494)) (node (lf 10330428900450345598984) (lf 1116994424628641944) (lf 121510733455517) (lf 3359031)) (node (lf 2214846493) (lf 5033730115) (lf 15906726059) (lf 3457387)) (node (lf 128104447385737) (lf 58829979607107) (lf 140203773452495) (lf 136350717116456))) (node (node (lf 5570224147) (lf 3691405347) (lf 990910679573102740) (lf 3219847)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 17114521759) (lf 3490115)) (node (lf 1368227) (lf 117111478853827) (lf 7584194637) (lf 3252619)) (node (lf 102815948431523) (lf 6241787981) (lf 141303419363561) (lf 116560715481146))) (node (node (lf 117108525703317) (lf 11437233557518980268054) (lf 136903762043033) (lf 3293453)) (node (lf 2214830101) (lf 16980091037) (lf 195720318058532) (lf 3391829)) (node (lf 56628540137507) (lf 118211393167559) (lf 1135037413930401964) (lf 3539325)) (node (lf 7315234853) (lf 1695823) (lf 25233924152) (lf 131954818023496)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 132505178595529) (lf 141304224653533)) (node (lf 118208171532435) (lf 8120639513) (lf 1810525) (lf 3178789)) (node (lf 4228112407) (lf 140200551833759) (lf 132506789159081) (lf 3424613)) (node (lf 10920724719606218129416) (lf 128107668906181) (lf 110621361574202983892762670) (lf 138548666662936))) (node (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 7583703085) (lf 1531274456545771588) (lf 140754603065534)) (node (lf 101715094446217) (lf 34638576115739) (lf 139103053717661) (lf 3522871)) (node (lf 10805821596) (lf 1614019) (lf 15772246187) (lf 3342703)) (node (lf 8560118005452542083208) (lf 129206509478091) (lf 8855513644349823500462) (lf 109963377180726))) (node (node (lf 84672462880915) (lf 12685090965) (lf 188022327492630) (lf 3326211)) (node (lf 120409073885339) (lf 4094124061) (lf 139652608147614) (lf 3227975)) (node (lf 3020234789) (lf 116561655931074) (lf 8389501005) (lf 3449251)) (node (lf 129205167022243) (lf 7315628109) (lf 141303419314385) (lf 126456320278586))) (node (node (lf 1237015) (lf 101717107859607) (lf 136903761928345) (lf 3244303)) (node (lf 6241361941) (lf 8523341883) (lf 196819964190758) (lf 3359063)) (node (lf 127004935774371) (lf 1035941177416278210) (lf 62129856929871) (lf 3441023)) (node (lf 12684992683) (lf 7449731147) (lf 25233924152) (lf 117661971955796)))) (node (node (node (node (lf 40134926082057) (lf 138553095848026) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 131955422773448) (lf 140754468831452)) (node (lf 963857191877664914) (lf 16711622839) (lf 68725718605901) (lf 3375401)) (node (lf 12819112095) (lf 1144019321196232862) (lf 1080992019110232232) (lf 3359079)) (node (lf 128104447402149) (lf 7969930299079227113608) (lf 132507192090799) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 139653681234026) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 121510599237781) (lf 141304224751857)) (node (lf 7969822186296669536392) (lf 11584834534455803985946) (lf 1135028616763637916) (lf 3522875)) (node (lf 2885984291) (lf 4899512387) (lf 68727060930667) (lf 3457393)) (node (lf 58827831877675) (lf 129207314768067) (lf 1974385) (lf 1490998))) (node (node (lf 1243008891927830546) (lf 12617973908) (lf 14564384919) (lf 3482023)) (node (lf 120409073868947) (lf 8389107757) (lf 1892515) (lf 3457353)) (node (lf 11611218085) (lf 47833655337027) (lf 132507057873069) (lf 3187075)) (node (lf 1417261) (lf 15906480331) (lf 8892402629997261095088) (lf 138550948364346))) (node (node (lf 47830836387863) (lf 101167352037526) (lf 1117012018962432152) (lf 3227925)) (node (lf 14832345243) (lf 8523341871) (lf 15638257831) (lf 3490135)) (node (lf 100617059360931) (lf 44535120437257) (lf 62129856897071) (lf 92369177608216)) (node (lf 15906250925) (lf 1712335) (lf 136904835801273) (lf 128657088397396)))) (node (node (node (node (lf 13423149193) (lf 1966192) (lf 13423149193) (lf 13423149193)) (lf 12819226791) (lf 5704933395) (lf 139104060407996)) (node (lf 18143619768329) (lf 12416524441) (lf 12839352759550854397980) (lf 3162411)) (node (lf 1302683) (lf 1441185969646010400) (lf 61030211084363) (lf 3506535)) (node (lf 128105521160359) (lf 8560262142083443753096) (lf 140203907735759) (lf 1376296))) (node (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 131953275027628) (lf 990910679573102740) (lf 141304157634800)) (node (lf 50031738724379) (lf 105015911211163) (lf 14698602655) (lf 3440961)) (node (lf 11208532131) (lf 5704851525) (lf 7315742765) (lf 3424627)) (node (lf 10994736874783114616866) (lf 5167996997) (lf 1657386792662171696) (lf 136351656640566))) (node (node (lf 10537312403) (lf 1499191) (lf 136903762043093) (lf 3178765)) (node (lf 981886983818403986) (lf 16980091067) (lf 23891640388) (lf 3178833)) (node (lf 56627600613411) (lf 56630687883331) (lf 139104396091565) (lf 3416479)) (node (lf 3288703013) (lf 14832738501) (lf 679987) (lf 119860189937736))) (node (node (lf 10256632915856673923090) (lf 3825655849) (lf 1558296054712647706) (lf 3408153)) (node (lf 12684861589) (lf 69823216705567) (lf 136905372803303) (lf 3440987)) (node (lf 1035923583082487970) (lf 114912455614661) (lf 61030076833871) (lf 116558433779736)) (node (lf 8707709976289488486564) (lf 1695943) (lf 136904768684216) (lf 139652204838996))))) (node (node (node (node (node (lf 548899) (lf 131955757547606) (lf 548899) (lf 548899)) (lf 7449485359) (lf 1513271052884099148) (lf 1711436585126035516)) (node (lf 118208171548823) (lf 66524279136281) (lf 14832853147) (lf 3277083)) (node (lf 2214846487) (lf 140200551866543) (lf 128108608430249) (lf 3514795)) (node (lf 10920724719606218145828) (lf 119311039013061) (lf 69826438291503) (lf 128653061865496))) (node (node (node (lf 1679533) (lf 131956831289446) (lf 1679533) (lf 1679533)) (lf 3288719401) (lf 6107586579) (lf 17249067247)) (node (lf 10330428900450345582600) (lf 1531963) (lf 139103053766861) (lf 3408183)) (node (lf 2214846489) (lf 11880072519325024026691) (lf 130307900137643) (lf 3244399)) (node (lf 128105521225897) (lf 12175256455500821782594) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 10134659219) (lf 3691405331) (lf 1761367) (lf 3227907)) (node (lf 120407194837147) (lf 104466155389082) (lf 139652608213198) (lf 3227973)) (node (lf 1400995) (lf 117111747289283) (lf 7584194605) (lf 3375481)) (node (lf 129205167038635) (lf 7315529805) (lf 141303419347177) (lf 117660227125306))) (node (node (lf 14295441557) (lf 11437260579666835849238) (lf 136903762026697) (lf 3326221)) (node (lf 4093911069) (lf 1135011022429847708) (lf 1892455) (lf 3424597)) (node (lf 56628540203047) (lf 127007486189767) (lf 1957999) (lf 3359103)) (node (lf 7315365933) (lf 5436465223) (lf 25233924152) (lf 136352864600136)))) (node (node (node (node (lf 1597603) (lf 1785946) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 132505178579145) (lf 141304224653501)) (node (lf 118209782145171) (lf 66524279021593) (lf 51133398294605) (lf 3227941)) (node (lf 10551816850933027127318) (lf 860289795624386718) (lf 136904835670185) (lf 3457381)) (node (lf 97318121824421) (lf 119310502109321) (lf 132507192090855) (lf 139648178307096))) (node (node (node (lf 148439304618014) (lf 131957099724906) (lf 148439304618014) (lf 148439304618014)) (lf 7583703081) (lf 1531274456545771540) (lf 141304359002361)) (node (lf 119309428007061) (lf 94902964506261946789871642) (lf 1135028616763703500) (lf 3359035)) (node (lf 10805821592) (lf 1630403) (lf 1071986469458493610) (lf 3375473)) (node (lf 8560118009301034123400) (lf 120410282221763) (lf 9372026984762365821102) (lf 116560447045686))) (node (node (lf 1220629) (lf 12416491669) (lf 1540278906820018198) (lf 3350935)) (node (lf 102815008776339) (lf 8389107771) (lf 139652339712158) (lf 3375433)) (node (lf 1315075283132653602) (lf 116561924366530) (lf 8389500973) (lf 3473785)) (node (lf 837765199746654370) (lf 14027432139) (lf 141303419314353) (lf 128655343566906))) (node (node (lf 30238247673875) (lf 105015642742935) (lf 1117012018962530504) (lf 3260687)) (node (lf 6241624093) (lf 4228309039) (lf 196819494158374) (lf 3408215)) (node (lf 100617059377319) (lf 1035945575865442498) (lf 62129856929839) (lf 3473791)) (node (lf 15906218155) (lf 7449731143) (lf 141303956185305) (lf 119860995244116)))) (node (node (node (node (lf 110512261243017) (lf 139652607492186) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 5839167571) (lf 140754468831420)) (node (lf 963870386419859607) (lf 101717107875993) (lf 68725718605853) (lf 3408169)) (node (lf 1319071) (lf 1144019320927797406) (lf 1117020816129196200) (lf 3408231)) (node (lf 101716705222823) (lf 8560226109437932765320) (lf 140203907735783) (lf 116559507521576))) (node (node (node (lf 13825851550) (lf 136355548954736) (lf 13825851550) (lf 13825851550)) (lf 132503030849705) (lf 119311307415701) (lf 141304291885304)) (node (lf 7969822190145161576584) (lf 105016045559979) (lf 1135028616360984732) (lf 3350935)) (node (lf 3422855203) (lf 5167947843) (lf 62129722712109) (lf 3482023)) (node (lf 58827831894059) (lf 981897982156300482) (lf 62129856946257) (lf 126456051843126))) (node (node (lf 1243039678521843730) (lf 12349374612) (lf 14430036119) (lf 3514795)) (node (lf 837756402579759250) (lf 8389107741) (lf 1925315) (lf 3162443)) (node (lf 94569275629730) (lf 56629748359235) (lf 139104127639757) (lf 3219847)) (node (lf 3288703019) (lf 14027432133) (lf 9445818464107209818288) (lf 139650460008506))) (node (node (lf 47832447000599) (lf 855785096552431766) (lf 1794139) (lf 3277077)) (node (lf 10805813397) (lf 8523341855) (lf 16040911015) (lf 3539287)) (node (lf 127005875298467) (lf 1477224663142154308) (lf 69826572574799) (lf 100065759117336)) (node (lf 12684992677) (lf 16040730831) (lf 140754200363224) (lf 131955623329876)))) (node (node (node (node (lf 630829) (lf 2031736) (lf 630829) (lf 630829)) (lf 16040452263) (lf 6107619411) (lf 2089087)) (node (lf 18143619751945) (lf 16711622825) (lf 12839492372788972978204) (lf 3244331)) (node (lf 12819095703) (lf 1441185969377509408) (lf 1630363545496281162) (lf 3539303)) (node (lf 97318121808009) (lf 1663051) (lf 140203907735727) (lf 126455112319016))) (node (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 131953275027624) (lf 120960776315028) (lf 3162371)) (node (lf 50031738740763) (lf 104466222637226) (lf 17114554575) (lf 3522881)) (node (lf 11476967587) (lf 5704884293) (lf 68726792478797) (lf 3473779)) (node (lf 96218878664867) (lf 6241755211) (lf 1657386792661942320) (lf 138550679928886))) (node (node (lf 117108525670547) (lf 30239992635415) (lf 119311441764505) (lf 3195149)) (node (lf 1286173) (lf 139100906021037) (lf 23891640356) (lf 3244369)) (node (lf 30239724216359) (lf 56630687948871) (lf 1135039063399416012) (lf 3441021)) (node (lf 4094042157) (lf 15906480325) (lf 24830951474) (lf 1638472))) (node (node (lf 87421443301523) (lf 3825655833) (lf 1558296054712582170) (lf 3424537)) (node (lf 14832345237) (lf 69823216672799) (lf 132506789404873) (lf 3490139)) (node (lf 1035927981128999074) (lf 119310502125765) (lf 61030076833839) (lf 117657945423896)) (node (lf 1433647) (lf 1958095) (lf 2072701) (lf 119861129461846))))) (node (node (node (node (node (lf 141841429446674) (lf 136353804124246) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 114912858317001) (lf 1711436585126035516)) (node (lf 118209782161559) (lf 3825541145) (lf 14698504347) (lf 3490079)) (node (lf 4228128799) (lf 140200551866527) (lf 136905372803273) (lf 3375461)) (node (lf 10920724715757726105608) (lf 128107132035269) (lf 110620845065368920025317422) (lf 131951596797976))) (node (node (node (lf 13691617436) (lf 136354877866086) (lf 13691617436) (lf 13691617436)) (lf 7583703087) (lf 1744981) (lf 17249067199)) (node (lf 119307280507029) (lf 33539064487963) (lf 139103053766813) (lf 3424567)) (node (lf 2214830105) (lf 13356277955) (lf 16040943819) (lf 3285391)) (node (lf 128105521160329) (lf 12175328513094859710530) (lf 9372026984762366017742) (lf 139649252048936))) (node (node (lf 10403094675) (lf 3959840803) (lf 47834326425623) (lf 3260675)) (node (lf 102814874558611) (lf 1548349) (lf 119861130412190) (lf 3293509)) (node (lf 1351717) (lf 117111747322053) (lf 68727060930637) (lf 3408249)) (node (lf 102816082649251) (lf 6241755205) (lf 132507057856721) (lf 119859250413626))) (node (node (lf 14295474325) (lf 105015777091751) (lf 119311307448473) (lf 3162383)) (node (lf 6241394717) (lf 1564735) (lf 61029808136231) (lf 3473749)) (node (lf 96218610196643) (lf 127008023060679) (lf 62129856929895) (lf 3383707)) (node (lf 11879686315) (lf 7449747535) (lf 25233924152) (lf 138551887888456)))) (node (node (node (node (lf 13020446866) (lf 126458467762266) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 114912791199944) (lf 141304224522429)) (node (lf 118209782210711) (lf 12416639145) (lf 68725718605909) (lf 3309861)) (node (lf 10805829787) (lf 1144019321196298414) (lf 1117024664621465800) (lf 3506533)) (node (lf 101716168335525) (lf 128106595131529) (lf 140203907735787) (lf 100066832859176))) (node (node (node (lf 1433759) (lf 136355146301546) (lf 1433759) (lf 1433759)) (lf 11216124826914795126824) (lf 1531270608053633044) (lf 141304359002353)) (node (lf 6789122479188201341064) (lf 11584834534455804051498) (lf 995415378645057692) (lf 3391803)) (node (lf 1335331) (lf 1663171) (lf 1941613) (lf 3408241)) (node (lf 8560118009301034107016) (lf 129207314784459) (lf 9372026984762097385646) (lf 117659958689846))) (node (node (lf 46730922074131) (lf 12684927125) (lf 188022327394326) (lf 3416479)) (node (lf 120407194820755) (lf 68723570860077) (lf 1925351) (lf 3408201)) (node (lf 11342749859) (lf 116561924391109) (lf 139104396091627) (lf 3506553)) (node (lf 1053937981860438178) (lf 13758980293) (lf 9445818464107210014928) (lf 131953878499386))) (node (node (lf 47830433718291) (lf 104465954168998) (lf 977398781112287384) (lf 3293455)) (node (lf 10537361557) (lf 4228309023) (lf 16040927463) (lf 3424599)) (node (lf 127005338443943) (lf 1646665) (lf 69826572574823) (lf 3506559)) (node (lf 11879686309) (lf 14027448523) (lf 141303956185273) (lf 1736788)))) (node (node (node (node (lf 11275534473) (lf 1884262) (lf 11275534473) (lf 11275534473)) (lf 12819226795) (lf 6107603027) (lf 140754468700348)) (node (lf 963870386419851410) (lf 136901614297257) (lf 68725718556749) (lf 3424553)) (node (lf 10671579287) (lf 4228259873) (lf 1117024664621220008) (lf 3424615)) (node (lf 128104984289447) (lf 8560262138234951729288) (lf 132507192058063) (lf 117659019165736))) (node (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 121510330671253) (lf 141304291885296)) (node (lf 7969822190145161560200) (lf 105016045559963) (lf 14698602703) (lf 3375425)) (node (lf 2886000675) (lf 5704818755) (lf 8389501035) (lf 3359091)) (node (lf 58827831861283) (lf 1053955576194228418) (lf 62129856946225) (lf 128655075131446))) (node (node (lf 10268876947) (lf 12617810068) (lf 118761685827734) (lf 3547567)) (node (lf 981871590655615122) (lf 12685107373) (lf 1925283) (lf 3244363)) (node (lf 1368103) (lf 56630151028807) (lf 139104127639725) (lf 3375485)) (node (lf 3020251173) (lf 14832771277) (lf 9445818464106941382832) (lf 116561655005256))) (node (node (lf 47832446984211) (lf 104465886920854) (lf 51133398278219) (lf 3277079)) (node (lf 12684894365) (lf 69823216705591) (lf 15503777959) (lf 3359067)) (node (lf 127005875364007) (lf 1477220814650114056) (lf 69826572574767) (lf 102264782405656)) (node (lf 15906218149) (lf 13893198023) (lf 140754200363192) (lf 136353669906516)))) (node (node (node (node (lf 147339658756124) (lf 2064508) (lf 147339658756124) (lf 147339658756124)) (lf 16040583343) (lf 5839151171) (lf 25636626542)) (node (lf 10330428900450345598996) (lf 16711622809) (lf 121510733455565) (lf 3260715)) (node (lf 1302679) (lf 1441184869865881632) (lf 1630363545496281130) (lf 3359083)) (node (lf 128104984289445) (lf 58829979623499) (lf 140203773485263) (lf 128654135607336))) (node (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 131953275011240) (lf 118761551593620) (lf 3187075)) (node (lf 50031738707987) (lf 104466222637210) (lf 17114554527) (lf 3547567)) (node (lf 1351843) (lf 11953868503918762827842) (lf 68726792478765) (lf 3506547)) (node (lf 102816082665643) (lf 7315497035) (lf 1657386792527724592) (lf 139650191573046))) (node (node (lf 14295408787) (lf 11437260579666835947558) (lf 136903762043081) (lf 3244301)) (node (lf 1946378261) (lf 139100906021021) (lf 23891312676) (lf 3342673)) (node (lf 56628003282983) (lf 12027664488512367419458) (lf 1135039063399415980) (lf 3473789)) (node (lf 7315267629) (lf 15906611405) (lf 2039929) (lf 126457259802696))) (node (node (lf 100615582834835) (lf 8120639543) (lf 12765561280206010400794) (lf 3490073)) (node (lf 14832607389) (lf 105015911309487) (lf 132506789404841) (lf 3277149)) (node (lf 1035927981531652258) (lf 128106595147973) (lf 69826438324303) (lf 119856968712216)) (node (lf 3288719403) (lf 1712209) (lf 208915598770268) (lf 1753174))))) (node (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 132505178595533) (lf 1711436585126035516)) (node (lf 100615985488019) (lf 8120639529) (lf 120960977551514) (lf 3178785)) (node (lf 4228112411) (lf 140200551833775) (lf 136905372803241) (lf 3391845)) (node (lf 10920724719606218145800) (lf 114912455598217) (lf 110621361578709332567638062) (lf 136349643374616))) (node (node (node (lf 385055) (lf 138553901154406) (lf 385055) (lf 385055)) (lf 3288703017) (lf 51132995625029) (lf 17114718399)) (node (lf 101715094462601) (lf 34638576115755) (lf 139103053717709) (lf 3473719)) (node (lf 1297054836638056472) (lf 13624713411) (lf 16040943787) (lf 3309935)) (node (lf 6789194545579406164104) (lf 12175328519692063703115) (lf 9372026984762366017710) (lf 102266795671606))) (node (node (lf 10403111059) (lf 3959840787) (lf 188022327492678) (lf 3293443)) (node (lf 120407060603027) (lf 4094124077) (lf 139652608213150) (lf 3342661)) (node (lf 2751766563) (lf 112163609419970) (lf 68727060930605) (lf 3424633)) (node (lf 129205167055019) (lf 7315497029) (lf 141303419347121) (lf 1523770))) (node (node (lf 954848893111279762) (lf 105015777091735) (lf 136903762026649) (lf 3211535)) (node (lf 4093878293) (lf 4228341815) (lf 196819964190790) (lf 3490133)) (node (lf 100616656707747) (lf 963883583378350274) (lf 69826572574827) (lf 3408255)) (node (lf 11611234469) (lf 5302214727) (lf 25233924152) (lf 139651399532616)))) (node (node (node (node (lf 1122313) (lf 131956025983066) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 131955422773452) (lf 139104127525053)) (node (lf 819742003801809042) (lf 12416639129) (lf 51133398294557) (lf 3326245)) (node (lf 10805829783) (lf 1144019321196298398) (lf 1117024664621465768) (lf 3539301)) (node (lf 92919941079177) (lf 8560262142083443769540) (lf 132507192090831) (lf 102265856147496))) (node (node (node (lf 1695903) (lf 138554169589866) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 121510599237829) (lf 141304358969585)) (node (lf 7969714099905612644488) (lf 11584834534455804051482) (lf 1135028616763703452) (lf 3440955)) (node (lf 2617548835) (lf 1613893) (lf 7584194667) (lf 3441009)) (node (lf 1400875) (lf 129207314800843) (lf 9372022478413690945710) (lf 119858981978166))) (node (node (lf 46731190542357) (lf 12617973924) (lf 14564384967) (lf 3449251)) (node (lf 120409073901723) (lf 68723570860061) (lf 1892547) (lf 3424585)) (node (lf 11611185315) (lf 1630279) (lf 132507057873101) (lf 3539321)) (node (lf 1053944578930204834) (lf 14832738507) (lf 9445818464107210014896) (lf 136351925076026))) (node (node (lf 30238650343447) (lf 104465954168982) (lf 1117012018962530456) (lf 3326223)) (node (lf 12684861595) (lf 8523341879) (lf 15638257863) (lf 3473751)) (node (lf 127005875314855) (lf 44535120453701) (lf 62129856897103) (lf 3539327)) (node (lf 12685025453) (lf 14027448519) (lf 141303956054201) (lf 126458065109076)))) (node (node (node (node (lf 13423018121) (lf 1917034) (lf 13423018121) (lf 13423018121)) (lf 16040452267) (lf 5704933443) (lf 1153060608667254972)) (node (lf 1253401) (lf 136901614297241) (lf 68725718556701) (lf 3457321)) (node (lf 12819095707) (lf 1441185969646010416) (lf 1925227) (lf 3457383)) (node (lf 101716168335497) (lf 8560262142083443769480) (lf 132507192058031) (lf 119858042454056))) (node (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 97318457409704) (lf 120960776315076) (lf 141304291852528)) (node (lf 1269787) (lf 103916399583387) (lf 17114554583) (lf 3408193)) (node (lf 3422871587) (lf 5167980613) (lf 7315742797) (lf 3391859)) (node (lf 10994520702001000833058) (lf 1679437) (lf 1657386792662171728) (lf 131953610063926))) (node (node (lf 117108257235091) (lf 103366442385556) (lf 119311441764553) (lf 3383707)) (node (lf 981886983952629915) (lf 12685107357) (lf 128658297077922) (lf 3342667)) (node (lf 30239321546787) (lf 56630687899719) (lf 139104396091597) (lf 3391869)) (node (lf 7315234859) (lf 15906513101) (lf 9445818463007429755056) (lf 117661166649416))) (node (node (lf 47832447049751) (lf 1515577) (lf 1558296054712647754) (lf 3375385)) (node (lf 14832378013) (lf 69823216705583) (lf 1071984270166769830) (lf 3391835)) (node (lf 819750800968704162) (lf 1477224663142137864) (lf 69826438324327) (lf 109961363914776)) (node (lf 15906349229) (lf 1695947) (lf 140754200232120) (lf 138552693194836)))) (node (node (node (node (lf 1417373) (lf 2080894) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 5839151123) (lf 210015244632126)) (node (lf 10330428896601853558792) (lf 136901614182553) (lf 139103053766869) (lf 3309873)) (node (lf 1564831) (lf 1597507) (lf 1630362445917274154) (lf 3391851)) (node (lf 128105521160357) (lf 58829979639883) (lf 140203773485231) (lf 131952670539816))) (node (node (lf 3422740499) (lf 3959873587) (lf 120960574849172) (lf 3195139)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 17114521807) (lf 3457347)) (node (lf 11476983971) (lf 112713432342723) (lf 8389533805) (lf 3539315)) (node (lf 129204361732267) (lf 5436448837) (lf 141303419363565) (lf 109963645616186))) (node (node (lf 10537345173) (lf 11437260579666835947542) (lf 119311441666201) (lf 3260685)) (node (lf 6241361947) (lf 16980091053) (lf 195720318058532) (lf 3375445)) (node (lf 56628540153895) (lf 118210990497987) (lf 1080994218401956012) (lf 3506557)) (node (lf 4094009381) (lf 8707854109071898132676) (lf 3080313) (lf 128656283091016))) (node (node (lf 118207768879251) (lf 31339772715033) (lf 1558295504352788506) (lf 3522841)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 136904835915977) (lf 3342685)) (node (lf 1384489) (lf 119311039013063) (lf 69826438324271) (lf 1245208)) (node (lf 3288719399) (lf 62127843418185) (lf 208915598770236) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x179a41fc2870f19 0x18c21e45e784fa 0x1cd43b287429083 0x1d6a421c5db0bc2) (w 0x211e2fe88458c9e 0x199a424c6670055 0x14015863f0ea6 0x21360b081631097)) (q (w 0x187a427c3390fb5 0x154c012485185ea 0x1d4436c48538aaa 0x195c3a185de90ab) (w 0x215642a866490af 0x1a8242cc14509b5 0x21763a1885b8eca 0x7431d87510cb1))) (q (q (w 0x18ec002485f800a 0x21862b284e88c77 0x190600e86410cb5 0xb74429465b8cce) (w 0x218e25180248ccf 0x10aa432c6570dbd 0xca433c64d0dc2 0x21ae25e88698976)) (q (w 0x1ba2427c84f0fd9 0x57c12e486590ca 0x21be039825e90db 0x1364438c6510e15) (w 0x21d6025842a90e7 0x1a9c43bc7330e2d 0x1dc03a884c90f3 0x1c1c3ac874490f7)))) (q (q (q (w 0x21fe19784dc90fb 0xc14440c3030065 0x22160de82be9107 0x2052443c3d10c21) (w 0x87401948898aca 0x1c763b2871c9117 0x14d428d488d8eaa 0x22460a28254911f)) (q (w 0x6da449c52f0a39 0xf3c443489583fa 0x225e20a85da910f 0x1c4244cc33909b9) (w 0x1c9434e489b8eca 0x117422a469d8d06 0xa44138489d86ca 0x228622b8454913f))) (q (q (w 0x106c451c35b088d 0x1b263a086c8914b 0x1bb4453c7490ed1 0x22ae3a585e89153) (w 0x2282456c70709b9 0x164c27b48af86ca 0x1d0c2f448b189f6 0x1aae32b86aa9167)) (q (w 0x22b63a2864d1159 0x1d2439748b58bca 0x226c3a148b78e8e 0x22ee3b287629173) (w 0x17a430f88bd8e86 0x23061ee84b0917f 0x1b82461c29b0bf1 0x1ccc37248c58eb2))))) (q (q (q (q (w 0x232621688c78e16 0x9c2465c6530dcd 0x22f42f148cd851a 0x23462cd8032919f) (w 0x1d142f148d38982 0x1c4a46ac6e10c9a 0x11742f948d78c9a 0x236e22c85f691b3)) (q (w 0x1d5a46ec4590bf1 0x18043a288df8eb2 0x164c31448e18bd2 0x23961a1843691c7) (w 0x180234bc6510d2d 0xa4413748e78596 0x1d2c43b84e891d3 0x195c39585b891d7))) (q (q (w 0xb6415e48ed8ec6 0x195c3b1862091df 0x111c1f5861c91e3 0x23d645e862091e7) (w 0x14fc26d48f78bc6 0x23ee08f831291f3 0x178247ec50b1185 0x1d1a47fc64f0e8e)) (q (w 0x1d9435a49018c9e 0x14142f949038d42 0x229e453861e920b 0x1d3433ec7030cf9) (w 0x24262ac8024920f 0x1872485c7590e0d 0x1d342f1490d919e 0xa442fb490f8ca6)))) (q (q (q (w 0x244e27c85f29223 0x1b9c30086530ebd 0x1b9e10c80328ca7 0x2332469c8d30c51) (w 0x215c3b1491582de 0x1a4e485869290af 0x13a248bc3010579 0x15b427349198ada)) (q (w 0x247642286e29237 0x2262484c5571211 0x864188491f9192 0x22ec3824921823e) (w 0x1a563a486949247 0x13aa492c5810c39 0x22ce45986570e22 0x17e2493c0d10585))) (q (q (w 0xc941b449298522 0xac325866e9257 0x19be2ab80248c97 0x17fa496c43504a9) (w 0x139a497c2cb0a7e 0xb7c337493186ae 0x226c382466f85c2 0x24d63b286e89267)) (q (w 0x1bb249bc865088d 0x22a422346ed8e92 0x24ee17786209273 0x17f449ec8bb0ea9) (w 0x194438584dc927f 0xa742fa46518dca 0x250614e85f68e17 0x1d124a1c2ef0c3d)))))) (q (q (q (q (q (w 0x1ccc3684945918a 0x251e48085de8da3 0x177a4a4c8570c41 0x2536326894b8e8a) (w 0x177a4a7c42d0dc2 0x1294431495190fa 0x202422c87f890c7 0x25562cb85d492a7)) (q (w 0x1ff24abc3d90695 0x256e3ed895988ba 0x24224aec16f0355 0x257e30a86130952) (w 0x258619383cd0695 0x217a369c7510da5 0x1c9a4b1c3a1073a 0xac2c2866d0e02))) (q (q (w 0x136446384288b0b 0x1d5a4b2c339118f 0x211c384494d929a 0x10aa4b4c4d912cf) (w 0x17f24b5c74d1196 0xd5c223496d8a6a 0x18ee31e863a92df 0x136231ec8c909b1)) (q (w 0xce426c497192a2 0x1d1e423874692e7 0x250a32cc6590039 0x1cc13049758aee) (w 0x25e6039844a92ef 0xc5a4bdc34f0895 0xaa4bec1df03b2 0x1d4c31f465b8cb6)))) (q (q (q (w 0x1d4e29784d88c7f 0x25fe12e88a70d49 0x8fc2ed498185de 0x261629a85fe9307) (w 0x261e27c86310be9 0x14dc4c4c33b09b1 0x262e0af84ea8a6f 0x263603982e704bd)) (q (w 0x13624c7c41d0c75 0x15dc2744991866e 0x2656148824e9327 0x16e2422c8450e11) (w 0x8fc12f49978302 0x266e42289849333 0x2676327870909b5 0x136a4cfc57709cd))) (q (q (w 0x195435d49a18e0a 0x25cc19c88c88cab 0x232614485e48d77 0x184a4d1c62d0c21) (w 0x1c1c26d49a58c5a 0x1c1e2f187450c9a 0x136a4d3c4131085 0x104c215495192a2)) (q (w 0x26ae14d85f49353 0x18724d6c29504e1 0x104c21449af8ace 0x26ce24486109363) (w 0x16e24dac3390851 0x1ba422449b78456 0x1bc2374c0730cae 0x1122487c449121e))))) (q (q (q (q (w 0x23544d449b980e6 0x26ee49a874291ab 0x26a24dec22b030d 0xb143004937926e) (w 0x111c4328428937f 0x219620983570672 0x270637587590e6d 0x270e003800909ad)) (q (w 0x271632b87350bb5 0x2ca4e3c16109d1 0x1d8c49d49c9810a 0x25ac2f246578cae) (w 0x272e3a4871492d7 0x1d2435249cd8ed2 0x9744e7c7690d4b 0x1cda4e8c2ef1276))) (q (q (w 0x57c2ed84e911ae 0x274e0af84e891af 0x13624eac45d0bf1 0x1b844da49d78a5a) (w 0x1da430e46e18c9a 0x1872327c7150c9e 0x11844a049d990ae 0x149e29382c293b7)) (q (w 0x9524eec0630541 0x158c31449df80ba 0x1c4412e84e905ca 0x159427346a18d42) (w 0x278e47f875a93c3 0x18724f2c7470bc1 0x1d9439549e7927a 0x1d1a3b1c76313d3)))) (q (q (q (w 0x17f24f5c5e10a7e 0x26e2326c64d0eae 0x14fc26c49ed8836 0x2236446851c93df) (w 0x17f24f8c32f09b1 0x158c2e949f38a62 0x1ccc38b84e693eb 0x27de22386ef0e2f)) (q (w 0xaa4fcc3570895 0x21ec12e46698cd2 0x1b843a249fb84be 0x14bc26d46e18bbe) (w 0x27fe174861e93fb 0x25162ef89450851 0x1882398c7330e61 0xda2500c91b139a))) (q (q (w 0x21dc3774a038656 0x281e29482c2940b 0x22fe177827d117d 0x942354c6bd0d51) (w 0x1d243674a0980ba 0x1c5e38b876a8d9f 0x187233dc7490cf5 0x282e37887030eda)) (q (w 0x1b8a384c7490e11 0xce4423c429108e 0x1b8e3a486e2941b 0x16f2506c53f1419) (w 0x5542754a0f8456 0x284e2a184da9423 0x19d2328c6510851 0xac03c866b0e4a))))))) (q (q (q (q (q (q (w 0x268c337861480f3 0x176c4e084468ceb 0x285e07c8908942b 0x24ce273893309b1) (w 0x24ca50cc3270769 0xca41a34a1b86ae 0x21ce439873a943b 0x612332c7510cc9)) (q (w 0x27044dc41858d26 0x3bc24346939306 0x287e26080329383 0x171420683d50c21) (w 0xce443988969443 0x288e22c843a90e7 0x1e443cb88730f25 0x289e1838032944b))) (q (q (w 0x173c2ea85570819 0x241622e89049453 0xca4dac4151369 0x1752515c4c1097e) (w 0x18a2516c2330b36 0x13da517c59b0606 0x28ce2278a318dce 0x244c27c86290982)) (q (w 0x28d625f862f0b26 0x1cd63b287351305 0xce438287bf0f52 0x9540a2865109b6) (w 0x183c2ab84ad01f6 0xce43ec49838a5a 0x1fb244bc89709b2 0x19d448480fd12be)))) (q (q (q (w 0x1d643828737112e 0x97435086a30eca 0x174c29682e5096e 0x12fc4828a291442) (w 0x28ac107859b0c5e 0x257a350c27902be 0x14b4512890905c2 0x1cde39b85da912f)) (q (w 0x174c11f86a1112d 0x166c1078a291442 0x241425f84b71456 0x260c3e048978c5e) (w 0x176430a895f0912 0x1e3c48486a105c2 0x28a451085d3112e 0x28ac2cd820f060e))) (q (q (w 0x241425f84b71106 0x10544c146a18c5e 0x18544af84890f56 0x1a843d7890905c2) (w 0xc1c5148a210ba6 0x220c515859b041e 0x18bc48284bf096e 0xce420a88c68d43)) (q (w 0x18544af84890fde 0x20343ee890905c2 0x14b425b8a350d42 0x24145148a210ba6) (w 0x83c2cd862f097e 0x83c51485071456 0x18bc4828a2b0b36 0x12fc31788d3097e))))) (q (q (q (q (w 0x225e28389aa8d43 0x231e11f82e704b9 0xf5c20648d384f2 0x260e16587ca920b) (w 0x93c510c0f900cd 0x18bc2f94a2584a6 0x28de08f83109453 0x9251cc3e3088d)) (q (w 0x1c5251dc4a9094e 0x26ec2264715914e 0xc32453c3570bbe 0x157a186c30f005a) (w 0xaba187c021003e 0x9b251ec23f05ea 0x8c2ae4a3f82de 0x237c396455b8ab6))) (q (q (w 0x1faa2aec5b90bfe 0x14fc3f94a418836 0x1c464f487109487 0xaea4f4c53f0ab9) (w 0x21540154a458392 0x291e2bb861c90ab 0x17fa524c1e70575 0x17fa3abc7590eae)) (q (w 0x1cc3bc4a4b927a 0x4c23480b2949b 0x294609f82ba949f 0xaea529c5d91371) (w 0x1d043614a55838e 0x1b1638086c48d87 0x111a31fc63f0009 0x1c043304a578836)))) (q (q (q (w 0x81c12e4661803a 0x7ac0e64a598412 0x1996332802a94b7 0x9252ec1c30575) (w 0x1fa252fc54f0aa2 0x46415e4a618836 0x29963ab874494c7 0x121a38fc7590e3d)) (q (w 0x29942f145238a46 0x1c86399872094cb 0xfce2e783f30bad 0x8e2533c7630c3d) (w 0x52c26d4a6983ca 0x5440e64a6b8482 0x25ec27b4a6d829a 0x97c0aa85d914df))) (q (q (w 0xf3450c4a7184c6 0x74e0e988949433 0x24c244ac29f149d 0x178c40d4a4f8aca) (w 0x190e321800494e7 0x12322c6450009 0x192400246478c8e 0x192632f801c800b)) (q (w 0x7232ec65d0039 0x19ac015401d8cc6 0xae336802a8cbf 0xc8a085c6850215) (w 0x1afc19146638d82 0x19ae39d85da8647 0x176a336c7390bb5 0x1cfc2ed46858e7a)))))) (q (q (q (q (q (w 0xc8e39983228bb7 0x1bea35fc7030de1 0x1c0c08546c18e06 0x198e38186628217) (w 0x1ac233fc6bd0cfd 0x1d9437a46b18d7a 0x1ab63ac86ac8d7b 0x1cda378c7590ded)) (q (w 0x1d2433646f58eb2 0x1a663a886988cdb 0x1a2a338c7410ce1 0x1d04321468b8e82) (w 0x191639286448c87 0x197a324c7250c91 0x1c04323465f8e4a 0xae380802a8c8f))) (q (q (w 0x12347c6b30d1d 0x1acc00e40058d66 0x1ace1058a68803b 0xc5a37bc14909b5) (w 0x9e40af825d1206 0xc5a37dc23f05ce 0x17e2380c2e704f2 0x1c96231870389fe)) (q (w 0xeb42408347086d 0x7cc0a947338762 0x17439bc25304a2 0x111622282608e73) (w 0x1cee0af86f509d6 0x1ce239ec02101a5 0x22c1374739800e 0x10f407d84368e7f)))) (q (q (q (w 0x1d2626a800c8e83 0x9e43b9475189a6 0x9ec3b84759850a 0x93a3acc7590f1a) (w 0x222440b4765827a 0x240e08e80949113 0x242534c3410721 0xbc2614a75823a)) (q (w 0xb426544c3898e 0x16b61fd85ad098f 0x20aa53bc2f50c41 0x1e9a53cc53f0a6a) (w 0x14d426c4a7b9276 0x29fe08c80d294fb 0x20c2540c5650a35 0x1882541c4d90a6a))) (q (q (w 0x29ee53d8a8585d2 0x24a543c3f906d5 0x14d43da4a89823a 0xa0c14087709517) (w 0x1e341458772951b 0x1cc2264a8d951a 0xe0c1c485d0951f 0x2a4e17382ae9523)) (q (w 0x2a5617382cb062d 0x2a5e006832b08a9 0x2a661f883f9072d 0x97254dc1bf0a55) (w 0x106c2244a9d847e 0x2a8619d8428953f 0x1d9a4d9c52d1365 0x2a9653b8aa38dea))))) (q (q (q (q (w 0x17d2553c5390ded 0x190c3404aa9852e 0x2aae310881e8d03 0x17da556c22b0df5) (w 0x2ac614b8aaf88d2 0x1ef2559c4ff0be5 0x2f442f4ab585ce 0x2ae614b85f6956f)) (q (w 0x13e42fa4abb88ce 0xbe417b865a957b 0x2afe07e84ac85f3 0x16ea560c6d30cb1) (w 0x57c4c94ac38456 0x2b1e042826e958b 0x212a564c22b062d 0x26da565c15d02b2))) (q (q (w 0x11642f94acd8aca 0x22f645e8a76959f 0x23de174828711ed 0x18ea568c4230c85) (w 0x206220bc4170832 0x1dba569c8150ada 0x122c55046b18d62 0x2b5637a87449543)) (q (w 0xd1c01283271381 0x10ec21f846307b6 0x29fa4e0c1f7093e 0x944438487008a) (w 0x18440fb89c101f2 0x2862443c49f0c2a 0x214c30949c187ee 0x2b66209844895af)))) (q (q (q (w 0x6e256dc45d0731 0x2aca060c0c10d3a 0x81c0c1469d88ba 0x159c4164ab38406) (w 0x117c1b2845495bb 0x2b8625a803295bf 0x2ae256fc08515bd 0x104c4044ae388c2)) (q (w 0x2b9e3b3862095cb 0x205a574c13f0395 0x205a575c8190ace 0x222440c4aed8aee) (w 0x2bc619c837495df 0x2492579c04f0145 0xfac2234af59272 0x2bde43b866a87d7))) (q (q (w 0xf620f803d0891 0xaba57cc8450bfd 0x192437e4afb8d5a 0x23c43aa44998932) (w 0x2bf656083a48dfb 0x103257fc0f70169 0x152c2ff4b018796 0x16c07f4b03859a)) (q (w 0x2c1e2a586f6960b 0xb342ff81d70559 0x178442e8a9c83af 0x5c4136485d82be) (w 0x2c2e08c84869613 0xdd2586c1190091 0xec40064b0f8022 0x2c4e34c81b89623)))))))) (q (q (q (q (q (q (q (w 0x2c56192837d068d 0x1c0a1f7c3ef081d 0x104c223470388d2 0x2c660aa8918962f) (w 0x111a58dc41b0de9 0x1c5c4924b1d883a 0x1a8a1aac58106aa 0x127c21d471791be)) (q (w 0x2c8622d843a963f 0x2c72591c457086d 0x10542144b1d86a2 0xc9c1e68346964b) (w 0x5660ac84e8964f 0x136a594c15f1539 0x265e48c853f132e 0xb3616685470bfd))) (q (q (w 0x217a2a3c4f90bf1 0x11dc05e80b90916 0x7436e40bd88fe 0x159c30f447f8802) (w 0x2cb619c87529657 0x19aa597c7310b6d 0x248c4d74b3190e2 0x15b44104b338ea6)) (q (w 0x2bc259ac61d135e 0x232c3424af18022 0x1d5435e8476966f 0x243e209890e9673) (w 0x6e2597cb2f0eb9 0x11e20dcc13103aa 0xcbc21b41d5882a 0x11541fc892a9677)))) (q (q (q (w 0x2c8e1a28b229257 0x2cf60b782950351 0x2cfe12f820504c1 0x133c5a0c4d10019) (w 0x2d1608a808e9687 0x2d1e330868d0295 0x77c09783c501d6 0x24644cb85fd0bfe)) (q (w 0x237c39884db09b2 0x1d9c3b587091396 0x265e2b6853f0ed2 0x18725a4c29104d9) (w 0x2424cbc56d132e 0x2cc426c4b4b8612 0x2d361dc833c9663 0x2425a7c3010575))) (q (q (w 0x9b40218b5185fe 0x11fa5a9c291113e 0x17f416982d10782 0xbb43324b558bfe) (w 0xc7259fc25f167e 0x1cb25abc2d3024a 0x2d6e4db8b599216 0x13625aec56709b2)) (q (w 0x85452d4b3b9676 0x17825afc2bd0582 0x2ab25b0c5b7116e 0x7a41614b638596) (w 0x1bd43514b65857a 0x2da6192836a96cf 0xb6c16e83db0049 0x221c24f86150c22))))) (q (q (q (q (w 0x2db61ed861096d7 0x2dbe16f82e10049 0x2dc61ac835b1095 0x61c050831504c5) (w 0x1bcc34b867f0d52 0xd5c00889790dde 0x13aa18ac15f00e6 0x2dce2258979940a)) (q (w 0xa745bac06304a1 0x152c168860696ef 0x2de608981288c0f 0x1d525bdc3f7090d) (w 0xcd442f4b7d938a 0x142c2fc4b7f8676 0x13ac0388aca9703 0xe541f783989707))) (q (q (w 0x2c4087812887df 0x8ac3804b85816a 0x2e1e14f85f68e03 0xdbc2734b8988c2) (w 0x2c404181289717 0xff44fa4083816a 0xddc274852d0442 0x1b4443b84d9030e)) (q (w 0x1a8c353890b0d2e 0x52a0c3c15f153a 0x9724fac4170d12 0x25342ff4b8d85de) (w 0x2e4616585fe971f 0x29661128a590b71 0xefe1df83c11361 0x38e18d80e3062d)))) (q (q (q (w 0x235a1e0c4150855 0x23ac2f048d78aca 0x982475c15f0502 0x25343004b938d52) (w 0x2e5e19083a2972b 0x14d45324b9987d2 0xb9405b82bc9737 0x10fa5cec62108f2)) (q (w 0x26ec2254b9f893e 0xbec037825e9377 0x2e861e285fc85f7 0x190a5d1c57d0cc9) (w 0x14042fc4ba5866a 0x43e0878094974f 0xb0a5d4c1cd0581 0xc4a5d5c1c70606))) (q (q (w 0x71c1614bad843a 0x2ec60b684f6975f 0x2ece20a848d0855 0x18025dac6311225) (w 0xb6412a4bb7891a 0x1a943768a709773 0x2eee0398ad894e3 0xddc1ba83e30805)) (q (w 0x90c20c86f48807 0x8140ff83168833 0x2efe24485fc977b 0x17fc5e0c8df0d6d) (w 0x8640bc4bc3862e 0x2f1e1078238978b 0x2cf25e4c1050c41 0xbcc32d4b3d8a02)))))) (q (q (q (q (q (w 0x2f362a484989797 0x13725e7c35306e9 0x15dc30f4bd18662 0x2f56249860097a7) (w 0x2bc25e7c011179d 0x4540484af186ae 0x152c16885fe97af 0x2f6e316862897b3)) (q (w 0x217a5eec0730139 0x2f860a48bdf828e 0x2ace0ae8ab309d1 0x21240c181dd0c81) (w 0x1bdc5ef41dd9596 0x2acc0ee46f789b6 0x198a0eecbe10dee 0x198e4518359074e))) (q (q (w 0x94412a829b02a5 0x2b2e07880d49567 0x23fa5efc1e70395 0x34a47fc76904fa) (w 0xf341d94be381de 0x2f9e23280ae97cb 0xd1a56acad50bbd 0x3c415f4be987b6)) (q (w 0x8a432d4beb81fa 0x1ffc59487c297db 0x2fbe53a82749653 0x1d4a5f8c11b0121) (w 0x26425f9c5e110fa 0xb8430a49918a92 0xb744844bf590a6 0x1bd25fbc6150c22)))) (q (q (q (w 0x1a0c32180bf048a 0x374104865f0cd2 0x18841f481070072 0x41e378847703aa) (w 0x921f4c42115a1 0x10da32fc3dd01fa 0x541c94ad188b2 0xa6c14e801497f3)) (q (w 0x2ff644d84e697f7 0x160420e841f1705 0x24d45fe8447089a 0x14044614b839136) (w 0x1ca6325872897ff 0x92600c1f70049 0x93c16bc2d505ae 0x93c07c8c009807))) (q (q (w 0x2f141374c0184a6 0x195418b4bc584e2 0x11162ec8444980b 0xaea603c52f0a35) (w 0xa542fa4c0985b2 0x1e9a606c5071817 0xcac1b54c0f8596 0x304e031843a9823)) (q (w 0x25260ac52d0ba1 0x2ce05a80b30086 0x305e37a86a310dd 0x121a60cc32917d1) (w 0xca41a54c1b81a2 0x211e2988846983b 0x11c260fc53f12d1 0x21f459d4c2180ae))))) (q (q (q (q (w 0x309624885fc9847 0xb02613c53509b5 0x22b42ef4c2981a2 0x9d40cc826e915b) (w 0x94c0218a248333 0x30b629789509857 0x23ca617c2ef10dd 0x1122479c9351176)) (q (w 0x2e0c3654c3180e2 0x104c4a246cb86ae 0x2fb61128bec9707 0x1802619c2970bf1) (w 0x1baa61ac2d3092e 0x424224464d8c9a 0x39418c4c378c42 0x30ee2a686109873))) (q (q (w 0x159c533ca67136d 0x30fe38a84e8987b 0x1962620c2ef02be 0xa1c2f04c438a86) (w 0x311e09c8152988b 0x31261628145049d 0x312e29a898509b6 0x8b2626c2f30c41)) (q (w 0xb4432041db83b6 0x314619d8944989f 0x2842629c4670a8d 0x5144a84a119396) (w 0x187c10284e898ab 0x1ca42c44c578b06 0x1ca609784da8b13 0x316600381391449)))) (q (q (q (w 0xc6418e82010459 0x266617389988403 0x95262dc16704d9 0xb145c74c5d80c6) (w 0x3186232843a98bf 0x54a631c2d90c31 0x2f043804c658276 0x1c6a5e0c2cb1722)) (q (w 0x11144dc471b9726 0x2e4e14c8252888b 0x1c5e24c6780c6 0x9c2634ca251856) (w 0x9b2635c085051e 0x23144d84c6d8602 0x2f5e0238bd698df 0x2f7a5a2c0471689))) (q (q (w 0x84c5744bdf8276 0x2d361908b4c95d3 0x2f218ac2790629 0x8425740bd882a) (w 0xc42d344ab8956 0x3b401244af8b4a 0x169e13d8c2e8b4b 0xca5aec52f16b9)) (q (w 0xf4c1a5421b8436 0x16a2617c395072e 0x167c3144c71843a 0x1aa44fd4c73860e) (w 0x28542ed835b06b2 0x4fc0bc45db8826 0x2c263ac2950586 0x4a409580f30026))))))) (q (q (q (q (q (q (w 0x31de0b5826c81e7 0xfb61f683cb081d 0x31e63f6848d1015 0x34a63dc4e71029) (w 0x14fc3e64c7d808e 0x320600f84b298ff 0x286a641cb7d0bf9 0x15dc6204c858672)) (q (w 0x322649e8a84990f 0xd5c499c5771265 0x313e62788489917 0x6a24f3c9e712d9) (w 0x6bc28e416982d2 0x195e32b8754991b 0x1b8c4d84c8f8bfa 0x226044800c9923))) (q (q (w 0x2c4a649c3890a25 0x14c432c8bbd026a 0xabc15683c901be 0x239c5c882cd153a) (w 0x1ab446f82cb047e 0x19543a1885b0e8a 0x191c34642cd8e9e 0x1a2c5358a589627)) (q (w 0x296632c865d0cca 0x32561ff833706e5 0x325e0af81610295 0x289a64cc8df125d) (w 0xb2c5cd4c9b8612 0x327e06482c0993b 0x24263ec11518f9 0x328e1b38ca18012)))) (q (q (q (w 0x2c32652c08b04e9 0x28142264b0d823a 0x1842502c357149e 0x2dbc56b4bf597ea) (w 0x72a653c4a3094a 0x18a4654c4d5042a 0x27ea655c58d0a56 0x14aa4fdc2e704fa)) (q (w 0x12742434ca99952 0x15b438a8918995b 0xa440218736995f 0x1372658c007113e) (w 0x47c5314185830a 0x32ce021808e94c7 0x32d60fb81f504ad 0x32de0f980fd05c5))) (q (q (w 0x178265ccb7504a6 0x2052166c27d059a 0x262a65dc7b102be 0x114c5444cbd9136) (w 0x33061778836997f 0x330e1ed83dd087d 0x3316314821b04e9 0x952663c4bd0065)) (q (w 0x2dbc3098cc983ea 0x3336267800c9997 0xa3c667c0631971 0x18c07b843a99a3) (w 0x33560a6800c99a7 0x9266bc45b0879 0x14aa66cc4a1093a 0xa4c4e44cdb8a9a))))) (q (q (q (q (w 0x3376310883c9393 0x165466fc36309ed 0x45c5654ce189f6 0x3182565c2c10576) (w 0x16440194c6180ae 0x70415d4ce38b1e 0x9408b82db19cb 0x55c5c64ce781aa)) (q (w 0x22320abc2790482 0x952446c9850a6a 0x196a5c6c24f13ba 0xb6c0124ce9873a) (w 0x45c06a4ceb85ba 0x168c3144ced8582 0xb3617382cc99df 0x33c630a866f0c21))) (q (q (w 0x264a679c14d049d 0x2dba327c5770c9e 0x33d63098611094e 0x33de23185051451) (w 0x33e64af866f19e9 0x1dce144827d0ee5 0x142c23182950bf1 0x297616d8a5c99f7)) (q (w 0x1c2c4a084690a21 0x33f63b486208e17 0x242267fc16f04e1 0x183e307825100be) (w 0x28bc31485990065 0x104c4dd85de9a03 0x15fe2bf8ba29377 0x2e8e29581430395)))) (q (q (q (w 0x340e0ba830704d9 0x442f48907013d 0x7c0a9428b8516 0x3416512890780ce) (w 0x341e3f289850fbd 0x8e2684c28d18ed 0x8e60d581a903da 0x28fa685c22b0ab9)) (q (w 0x323415d4d0d851a 0x17340f88236991b 0x165c0194d0f8baa 0x4945794d118b2a) (w 0xfec08f888a95e7 0x344e10785d29117 0x22bc68ac08b1685 0xbf417f80329a2f))) (q (q (w 0x346e6528b429a33 0x296a2d0c5a119bd 0x29421b4cdf8286 0xc240194d1d887e) (w 0x34860b582749a3f 0x3292691c59b17b5 0x346a652c03302ea 0x7a40e64d1b82ea)) (q (w 0x349608c82c314c6 0x33e25adc52f16b5 0x3bc06b4d278c5a 0x2b261438ac89a53) (w 0x13da05cc0b9156d 0x18c66b4ab78a2a 0x34ae0a8825699af 0x10ec1ec8a3b16de)))))) (q (q (q (q (q (w 0x34b622d8cd700c6 0x271222dc45b1825 0x5340b44d2f848e 0x2dec50c848682d3) (w 0x1bac35184449a63 0xb7c2ac8612888b 0x15ee2bd84e88ab3 0x14bc5984d3382ba)) (q (w 0x45402380949a6b 0x46c08a82c2812b 0x327e16b8c9e9a6f 0x2fca69cc2dd0049) (w 0x13442864d3b84fa 0x20f4599882e9a7b 0x177c40d4b33906a 0x1364438874b1a7f))) (q (q (w 0x185a6a0cb3314f2 0x121c15a8d410c6e 0x265c40a461789aa 0x350e31b86109a83) (w 0x12ec19789610c2d 0x20b4595883a8c2f 0x21c445d874b0bbe 0x248c26c4d458e0a)) (q (w 0x352641b86211a8f 0x1cc42ef8add0b71 0x18843b4876b1202 0x7e41108d451506) (w 0x5146a284e095bb 0x352453c82e515ba 0x9459982e514f2 0xcbc26a8d3d068a)))) (q (q (q (w 0x186406482b90976 0x185e30b8b7b056a 0xbc18986351571 0x19c12a4ab98062) (w 0x4f400386191572 0x841c48487056a 0x2c1a589610692 0x1f8255cc6170976)) (q (w 0x7e256ec82306ae 0x8ee09e80310476 0x20ac4018add1265 0x24ce53c88371046) (w 0x2cd256ec29b049d 0x29e4499881f1a8e 0x2cce14d8cf29267 0x92499c9331039))) (q (q (w 0x24cc28583450476 0x12ec19784b509aa 0xad430c80c90572 0x185c55c84d116f6) (w 0x8dc31985d28477 0x24ce27488148c2f 0x18843b489011a7d 0x2cd643e8a829573)) (q (w 0x351641d883d0bbe 0x22ec40b8bd31029 0x248e4918a7c9a93 0x20b4412883917a6) (w 0x20b453e88389a97 0xcbc26a85df1a9b 0x1da438489010c32 0x12ec6a282e50c42))))) (q (q (q (q (w 0xad430c84d5065e 0x17b41274d4f96f6 0x141c01882370ba6 0x35461fd8b7b056a) (w 0xd5c53e8cbd0e09 0x20f440488290f7a 0x32f63f387a51062 0x8c1e9813d1aa1)) (q (w 0x2c6a78505068e 0x12ec188423b8476 0x8ee11d8031005e 0x353e3e184130f81) (w 0x200a65dccbb0f31 0x20ba6a8c7f30826 0x29e426c4d538ea6 0x354e6a988349aab))) (q (q (w 0x355e4858d559aaa 0x22b26acc3890875 0x3b40694d5b828a 0x357e01883109abb) (w 0x8fc3d84d61805e 0x1c06984869ac7 0x18842f0883a9acb 0x1c1443888bb0e96)) (q (w 0x1e94622883a9acf 0x21c445d874b0c42 0x20ea6b4c4dd0e0a 0x846b24d6b9a96) (w 0x2c1a58961023e 0x35b6569861e9acb 0x21826b7cc450f49 0x2a0c0af87051136)))) (q (q (q (w 0x20a441888370f7a 0x35ba6b8c7a5107a 0x93a59ac83d166a 0x1da448085e104ee) (w 0x121c15a8b350c42 0x13546b58d69028a 0x34ec3de4d6985ca 0x69a69dc831106e)) (q (w 0x24042f082771ab6 0x142469d86210ed2 0x13541728d6b1ad2 0x186415a84869a77) (w 0x35a63b985e09ab7 0xc0c3738d5b1a75 0x47c01982fd041e 0x20bc29788349a77))) (q (q (w 0x1c246aa4d7394f2 0x356c6b886210ed2 0x134469d850b0a0a 0x47c019830305fa) (w 0x25841a484d5071a 0x8ec00582e5065e 0x35641a34d3b9aca 0x34c40698d5d0042)) (q (w 0xb469d800b000e 0x18d42fb4d5589aa 0x113c1b34d5b84ce 0x28160398a049acb) (w 0x1eea6b8c5310ab9 0x201c41a8789140a 0x35d63f2882f104e 0x8ec08f8d550065))))))))) (q (q (q (q (q (q (q (q (w 0x23d647a8d689aab 0x359c3a188f11505 0x20f26bbc7731ad2 0x324a47acd7711ea) (w 0x23d45ba8c130532 0xb9419784d11ad6 0x47c01982fd0606 0x34c415a86190476)) (q (w 0x1d9247acd551a76 0xf4c1a34c938bda 0x7e26bbc5050ba6 0x14441a28025029e) (w 0x2c6498d771666 0x85410e88f509a2 0x34c415a80c9041e 0x8ec69d811f0066))) (q (q (w 0xd2211dc4d51aaa 0xb8a47ac37d064a 0xd32649c0210046 0x1cf269dc38507a6) (w 0xd361a4834d0012 0x20ca39eca831079 0x11442654a83932e 0x355601680311ab6)) (q (w 0x17fa6adc4550995 0x350440c4a7994f2 0x141431286329a83 0x83c10e8d3b0ba6) (w 0x1d126bbc02d069a 0x206c6abc5df1aae 0x326bdc32f1af3 0x35fe4e18d7d8652)))) (q (q (q (w 0x35fa46bc41311ad 0xb41a68d7b09fe 0x35726bfc961090e 0x35dc6bf4d5d808a) (w 0x35de4b0823b090e 0x18626bfc6250c21 0x132c22a8c7d01de 0xd341c4803111ea)) (q (w 0x25842438d771afe 0x2ae46a2434d805a 0x47c43483109573 0x35321a6c34d1aef) (w 0x18843b489010bc2 0x35f26a6cd670e7a 0x8ec2438d6781a2 0xd361a68d7f92c2))) (q (q (w 0x174a6c0c15f10c1 0x3440064d83846e 0x10326c3c4871b0b 0x9426c4c38507a6) (w 0x2fcc3e64d8b8532 0x362a6c6c7cb0f9e 0x36461a38d8f9926 0x13bc1c48471156e)) (q (w 0x1cda6c9c43b1386 0x10ec4e185f10a02 0x174c194800d1b26 0xcc08b8d5d041e) (w 0x189425b86e71b12 0x34c408b84bb0c4e 0x18ca6c9c34d0476 0x36566c485d30bd6))))) (q (q (q (q (w 0x365e4178577104d 0x34c26ccc0470121 0x18cc5118d9b9aba 0xc46c484cb0ba6) (w 0x364c188821d041e 0x10ea6cec34d023e 0x245455b4d9b9b36 0x366c1c4844f08a2)) (q (w 0x2adc22c8910956f 0x22c0064ab78c6a 0xdf41a088a11b37 0x116414a85f69b3f) (w 0x2adc6cf850d0a22 0x2ade01886350996 0x2ada6d0c05d0019 0xc3410e82191b3a))) (q (q (w 0xd3408f823b0622 0x14d46454ab79b26 0x20e43f18805104a 0x24045394c8b905a) (w 0x9dc40f86210ed2 0xc44186821904e2 0x2c7c63e85eb0c4a 0x34c43088d5d01de)) (q (w 0x47c1728ab70c32 0xcbc55c434d869a 0x174c2864ab785ca 0x359c6984ab98c66) (w 0xc2a1a6c34d0476 0x2a8c5e94d678062 0x2bee57d87449b27 0x353c3e189b90ee9)))) (q (q (q (w 0xd5c4e6899e9b3b 0x1f8c402882517a6 0x2c3a6d1c83b105a 0x36043cc4b0f86ae) (w 0x206440a88170f62 0x1eb459487949b4b 0x200458787829653 0x2c3e3ef879d1042)) (q (w 0x369e01983f71835 0x32a26d4c9cd17a5 0x32a26d5c21d1536 0xcc1fd8c1d0046) (w 0x36b64b0811f1b56 0x20ec41c8a831049 0xe2402e843a9507 0x36ac1948b27001a))) (q (q (w 0x36b611d834d1b5a 0x47c188811f10d2 0xae42434dad9b5a 0x35fc6d64daf8a56) (w 0x32cc45084ca9aff 0xe241be8c610876 0xbf46be8daf164e 0x8ec018821d0606)) (q (w 0x35fc08f8dad069a 0x2c9c4458dae9afb 0x222c1a0800c9117 0x35f46d3834d0476) (w 0x8ee6bf811f1b5a 0x354a1a6c2d704a9 0x222e48588df0bfa 0x132a4b4cd7312d1)))))) (q (q (q (q (q (w 0xf6460e4d539abe 0x307c4194d5f8476 0x180440e4d7d9072 0x177c3a288df1aff) (w 0x252c6b9888a9b5b 0x83c2e98d7d1117 0x189c312811f0066 0x2ab43d14d7d8976)) (q (w 0x1f443dd8827106a 0x4f40fc82c512d2 0xd1c28584ff09ae 0xc1c2e98329065e) (w 0x35f40198215041e 0x189431384bb1b12 0xf64244832f023e 0x8ec6af849f19b2))) (q (q (w 0x344e10e8d1292d3 0x8ec6af849f156d 0x141450e4ab792d2 0x35f611d83d9156e) (w 0xcc6be8d550619 0xf6458a84b508aa 0x25a46af849f085e 0x354c55b811f0476)) (q (w 0x1e8a186c969023e 0x1eec413883910ba 0x124006485d8fa2 0x12046d58d7692d3) (w 0x94a186c30d0476 0xa341294ab7851e 0x3ec07e8254962b 0x93c14780669aa7)))) (q (q (q (w 0x104c4034d5584aa 0x47c0194d5f8fee 0x35f64ab823a9aef 0x14ac6c4c3af0065) (w 0xc1418188689b63 0x53c6c282c09b67 0x336416b834d03ce 0x338c1d7852a9b6b)) (q (w 0x36d41864db78066 0x8ec1ec8d7d086a 0xc3628483468477 0x27be41b89ef1079) (w 0x207211dc3290475 0x1d1446f8d7d8bfa 0xbf45d44db58bbe 0x85410781f89753))) (q (q (w 0x36ee28283469b73 0x20aa6dec30510d1 0x20826dfc8230aee 0x36fe6df856d0ace) (w 0x3706300896d1305 0x370e0e784f1043d 0x12ec06980070066 0x8c65685cb097a)) (q (w 0xd1c1a486290042 0x371627d8593164e 0x201c1ab87731165 0x22ce3f288271072) (w 0x87a6e3c9c301a5 0x5042cd86290b96 0x172e26b81430066 0x37146e4c4bd0976))))) (q (q (q (q (w 0xb9c42e4dc58476 0x20e43d187bb0502 0x127c4ab4dcb8fa2 0x1ee417a8d6a9b9b) (w 0xba43e54dcf8f9e 0x1f3c1748d6a9ba3 0x374e2bb89fe9ad7 0x13626eac2e90fa1)) (q (w 0x29f43e54dd79516 0x1eec2bb88509bb3 0x376e3e88827105e 0x1e2c43882831155) (w 0xa0e41d87bd0e7a 0x2d439c810f0161 0x375c17a8dd8821f 0x365c53e88168e7b))) (q (q (w 0x1d0c48588bb0c3a 0x22ae64585df0e8a 0x22ec6ed873d0c41 0x1cf63a287431216) (w 0x209a645cdcf0bbe 0x18746e8857714fa 0x1cf454685e09bb3 0x952141c2831b9e)) (q (w 0x1c01181531926 0xcc6908c8a9bb7 0x376c27e88ab096a 0x29fc63e8119008a) (w 0xd246a28021195a 0x22ae1978b27068e 0x132c01883fb0c2d 0x31f408c84551917)))) (q (q (q (w 0x258424380210046 0x35126edc9570696 0x22ec6ec4ddd865e 0x17843a287431216) (w 0x326a6c2771a9a 0x1cfc6ecc0331612 0x34c239fc4b50972 0x94c21a806514fe)) (q (w 0x3453a82730272 0x35aa39fc73f0e72 0x33446094d4d9a9a 0x376c6ee8d4d0e7e) (w 0x9dc058473f865e 0x29fc63e85e1008a 0x842438dcf0e7a 0x255c1a589611a8a))) (q (q (w 0x32e2668c32f0506 0x1784609806304ee 0x33446a28dcf0e7a 0x13ec284873f0506) (w 0xe241c6837d070a 0x371411d832f1156 0x1cf60ba82748507 0x9d239fcb351075)) (q (w 0x64413948ab89e2 0x22ac289828d162a 0x8fc1738afa9157 0x1f4c41d87bd1ade) (w 0x1f3c51e87b895f7 0x1d9c48086ad0bd2 0x9dc57d8a7b0ed2 0x13f44e14afb8e72))))))) (q (q (q (q (q (q (w 0xb1402288ab15f6 0x186405b8a7f18fa 0xd1c1a484870042 0x37346e2823b164e) (w 0x270c53f4afb8506 0x32e608c8d5c966b 0x270a668cd31163e 0x121c0108a7f09f6)) (q (w 0xe24668834b12c2 0xa0e1418dcd15f6 0xbc01685af0c2d 0x10ec6c784708b5f) (w 0x121c25e84b71aba 0x2c9c1a383490a26 0x10ea57dc283099a 0x31f413a4d4d80ca))) (q (q (w 0xcc29584870426 0x368421d4d6b92c2 0x10ec02d800c9adf 0x95202dc0210696) (w 0x121c0a98d8f9aba 0xd2c4b080231926 0xe2426a8d6f1b8b 0xa0c25e8afb0a12)) (q (w 0x120454d803295f7 0x16344ab8cd9097a 0x2bee1418afb0976 0x338c2958ae904e9) (w 0x8c243811918fa 0x2ba61a589610042 0x121a6e7c4cd0a25 0x22c3a44ddb9972)))) (q (q (q (w 0x1d226efc4551bbb 0x378e21d8de180ba 0x373c1c4823b15d2 0x13546e24ae98506) (w 0x94118821e9b8b 0x14a402d803302f6 0x10ec6ed83af09aa 0xe2411d8dc5068a)) (q (w 0xa0c6e784fb15d2 0x185a02dc28319c6 0x378c016834b0046 0x373c1c2838915f6) (w 0x2c2a0bdc05b0506 0xa0c02d817b0a4a 0xc41198d9480b7 0x338c29581cb0876))) (q (q (w 0x376c5858a7f000e 0x8c1e68349090e 0x16c18685090042 0x36c202dcafb0506) (w 0x338c2e981e50462 0x474024417b8c66 0x5ec26a800d019a 0x10d466c8347070a)) (q (w 0xa0c02d83d912ae 0x10c006405b95f6 0x2f6a0bdc455019b 0xc46ad43858b1a) (w 0x2c2c5d18a7f008e 0x25840108023090e 0x1e9a292cdcd0696 0xd145b74ae985de))))) (q (q (q (q (w 0x18642e0852515f7 0x16c6e683851876 0x373c1be83890476 0x1ab415545258506) (w 0x177c11f82e70e8a 0x17063e9883b0f7a 0xba454286b10561 0x14ac0d785c10f8e)) (q (w 0x11c1628ce31156 0x2c2c30c80b714fe 0x841e684871bb6 0xe14292830d0a12) (w 0x8ec141805b1b9a 0xa0e31c862880b7 0xac66988cb90875 0xc366df8d470c39))) (q (q (w 0x35ea1c2c151049d 0xa4c6cc452580b6 0x17060b5826d04ea 0xca358c2e90f8d) (w 0x133428745c18b82 0x2a6a41dc52500b6 0x167c14148ab8b3e 0x16c292823b10d6)) (q (w 0x14ac01881ca9747 0x11542d684cb17b7 0x2c2c63e8a7f000e 0x25840108023090e) (w 0x5ea65cc9570696 0x242c4f74d4789aa 0x1dcc2f0890d0e8a 0x367c2b1804900fe)))) (q (q (q (w 0x120c26a8a9b001a 0x351c21d8cd90902 0xe241be8cb9065e 0x351e26684b50066) (w 0x242c45d861d13dd 0x2a0a6adc7450e86 0x13342868ba31a8e 0x1eca6a3c05b0a4a)) (q (w 0x1f326bdc7c914ee 0x35ec2b687b714ee 0x356c48588bb13de 0x376a4f7c7450e86) (w 0x72c0f48255086a 0xebc29584d517be 0x351c2d684cb0062 0xe241be8ba31972))) (q (q (w 0x16c29284cd0a1a 0x177c0cc89ee97bf 0x2e8c5418bdf023a 0x8ec197883b099a) (w 0x370a292c52500b6 0x140c2d1823d09a2 0xd2c1a480330046 0x87c0ce82529077)) (q (w 0x5b401181cf0532 0xcc1a385151a7a 0x18441c484710c46 0x28646ed883b163e) (w 0x16c11d84bb096e 0x350a0e7c5251b9a 0x73c2928dcd00b6 0x846e38486839f)))))) (q (q (q (q (q (w 0xe24668834b12c2 0x373402d81cf0a1a 0xa8439b41cf8a4a 0x20ee26681ce8a2b) (w 0x367411f82e70555 0x24d43a286ad0f62 0x2bc40d85df0e86 0x18640d782c50252)) (q (w 0xcc2cf852b1ad6 0x32e405b84bb096e 0x842438ddb18fa 0x2be6e6834b12c2) (w 0xdf40578afb0c31 0x20ec2868389071a 0x14946e6805b0476 0x36743d340af839e))) (q (q (w 0xaae3a18d68839f 0x6641bec4d50199 0x18dc25e80ae8333 0x14946e6805b0c22) (w 0x2be11f86f480b7 0x3a44a245258f62 0xb9c3d5483b929e 0x205c430881493df)) (q (w 0x1ea44b787b29507 0x1eb41738b2895f7 0xd5c4c54b298f86 0x1ffc4dc87809747) (w 0x205449887da97bf 0x121c25d8a1898fb 0x350e146824e9a7b 0x1fe26a3c9ff0f8d)))) (q (q (q (w 0x2ad43e94ae595ca 0x356e023800c956b 0x20526b5c5310b71 0x24c26bdc8170aee) (w 0x1f1a45cc5771172 0x234a6cac8151ba6 0x322447348d382be 0x93c14e80669913)) (q (w 0x4f45594d9984aa 0x324c0118ddb04aa 0x16c4ab834b12c2 0x1e9c50287ca9b3b) (w 0xca502c7c30eea 0x28143e64d9f8b3e 0xac2502c7bf0f92 0x326d8c3891bc6))) (q (q (w 0x1f2c2f684d50e72 0x26dc2b185650c52 0x31fc26c890b0e5a 0x31fe3c787c90f9a) (w 0xa44129813d0e6d 0x234c38b88e69b87 0x371660f879f0f6e 0x1e6c3d9853f1781)) (q (w 0x10d46e18dc51046 0xcbc63f8db10912 0x9425e0c81d0a16 0xf64649829b1bb6) (w 0x2f0459383470a22 0x12f425d88d09783 0x36745e0862f0c52 0x18a2468c23b00b6))))) (q (q (q (q (w 0x255c3084bc18bd6 0x31fe02d862b110e 0x376c21d84ed1781 0x2c9c1a3834907b2) (w 0x8ec63f88d109fe 0x2d8c3de44ed80b6 0x1f4c41488370f4a 0x28640178d5c91a3)) (q (w 0x2cd250ccddb1a62 0x255c27684871972 0xd2c01088f512c2 0xd2427f85050712) (w 0x5d413648f580b6 0x2346468883c966b 0x15b46204bc19a82 0x20d43d187bb18ff))) (q (q (w 0x24444688bc1104e 0x16c28583890c6a 0x376c21d48d189da 0x32e60e5852a9783) (w 0x132c0038bdb1385 0x121c58585ad14fe 0x8c1ec8bc108b2 0x234459383470042)) (q (w 0x16b602d88f509da 0x131a468cd7b1a8d 0x163c65c44c78062 0x132c00389c30062) (w 0x11642438b0b14fe 0x8401183d91782 0x16b42828dbb164e 0x13b602d88f509da)))) (q (q (q (w 0x17c42c7c4d10e6d 0xf642808bc10866 0x13b427f8b27068e 0x2c7a276c05b11ea) (w 0x2dbc1e688f51bb6 0x373430885eb0c32 0x243202dc05b09da 0xbbc6d144ed850e)) (q (w 0x4746ec45ad8f72 0x1ee247ac8e90522 0x1eaa5edcd4b05de 0x1fbc3c987f1190e) (w 0x200464387ac9973 0x196a6a0c7ff0f2a 0x13546bc4d4798ae 0x306c1978d4b801a))) (q (q (w 0x35ee02d8c6312c2 0x35ec00684d51b91 0x8ec02d89611836 0x318c2d78c8a9b3b) (w 0xd2c006802309aa 0x15dc27645af9836 0x20e43d1882709db 0x266e4cd8a7c9917)) (q (w 0xb1439f88171916 0x12d401981c50576 0x13546ce85af1616 0xcbc6bd8509001a) (w 0xd2411d89611836 0x16be02d8c631a76 0xcbc2d784fb1a95 0x16c4b08c1b18c6)))))))) (q (q (q (q (q (q (q (w 0x237c53c45af8692 0xaec09d8d988e7f 0x20d4566882e9917 0x1cb453c87a3104e) (w 0x1364438890b0eba 0x135464582c51ae6 0x141428584ff001a 0xd2c1a480210b5e)) (q (w 0x258460d8c63065e 0x177a1a4c05b0476 0x201c41787e51172 0x16be41c883d104e) (w 0x69a1a4c9570691 0x59411982bb0492 0x22e60a68033038a 0x3416b8ce50049))) (q (q (w 0x1436286834512c3 0x299445d893b1515 0x16b46b487730e86 0x92455c819504e6) (w 0x6562d78513058a 0x65412781a31571 0x12d41fd8d4514ea 0x53445c84d50976)) (q (w 0x144c58583d30a1a 0x25841e68345002e 0x304c21d806500ba 0xd24197823b18c6) (w 0x10ec02e800d00b6 0x1745a041958692 0xd2421d819504e7 0x158c4868bda832b)))) (q (q (q (w 0x11c425b8ab91a8a 0x2c545c982770346 0x1d2466a851304a6 0x306c1e98b410a26) (w 0xe242198b27068e 0x318c1a4832f032a 0x70c26b419580b6 0xb5c01282bb0382)) (q (w 0x29e20d1c065068a 0xb1459d88710eba 0x172c15d8d751ae6 0x3463184d50286) (w 0x304c25b84bb11ea 0x1436585843b00ba 0xc3640f8d730619 0x1e0c3ce86cb161d))) (q (q (w 0x1eea2d6c7df1042 0x266c3d18827190e 0xaec1628d410b5a 0x29d44748cbd0286) (w 0x1354186850700ba 0x10ec0d18b270a1a 0xd246318c130476 0xc360ca832f00b6)) (q (w 0xda447a8b4508a9 0xc340064369896a 0x2c9c1a38cad06d2 0x16c0ca823b0346) (w 0xd2421d805d1826 0xd2421d805d1682 0x306c09e800c8347 0x10cc2f88b2704a6))))) (q (q (q (q (w 0x16c0ca81a30712 0x29241a641958692 0x10d466c81a385ae 0x8ec1a4819507b2) (w 0x724161405b80b6 0x8ee17787b2832b 0x1e2a186ccc10f6d 0x1f9c40487bd062a)) (q (w 0x23b21a4c8290f4a 0x1ed21b4c9af0ace 0x266c41c438985de 0x36fc30e4433905a) (w 0x16b629a88168a1b 0x59410f45af8bfe 0x172e2428a0682cb 0x1ed2365c62f145d))) (q (q (w 0xfec2e948b99276 0x9f441f48ed87e2 0x23d6209896e907f 0x188445c89af0619) (w 0x1eac4bb877892c3 0x281e5f18d8e92ef 0x292630e85771171 0x16aa545cc7d0ff9)) (q (w 0x12e40194ab987f6 0x7c5594b0f896a 0x34e0698d5d17c6 0x336202dc32900b5) (w 0x20725edc48316ca 0x31f63a288df1b82 0x27cc40b4c8b8bbe 0x221616d8884995b)))) (q (q (q (w 0x12ec25e8cef0065 0x330664487c6997b 0x234c3d44cd5903a 0x1f763df87910fba) (w 0x3396438875d1af9 0x234a69dc3d91439 0x1ef43e98d8110f2 0x350641487a51062)) (q (w 0x36626a2c5ad0bf9 0x235c3d84d4b85ae 0x235e3f68799102e 0x1eb21a4cae50691) (w 0x35763ca87ff13a6 0x1f4c3e489750f4d 0xba455a49758f96 0x20944cf882c9af7))) (q (q (w 0x1a6e321869a9b1f 0xaf416082150399 0x205c56287b09b3b 0x8c6404ac58f32) (w 0x27de2bb89f69903 0x10dc21f806308e1 0x36c629e885e9b47 0x187a6ddccd9087d)) (q (w 0x3446aa493f927e 0x355600f8b6505aa 0x21826e2ccd916f5 0x36fc30f4dc790ee) (w 0xc342b6823a9b93 0xb02186c6210c3a 0x49432d4dcd8a46 0x36ee0328dba9b9f)))))) (q (q (q (q (q (w 0x21026e9c07d0019 0xb2c6854de388ca 0x3796390876a9a17 0x10fa4bac9ff12e9) (w 0xa243b84de780ba 0x237c6254771850e 0x2b045cb4de99216 0xf140ef80eb07ce)) (q (w 0x309c53e8985111e 0x237c3b4870913ce 0x2b0630e87670e3e 0x13b640a84ed0f31) (w 0x37ae19d854909b1 0x2f2a276c4ed102d 0x79c6324bcb986a 0xcbc4eb805a98cb))) (q (q (w 0x37b61d683de93af 0x242c2a48ba109b1 0x30e43004ba191be 0x19543a288df05a6) (w 0x134c0064c398e9e 0x37c60e180249bdf 0x9526f9c3c909b1 0xaf40e181530b4a)) (q (w 0x375416b82bb148a 0x160c2744dd585ca 0x29744314df582ba 0xb9417487c718c6) (w 0x237c5d08bca9bef 0x24943108dd51bf3 0x37d43a287431176 0x37c26fdc74b10ee)))) (q (q (q (w 0x37f615e82bb0192 0x2c1c6ea4dff85ae 0x1d0c45d86211bf6 0x14aa6eac7451216) (w 0x185c2e98dfb8416 0x8c2a783ad0816 0xa1c4868dd50ac6 0x144c3f68633188a)) (q (w 0x186230bc79909da 0x297469c4dd596de 0x102c1ef4d399bfa 0x15346fb4dfd875a) (w 0x31143a188bb0c42 0x38061f184e69bef 0x13b430b8df70f31 0x239c3e34617902a))) (q (q (w 0xf7a701c8df1bef 0xeb42058345093a 0x23dc3e34e058a9e 0x22ec31082e51bfe) (w 0x38143cc85df0e86 0x13b628984ed0c2e 0x33646dd80651ab1 0x2c1c4228bd88c2f)) (q (w 0x23de0aa826c908b 0x139a276c4ed1035 0x2f2a6acc58106b6 0x71c0194bcb85e2) (w 0x27346c74e078972 0x20b42bb8ac10c3a 0xb5c6e649cd904a 0x70c0a881f89583))))) (q (q (q (q (w 0x926c7c2d5046a 0x25cc3fb4c9f993e 0x67c1284dcd8fca 0x1fb20cfc0fb1aa6) (w 0x1d1448587db12e6 0xb2c3e34e098bbe 0xb541c24e0b8bfe 0x363e2a88d8e9c1b)) (q (w 0x383e27685090fb5 0x315c310854b1bf1 0x242c43b88bb12e6 0x177c3a2874b0e86) (w 0x205470787ed06aa 0x5ac0194355903a 0xd561aa881a9bf3 0xae46dd8ac100b5))) (q (q (w 0x33646ff8c9f004a 0x306c6f74ac19b1e 0x2b0466c83ad09aa 0x2b061aa84ed1b1e) (w 0x66266ac48919a9 0x275c66a843f09a6 0x242c31082e514f6 0xd5427685df0e8a)) (q (w 0x66640d88571582 0xd5642b8aed0c39 0x802276c199102a 0x273441c420181ca) (w 0x666239819909da 0x22ec276ca850f8d 0x27362ef88578e86 0x13b416d81c30581)))) (q (q (q (w 0x120c2ef87431176 0x172430844ed90c6 0xb9469c83ad07be 0x22ec2a6805b0c42) (w 0x273427685df0e86 0x20541aa881b0332 0x1c03341999036 0x297c2c88a9a86ab)) (q (w 0x3bc698843e89db 0x30ec3088909142e 0xaea4e6c49f12be 0x16c1ef49d7837a) (w 0x2b0610a82bc942f 0x18620ccc199103d 0x18ea66ac6150b86 0x109c37a8247048a))) (q (q (w 0x4f40a94d39866a 0x105c697863a9c1f 0x18ec53e8662882f 0x125c32c86d31a72) (w 0x914123890b1bd6 0x105c32c46638dea 0x34e62328c129a5f 0x14aa708c57910f5)) (q (w 0x2062580c5d31602 0x66440a881d132e 0x7437f849a9c27 0x4cc345814a8937) (w 0x1bd416886ff8cba 0x385646f85ff186a 0x207a70bccb519b1 0x329c5fa4e139c26))))))) (q (q (q (q (q (q (w 0x12d425c86e6994f 0x302270ccc6b158e 0x22ec6e4897505ca 0x350c0f58d690e86) (w 0x218c5b781510c26 0x386e6538dbf0946 0x300c3a188bb12e9 0x2dbc0a885df1a86)) (q (w 0x23424bac4a310c6 0xb642ef87431176 0x329c14c89750c2a 0x185416c88d092eb) (w 0x177c3a188bb1c36 0x18dc6538dbf12ea 0x66670981990a1e 0x148e0648523193d))) (q (q (w 0x18620ccc1991035 0x250c3d3497590a6 0x14bc40b494393fe 0x1d0c45d89ae9c27) (w 0x1c2442c81a69c37 0xda43b481550442 0xda6297850d0c9e 0x193e2518ceb0c25)) (q (w 0x177a70ec1c31851 0x199c30a4e1b9c36 0x10fa70fc853094a 0xf6c1e88e219bb6) (w 0x185430882d916de 0x66440f4e23893e 0x13a40ff85b88333 0x7fe43b87310ae2)))) (q (q (q (w 0xeb429581c710d5 0x16346a98e258966 0x14246408e0f0332 0x102c5178d829c4f) (w 0x354c640858d0966 0x38a602a800c9b07 0xb8c26a815304aa 0x354a715cc8109a6)) (q (w 0x38ac716c4d502a6 0x389e2848e271902 0x2a1c715c46f0721 0x16c0cc84d3096e) (w 0x38be2e48509002a 0x32040cc8e0f1b06 0xeb46554d838a12 0x32040cc84b31c5e))) (q (q (w 0x14247138d831c5a 0x11ac0594d839902 0x31b425b84bd16f2 0x2e4a059c1910342) (w 0x135426980b31c52 0x3f46c540b38532 0x362a059c0b301f6 0x134c17184d51c52)) (q (w 0x1fc0064b939902 0x68405a80ad08d6 0x3f407b8257029a 0x2cc2698b9301f6) (w 0x163471240b38532 0x67e07e819e81ef 0x239c40340f781ee 0x2a24024804b1352))))) (q (q (q (q (w 0x120c684800d039e 0x32a429584b70396 0x163425984d5075a 0x1d1446f88c50912) (w 0x134c2ef8743126a 0x2cc07b819f1902 0x2ce0cc8d830a26 0x237c47380f70f81)) (q (w 0x360c28985df0e8a 0x12240cc80b30fee 0x3de3168ca68167 0x37ba059c1990166) (w 0x9426a82d51c3a 0x2cc02d85131bfa 0x36bc2e486288397 0x163401283ad1bda))) (q (q (w 0x363c0e544b380b6 0x72e05981990966 0x36bc0e48da71621 0x37fc64f8bab060a) (w 0x72c010801f0192 0x72605981990b1a 0x104c40a86630f8d 0x2174331cdf70397)) (q (w 0x198c6e5485d91be 0x1cdc13b828f1652 0x134c25b800d00aa 0x216c3a288df08e6) (w 0x177c3a68743126a 0x7440e4819901ee 0x144c6fe802509aa 0x37ba331c05b0166)))) (q (q (q (w 0x1eac1478bc500fa 0x31143a1885b11a6 0x198c3f787c10f26 0x94a331c1c909aa) (w 0x2e4e14c84d31c52 0x362a64fc4d502a2 0x9417183ad1bb6 0x66407b8663193e)) (q (w 0x38aa171c1c90166 0x18a425b8a870b92 0x234c3c946638332 0x2ca442e87ab0fde) (w 0x216c49a84b7039e 0x2a346b487430e9a 0xb942398033060e 0x134c25d8663097a))) (q (q (w 0x177c3a281c900b6 0x6642c681d101ee 0x207242ec513002a 0x1d146d687fd0396) (w 0x177c3a68743126a 0xcc6dc82c50fda 0x327e0e88473097a 0x1ec40e5823f12ed)) (q (w 0xb1445986010ffa 0x7e40aa8773039e 0xcc0df821f1a12 0x8d425b8c9f097a) (w 0x217425d850902a2 0x7242c6847303a2 0x24d442d874511be 0xb8c2ef874d0e86)))))) (q (q (q (q (q (w 0x32aa0dfc19901ee 0x941d68ded0b92 0x2cc02d8199037e 0x176439d41bf8392) (w 0x11243f787930f56 0x216c49a8b2915b2 0x1d2c3a1806910ee 0x3bc2ef80490e8a)) (q (w 0x95455b800d04ee 0x66402f84b70e6e 0x14520e5c01f02a6 0x340198059060e) (w 0x72c00a8663097a 0x24a0e5c1990a26 0x87c68481911726 0xcc1198b010c4a))) (q (q (w 0x12425e84b70a52 0x3402c80c7090e 0x135425d81cb0a12 0x2cc02d81990b1a) (w 0x2ce0e481bf09a6 0x36f20dfce030e89 0x7260648dff1756 0x353a0e5c54f14be)) (q (w 0x1ff46e584491722 0x124034807f00fa 0x237c49a800d018e 0x134c02f87450e86) (w 0xe4425d836a80ff 0x5423784d30696 0x135425b85df00fe 0x171429685130396)))) (q (q (q (w 0x3dc059854f14be 0x68412b407f8332 0x67e0cf8a5e8343 0x1640e5cb111bb5) (w 0x229c56c87ee83f3 0xa640d080b084af 0x3fc0638dee8163 0x95c03480b10256)) (q (w 0x7e425b87fd097a 0x37342ff82c509aa 0x11ac0e4819f0fb6 0x297c296807f0a12) (w 0x1d1446f890b0a9e 0x12dc2ef8743126a 0x1fe0cc80f70166 0x2c616b8e1d0ea1))) (q (q (w 0x12f424088ab0065 0x10fc6f381ca8167 0x3dc25d80b281ef 0x16c70284d50162) (w 0x2c60cc807f0a26 0x381405886170049 0x37ba058c07f0a26 0x2ce26a825500ba)) (q (w 0x120429540f782a2 0x3de2c680f703d2 0x3dc0cfc4b71b45 0x12cc71040f7804a) (w 0x3dc01183ad093a 0x3de284805b0332 0x3dc0d0c01f1b75 0x2c603f805b0162))))) (q (q (q (q (w 0x15440d086171831 0x1fe03f80b114be 0xca058c8990fed 0x31cc01940f78466) (w 0x72e44086288393 0x7a63e385ad1721 0x1d140fcc8df103a 0xb8e03f85df04af)) (q (w 0x7a21b5c1990c5a 0x18a2235c74511be 0x17162cd84b3860e 0x1fbc3f489310fa9) (w 0x268c3378cd48b93 0x185c2ac88628c2f 0xb8e0cc836b05c6 0x237c40b896d1039))) (q (q (w 0x96c4e2436b8e8a 0x2134275425b89d6 0x14745cc851e8c2f 0xaec32c81af0da6) (w 0xf1416280eb03be 0x29f44c28535184e 0x205c40e866392da 0x1d1448588df0e3e)) (q (w 0x189439dc5df0cdf 0x1fc0cc84730c5a 0x28bc019407f85c6 0x1fc25e84bb05c6) (w 0xc04680407f8332 0x12642138e1485c7 0x29f41e281df01d6 0x242c4c28535184e)))) (q (q (q (w 0x166c31447d591be 0x1fe03f881a909b 0x85466d84811875 0x237c38f866290bb) (w 0xc0c69146639216 0x234c43c898a9103 0x104c39a48b386ae 0x1f443fb88070f76)) (q (w 0x354405787b68e6b 0x25de11f89fa815f 0x25da4fdc21d1a3d 0x1d0a588c35b06b2) (w 0x7dc12a4b938e6a 0xbc01685a89733 0x327e0a88d429877 0x302655c3c51be5))) (q (q (w 0xc5c18c81fd0202 0x7cc07780248183 0x7f60178d668203 0x27a2680c30f0c31) (w 0x262a68fc2250ae2 0x126a57bc23f15ee 0x24c43ee40e981d2 0x1e8c45987ba8937)) (q (w 0x126a459c7d10fca 0x10b224dc6a51396 0x23dc5b940e981d2 0x2dce004808e91ef) (w 0x3a646280e91361 0x4417a827f030d 0x2f1426980cc830f 0x359e14884d51b86)))))))))) (q (q (q (q (q (w 0x1ec41ab841315ed 0x2bde3cc87fd0fda 0x93c0258145123d 0x61a48fc33904a2) (w 0x119c08741878672 0x94a087c063053a 0x19b26c1c1450096 0x36ee2098daf9ac6)) (q (w 0x274e4db871113a5 0x23de474806911ed 0x1c4c2a1854101d1 0x104c19c89311436) (w 0x7b40f7825481d3 0x1fe419c87e69b7b 0x20644cb881e9b9b 0x37f606687369be7))) (q (q (w 0x380e3cc8b630f61 0x10f470ac05d0ea1 0x36fc2b288309c43 0x272c24d8d5c9c4b) (w 0x2cc619c8b308937 0x18c42ac886319e1 0x9e613c89d09abb 0x207c3cc8c7f0f61)) (q (w 0x26dc5ac84da93a3 0x30f25acc8310a5e 0x14bc4db4c3d8a5e 0x389e0fa824e98ff) (w 0x19b2715cb2d0fb5 0x784097823f13ea 0xce444c87b109b2 0x172427487db0e12)))) (q (q (q (w 0x15b44ff87691396 0x17260bf881f0f8e 0x365259bcb370851 0x36fc40b849b0ed2) (w 0x36560458bc48937 0x218c5b781f50c25 0xa446344e2d8946 0x38c619c8b369c5f)) (q (w 0x2bde3e38af70fb5 0x1e6440b8c870f61 0x21943f24c87903e 0x176443a82509c67) (w 0x38de14f85f89c6b 0x3b40334e3988c2 0x324c0804e3b808a 0x40671d825104a6))) (q (q (w 0x8fc37a86a30b4d 0x20746f988149c7b 0x380e70188189be7 0x263271fc1451131) (w 0x17d24c6c23f04f6 0x26343bf4e418522 0x3fc088812a9c87 0x391602a82508223)) (q (w 0x1fa220fc41f131d 0xfcc206498f949a 0x184c0f783f38bae 0x128c25288631212) (w 0x1fb420987fc949b 0x392623085f89c8f 0x1da43528e430f61 0x8fc3364e4393fe))))) (q (q (q (q (w 0x393634987bc9c97 0x135a5efcbdf0f65 0x2bc3b34e4f865a 0x1ff42b68e42815f) (w 0x58c2744e43902a 0x394e2b788489ca3 0x2f9232fc1f70cbd 0xee45cb4327864e)) (q (w 0x2e5e1fc8d648773 0x35ea5f2c49f086d 0x138c7124d658546 0x13b600f84ec9af7) (w 0x2b8270cc28f1c31 0x10d450c4e2582ea 0x68e01181a29433 0x3492665c0231995))) (q (q (w 0x33445f24d25805a 0x2bd61ad8af499a3 0x258206ccce701b1 0x148c01249618c36) (w 0xac615884368a47 0x35ea549c5d91525 0xa646964ce78b62 0x349608f8d249a5b)) (q (w 0x33426bdc3071a35 0x1c6ca4cd1893e 0x36600380d89b2b 0x207a083c415020d) (w 0xf5c2074e55950a 0x14142348a2887af 0x302e2858c0a9caf 0x225272cc5650fe1)))) (q (q (q (w 0x2a64265811d0226 0x396e23480130a16 0x173a426c62f1099 0x1f9a482c5d5120a) (w 0x1afc3b388f5150a 0x1a1620986850dea 0x348a07fc0c701fd 0xb9c2ed485d90ba)) (q (w 0x397e6848d669cbb 0x1d6c3528dbb1651 0x3972730c1e91b77 0x398440387bb047e) (w 0x36ee6dd8b909cbb 0x201c3dd823f0bb5 0x83c2e7852d1b76 0x163431482e50616))) (w 0x14142fa82771cba 0x22cc40345db8c5e 0x176e2ed8af69167 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(14,224855228514332),(21,222656339492894),(30,188022327042067),(45,129758010237125),(60,23576045938027306682605586),(63,1117025214377279707),(65,65289927187889774153334920),(68,968380583385489559),(74,117659959255191),(87,115763502629143004767453243),(88,13135216804143852757028),(89,129206911991972),(92,27505866598602031528951835),(94,856682013384159178234811220002),(96,3568263526443546791099684667418792828747341842),(102,106663500767381),(105,9187316307309093937298),(108,9335034398176925941915),(113,1441185969377509405),(116,307043285955926037910751191113),(121,65289410679062857648423062),(123,1085480771773603998),(127,66499000599473590805627027),(128,9298113878537547243672),(131,8458710629300250961646065736499221),(133,15827585656013958889494),(135,75263528436841001277137032),(136,66497967581803813602001044),(171,1396185707164540963),(172,1612349146650714147),(178,71938096822548198619160739),(180,8560329682881567023240),(189,7969961822627082551445),(194,2509009418146170568712),(195,42540184240299690940110951484863356953),(202,1058450378587398298),(204,1144050660432199899),(207,77078171576405498665697476),(208,120410819035293),(209,104466155413652),(220,1342130966160039973),(223,207270425108572),(228,9445881512850712092830),(229,9445881514499979567262),(231,103371053738379729924456506),(233,1342104578082299938),(234,1558296054712672282),(235,114859537981652103437107245),(237,11216124833512066236456),(238,3992318001811002084079546990054010034137038866),(244,208922914275453),(252,229265087742138),(254,113812272791734),(255,1914091971288031279),(256,6491123774565774360724352868352029),(269,131405465313438),(284,72544109294885952004866184),(285,1035927978377003071),(299,207274855186618),(301,124834799207883084621340695),(313,127007888785557),(316,571987392601595942),(321,9408974521053518610622),(325,4464440851152175808532),(341,226511610380409),(344,8634067138825112166586),(358,563016481458577463),(363,13691756731),(369,9445881516147971907742),(380,38386272807148185243189276),(381,93696436745360302324047897),(390,14094456518576281403519),(391,131957302050973),(394,31133049957880832020783129),(401,15680101798509191659587),(403,119860593516741),(420,5152301556430949232298961428217982),(422,112162736734356),(426,954852741670437013),(436,39881586526902765572582671150568267879),(437,207274855186524),(446,129205636620437),(450,103366442459305),(452,1053942376886517823),(476,1486237360290619461),(479,1531271707766693965),(480,1531274456948449300),(491,131957301846222),(500,218259165700130),(501,1540292101295194191),(502,16107839691),(503,72544109439017634902868104),(505,77380144848956864285180080),(513,101561870416186148748034056),(523,15238762551872810606626),(524,229253879095315),(527,213860850753570),(537,9298276034508115968060),(546,125731495293176623191605273),(557,120960709206169),(565,207273646833789),(575,2988723862498156314652),(588,3431499767861028945948),(589,39881586526911833660153123661000204391),(597,138553297944788),(599,1144046262788374758),(601,1153061708312797359),(609,17047437526),(611,17047404719),(630,1085496716369977517),(646,1720507014756221055),(650,9150404808061968646292),(657,71637525772793750327091372),(658,229260388876347),(659,1076489516310028442),(667,195720251088973),(675,1121528813870317752),(684,140754468872365),(685,138554573168874),(686,4612194985665668546608),(701,1612347497383321638),(703,1751970081485447198),(706,33854018603831621241389086),(708,38085258972482823352860702),(711,127005942415508),(720,9408884439712907468966),(722,112161730027669),(723,11437553330685045260313),(726,15704498285),(727,208922913775676),(736,64685132263725575039074459),(738,1153061708514123951),(740,42207654350282336111011114116193329255),(741,1058466322579964091),(749,190836675197481494360055005009840037010152310493061179),(755,25233924151),(771,208915598639149),(775,9335137999114189865113),(779,886396200846194717289202565138),(797,213859441066002),(798,486435494503677972),(799,216058464321554),(800,216059135492124),(801,218257487577106),(802,220456510832658),(803,222655534088210),(804,220457182003228),(805,224855362748446),(806,188574633656412),(807,9445872506202220093627),(808,414377900465750052),(809,187475121897532),(810,3547457),(811,25569517623),(812,213310356422684),(813,2878034374362090684444),(814,217708402933788),(815,15906611389),(816,222656205258780),(817,15385440344215693123674),(818,213860246470686),(819,1139541013624758459),(820,217708537167902),(821,28454830130),(822,28253503538),(823,13909980067338711949402),(824,3252501),(826,1153061709319905500),(829,3449113),(830,3514649),(831,3547417),(832,155585324793874),(834,76774168707077032494194738),(837,3252517),(839,3350821),(841,391858251517845529),(842,3449129),(843,3481897),(844,3186987),(845,164381417816082),(846,1153058409308414153),(848,1148557009912471767),(850,3449143),(852,3547447),(853,3383611),(854,3416379),(856,12483289151),(857,16107577515),(861,486435494503718932),(862,3383643),(863,3514711),(864,3514715),(865,3252549),(866,3318085),(868,3252551),(869,1148554810351902895),(871,3449161),(872,3481929),(873,3187019),(880,544986138151632969),(881,3449173),(883,113262516822174),(884,1860034480363200537),(886,3449175),(888,3416411),(890,27985068082),(891,107598382784731776127565842),(893,3800299527601094262825),(894,25569517630),(895,2804134806976788209692),(896,11806425146921314607145),(897,1121523314298650777),(899,66527701696548),(900,3449189),(901,9445854494003337429145),(904,3023207),(906,197370860912702),(907,3121463),(909,13245014476742516326422),(910,3383659),(911,3416427),(912,3481963),(914,1121523315104096440),(916,195720317820963),(920,3481969),(921,8670956121723435049160),(922,124830888998110492875997308),(923,101166345371796),(924,117110337765523),(925,9298212959928573698138),(926,1040435979809579158),(927,1878133001713328188),(928,118761551593629),(931,207266331328604),(932,15772172434),(936,1925266),(937,195720653922372),(939,229256563884092),(940,100066833662009),(945,3137905),(946,12617973923),(952,92369178271801),(953,100065759666233),(1002,15385147566257301307432),(1006,93700237423229859704143944),(1053,544982289659494429),(1055,100066833408057),(1056,118761551593625),(1057,66525956866098),(1058,8388976681),(1059,37783101309053563436679236),(1060,215509513912350),(1061,2877989338365145890834),(1062,1148554810351927471),(1063,14228717637),(1064,1720444884026351671),(1065,139104127639708),(1066,185272944148510),(1067,25301565567),(1068,23892107372),(1069,3383607),(1070,633902378470253133023124611247),(1071,2804202360970796040210),(1072,1612350796187099174),(1073,139103053766828),(1074,463921344993206345),(1075,1878051627853299732),(1076,140202430808222),(1077,17114554542),(1078,93695551328666912121307177),(1079,93694961032856553415655449),(1080,3481957),(1081,486438793239928882),(1082,1531305793096949842),(1083,3481959),(1084,2941239),(1085,31133049939862585220587543),(1086,3088741),(1087,23892369444),(1088,1148557009375158447),(1089,140201558532283),(1090,9334908288042316177562),(1091,9445872513348911407290),(1092,128658296414319),(1093,9298240005711164309572),(1094,563010433741979690),(1095,1630371791967707210),(1096,12617678885),(1097,1630365194897940522),(1098,9187383865151929393302),(1099,140754200436905),(1100,195718774595620),(1101,3383655),(1102,1121523315238314134),(1103,136901479940246),(1104,968391031363518614),(1105,1540287703248683087),(1106,1540287703517159503),(1107,544992185599729686),(1108,3137879),(1109,9408902456310104449197),(1110,8120729636),(1111,1040449725718405270),(1112,9408924972109151125670),(1113,623986464710716440291350380647),(1114,66525017341988),(1115,3088753),(1116,1720503712730833002),(1117,3383679),(1118,207266465144887),(1119,69827109437495),(1120,1135037413058101404),(1121,136904768684201),(1122,3416405),(1123,1396148323836420134),(1124,25233924121),(1125,3514709),(1126,100616656699542),(1127,25703686200),(1128,1720503715952541823),(1129,1396172513293557801),(1130,4464526444837890097172),(1131,579420018169369053696044490802),(1132,1153058409375523017),(1133,1153058408234655928),(1134,1121523864994226360),(1135,3416445),(1136,563016480049299512),(1137,1153061708514517182),(1138,990910679573176515),(1139,208915598639163),(1140,136901949841558),(1141,544996034964021289),(1142,1153054011597381808),(1143,139100973129882),(1144,27717001278),(1145,1860056470931521615),(1146,1540287703248707657),(1147,616551570329777106273174175814),(1148,195721459277860),(1149,139650796011694),(1150,136903694819497),(1151,25703686199),(1152,3449209),(1153,117659959222418),(1154,77380144857964063674138800),(1155,64079267288767121828520082),(1156,139104396091548),(1157,3416421),(1158,69827109437496),(1159,544983389372350486),(1160,140754200232119),(1161,1153058409979633880),(1162,127005875314838),(1163,1148521271623344282),(1164,1612358493171146790),(1165,1612358493171146822),(1166,3121493),(1167,846777890720333897),(1168,139650796044455),(1169,210564866203716),(1170,210015244574799),(1171,986392784549527699),(1172,136904768684215),(1173,8486475169636829143190),(1174,995412628859224228),(1175,208915598811195),(1176,1612349146651091017),(1177,196828017311782),(1178,3383639),(1179,3394592769464886411284),(1180,210562315862086),(1181,25636626487),(1182,3137917),(1183,4686036005156035461182),(1184,140754200232089),(1185,1720477324451766382),(1186,544986138151632964),(1187,3448953),(1188,8523817022),(1189,3407993),(1190,3121273),(1191,544982289659494420),(1192,8121057316),(1193,9372067505057135509588),(1194,77380144830941916288123055),(1195,121510263562434),(1196,136903761928278),(1197,136903760986184),(1198,70126220762173494508462216),(1199,1153060609002741948),(1200,1720507014755827839),(1201,32342123319906909152313362),(1202,486439342995816521),(1203,196271215050844),(1204,873787398487720084),(1205,4464526443738177142804),(1206,208915598762076),(1207,1540287703248683081),(1208,8121057348),(1209,195720318197833),(1210,1139539913106489500),(1211,767559398163400248207123898423),(1212,188573156950054),(1213,1540340479806816278),(1214,1441185969377484837),(1215,38387453335714659312222246),(1216,4685968421471253839910),(1217,1053944575775555645),(1218,208915598762044),(1219,1139547611097522360),(1220,195720318197837),(1221,1612345296145539113),(1222,1396163717200535577),(1223,7896161310237211942935),(1224,195721458982985),(1225,1612358492768493606),(1226,136901815623844),(1227,69827377897575),(1228,1396148323836420118),(1229,68726657941564),(1230,28253716516),(1231,1612358492768493638),(1232,27649736740),(1233,1148557009375559900),(1234,1148557009375559868),(1235,544983389372350514),(1236,1531274456680013844),(1237,140754200363177),(1238,1121496923871953046),(1239,210015244656747),(1240,1531274456680013892),(1241,140754467790941),(1242,1531274456948449353),(1243,1657386792662171689),(1244,1540278906819895321),(1245,544983389372465174),(1246,10920981429183024775176),(1247,208919893876828),(1248,15705137349),(1249,15705358483),(1250,27716632626),(1251,1612349146650828835),(1252,65289927183393321821347976),(1253,3449191),(1254,1153060609002791125),(1255,3137847),(1256,1144014372185448551),(1257,4169459615997909983273),(1258,1121523864994128056),(1259,855787295844196525),(1260,8523817070),(1261,140754200223897),(1262,9150544428997608276117),(1263,117110606168211),(1264,1612350796187099206),(1265,25569468472),(1266,563016481123303480),(1267,572025879535640668),(1268,563012083210747952),(1269,563016481458847800),(1270,1540281106178695193),(1271,954863182198333499),(1272,23892369516),(1273,1711436585461702748),(1274,3136320315491635994658),(1275,4685954936513042726982),(1276,12618036865013211799574),(1277,1148549310444986551),(1278,195720653922340),(1279,210015244632123),(1280,572019281995808830),(1281,126457663258823),(1282,4868357730335917194842910603018298),(1283,837759701248860306),(1284,117110606332051),(1285,23019380846),(1286,4612194975768520573001),(1287,1657386792527724585),(1288,231458405670982),(1289,195720653414436),(1290,47834259308594),(1291,71335220530913798463791306),(1292,8634062631925674623125),(1293,4058770141606545268804),(1294,13691846853),(1295,140202162634926),(1296,954867035053138066),(1297,1121517267924459668),(1298,954864287079399570),(1299,1148531167496429726),(1300,1148554810352271576),(1301,17114521774),(1302,77380661380308926557708457),(1303,1153061708514156719),(1304,71939646596765414036332702),(1305,589329584920751820728394309790),(1306,1148554810352263383),(1307,139650796044462),(1308,1540278906820108367),(1309,139103053717676),(1310,11585127268431583174682),(1311,1040435979876753577),(1312,981901272838471763),(1313,1080980467190964308),(1314,1058450378654703779),(1315,210015244607591),(1316,1720503712730832999),(1317,210564866211900),(1318,77380587593332632592277704),(1319,13208377722364716834889),(1320,855787295844130979),(1321,1540278905007923225),(1322,1058450378654703791),(1323,188022595969094),(1324,33618507613225018087701479953782101196122192330780),(1325,1067481766225600674),(1326,1139539911093215405),(1327,132507057873052),(1328,963886874597425235),(1329,12617998495),(1330,563016481123041336),(1331,4685981961960506769449),(1332,65289853509024612403929224),(1333,107605171330660042675683368),(1334,1053937981793312933),(1335,846822926517796851447354769430),(1336,8539483772722273414750446920589334),(1337,25234964536),(1338,117657945956498),(1339,210015244214327),(1340,1711499815500619836),(1341,210019204644991),(1342,195721459228740),(1343,102265051635858),(1344,13355951675504417628234),(1345,1612417324895051814),(1346,25636626491),(1347,126458200121538),(1348,117659959230615),(1349,1612415124798767214),(1350,819747501359702073),(1351,1540278906014588953),(1352,72846562344929316084162736),(1353,11584929110047978872858),(1354,11806479189566885912624),(1355,972895727884877970),(1356,1044953874698936456),(1357,8781713157803979694253),(1358,11437260581316170539046),(1359,188022595969046),(1360,1531273906789957709),(1361,25703366706),(1362,572002236612665394),(1363,195720250761257),(1364,1153058409375260825),(1365,25637666878),(1366,4169428064409286533161),(1367,1153058407294894233),(1368,1153058407294886041),(1369,1121499672852316308),(1370,1144016572148334655),(1371,100616321048724),(1372,1144046262788374702),(1373,1153058408100192409),(1374,1153058409979633848),(1375,995415378645057725),(1376,846779546028302490),(1377,1657386792661942313),(1378,13208922699155677110375),(1379,968378385838825625),(1380,11806461204855593074729),(1381,8154442768665032343698),(1382,13577312604388932247593),(1383,1153058409375523029),(1384,1121517267924459716),(1385,131956831412335),(1386,8120844338),(1387,1153060608599883932),(1388,188022327517206),(1389,75264192528649149941842056),(1390,136901815509156),(1391,1040449724912951449),(1392,120410953072798),(1393,1153058408234410137),(1394,1144031967324389459),(1395,27918327870),(1396,837769594772381754),(1397,131957099847791),(1398,128651384184935),(1399,131957100691567),(1400,99135717629538678218235929),(1401,10330559518033947336712),(1402,572013783364026447),(1404,196271215050812),(1405,103371643980144687702491190),(1406,32039412254177979615510556),(1407,66801121355896757796634760),(1408,5192893617573557370555400063418538),(1409,208915598368813),(1410,66498779238544706291056787),(1411,195721458720809),(1412,855785096552505507),(1413,120960977551519),(1414,10671521939),(1415,14698602670),(1416,93696215596118193891401783),(1417,161082882932754),(1418,100616656683156),(1419,188022327517254),(1420,1612380484343308391),(1421,229254282010674),(1422,188022327418947),(1423,1139531116745236628),(1424,990910129816936596),(1425,990910129817362633),(1426,1531274456948449348),(1427,13624737989),(1428,767592345487607844760214749240),(1429,1720444884228071486),(1430,1603343596932210761),(1431,1715933587817988176),(1432,486435494503718962),(1433,136901815509155),(1434,1040435979876753583),(1435,414377900465750066),(1436,1715922041670615114),(1437,1603402428120211564),(1438,9187518980837935972488),(1439,117579473290159948114051094),(1440,15503736978),(1441,1892498),(1442,100065961246871),(1443,2804103279580172009500),(1444,136901949841574),(1445,77076917067184301919101074),(1446,1459212463790161989),(1447,1148521271623344298),(1448,64684578847892563729506450),(1449,75263528319747960587092117),(1450,14020088505351744897096),(1451,11806479187917081387033),(1452,76775423189271131501961252),(1453,1607847196761088041),(1454,572019282264227881),(1455,8744810636617775857818),(1456,4464621033075992297528),(1457,4612194981814089474089),(1458,104466155413658),(1459,20871528498),(1460,1035945575865442501),(1461,9445872513348911407301),(1462,1153060607593390277),(1463,16980213949),(1464,31133049908326391303356434),(1465,878301993499820183),(1466,117110606332057),(1467,136903493386393),(1468,1319068),(1469,120960977592474),(1470,25569148978),(1471,3136257265096450080786),(1472,1121515067961442473),(1473,544986138285875268),(1474,7969822187946138304648),(1475,1153058408301404313),(1476,1153058408234295449),(1477,13208364209365334958149),(1478,9150544430646875717796),(1479,68727597793340),(1480,208915598770235),(1481,113950556621578830303641724),(1482,68727597662268),(1483,119310435016898),(1484,130303739068564),(1485,563016481055932472),(1486,945890769034245210116815806546),(1487,1139531116543770772),(1488,27985420365),(1489,13208332675371313324073),(1490,1787975785941057554),(1491,1121523315305283753),(1492,579413671530262612657850040474),(1493,1148547110146531482),(1494,1144045709810909342),(1495,1058450378587496602),(1496,8781695141206178521257),(1497,1531292598890307604),(1498,1139547611097522392),(1499,1711436583985127484),(1500,139100771614868),(1501,1540278907021221913),(1502,1441184869865873447),(1503,208922041360492),(1504,8117553799512148492474),(1505,4612172441276031369264),(1506,8486331036854419472534),(1507,131954214576300),(1508,210015244001311),(1509,940872817863730640681400000556),(1510,37782953672049479398031388),(1511,99135717566478937183559705),(1512,195717969240100),(1513,1720444883825385534),(1514,1711436583984922653),(1515,117658147291287),(1516,25502392365),(1517,995415928467865787),(1518,84628017358724685541613588),(1519,103371644043195086847918162),(1520,2804202359321729925138),(1521,851282594758877330),(1522,1139531116745236676),(1523,64382716206256697879199880),(1524,130305551278274),(1525,995399983804268701),(1526,4169315483214023999516),(1527,7896062248093343744146),(1528,963875333819523218),(1529,544997684500004920),(1530,140754468823260),(1531,1153060609002799291),(1532,70125372288515545213763736),(1533,16711622793),(1534,227056533954630),(1535,136904701575337),(1536,130305819607204),(1537,112162736898212),(1538,1950092727538876464),(1539,1630365194897940554),(1540,139100973129898),(1541,1153058407294886057),(1542,1153058409979240617),(1543,837769594638147638),(1544,126458200178887),(1545,120960776315033),(1546,8892402627796626964589),(1547,26297162121900239830269977),(1548,15906439365),(1549,990912328102273171),(1550,14228750533),(1551,68727060791364),(1552,74961407666922430445822099),(1553,1697978020294991980),(1554,1711436585126027341),(1555,195721459228708),(1556,986391685037899923),(1557,954864287079399575),(1558,66528037658660),(1559,70125667485961969869537416),(1560,1540278906819698713),(1561,1121523865061089433),(1562,208915598581789),(1563,14094852773211485650975),(1564,1697925783156621341),(1565,1080995317913796767),(1566,572019282264178729),(1567,572017632728301606),(1568,572017632728244265),(1569,1747458785142210588),(1570,25233924137),(1571,94569275646117),(1572,12348530725),(1573,1711563583819587691),(1574,25636626463),(1575,37781809897339770271678492),(1576,544986138151632973),(1577,9187564043225441697945),(1578,11073953900),(1579,1720571878760570927),(1580,954864287280816280),(1581,855785096552456355),(1582,117110606168217),(1583,103912238424172),(1584,990909029500002451),(1585,139104060407995),(1586,11476992165),(1587,117109331099801),(1588,69521056876091378421235864),(1589,118209782268057),(1590,1148520721666203814),(1591,1878051627987542084),(1592,8855513644349823500479),(1593,1153061708111470767),(1594,5050889501158213557734320394002586),(1595,855785096552505513),(1596,119860995530845),(1597,196828017311814),(1598,1697995613688774748),(1599,1657386792662163497),(1600,138553297895597),(1601,563009333223899186),(1602,4058770141606545367113),(1603,1144042960427745383),(1604,69827377725499),(1605,1135035761441054812),(1606,109414797284651491606233195),(1607,572025879401300023),(1608,1896066026497024068),(1609,138552223965370),(1610,1477242805352472646),(1611,10773362440047520178213),(1612,229256563925051),(1613,140201558532279),(1614,563016481055924280),(1615,103366375350441),(1616,963877533245440151),(1617,64685132308770366667554967),(1618,69823399110542519071654035),(1619,140754468823259),(1620,71939794188730202729169068),(1621,23891517517),(1622,1711496509650772060),(1623,572019281995743270),(1624,1121496923804844179),(1625,819742003801809045),(1626,130304477339796),(1627,1135028614817333413),(1628,70730646904592900950057044),(1629,126456052383783),(1630,1153061707843330238),(1631,109413622022295),(1632,102263105232988),(1633,130306423758996),(1634,77380661222659848177696918),(1635,140202431070382),(1636,130304745775252),(1637,140754468315284),(1638,15503474834),(1639,9298154425777735008409),(1640,9335106464020858314938),(1641,972894628306198681),(1642,1139543212514050236),(1643,118211795779737),(1644,121510733455532),(1645,9335137999664885350570),(1646,1720514712544706622),(1647,130307832791211),(1648,1085494517682479270),(1649,132507192090782),(1650,196279737876572),(1651,1144042955796766823),(1652,264946674347497482404600463388),(1653,139101912670395),(1654,65893504672012992762839186),(1655,1153061707843092655),(1656,140754468872412),(1657,103366442426531),(1658,140754468831445),(1659,1148554810352115913),(1660,140754468872405),(1661,1121513418693992617),(1662,28186763326),(1663,1040432681274646678),(1664,9335133493865227976861),(1665,1148544910922014895),(1666,64079857598088279416283282),(1667,14020660531781639405628),(1668,104465886994601),(1669,4612194985665668538409),(1670,127006345191593),(1671,77380144857964063808143528),(1672,132507192058014),(1673,9445818463005819003055),(1674,127008022913175),(1675,1040449725718405303),(1676,113262516986039),(1677,1040449724174753967),(1678,990909029164458135),(1679,563012082740985903),(1680,855784546259771542),(1681,1148557009375183023),(1682,128655411134623),(1683,140204713058517),(1684,981888635099136155),(1685,846777896626626708),(1686,1139528917520294041),(1687,1022564164927593287154443501596),(1688,1053963273782206618),(1689,1612347497383321641),(1690,508965587268436018),(1691,102815747006615),(1692,120960574890137),(1693,14832697541),(1694,9408893440865653530778),(1695,3080440),(1696,628944270603760678959393521777),(1697,103366375317668),(1698,208922913775708),(1699,7748766872050261587590893558546460),(1700,1860115304400543806),(1701,75263454609335058303254674),(1702,120960776315037),(1703,963886880972759098),(1704,1080981572541087827),(1705,14832402589),(1706,66196510899174945984979108),(1707,1135039063197163588),(1708,1612358492499927119),(1709,106663500800151),(1710,139104932995291),(1711,1135024768069632083),(1712,139651869827258),(1713,12214296627),(1714,139650191056955),(1715,1121525515268055208),(1716,206720401080441),(1717,13577366650333441122352),(1718,1720507014486941758),(1719,990910679573086370),(1720,4612194985665601437744),(1721,138554573144173),(1722,5111761502069724842976655652880508),(1723,13825990830),(1724,1135043461647253572),(1725,1148544913002389679),(1726,208924121595996),(1727,208924121464892),(1728,13208377722364716572713),(1729,12348334101),(1730,986394983572717723),(1731,8117553791814291906722),(1732,1058466322579832990),(1733,103365435662484),(1734,74962256307206961366515768),(1735,1085496715363328169),(1736,623982233359703355643091165332),(1737,4685954936512707018802),(1738,8486470648993630453907),(1739,9298212981914779746415),(1740,9187433415193459392658),(1741,968380584794800279),(1742,8633923006041897058458),(1743,1148549312391266462),(1744,117111008805013),(1745,9150575970139999109316),(1746,13208949749344904855720),(1747,8117553783566612283539),(1748,1616862092395864126),(1749,8707921659766834151599),(1750,138546586026044),(1751,231459412131899),(1752,309517956997875109001481650194),(1753,140202430947515),(1754,138546586157148),(1755,72846488553450519318053022),(1756,8707723493685574607012),(1758,11879686292),(1759,1080992568865448047),(1760,1711496513744511068),(1761,136901479956628),(1762,986405430275440794),(1763,1914091971220922406),(1764,14094393464882962882622),(1765,76171477256712379035877500),(1766,1144030867007455301),(1767,23576857594774247088308249),(1768,1053944575909773375),(1769,873798943896707223),(1770,139104060408012),(1771,13135135722857952739382),(1772,62266837902639098355761298),(1773,990912328102264981),(1774,1058464122952671383),(1775,8670942610373790417079),(1776,129206912041109),(1777,117111478845593),(1778,3137899),(1779,120960574849171),(1780,229260523446379),(1781,195721459048525),(1782,71335294317890093301997764),(1783,15771910290),(1784,1058458075168858268),(1785,139654890127590),(1786,1612358492499599401),(1787,208919692550236),(1788,927842139895029918),(1789,8781713157803979710639),(1790,873799494055248023),(1791,1058466322647072955),(1792,1612349146651041871),(1793,8855256902880132390971),(1794,8892389109851255054537),(1795,8670956121173209342123),(1796,116561655308396),(1797,208919692550252),(1798,102816686645417),(1799,11544101029),(1800,274855031287450240997352857623),(1801,15704399981),(1802,15772328085),(1803,8744752106866795282580),(1804,120410953146521),(1805,69827109462123),(1806,8670956106328527184019),(1807,9445872506752915431611),(1808,129207113523396),(1809,140754468692181),(1810,8523382168581989261470),(1811,130304745865389),(1812,106663500783765),(1813,1603391426090852437),(1814,1153060607660613797),(1815,75264118728148310111322264),(1816,414377900465791026),(1817,76169705891854106644635733),(1818,12544632748013685219379),(1819,1121523865060974745),(1820,1121523864993865881),(1821,116558635663509),(1822,4685864852973743955993),(1823,195724143403081),(1824,140754200363191),(1825,69521130654043428822589499),(1826,103366442295443),(1827,14363033683),(1828,1121523864993988761),(1829,231452701057079),(1830,76773504727873170178531353),(1831,128658297151650),(1832,1612349146650828847),(1833,14462756321575989264414),(1834,25637666875),(1835,1148554810352017561),(1836,8634031051746929598548),(1837,9372067503412901912729),(1839,9187537021076378149039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc57bc3071099 0x12f425d88970bb6 0x1da22edcd5d0c5e 0x104c40f8a851b5e) (w 0x62c60a4daf8ffa 0x4e446f81791722 0x11a42248c2b0dd6 0x104c03485050bf2)) (q (w 0x1f6c1ab88f6982b 0xa443fe8413182a 0xfec40e88e91692 0x23a408e803307e2) (w 0x35742638a371b5e 0x1a4c3bf45db8bb6 0x30563d8841311ef 0x30ae3fe88fd08d2))) (q (q (w 0x380a5b1cb630f29 0xd5c3ed4c2b9856 0x1ff42098d63142a 0xca50ac81d1856) (w 0x38d2615c62518ee 0x231446f86f5137e 0x34246b38a82937f 0x554497875b1396)) (q (w 0xcc40c83071692 0x176c50a84bd0976 0x21846b3882e9507 0x1a422486ef10ee) (w 0x34245a488e902aa 0xcc41a8413060e 0x176c50a8a83100e 0x218250ac4bd0976)))) (q (q (q (w 0x142c2fa4a8390f6 0x235c3ed8d638536 0x329c11f888901d2 0x17ec23987b11032) (w 0x270c51040e98ffa 0x31a47168dc30c2a 0x235e65382910e16 0xcc46b83071a11)) (q (w 0x285431580e90c56 0x3a62ed84bb097a 0x2be41b80af0619 0x390c11f8e5b0d09) (w 0x3a4057881f0f62 0x9e2057c7ed0bb6 0x1ec43cc8cbb047e 0x1fb407480af103e))) (q (q (w 0x390c72d85c8815f 0x1da435288d30f2a 0x202440187ad061a 0x1fb42ed80e9015e) (w 0x207c1748cae815f 0x28dc40c8b4902aa 0x2bc2ed80e9098e 0x1cda057c7c70fda)) (q (w 0x2bc40a40e98096 0x218c33a40af9036 0x37f213cc62d0ab2 0x34241378b0909a6) (w 0x6a4106817c861b 0x8fc55245c9835a 0x1a16365886a8bb7 0x17e246bc93d1309))))) (q (q (q (q (w 0x9d249ec4690a0a 0x184a50ac26f18ea 0x128c2528ceb1212 0x38da510c63117ee) (w 0x2eaa552c4690a16 0x1842584c75101a2 0x8942dc464f8c9e 0x329e1ac84e698eb)) (q (w 0x732526ca4d17ed 0x2c244354daf96ca 0x1c4638889b69b77 0xb5c01280c91b39) (w 0x318c2a985229c6b 0x3874006452390c6 0x30a2291c2d90a46 0x7ce632815303e6))) (q (q (w 0x134c26a85231be5 0x2bc6dd85dd015e 0x1ec0244e1d8bba 0x2a24024407b80aa) (w 0x9345314e3781a2 0x390e068807b1c6e 0x26a4371875b1afd 0x1e8c62087ba9aff)) (q (w 0x24da72dc827107a 0x21c47449378826 0x62c5a44e5d85fe 0x197c6db85d10566) (w 0xfc46d38ce30a0e 0x227a6dbce5d0066 0x148406685d10316 0x134c6db8c2904a2)))) (q (q (q (w 0xfc467185070536 0x23a20c5ce5d0066 0x197c066852b0566 0xebc0c58add04a6) (w 0xa6c26980331b4e 0x397a0c5ce5d19c6 0x2bc006818b05fa 0x27a0c5c4d30bba)) (q (w 0xbbc13d88f10cee 0x1fe43d5898f0ef2 0x153c6f684891afe 0x102c1c582c5001e) (w 0x2b742e48c030096 0x1ec7218e3708da 0x34414d85070bf2 0x38746ae818b1bde))) (q (q (w 0x209a007c5dd015e 0x1bac4df807b9c66 0xe4c034841315b2 0x27e126819b0092) (w 0x27c129804b1afd 0x2a1c16285d10fda 0x12244ab865f080e 0xcc6d38dff057a)) (q (w 0x134c0078ce30626 0x37bc068829b0a0e 0x2bc70e8d5d0316 0x1fb2007c4c70bba) (w 0x12c60d84891afe 0x47c58682c50b96 0x194c4d4409f94c6 0x17b403d87370096)))))) (q (q (q (q (q (w 0x174c2e887ed0a0a 0x122432f8237058a 0x369c5b282bd07e2 0x338c06883130066) (w 0x3c6b38def013e 0x38742ee80af1aba 0x2bc26a8dbb098e 0x31946a5400f8bba)) (q (w 0x36741608023003e 0x20544e8881880f7 0xb946a489a0813f 0x131c536881f1812) (w 0x5444318c630a5a 0x2bc16c8add028a 0x1e620c5c00f0bba 0x20640cdc817187a))) (q (q (w 0x101e45d8dc88717 0x21c420389fd1061 0x20644d486df0dca 0x1fc461e8792880f) (w 0x101a329c7f30ff2 0x12240a28dc30096 0x194c0a981f518c6 0x36646328c0905ca)) (q (w 0x270c16c807b0192 0x3c0c585dd015e 0xb0203dc18b013e 0x1ec6f9418b849a) (w 0x101e6df8c7a80f7 0x2bc16c82910ec9 0x2ccc04f807b0bba 0x1ec2ee80af05b2)))) (q (q (q (w 0x1e9467389d280f7 0x19de41488370f7a 0x366203dc07b1be5 0x218c71681eb1852) (w 0x18ac3098615061e 0x12ec2e048f185b2 0xc0447482c31a6e 0x35522e0c5dd015e)) (q (w 0x34242e081cd03ce 0x17062ee80af0602 0x271c4abc2430c85 0x1c4c19a866d0cba) (w 0x125c4cd875b0452 0x20742ff855d0faa 0x206440b85650f62 0x1f56209817f102a))) (q (q (w 0x263e15b8e4f090d 0x90419a869b03a5 0x307c446855d0486 0x205c3d8881d1906) (w 0xedc3ea88191112 0xa8c23982c505ae 0x2bc03d88f11ae6 0x74e209800f0bba)) (q (w 0x4a444a891f0fb5 0x8406780951c76 0x9440a88e351b3a 0x1ec2e081d315ba) (w 0xa6c00785dd015e 0xc0462d45c18826 0x170459981d30d37 0x1774057829b0fda))))) (q (q (q (q (w 0x371c40b41d380f6 0x205420984490dde 0x31b40aa800f1032 0xc0447480690522) (w 0x17062ee80af00f6 0x1f563d889d30f31 0x23c46b988151112 0x3c2ee80af00f6)) (q (w 0x170640c85c103a6 0x1eac39683010cc5 0x1e4c2b289d3136e 0x1fbc3f987f10fee) (w 0x23c46b981d30b82 0x1774057847300f6 0x14d440e407b801e 0x2d4444f41d3902e))) (q (q (w 0x102c1c9818f1692 0x3471a833f0656 0x270c512814d02a2 0x15dc64287db127a) (w 0x2bc0e9881f102e 0x303431785070bba 0x3c03d8d5d0536 0x228c1d1433f902a)) (q (w 0x190c18f800c8b83 0x19741cd8c1b1666 0x146c2448495058a 0x17f42ff8c3517b2) (w 0x90c12088df0e3e 0x14d430f8d930ece 0x1ec440e82ef0aee 0x1774057881f102e)))) (q (q (q (w 0x3574007833f0826 0x225a19fc81500f6 0xcfc3f6488d8c5e 0x291a19fc07b111a) (w 0x20746f488958ece 0x2054148881f102e 0x23c603d8d5d001e 0x268641e8d971cb5)) (q (w 0x23c44fecc871029 0x2bc342833f001e 0x2e92007c07b0bba 0x1ee21482430482) (w 0x30fa007c00f0ff9 0x280c22a433f85ca 0x23c62308085096a 0x183467583ad1835))) (q (q (w 0x2a1e70f864e94db 0x29b425a8e070581 0x29b6543875101a2 0xa5c56384b51a31) (w 0x3c5368df2950f 0x2c3610881aa94db 0x8ec6e48a470711 0x6f416043899b92)) (q (w 0x2cce43184830c1a 0x14b41c4899d0ed1 0x5140a8886318c6 0x23c440f82d915ba) (w 0x3c14f8e490a16 0x31043ce48f194da 0x31fc3cd499d9042 0x2a1c04f479b9046))))))) (q (q (q (q (q (q (w 0x267a478c00f11e2 0xbf463b4b519b52 0x30fe14a8b0f174b 0x182c6464c77801e) (w 0x50c4c74c7b8a5a 0x186416d823d043e 0x18743b3871f18f6 0x11545998269102e)) (q (w 0x144450185f30bf2 0x3c58782fd096a 0x84c604423d9b7e 0x30ba134c2fd04da) (w 0x9d24c7c3950652 0x3072501ca970282 0x193c1eb839107b6 0x8f4134898f0bda))) (q (q (w 0x3c58784b5002a 0x2d640a28e2e847b 0x20a441b87a519ce 0xbf45018453047a) (w 0x12bc0078c77161e 0x101a11ec8f114da 0x207c1c487691396 0x139c3cd882084d3)) (q (w 0x1da43b589cb0e62 0x9a2203cdbf0712 0x12e40478455069e 0x29b400788f1047a) (w 0x205c1778b50847b 0x1fb4715881884d3 0xce45ae44af902e 0x20643cc87db102e)))) (q (q (q (w 0x370c71d82bc8c9f 0x193c32982e505b2 0x117440f8461187e 0x29b400789c3047a) (w 0x194e38484ae8c9f 0x11741c4879b8ed2 0x8f440f864f001e 0x8f66f98a6d1386)) (q (w 0x139c1a784d31bbd 0x15b430e87691396 0x3c40f8819102a 0x11446fc82708713) (w 0x12e425a82950712 0x2e021c4cd67001e 0xda440b464f852a 0x5c40f88151032))) (q (q (w 0x23c6196848686d3 0xd3c22a808506d1 0x14343b489cb09ce 0x3c40f8dbf102a) (w 0x23a2286c2950712 0x23364668a038dce 0x3c286846106d1 0x193a1b4c2950712)) (q (w 0xda6007836908ba 0x241a1c4ca03113d 0x31a46ca8dc3027a 0xda470c84618522) (w 0x150c4fa4369801e 0x58438484dd09b2 0x32bc19c87690bb6 0x1ec43ed8a8505d2))))) (q (q (q (q (w 0x1f1c40a87ed1032 0x8f41b4817f103e 0x8f422e88fc847b 0xa74724423d801e) (w 0xe541e9840e8a1b 0x8f404f45db872e 0x8ec310409f86d2 0x18c4526423d9492)) (q (w 0x1c2444c87da86d3 0x62a327c93b0ed2 0xcc0688049038e 0x12d425c8451001a) (w 0x5c26a84d30b92 0x1d5445d823c9133 0xb1440e89078b5e 0x38d4010806704a2))) (q (q (w 0x270c5128151029a 0x230c14d8e391132 0x141c1b4800f18ee 0x230a1b4c81f013e) (w 0x27c283836908ba 0x38ec0c54369801e 0xa446348dc318ca 0x38a439b418b950e)) (q (w 0xa744fe84d509a6 0x226600783690316 0xb5c2a783ad0a55 0xcc2b181c71852) (w 0x2f824face5b001a 0x1b3c4c88af3179e 0x1da40c287090cf6 0x24ec0088339006a)))) (q (q (q (w 0x1dfc65d8799001a 0x1f6c40a87590f62 0x12e44fa881f0fda 0x288426a84d3096a) (w 0x3c1b4818b013e 0x2b1440a41859132 0x173410882369133 0x272c44c45d78bae)) (q (w 0xda40c5823d0ed2 0x61640f8185001e 0x117404f85051251 0xb020c5c00f030a) (w 0x124124823d9582 0x34425c8cbf0066 0x8f244cc4d5001a 0x20c24facd990192))) (q (q (w 0x2b6c19789071336 0x27d416282d70816 0x135c25c8033027a 0xd7c44c89c31342) (w 0x2fec14e898f06c2 0xda451085f90316 0x614282800f08ba 0x141c71c4185813e)) (q (w 0x230c22888cc8317 0x12e46b383698a0e 0x2266007809f096a 0x237c0f480b10fb5) (w 0x2c63b487670e12 0x2c4466c8d1103d 0xe2422885f90a0a 0x226470c8c69028a)))))) (q (q (q (q (q (w 0x12e425a829106d2 0x27c6ae800f030a 0x51432787b08163 0x1fb400b84d50b92) (w 0xda40fc876686d3 0xa6c22e881f14f6 0x61428388c30316 0x2c404f8d5d001e)) (q (w 0x1ec44698798813f 0x7e6352818b8f8e 0x205440f8a7b0ed2 0x27e0c280b1013e) (w 0x2c6119816b0355 0x27a0c2c45d1701 0x1e12007c00f096e 0xaea04fc781132e))) (q (q (w 0x7be11b81e503de 0x87a1b4ca4b0c41 0x30f441745c9835e 0x193e41e88350f46) (w 0x2e9204fc09f0f11 0x23460198899852a 0x1d6c4db89f30f39 0x384c40c49078e5e)) (q (w 0x268614a8a3e932f 0x1fc24facaeb103d 0x14bc40c4a038ace 0x29265a1800e944b) (w 0x292e28d8de50c3d 0xb022d5c21d0b55 0x9941274a4d8382 0xbbc3274a6d89ee)))) (q (q (q (w 0x1fca327c83d0f76 0x2cb43f34a039406 0x1fe441b88310fcf 0x1d5438488bb12c2) (w 0x36bc1614a878eb6 0x193c54385fe952f 0x2a1e49d87b08c9f 0xb02560c2ef0f75)) (q (w 0xb454b4ac598ca 0x2c3e493800c95b7 0x249a55ccab9042e 0x13dc0068b338426) (w 0x13da55ccab90066 0x16ae55c86e70b56 0x17d431a860d14d9 0xc4c0b7826503e6))) (q (q (w 0x13dc0688da7152e 0x16ac01883fb001a 0x3c26684d1099e 0x12412485f88b57) (w 0x114c227823d14db 0x3401984cb01a2 0x134426785ab07f2 0x35cc32745ab801e)) (q (w 0x2ae61898a968c9f 0x140426682d90c9d 0x8f4162800f09fe 0x34426684d11572) (w 0x193e00785ab1686 0x2d0c28084f11961 0x16ae2d5864f001e 0x11542fc80a70029))))) (q (q (q (q (w 0x29e1b2845d131e 0x114e229844f14d9 0x114c27b86e71665 0xc42cb84c7047a) (w 0x13445a180d11572 0x16ac00784f9099a 0x165e32f85d088a7 0x32040b782371752)) (q (w 0x3446d384f7152e 0x341fc83f107f6 0x3292327c4cb098e 0x12d45a1803305fa) (w 0x133426884cf0c9e 0x16ac510800f09f2 0x47c56d445388a6 0x133422985ab819e))) (q (q (w 0x103a229c00f09a2 0x3334007464f87aa 0x283650687da9443 0x1224536c9a90ff9) (w 0x1c8428f839b1836 0x26143ad875d0dc6 0x12c390c817103a 0x35cc06880930092)) (q (w 0x2cce14e87029573 0xd9c5998ab90fd9 0x18ac0d7821309ee 0x2c2467782c5124e) (w 0xcc11e85a30606 0x1344510800901a2 0x114c25d84b7001e 0x1fb46b987209573)))) (q (q (q (w 0x17b40d782530096 0x33bc16289270c56 0x7cc11e83031612 0x134451080d10066) (w 0x12dc25d8ab90a02 0x340a0d7c453001e 0x12ec01981f38522 0x6be229800f035e)) (q (w 0x114c0d786cb10d1 0x1c861828ada835f 0x6be22984bd035d 0x262a434cd050e6d) (w 0x57c13f80730e36 0x156c02d471b86ae 0x35d470188149317 0x34f421f4a05940a))) (q (q (w 0x118c28585f29443 0xcbc4cd88169573 0xb1416b848507be 0x2f6c15d82c30ab6) (w 0x2d662088a051aea 0x16c1c8864f086d 0x156c5ac84630bb6 0x23c2327cc11002a)) (q (w 0x54400680d319b2 0xb414d81a7027a 0x285c16b40d3802e 0xaec16184851356) (w 0x193c20880d317b6 0x388c2ad84b717de 0x86c10882171386 0x193c55c802d043a)))))))) (q (q (q (q (q (q (q (w 0x270c71184b717de 0xb410e821b042e 0x2c7c4c5843c834f 0x119c4a042118be6) (w 0x28120d3c1a7043b 0x36e466c40d381a6 0x84415882490496 0x156c06984630bee)) (q (w 0xc1c10789c3110e 0x12dc373821d0606 0x34e01681a70c52 0x209a0d3cc1900b5) (w 0x62c40a42119166 0x8763ad86a50317 0x341da8c930ec9 0x10fc6ed85f1065a))) (q (q (w 0x8746e0424b886e 0x270c0d3824b0912 0x8764e685070422 0x24120fcc1f90eb5) (w 0x12dc426820f043a 0x33dc5178af70b36 0x12f418540d381a6 0x34c663421d8c52)) (q (w 0x1c6c2ec831481a7 0xc5614d8e0c8497 0x34a1dac467170d 0x92c3ba40d38976) (w 0x1f0c3d3878f0f7e 0x84440a81f91722 0x336460c843708ce 0x83c580852d0aa2)))) (q (q (q (w 0x12ec4e6821d042a 0x33dc2c68629096e 0x12f425d8a2701a6 0x1a14069858d0c52) (w 0x141c07b890483f3 0x33dc2c684bd03f2 0x2e6207bc0d30976 0x1204218852b03ea)) (q (w 0x379c00641f999b2 0x14aa10ec4d30423 0x874208cb271832 0x189c185821503f2) (w 0x17cc0fcc4d5097a 0x154607b80d30a22 0xe4432f81f51259 0x1204207852b1822))) (q (q (w 0x3682327ccd9093a 0x193c21b843b0652 0x12f4313830b042a 0x3dc0fe855108c6) (w 0x367a07bc0d309aa 0x193e31484bb097a 0x15445fd8aaf0029 0x12dc069864f01ee)) (q (w 0x21aa07bc0d31b76 0x34c07b855198e6 0x7e46cf862881ef 0xa6c2fb84bb097a) (w 0x3de07b80d31ac6 0x34a0fcc53f1031 0x154407b464f9b76 0x23f2069c0d30c9e))))) (q (q (q (q (w 0x1c5c4c640f788c6 0xb2c3ab86a28aa3 0x1f1c3bf898d0c9f 0x2a3a342c7fd0f62) (w 0x1d6c46f86ed088a 0x20740fc8684888b 0x34c25b862f0c56 0x210402d85f88e2f)) (q (w 0xa7470b8467053a 0x1c6e2338c1300c6 0x86c58647178e2e 0x92c3cf421b8066) (w 0x1e143db88030fc2 0x92c3ce47579046 0x1e0c3da88010fbe 0x1dd42b287d48eeb))) (q (q (w 0x18ac40a8d730eae 0x1c5c6dd80d30c5e 0x293c6f487128eaf 0x20643fe87db102e) (w 0x34c31787570536 0x69c21b4775902a 0xa6c66c82390bd6 0x2c2426a817d062a)) (q (w 0x18bc00b87570eea 0x5f638d871701a6 0x237c59d848912d9 0x9045b847579216) (w 0x34cc275824305da 0x1a8c389826104c6 0x1e7c039815f0eae 0x1e143db88031056)))) (q (q (q (w 0x1dd63ac8d731046 0x15943ab872d136d 0x274a3c1c78d0f6a 0x118c3c187991112) (w 0x118c07b8775102a 0x18ac6dd871b1ae6 0x5f438b80d30c5e 0x34c315881d096e)) (q (w 0x227c5a5826c82fb 0x29d45e247178522 0x1dd40b5886a8eeb 0xa444e187170282) (w 0x12f4615416b82fa 0x2a0440b47178976 0x17e438b85108eeb 0x5f40b58467052e))) (q (q (w 0x359a3c1c0d30c5e 0x1e0c0be80d30e2e 0x5aa069c17d0522 0x34c67d8d670e36) (w 0x2da42ed40d382fa 0x34e25b80d282d7 0x9bc6818bd7152d 0x9c20bec30109a2)) (q (w 0xe2238bc04309e2 0x1c5c25d84bd14ea 0xe2606985f9087a 0x17ac019830719dd) (w 0xca38bc4bd0976 0x1c5c2fa8625166a 0x1c6c1c484bb097a 0x2c7c4c5438981a6)))))) (q (q (q (q (q (w 0x9ba3c1c5470bf2 0x2f5c38b85f50c4a 0x28643c1842f1a62 0x34c38d817d0712) (w 0xe26183873c82fb 0x133c50e849d1b0d 0x2c9c06984d10e2f 0x1334148817c8e7b)) (q (w 0x1ce45a1417d81a6 0x13dc2678b968e73 0x188c019816d0f07 0x1e362808ba70bea) (w 0x1ce23c7c62517b5 0x34c25d84bd0f1a 0x35cc342881c8f1b 0x1e7e3178abc8d0b))) (q (q (w 0xb023dac4cf06cd 0x1f561a682d503ce 0x20ae0e585a310d5 0x12f425d80d30bde) (w 0x1e3c6d98cbc9167 0x34c3c688b3086e 0x134402e8ccc8f1f 0x23c621e80d31167)) (q (w 0x1e0a496c0571999 0x18a425e830b0432 0x17bc44386848617 0x1e3c3c6817d08ce) (w 0xc2c514468591e2 0x1e0e31784f90b26 0x5f4069878f0d0a 0x1e3e24e8a1c8d0b)))) (q (q (q (w 0x17b402d8b6b0ab5 0x1344593871691e3 0x1cf639e86848e2f 0x17bc01985a30615) (w 0x12ec25e878f1782 0x1cf4593817d01a6 0x1e0c3c6868511e2 0x5f60be80d30e7a)) (q (w 0x5f2185c4cd01a5 0x5f625b80d3099a 0x3445ed8d31086d 0x13fc2f98625199a) (w 0x34c268817d08c6 0x2fec1cc430b8616 0x118c21b849d081e 0x1245998a888733))) (q (q (w 0x286421d84831252 0x118c27f87250732 0x12ec1cc83411682 0x13fc67b830b0e4a) (w 0x34c266817d01a6 0x18e441540d3896e 0x10fa0bec4bb097a 0x5f424f84d1125a)) (q (w 0x5f2185c0d308e2 0xc2c5f2417d81a6 0x165c15f417d82fa 0x120c0de8231081a) (w 0x20e215fccd9093a 0x11c2185c82d0a6a 0xe6621f8437125a 0x72c0198625057e))))) (q (q (q (q (w 0x12f4268817d0b26 0x5f638b80d30976 0x10da0e5c49f0c71 0x34451085979842) (w 0x33bc0e584cf001a 0xcc06984d10606 0x5f40d384bd0976 0x170c02d8da28397)) (q (w 0x72c43580d3145e 0xc0c5ed417d82fa 0x5f60be886b0397 0x5f2342c05d0fa9) (w 0x308421f417d899a 0x133c0d382b1001a 0xac6268817d01a6 0x127c6b98db51035))) (q (q (w 0x34c15887178912 0x1e0e46387b08e7b 0x36342f4874310b6 0x2de405682771036) (w 0x6404a832f018e 0x5b40ba8b9f1442 0x3427b805702aa 0xd9c39e84d10b46)) (q (w 0x334423884bb099e 0xa0a04ac0d302fa 0x168c04a84f70dce 0x12f4267836710d6) (w 0x25639e80d30976 0x168c0b687b509ed 0x34c38b80948e7b 0x1e3631689cc812b)))) (q (q (q (w 0x1e3e2448c7d1a7d 0x1e34069817d0562 0xf4c2e842b1812a 0x8341cc834717d2) (w 0x1344267836709ee 0x164c158803301a6 0x1e3c04a84bd0976 0x2543c680d302fa)) (q (w 0x20d4603882e812b 0x29e4447898282fb 0x5f646f871f02fa 0x25625b84cd0129) (w 0x30220cfc0d3033d 0x67c19484d7038a 0x83604a8db310d6 0x8346b989710865))) (q (q (w 0x135c0e282bb058a 0x21ac0cf832f0652 0x1c5c06980951b66 0x340453f420d81a6) (w 0x35e4158c9c317c6 0x34c0cf832f1a62 0x1c5c10684bd012a 0xb34413420d81a6)) (q (w 0x71444182ba86cf 0x2e8c3ce43998066 0x1c5e41088010fbe 0x24c458e8e1109d5) (w 0x20bc3dd8357114e 0x1e3e41388070fca 0x1e3c33187171bad 0x24d443b87451216))))))) (q (q (q (q (q (q (w 0x1c5e2ef874b0e86 0x376413a828f14e9 0xf4c2e882330e2e 0x135c0a0859b0606) (w 0x21ac50e8c190652 0x12dc25e84bb08e6 0x254069807f0f1a 0x270460d832f041a)) (q (w 0x9d43dc4233833e 0x15e4034815510f6 0x286c58e844d09d6 0x198c19786eb0e26) (w 0x209440283571b46 0x20e4416830b0fc6 0x11cc11980330606 0x12ec25b809501a6))) (q (q (w 0x8ce106878d097a 0x24d40a28ab70f1d 0x1d2c3a188ad10ee 0x14d44b8430b8bbe) (w 0x2adc4bb8dd68e2f 0x5141b98b1d07ca 0x1b4442d893517fa 0x1d2c3a188ad1216)) (q (w 0x1f2c2ef83570e8a 0x1c5c41088010fbe 0x286421d84710616 0x12dc04a8da3065e) (w 0x8cc106878d01a6 0x368c19784328617 0xc2c41c87cf0596 0x8343c684b701a6)))) (q (q (q (w 0xc0c15f42338466 0x322c15fc4bb0b36 0x8cc244878d10d6 0x83404a80d300fe) (w 0x87c508875a8617 0x189429681eb0c06 0x24142e887cf0596 0x166c11882bf06ae)) (q (w 0x1f8c4028839104a 0x12f403f830b0066 0x1e340698095096e 0x103466c8489041a) (w 0x83625d8233093a 0x8ce11a81510359 0x10403b83e50c2d 0x2c744b7837317fa))) (q (q (w 0x21dc3688357114e 0x177c3a189350e96 0x9d2020c7b10ffa 0x229c03484eb02aa) (w 0x177c3a5887706ae 0xcbc40a80410ffa 0x1f6c24f8ddb173e 0xafe02b8748846b)) (q (w 0x8d41d88b27173e 0x25425b86251b76 0x11c4399430b841a 0x25406982350616) (w 0x8346dd8625096e 0xc2e147826e846b 0x3e42438b27173d 0x184430a885301de))))) (q (q (q (q (w 0x8d6106849f046a 0x1eca1f2cb090065 0x1f24019836718e6 0x31cc3d444339046) (w 0x1f943df8033059a 0x72402042cd8fc2 0x36ec21982cd065e 0x83425d84bd0c72)) (q (w 0x34c11a84b7012a 0x12246fb881c8083 0x1d1446f8041033e 0x8d41068dbb0bbe) (w 0x67e0318d908083 0x206a0dfc1bf0bbd 0x10fa020c0d30082 0x82c2e841c98b2e))) (q (q (w 0x13540e4800c846b 0x7942e841c989a6 0x120452f840d0a56 0x7962508cd9093a) (w 0x1fc0f284b70391 0x1042c6809501a6 0x8320e4c20d0976 0x1f418542cd89a6)) (q (w 0x25440a440d860e 0x17442428dfa8b2f 0xdcc03483fd0092 0x2ca21fec357114e) (w 0xff43ca8287081a 0x17421d8471033e 0x136429684d5001a 0x163403f81e51b76)))) (q (q (q (w 0x7241978597059a 0x12ec04a80410f1a 0x1b443a2890b041a 0x12dc3a1885b0e96) (w 0x10343ee43fd81a6 0x17421d8471033e 0x7946dd84d5001a 0x724166858d00fe)) (q (w 0x34c04a80410f1a 0x216c10684b70976 0x177c01983fd0e86 0x8d2020c4bb097a) (w 0x2c9c1a3852b07a6 0x34c020881a812b 0x67e2ec82ae8083 0x208c3e483670f65))) (q (q (w 0x16e40ec8c968393 0x1ec440c856510c2 0x254419e86c70d1e 0x1cc43a2890b09b2) (w 0x1dcc2f4874b10ee 0xc7c2678817102a 0x9413a800d076e 0x6f40e2821301a2)) (q (w 0x34e460488ef17ae 0x1094296855b061e 0xc0c25b804106da 0xc0c14141bd98c6) (w 0x10e20dec0d3037a 0x6f401941e588ca 0x2fe20dec4bd0976 0xc1c141420d8a1e)))))) (q (q (q (q (q (w 0xb3628f8800846b 0x1d1438f8a811031 0x28943b985e9102a 0x34e41cd88171686) (w 0xcb6196800c863f 0x376c18f827502e2 0x6f425b8a75087e 0x10471186251a72)) (q (w 0x3426882b0863f 0x10418f83411a62 0x72218fc1bd097a 0x1d1438f88190eea) (w 0x376c1cd8b430bbe 0xc7c6b981bd087e 0xd9e62a82548393 0x72450c8d3117c6))) (q (q (w 0x6f418f8d73097a 0xc1c31c8cc4837b 0x34c53a831f037a 0x34e425e84bb096e) (w 0x2dbc66441bd8082 0x946ab81c99baa 0xcbc1a28d31018e 0x1040de8de700ba)) (q (w 0x6f625e84bb0066 0x127c2448d731b69 0xe6c0be41bd837a 0x11cc21f873b1bb6) (w 0x177c3a286270ac6 0x5f60de86231c46 0x237c0be84891af9 0x388c6b985df0e8a)))) (q (q (q (w 0xe620bec1bd0c46 0x4f4503831f85ae 0x222a1ccc9c3001a 0x27041cc84870912) (w 0x5f41978341068a 0x388c25e84bb0b46 0xcc02081bd0c46 0x34c40d84bd0976)) (q (w 0x6f618189d682fb 0x12f425d83e502f9 0xf961838d208733 0xec41fec74902f9) (w 0x5f46f3843f1bb6 0x277c1fe43998732 0x22ac32f81f509a6 0xcc0be848119b2))) (q (q (w 0xe6625d84bd0732 0xd321fec75102f9 0x197c664440d828a 0x4ac07f88528873) (w 0x127c6ea8b6f18c2 0x2a6a07fc05d0082 0x165e66c84810872 0x7de0fb81f513bd)) (q (w 0x121406380251536 0x165c6308a890092 0xcc2cf80ff046a 0x12ec25e83fd00ba) (w 0xd140be80d3096e 0xa8207fc0410732 0x35a20bec251029a 0x5c413a423598fa))))) (q (q (q (q (w 0x5c410f4399860e 0x19bc6b44171860e 0x84c15d43fd9036 0xff413782750492) (w 0x95c6b443fd8606 0xe6419642579036 0x11cc1fe8ddb04ae 0x29d406980ff0f1a)) (q (w 0x10fc0208de3096e 0x1e1c2a88dc084af 0x1f3c41c88050f72 0x31f45394235846a) (w 0xc1c137832d84ee 0x95c24481cb046a 0x29d406980ff0f1a 0xcc0208de3096e))) (q (q (w 0x281a12bc4bd0976 0x29d41cc8be302fa 0x12dc0698d311a72 0xd04006831f1432) (w 0x12ec25e8041068a 0xe1c5f3823482fb 0x16c2e88b791206 0x8c40dd843902e2)) (q (w 0x5f424484a119b2 0x166c006831f1432 0x12dc07f878d01a6 0xd141a084bd0976) (w 0x12ec019804104ae 0xdfc2e84171897a 0x270c27d81751162 0x12421c82311512)))) (q (q (q (w 0x378c66c8483087a 0x12dc0208de700ba 0x12f40b880330b36 0x1fa0bec0ff0976) (w 0x7ac2e8407f89f6 0x5d427b821f06f2 0x1042cd83071386 0x95e07f8cd90462)) (q (w 0x12240e5832d199d 0x12ec25e80331a72 0x34c07f878d0082 0x8c40fb8a90863f) (w 0x306c5e080c7004a 0x8d20fbc3451a62 0x122425b878d063e 0x27040fb82570396))) (q (q (w 0x12f4019817d0b36 0x3fc03f81710976 0x2d3a0b8c0d30082 0x5bc2d0417d839a) (w 0x7de0638b048397 0x297c01282310b9d 0x336424084ec846b 0x87626a821c84af)) (q (w 0x297c01282311521 0x22b40f08bcc8463 0x237c26c881d0c02 0x206c2f187451216) (w 0x124544830d04ee 0x36c0fb80c7058a 0x3402e843b0462 0x135410e832f0682))))))))) (q (q (q (q (q (q (q (q (w 0x1e3421284730c4a 0x5c407f8e050b1a 0x34e409580d3096e 0x2992063c4bd0082) (w 0x1bec3d040db951a 0x36c3e788250f72 0x13341288dcb058a 0x28b429682210542)) (q (w 0x10ec1c185cd0baa 0x31cc11a80650342 0x16343c68d39018e 0x10407f807f1c0a) (w 0x95c0b88b0901a6 0x12ec019817101fe 0x29b43f64041897a 0x34e59687d6818f))) (q (q (w 0x177c3a2890b095d 0x1f6c47a87fc81b7 0x221207fc8150fda 0x2ec2095c8630906) (w 0x8842e441718a06 0x18e466287ba8343 0x23bc0688b4283ef 0x168c18186290c72)) (q (w 0x8c602087ec8443 0x1bd411f83890f61 0x1a420987450f8e 0x177c3a1893515b2) (w 0x95e3c187c6846b 0x1ff411082350461 0xe42110c81b096e 0x19c05580a907ae)))) (q (q (q (w 0x270c12786190192 0xb64477812b1772 0x2a618184bb0082 0x7dc055c8a31505) (w 0x198c0548069104e 0x12f425d84730606 0x2ac3d340a98442 0x170454040ab8f92)) (q (w 0x91400287b30dae 0x2ac37a8247047e 0x541ca40058e3e 0xf94147850f08de) (w 0x2a4002830704de 0x1d4c0a2832f066a 0x11cc29b852f185a 0x36c3a588771216))) (q (q (w 0x2c5c1a787450826 0x24d43f68ad900d2 0x10425b85df0e86 0x1ff440b88190442) (w 0x2cc2002c81b096e 0x8fc3ed84130a5e 0x7cc3e387fd0f62 0x1f1c60a87fc8153)) (q (w 0x8c40f980a91666 0x10400784b7035e 0x1640c8817000a 0x341a054c4fd0e79) (w 0x12c162894f0672 0x2d0c0688049057a 0x237c49a8ad900d2 0x104c2ef87450e86))))) (q (q (q (q (w 0xc0c69187ed1036 0x12dc3fe8041000a 0x1fc45cd87f68093 0xa1c64e40ab8fea) (w 0x1fc43e087930fee 0xe2439a40db8fea 0x1ff40f48ad900d2 0x1d143a188df126a)) (q (w 0x12406d881b0bbe 0x10425d84b70152 0x306a024c00504f2 0x102c2e8865f07a2) (w 0x249c15e820b05ae 0x2a62cd830301a2 0x9dc13e8d030f55 0x1f043fb82cb0156))) (q (q (w 0x2e4c2ef40d18fea 0x4ae4a681e881b7 0x2c5c3fe40db81b6 0x178c0f9c743126a) (w 0x340c4588277069e 0x34440d80db02ea 0x1fc2688ccd0152 0x12dc00282790092)) (q (w 0xc0c33740498082 0x1444084730bbe 0x9e4002407f9036 0x30d424a8db08153) (w 0x20746fb8b91048a 0x104c37a803f0f8e 0x2b6440b835911be 0x1d0c0f98935102a)))) (q (q (q (w 0x2a43f685df0e8a 0x12dc020807f015e 0x12625b87fd0092 0x13dc482837f12a9) (w 0x13e410c820f1226 0x124007884d0c5e 0x12ec02080050b36 0x2172024c4cd000b)) (q (w 0x177a03fc59f0c5a 0x10744bb40a983e6 0x2dc45fe84470ade 0x97c0b0807500ee) (w 0x1d0c42d8935153a 0x27bc13e823f0bd2 0x9044d340d18f56 0x9f403a807716e2))) (q (q (w 0x1f0c3d384470892 0x2ba03acd4f0f92 0x12dc0028b090152 0x2c443d840db8082) (w 0x24d403a885b102a 0x2c2405785df0e86 0x10425b81fb000a 0x1d606d84b70ffa)) (q (w 0x263a06dc0351bdd 0x3fc147846f002a 0x24d456c806904de 0xf9428785df0e86) (w 0x12ec6088ad900d2 0x1d0c49a8075060e 0x8c458480af0bbe 0x1402084b70092)))))) (q (q (q (q (q (w 0x1403f84b70ffa 0x1fcc06887c080eb 0x25dc3d8407f8fd2 0xd6c1ac87c701a3) (w 0x1d0c0f9885b0ffa 0x31cc219807f0bbe 0x30203fc1fb0c72 0xabc54e8135007a)) (q (w 0x24d432a81d7055a 0x1d3c46f86ad10b6 0x8fc61c87450e86 0xb2c4f7827d0bce) (w 0x1fa43fb87c10f56 0x1d0c42d80d0807b 0x2a41ad83590bbe 0xf43fe87c7102a))) (q (q (w 0x190c391403d8a2e 0x13a44d38587048a 0x9bc13a827702aa 0xc1c28b81fb0c36) (w 0x2b64034839901b6 0x21dc49a835b06b2 0x16c43a5874303e6 0xf411888150f8e)) (q (w 0x12ec25e807f08e6 0x2c2402480af00ea 0x177c02084b7000a 0x1240028b09015e) (w 0x12dc3fe8041096e 0x104266800e807b 0x12f40198005007a 0x133440b40058976)))) (q (q (q (w 0x1061638640807b 0x177c3a285250f8d 0x1f1c17387b08093 0x1fe0db851e80eb) (w 0x2fb2040c0810615 0x2a62dc85b7077e 0x30611485330b71 0x3942068c1e70399)) (q (w 0x1d412f40db8ae2 0x23dc3d841b78f62 0x354c6cc41d78ffa 0x7de4db879883e7) (w 0x1d120fdc5011355 0x283a105c5e10e7e 0x15ac6b5422196aa 0x1e1a118cbed0cca))) (q (q (w 0x16fc30c423584f6 0x7d4012425f92be 0x9e61288c0300ca 0xa742338cd30169) (w 0x10141c940b580ca 0x104c3fd430b86c6 0x140cc430d882a 0xc7e1ee84ac8333)) (q (w 0xcb626280050995 0xc2c2ca83db0ba1 0x474196430b8816 0xc641118dce86b7) (w 0x360c2164223862e 0x2dbc1a2844086c7 0xde65bb80630c1a 0x33d21c1c5010be9))))) (q (q (q (q (w 0x31e440e43878cbe 0x7640c08b468713 0x60626d85b90e52 0xd1a0ecc5411885) (w 0x23c21d8009094e 0x1164047c11d1966 0x116414d85f68723 0xf5e22c892a872b)) (q (w 0x342648d6118b5 0xf6c1a1805b18c6 0xf961c2802480b7 0x288c032805b16de) (w 0x14041eb808b011a 0xe54315850b0bda 0x28ec306838480b7 0xf5c1c8805b0117))) (q (q (w 0x14041ca85ed0a16 0x16c0458ad080b7 0x2b4202dc3950bda 0x34b402d408b8912) (w 0x23608e8cb280b7 0x29ea047c08f08a9 0x230a1c2c6b51176 0x4a202dc45900b6)) (q (w 0x230a07ac0f5021a 0x248c40b410d8a0e 0x4a62b1858b0c3e 0x29c41c8c7691275) (w 0x1ff4039881f05de 0x28a414e82770efe 0xe562fc89290f62 0xf14190824310bd)))) (q (q (q (w 0x21bc5ec898501d6 0x237c49f8a4b02ae 0x1da43b385350d4a 0x162c094861f102e) (w 0x1e6413b83950ac6 0x28a440f82ef1186 0x17e414e877f0ffa 0x2ed440e89290f62)) (q (w 0x55e16586028253 0x29021cacd651539 0xce43f243fd861a 0x2ad46b28ae8880b) (w 0xff418687e8883b 0xaec08b8bac861b 0x303c3dd43fd8582 0x2b94002830c8867))) (q (q (w 0x1ec472587c68873 0x111e40f841d19fa 0x111a237c1d70f8d 0x1bb467e44479c8e) (w 0x120e17784819372 0xc343fe881f0f62 0x2b12242c447035e 0x184c4848d5301e2)) (q (w 0x12de3188bf705b2 0x24ec4278c910ed1 0x1dfc3d887ed1666 0xe2424287fd103e) (w 0x111e22381af096e 0xf2242c5350079 0x213c21444bb92da 0x1b8c05384bd8fda))))))) (q (q (q (q (q (q (w 0x202c20a84bb0eb6 0x13e440e87ed0712 0x100c1f18854898b 0x213c008837506ee) (w 0x56c034889d0fb6 0x1b3c12b81b705f6 0x8fc3bf827b0d4a 0x29ea0adc7b10f8e)) (q (w 0x322424a815b0ed2 0x207426281af0f8e 0x16c440f87990fda 0x56e27c84470a1a) (w 0x213c20a823f166d 0x1ec43f6880b0f8e 0x2ed422e84b71aba 0x100a0dbc44702b6))) (q (q (w 0x19d41c442fb8dba 0xdd624480050c5e 0xdd40ad863119e1 0xf4c50e415b8912) (w 0x122421f43778bae 0x36f41f9440382b6 0x100c60c83770046 0x118c27c85f50492)) (q (w 0x17bc39c437782b6 0x8421bbc15b06ee 0x13440a98023068e 0x56c23184cf0912) (w 0xfce52985a68423 0x844201c9df1685 0x288a108c15b06ee 0x13e409484cf04e6)))) (q (q (q (w 0x4a6244815b0422 0x14405841b0dd1 0x846376839082b7 0x84449d89cf07e5) (w 0x1ec440f877f0ffa 0x7a2108c129111a 0x8fc72384cd16fa 0xe240d787c70f62)) (q (w 0x844233829b130e 0x207427c81291186 0x846094829b130e 0x4a414d89871039) (w 0x22ec53b881e84e7 0x13340f443778eaa 0x6bc3e3827306ee 0x84422c83890f62))) (q (q (w 0xa6c44688c3130e 0xd6a094c4f90252 0x33fc243845107ee 0x8460048a7483d3) (w 0x2d2447481731bfa 0x9ce14884c7146e 0xdde39b804310d1 0x114425c8e2504e1)) (q (w 0x122408081e904e6 0x6bc3cf84f91252 0x4a414889870712 0x23a40ba8a368203) (w 0xe240d7829104e2 0x2964948dc3014a 0x33fc0f480471685 0x12241c48101014a))))) (q (q (q (q (w 0x261c3cf84f91252 0x1132052c1290522 0x4064038cdd1152 0x40440b88d71555) (w 0xb0427b82c5069e 0x11c18881cd1a22 0x46c2668b4300d2 0x2c4119816905ca)) (q (w 0x1e7c686816f19fe 0x13e44948459130e 0x4066298725002e 0x1ce40948291014a) (w 0x2960948291014a 0x1ec43bf898d0f8d 0x1ce20b4c7fd0253 0x162c53841018202))) (q (q (w 0x24ec29a8769102e 0xbbc039827b191e 0x207c3bf881d0ffa 0x314c22c81010f62) (w 0x151c4c3879f014a 0x391c241410189f2 0x8ce221881f0efe 0x1cda188c0a50975)) (q (w 0x2b640258069122a 0x1d6c37186ed018e 0x1ec43f684d10622 0x1e7c0528233103a) (w 0x8ce22189870202 0x17f430383bd1795 0x1d6c405862108ee 0x6bc45d86bd11e6)))) (q (q (q (w 0x26c43e386df0dc6 0x1fb4723884f1912 0x1baa188c443103e 0x2ccc188439198de) (w 0x2943cf81010466 0x11dc28c84d88623 0x1334408882f0c3a 0x21c454287d1035e)) (q (w 0x1b7c37288bb0d7a 0x20f46af84051362 0x8cc59983110fee 0x4043cf80a50886) (w 0x247425e4233930e 0x202c40b841512da 0x40405281af099a 0x207440f89591982))) (q (q (w 0x261c2a3879f014a 0x40608087ed0466 0x12ea020c2c90081 0xa4405287b10cae) (w 0x7c25842338202 0x205c4278a7c8623 0x1ff44ac84cd159e 0x1d6c3aa870902b6)) (q (w 0x1dfc25d862f1452 0x13e4119881f0f62 0x40414e8291014a 0x8ce1ec84b082b7) (w 0x7521dec511159d 0xec37a40398072 0xf1c324867300a2 0x17f421481e301ce)))))) (q (q (q (q (q (w 0x237c4628415176e 0x179443e8c268077 0xe7c2bc851a81cf 0x8f42908cde87e7) (w 0xb5c1a685a50582 0x113668a8914888f 0xa7405a80630105 0xa440db408388b2)) (q (w 0x1872052c101014a 0x2042083c335020e 0x13aa0dbc405164a 0xf64511440590f6) (w 0x141c31a4483887a 0xa6c08044bb8bf2 0x12ee25d85f6898b 0x2a7a265c0230bad))) (q (q (w 0x10144fc44ed9416 0x1016452841b06ae 0x8c2286ca6b0de9 0x3ac29789b70ad2) (w 0x184a118c98512da 0x2a642ed451985be 0x14d61b284ff0a67 0x33b4604453788b2)) (q (w 0xb0417f80d48a83 0x7322a3c2d91812 0x319444c855189a6 0x151c0f3813b001a) (w 0x93c5ba81af00aa 0xb6414e825100be 0x15e6315881e8a8f 0xaf22a0c2d90a81)))) (q (q (q (w 0x162e06a823d0626 0x151c2c5802d0aa1 0x4ec00681e70c56 0x2dd40d7805f0a82) (w 0xa741288055049e 0xf7430a454785b2 0x79c01285470c26 0x6bc02f80550a82)) (q (w 0xa745ba824f04a2 0x4ec559405585b2 0x28ec01281f301f6 0x18541ee8acb03d6) (w 0x2aca2a3c2d90c26 0x332a2a8c01f01f6 0x2b5c0128b5f008a 0x18541ee80070aa2))) (q (q (w 0x114a2c5c2d90c26 0x151c0028595893e 0x151e16c86150b16 0x79c2a880671565) (w 0x27f20f9c1f30276 0x93c0068291099e 0xc540e181e70382 0x165456581f31476)) (q (w 0x151c315805505b2 0xd3c20386768383 0x28740188b430bb6 0x17bc0678be50626) (w 0x150400a82910bda 0xc5413c8c090582 0x8c00f855503d6 0x18c4315805505b2))))) (q (q (q (q (w 0x704631852d0a8e 0x10ec1ed85a483e7 0x101e16085ef086e 0x37243b489cb1265) (w 0x133c0aa881f1b7e 0xc4c3b2800d16a6 0x154c1ed8ad1098e 0x45c203825104f2)) (q (w 0xb6460482c105ca 0x318c318862b00aa 0x101e2a381f30382 0x154c0e682130355) (w 0x9e400b813b18ca 0x17bc2f58463049e 0x18c4359805505b2 0x353442942798a8e))) (q (q (w 0x157c1ed8436898f 0x151c6318631098e 0x704631840704f2 0x7d470741f383e6) (w 0x8400f844684f3 0xb6414d82791b32 0xf6e0f981c118c6 0x38ec18785210581)) (q (w 0x7cc1ed825100ce 0x15416c81c118c6 0x60a033c5470c62 0x5140e0c22b050a) (w 0xa4448a824f0f32 0x11244dc80690f62 0x18843b486950dda 0xc343bf8819102a)))) (q (q (q (w 0xecc295838a83e7 0xff406583130062 0x8c0fa81e70faa 0x944559829b0522) (w 0x24003805d13be 0x1dfc24087b08717 0x5540f943db861a 0xf6c148825116a6)) (q (w 0x68c55941f38716 0x1c16c88ef008a 0x148c4e0438b80ce 0x114c2ca8c1b1bce) (w 0x2400385470c56 0x7cc40f43db80ce 0x15416c838b05ca 0x18ac1ed80670c62))) (q (q (w 0xa4412841f38a8e 0x7ce0f987fc87fb 0x370c18980310991 0x18ac02e805b023e) (w 0xe2c03383db0a8e 0x7c25681c8880f 0x1c16c8ab30046 0x318a0e4c3db00ce)) (q (w 0x111e01181eb095a 0x111c6ce84cd1029 0x72471d80590582 0x1c02a82d9080e) (w 0x1660f9806707b6 0xb046ce801f088d 0x105448f41f385b2 0x230c40587ed12b6)))))))) (q (q (q (q (q (q (w 0x227c6b3824f0322 0x138c26184430522 0x10c0038e3b03e6 0x19c1ed80590392) (w 0xb6402a85470c56 0x10c53183128087 0xb640e48e3b047a 0xe2c2a3862b00aa)) (q (w 0x15601883128087 0x1a141a380cb02d6 0x17b42f78023087a 0x944559829117f6) (w 0xe2c021805d080e 0x1c004805909c6 0x151c315863100ce 0x350441b404385b2))) (q (q (w 0x7f41fd862880b3 0x5ae72c87f280cf 0x64630e82090c41 0x2144e4811301e5) (w 0x1af43aa40858026 0xc240e5803281e7 0x24e43104113860e 0x18844548a9e8393)) (q (w 0x7ce1478ac68397 0x8263e1823f0f59 0x13041b281710065 0x26343c0438b897e) (w 0x2efa203c7c90f66 0x12343fc444793c6 0x30e06184868903 0x7221cac64f0729)))) (q (q (q (w 0xd041c741c98836 0x160c17b861e871f 0x12b6250800e85ef 0x287a263c50b11b1) (w 0x220c290c4bf19de 0x10c2554523897e 0x45c18944ab835e 0x1462189c2c10576)) (q (w 0x8fc71845479c4e 0x162e3e385538f62 0x13720c0c5430301 0x123c0c08b7f168e) (w 0xca0c0c1370916 0x12e4227821b1762 0x3f421d421b896a 0xbf45d7406180c2))) (q (q (w 0x16561ec843c889f 0x165e3148a2f1aed 0x166e11f8b671539 0xcce31f83330c81) (w 0x16da02ac02f00a9 0x17f22b7c56f1c02 0x248463545a39672 0x169e14b85a5958e)) (q (w 0x284051803700a5 0x17dc2828634806f 0x140471c40a18bf2 0x30ec1fd832c8147) (w 0x9422dfc62b0c52 0x184a2e0c05f051e 0x2bfa2e4c611157e 0x31cc50f405f80be))))) (q (q (q (q (w 0xc7c30945cf897e 0x2fc444f431f8c2a 0x225c2eb45db9692 0x2dbc318802307aa) (w 0x175e31886110c26 0x24246a9813d0aa1 0x1fb209ec5d70cbe 0x154640587db10e6)) (q (w 0x18a2043c0870019 0x4f467845d7823e 0x61c406413d8c62 0x1df43e287eb0f5e) (w 0x61e40987d90f2e 0x105420e8cbb0b35 0x2940c387b10f8e 0x1f4c726878a8bcf))) (q (q (w 0x180e20d8b668bdb 0x23c08e8cb30879 0x18c467c408f88aa 0x1ff420d880a8c0f) (w 0x1e5c20a87928c1b 0x189e30387ec8c2f 0xc343188ae308c1 0x13e46ae86070a0e)) (q (w 0x10c0c3464f827a 0x1a8427c85070c62 0x14146ae8607061a 0x189c20a864f027a) (w 0x18c4303830d13b6 0x2fd440b41879aba 0xd5c43289f70912 0x207c186c8150ffa)))) (q (q (q (w 0x13e431889db030e 0x242c71f4607827a 0x2bc414886cd18d2 0x1e94414878b0692) (w 0x18c418684251012 0x4f428284f90a0e 0x179a186c607030e 0x4f428285070eb2)) (q (w 0x357421286070c62 0x181c18684610086 0x109409e84f90a0e 0xc3609e85050fb6) (w 0xd2609e85050fb5 0x166419689fb0101 0x8dc2e483d50ba6 0x4f428385c50c1e))) (q (q (w 0x33c414e86a11aba 0x166a040c6310ab2 0x2042c5446185ce 0xc34212818706ea) (w 0x4f428384b70692 0x4f428384b68103 0x162e2368910896f 0x1a84212813d0a0a)) (q (w 0x166e18686310102 0x216c1048931080d 0x10a436f8b371136 0xcb42eb83390ac6) (w 0x12dc2cd806706ea 0xc3435083490102 0x61c09e84f90c62 0x25e44b74081884a)))))) (q (q (q (w 0x204313413d86ae 0x61e1cf8ce88103 0x367a104c579098d 0x219c33c430d8b3a) (w 0x1e2a1a4caf3091e 0x15b44c0409f813e 0xb7402380d486eb 0x331410b8b4f0586)) (q (w 0x18a41fd8c3b0b52 0xa7c1c142178602 0x1c2429784de85bb 0x28f43db44078ed2) (w 0x1d9c35684070f9a 0x29c4357440792c2 0x1ef4549827b00e6 0x1f4c4a985ed0f16))) (q (q (w 0x205c002841d080e 0x18641628253028a 0x10940408c1904de 0x17bc2f580b7065e) (w 0x3584698846717ae 0x2c2c19683fb000a 0x118c59388871446 0x127c1ed8a19163e)) (w 0x2045938b0b0562 0x2c7c231849f1a62 0x158c3db1432 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089179),(7,136904634491092),(14,224855228514332),(21,222656339492894),(27,693329840980671586912967008264),(28,12765561280206211293203),(29,126035128795224718052622357),(30,1892458),(32,216059135631419),(33,16980582587),(36,102266796187730),(42,139651869827254),(44,628946084140262214076399419518),(45,1139547609352544425),(47,8154433759264740941960),(48,972894630185246873),(51,1153061706232447158),(58,12483739711),(60,23576045938027306682605586),(61,119998431797099968550330419),(63,7342970121430263846237767754678306),(64,16980582641),(65,1121514519010680968),(66,65289927264466362994860185),(67,873798943896756375),(68,968380583385489559),(69,1121514519011033181),(70,100065759912085),(71,626462949805720937454579925144),(74,4888650045274046785104982274752687),(79,9372081028507381202968),(80,9372081033454244405432),(81,1121523315238051993),(82,9372067518258322505896),(83,75264192600710593008705704),(84,61151384105179070044943191091162890268),(85,76171477274741064618967096),(87,8486488679886760657016),(88,72846340749794557503545480),(89,129206911991972),(90,1121513415740956808),(92,27505866598602031528951835),(94,856682013384159178234811220002),(96,1657386792662163501),(97,990912328102043805),(99,1531341535277973524),(102,106663500767381),(104,1053937981793280162),(105,107602294052947599299362901),(108,9335034398176925941915),(109,1612350795918270511),(113,1441185969377509405),(115,563016481055899684),(116,101166345371669),(121,3121499),(122,12684894363),(123,136903493492905),(127,1540357530760937672),(128,136905372786872),(131,1032557449865667722273482121237),(133,15827585656013958889494),(134,136905372663977),(135,75263528436841001277137032),(136,66497967581803813602001044),(137,77077581330124838779936937),(148,1396218151281295447),(149,128655343722617),(158,463918595878494246),(171,1711436585126035515),(172,1612349146650714147),(173,136905372786813),(178,71938096822548198619160739),(180,1396233544712765592),(181,8855491114249071943764),(184,8781690621113876734121),(189,7969961822627082551445),(190,631420149132809441467375648930),(192,500954797045618507106596179415814493233170),(194,1121514518205628585),(195,32342123319908009335046172),(197,1396242340805787816),(200,25636626479),(202,1058450378587398298),(204,136355080093915),(205,1053934680305180734),(207,11584929111147557642266),(208,8781505959233354866731),(209,104466155413652),(211,128107803115717),(215,136903896236219),(219,102767992808151307715838037),(220,1342130966160039973),(222,1148521271623278765),(223,102262970982492),(224,10920981420936486223897),(228,572007186294161470),(229,572007186294095894),(231,103371053738379729924456506),(233,16913350765),(234,1558296054712672282),(235,963870386016632891),(236,213312839983132),(237,11216124833512066236456),(238,3992318001811002084079546990054010034137038866),(242,8117526769666905809044),(244,571994797150575778179279298714),(247,855786745417285800),(249,118210252169369),(251,1657417029433278572),(252,16107151469),(253,140754200354985),(254,113812272791734),(255,1914091971288031279),(256,6491123774565774360724352868352029),(260,9335174015815238623358),(261,8855491066420986871864),(262,5030631862445380626379100524970136),(264,117660831645847),(267,5192928284428276754220142040670391),(269,574474001775150496001805328520),(270,129207381958852),(272,940945655644488539371551129641),(273,53170702047531346281888693449975382041),(280,7890798281476144283454302411104286),(281,1135028616763580572),(282,1116976278525124663),(284,72544109294885952004866184),(285,1035927978377003071),(286,103366643802266),(293,3800421132487614603289),(299,1396218151280508966),(301,124834799207883084621340695),(303,9335138000213634621628),(308,1053912138705846327),(313,628948804112603824955814379672),(316,15906177189),(321,9408974521053518610622),(325,4464440851152175808532),(341,226511610380409),(344,9335174026261807407301),(351,1058463023440797845),(358,109416420715180136038219818),(363,13691756731),(366,1153058409308037273),(369,9445881516147971907742),(379,1720444883556589615),(380,38386272807148185243189276),(381,123322535169249473892745224),(389,596757225156419060883621544072),(390,140203773485214),(391,131957302050973),(392,1135028616763637933),(393,9371792768990950310058),(394,136901748433065),(399,9445872496306011209884),(401,15680101798509191659587),(403,119860593516741),(406,14362984606),(409,14499451614501533876242),(415,860257355198947366),(420,225330779849124266513698816008),(422,112162736734356),(426,954852741670437013),(429,14362984599),(433,12544614679188678934565),(435,103364026114156),(436,572025879401054268),(437,207274855186524),(442,38387564200826686291722278),(443,7822248241954135670935),(444,77682819084256290274877593),(446,129205636620437),(449,1153058409308160169),(450,176484099997823),(451,1153060607660564669),(452,138553096568925),(453,9408911461311208562857),(455,70125667490469417988964547),(456,1544785255562125380),(458,628928550693938084902699720742),(460,1148518522038804630),(474,1153058408100077721),(476,1486237360290619461),(478,633900564601858812921152864424),(479,1531271707766693965),(480,1531274456948449300),(491,75264118741675603815604374),(493,139104932815035),(498,918837690426007708),(500,218259165700130),(501,1540292101295194191),(502,16107839691),(503,72544109439017634902868104),(505,13355929156956256428111),(510,136901815623828),(513,127007888736420),(514,886468435086348482206123966519),(518,112162736603173),(520,1071985917353828522),(523,15238762551872810606626),(524,229253879095315),(526,139650460467263),(527,213860850753570),(537,1135009372893061174),(540,117661972283475),(546,14056810828124276441113),(547,995364245246672952),(550,127008022913193),(551,1058448729051619482),(553,1144051209248342203),(557,120960709206169),(560,369327608795947046),(565,207273646833789),(567,963872587053727826),(575,2988723862498156314652),(576,9371900821843076685915),(577,9187451444438664585364),(578,15503171693),(588,3431499767861028945948),(589,39881586526911833660153123661000204391),(597,136904030453947),(598,1121522765885300893),(599,1603413424444440776),(601,1153061708312797359),(605,9372081033454244266153),(606,1531340434961039442),(609,17047437526),(610,136905372786857),(613,77380144848956864553656488),(630,572017631923200022),(646,1032549597935337824152220696616),(650,9150404808061968646292),(652,140754468831405),(656,1153061707843297470),(657,1153061707843297467),(658,229260388876347),(659,1076489516310028442),(665,8855482109254881034376),(666,75264487748616322318672008),(667,75264487748615772428640392),(672,9335034388831546867858),(675,1153060605445734573),(680,981901280421969970),(681,6715029220730742579259),(684,140754468872365),(685,138554573168874),(686,4612194985665668546608),(695,13578415989046484197455),(701,1612347497383321638),(703,1751970081485447198),(706,33854018603831621241389086),(708,38085258972482823352860702),(709,77380439897771856451002520),(711,127005942415508),(714,995414279200546964),(715,9445881516151394648251),(720,9408884439712907468966),(721,4612172457770786373706),(722,9371914365631267791001),(723,9372067503961651208345),(725,1053962721878622367),(726,15704498285),(727,208922913775676),(735,631425893781194106770076385470),(736,103366375219353),(738,1153061708514123951),(741,1058466322579964091),(743,1153061708111732919),(747,140754603065503),(749,9187442419644069249170),(769,170980165738546),(774,14631485523),(779,981901278274281512),(797,213859441066002),(798,486435494503677972),(799,216058464321554),(800,216059135492124),(801,218257487577106),(802,220456510832658),(803,222655534088210),(804,220457182003228),(805,224855362748446),(806,188574633656412),(808,414377900465750052),(809,1896147400223523016),(810,3547457),(812,213310356422684),(813,2878034374362090684444),(814,217708402933788),(816,222656205258780),(818,213860246470686),(819,1139541013624758459),(820,217708537167902),(821,28454830130),(822,28253503538),(824,3252501),(829,3449113),(830,3514649),(831,3547417),(832,155585324793874),(837,3252517),(841,391858251517845529),(842,3449129),(843,3481897),(844,3186987),(845,9408681751889541669027),(846,1153058409308414153),(850,3449143),(852,3547447),(853,3383611),(854,3416379),(856,12483289151),(857,16107577515),(861,486435494503718932),(863,3514711),(864,3514715),(865,3252549),(866,3318085),(868,3252551),(869,1148554810351902895),(872,3481929),(873,3187019),(880,544986138151632969),(881,3449173),(883,113262516822174),(886,3449175),(888,3416411),(890,27985068082),(891,107598382784731776127565842),(893,3800299527601094262825),(894,25569517630),(895,2804134806976788209692),(896,11806425146921314607145),(897,1121523314298650777),(899,66527701696548),(900,3449189),(901,9445854494003337429145),(904,1616854396015837225),(906,197370860912702),(909,136903896244377),(910,3383659),(911,3416427),(912,9408893422719886155930),(914,1121523315104096440),(916,195720317820963),(920,3481969),(923,101166345371796),(924,127007888703656),(928,118761551593629),(931,207266331328604),(937,195720653922372),(939,15385557452099655925867),(940,100066833662009),(945,3137905),(946,12617973923),(952,92369178271801),(953,100065759666233),(973,1725010614383444168),(975,1148554810352263352),(1002,918837139931873428),(1011,107603769792480643291897941),(1053,544982289659494429),(1055,100066833408057),(1056,118761551593625),(1057,66525956866098),(1058,8388976681),(1059,37783101309053563436679236),(1060,215509513912350),(1061,2877989338365145890834),(1063,14228717637),(1064,1720444884026351671),(1065,139104127639708),(1067,25301565567),(1068,23892107372),(1069,3383607),(1071,2804202360970796040210),(1073,139103053766828),(1074,463921344993206345),(1076,7822248241954135670930),(1078,93695551328666912121307177),(1082,1531305793096949842),(1083,3481959),(1084,2941239),(1086,3088741),(1087,23892369444),(1089,140201558532283),(1091,9445872513348911407290),(1092,128658296414319),(1094,140204444623017),(1095,1630371791967707210),(1096,12617678885),(1097,1630365194897940522),(1098,228706942279783),(1100,1121499123834806441),(1101,3383655),(1103,136901479940246),(1104,968391031363518614),(1105,1540287703248683087),(1106,1540287703517159503),(1109,9408902456310104449197),(1110,8120729636),(1111,1040449725718405270),(1112,9408924972109151125670),(1113,15503892629),(1114,66525017341988),(1115,3088753),(1116,1720503712730833002),(1117,3383679),(1118,207266465144887),(1119,69827109437495),(1120,1135037413058101404),(1121,136904768684201),(1122,3416405),(1123,1396148323836420134),(1124,25233924121),(1125,3514709),(1126,1720514711337615546),(1127,25703686200),(1128,9187406393047214530718),(1129,1396172513293557801),(1130,4464526444837890097172),(1133,1153058408234655928),(1134,1121523864994226360),(1135,3416445),(1136,563016480049299512),(1137,1153061708514517182),(1138,990910679573176515),(1139,208915598639163),(1140,136901949841558),(1141,544996034964021289),(1142,1153054011597381808),(1143,139100973129882),(1145,1860056470931521615),(1148,195721459277860),(1149,139650796011694),(1150,136903694819497),(1151,25703686199),(1152,3449209),(1155,1039940361358835907571605143644),(1156,139104396091548),(1157,3416421),(1158,69827109437496),(1159,544983389372350486),(1160,140754200232119),(1161,1153058409979633880),(1162,127005875314838),(1163,1148521271623344282),(1164,1612358493171146790),(1165,1612358493171146822),(1168,139650796044455),(1170,210015244574799),(1172,136904768684215),(1175,208915598811195),(1176,1612349146651091017),(1178,3383639),(1179,414379000178720788),(1181,25636626487),(1182,1121528811856789657),(1183,4686036005156035461182),(1185,1720477324451766382),(1186,544986138151632964),(1187,3448953),(1188,8523817022),(1189,3407993),(1190,3121273),(1192,8121057316),(1194,77380144830941916288123055),(1195,1787965339641208866),(1196,136903761928278),(1198,70126220762173494508462216),(1200,1720507014755827839),(1201,32342123319906909152313362),(1202,486439342995816521),(1203,196271215050844),(1204,873787398487720084),(1205,4464526443738177142804),(1206,208915598762076),(1207,1540287703248683081),(1208,8121057348),(1209,195720318197833),(1210,1139539913106489500),(1213,1540340479806816278),(1214,1441185969377484837),(1215,38387453335714659312222246),(1218,208915598762044),(1220,195720318197837),(1222,1396163717200535577),(1223,8560262144282467025032),(1224,195721458982985),(1225,1612358492768493606),(1226,136901815623844),(1227,16108044397),(1228,1396148323836420118),(1229,68726657941564),(1230,70730646706404276883505207),(1231,1612358492768493638),(1232,1121523313560445097),(1233,1148557009375559900),(1234,1148557009375559868),(1236,1531274456680013844),(1237,140754200363177),(1238,1121496923871953046),(1239,210015244656747),(1240,1531274456680013892),(1241,140754467790941),(1242,1531274456948449353),(1243,1657386792662171689),(1244,1540278906819895321),(1245,544983389372465174),(1246,10920981429183024775176),(1247,15385413288530853666898),(1248,15705137349),(1250,27716632626),(1251,1612349146650828835),(1253,3449191),(1256,1144014372185448551),(1258,1121523864994128056),(1260,8523817070),(1261,140754200223897),(1262,9150544428997608276117),(1264,1612350796187099206),(1266,563016481123303480),(1267,572025879535640668),(1268,563012083210747952),(1269,563016481458847800),(1270,1540281106178695193),(1272,23892369516),(1273,1711436585461702748),(1274,139654084771951),(1279,210015244632123),(1280,572019281995808830),(1281,8855491114250145751124),(1284,117110606332051),(1286,7379260641565823639634),(1287,1657386792527724585),(1289,195720653414436),(1290,616563659809352239834249511062),(1294,13691846853),(1297,1121517267924459668),(1300,1148554810352271576),(1301,17114521774),(1303,1153061708514156719),(1304,71939646596765414036332702),(1305,589329584920751820728394309790),(1306,1148554810352263383),(1308,1540278906820108367),(1309,139103053717676),(1311,1040435979876753577),(1313,1080980467190964308),(1314,1058450378654703779),(1315,210015244607591),(1316,136903896236178),(1317,4685968450062046019646),(1318,846779545894019226),(1320,855787295844130979),(1322,1058450378654703791),(1323,188022595969094),(1324,33618507613225018087701479953782101196122192330780),(1325,1067481766225600674),(1326,1139539911093215405),(1327,132507057873052),(1328,963886874597425235),(1330,563016481123041336),(1331,4685981961960506769449),(1332,65289853509024612403929224),(1333,107605171330660042675683368),(1335,846822926517796851447354769430),(1340,1711499815500619836),(1342,195721459228740),(1344,13355951675504417628234),(1346,25636626491),(1347,25637077119),(1348,117659959230615),(1349,1612415124798767214),(1350,819747501359702073),(1354,11806479189566885912624),(1355,8633932013241286017178),(1359,188022595969046),(1360,1531273906789957709),(1361,25703366706),(1362,136902687924377),(1363,195720250761257),(1364,1153058409375260825),(1365,25637666878),(1366,4169428064409286533161),(1368,1153058407294886041),(1369,1121499672852316308),(1371,100616321048724),(1373,1153058408100192409),(1376,1135007170179334207),(1377,1657386792661942313),(1380,11806461204855593074729),(1382,13577312604388932247593),(1384,1121517267924459716),(1385,131956831412335),(1386,8120844338),(1387,1153060608599883932),(1388,188022327517206),(1389,8633932013240480686234),(1390,136901815509156),(1391,1040449724912951449),(1392,120410953072798),(1395,27918327870),(1397,131957099847791),(1398,128651384184935),(1399,131957100691567),(1402,572013783364026447),(1403,1148554810351870127),(1404,196271215050812),(1405,103371643980144687702491190),(1406,32039412254177979615510556),(1408,5192893617573557370555400063418538),(1409,208915598368813),(1411,195721458720809),(1413,120960977551519),(1415,8080547707078648873122),(1417,161082882932754),(1418,100616656683156),(1419,188022327517254),(1420,1612380484343308391),(1421,229254282010674),(1424,990910129816936596),(1425,990910129817362633),(1426,1531274456948449348),(1427,13624737989),(1429,1720444884228071486),(1430,1603343596932210761),(1431,1715933587817988176),(1433,136904701452441),(1434,1040435979876753583),(1438,9187518980837935972488),(1439,117579473290159948114051094),(1441,1892498),(1442,100065961246871),(1443,2804103279580172009500),(1444,136901949841574),(1446,1459212463790161989),(1447,1148521271623344298),(1448,572015983460925502),(1451,11806479187917081387033),(1453,1607847196761088041),(1454,572019282264227881),(1455,8744810636617775857818),(1456,4464621033075992297528),(1457,529889116310761553898064273463),(1458,104466155413658),(1462,1153060607593390277),(1463,16980213949),(1464,31133049908326391303356434),(1465,878301993499820183),(1466,117110606332057),(1468,1319068),(1469,120960977592474),(1471,3136257265096450080786),(1472,1121515067961442473),(1473,544986138285875268),(1474,7969822187946138304648),(1476,1153058408234295449),(1477,13208364209365334958149),(1478,9150544430646875717796),(1479,68727597793340),(1482,68727597662268),(1486,945890769034245210116815806546),(1487,1139531116543770772),(1488,27985420365),(1491,1121523315305283753),(1493,1148547110146531482),(1494,1144045709810909342),(1497,1531292598890307604),(1499,1711436583985127484),(1500,139100771614868),(1501,1540278907021221913),(1502,1441184869865873447),(1505,4612172441276031369264),(1506,8486331036854419472534),(1507,131954214576300),(1508,210015244001311),(1509,940872817863730640681400000556),(1512,195717969240100),(1513,1720444883825385534),(1514,1711436583984922653),(1515,117658147291287),(1516,25502392365),(1517,995415928467865787),(1518,84628017358724685541613588),(1519,103371644043195086847918162),(1520,2804202359321729925138),(1522,1139531116745236676),(1524,130305551278274),(1525,995399983804268701),(1526,4169315483214023999516),(1529,544997684500004920),(1530,140754468823260),(1532,70125372288515545213763736),(1533,16711622793),(1535,136904701575337),(1536,130305819607204),(1538,1950092727538876464),(1540,139100973129898),(1541,1153058407294886057),(1542,1153058409979240617),(1544,126458200178887),(1545,120960776315033),(1547,26297162121900239830269977),(1551,68727060791364),(1553,1697978020294991980),(1554,1711436585126027341),(1555,195721459228708),(1558,66528037658660),(1560,1540278906819698713),(1561,1121523865061089433),(1562,208915598581789),(1563,14094852773211485650975),(1564,1697925783156621341),(1566,572019282264178729),(1568,572017632728244265),(1570,25233924137),(1571,94569275646117),(1572,12348530725),(1573,1711563583819587691),(1574,25636626463),(1575,37781809897339770271678492),(1576,544986138151632973),(1579,1720571878760570927),(1580,954864287280816280),(1581,855785096552456355),(1582,117110606168217),(1583,103912238424172),(1585,139104060407995),(1586,11476992165),(1587,117109331099801),(1588,69521056876091378421235864),(1589,118209782268057),(1590,1148520721666203814),(1592,8855513644349823500479),(1594,1657386792662171695),(1596,119860995530845),(1599,1657386792662163497),(1601,563009333223899186),(1603,1144042960427745383),(1604,69827377725499),(1609,138552223965370),(1610,1477242805352472646),(1612,229256563925051),(1613,140201558532279),(1615,103366375350441),(1616,963877533245440151),(1617,64685132308770366667554967),(1619,1612349146651091011),(1620,71939794188730202729169068),(1621,23891517517),(1622,1711496509650772060),(1624,1121496923804844179),(1625,819742003801809045),(1626,130304477339796),(1627,1135028614817333413),(1628,70730646904592900950057044),(1629,126456052383783),(1633,130306423758996),(1637,140754468315284),(1642,1139543212514050236),(1643,118211795779737),(1644,121510733455532),(1645,9335137999664885350570),(1648,1085494517682479270),(1649,132507192090782),(1650,196279737876572),(1653,139101912670395),(1656,140754468872412),(1657,103366442426531),(1658,140754468831445),(1659,1148554810352115913),(1661,1121513418693992617),(1663,1040432681274646678),(1668,104465886994601),(1669,4612194985665668538409),(1670,127006345191593),(1671,77380144857964063808143528),(1672,132507192058014),(1673,9445818463005819003055),(1675,1040449725718405303),(1676,113262516986039),(1677,1040449724174753967),(1678,990909029164458135),(1679,563012082740985903),(1682,128655411134623),(1683,140204713058517),(1684,981888635099136155),(1685,846777896626626708),(1686,1139528917520294041),(1687,1022564164927593287154443501596),(1689,1612347497383321641),(1690,508965587268436018),(1691,102815747006615),(1692,120960574890137),(1693,14832697541),(1697,103366375317668),(1698,208922913775708),(1699,7748766872050261587590893558546460),(1700,1860115304400543806),(1704,1080981572541087827),(1705,14832402589),(1708,1612358492499927119),(1709,106663500800151),(1712,139651869827258),(1713,140754200109225),(1715,1121525515268055208),(1716,206720401080441),(1717,13577366650333441122352),(1718,1720507014486941758),(1719,990910679573086370),(1720,4612194985665601437744),(1721,138554573144173),(1725,1148544913002389679),(1728,13208377722364716572713),(1730,986394983572717723),(1732,1058466322579832990),(1733,103365435662484),(1735,1085496715363328169),(1741,968380584794800279),(1742,8633923006041897058458),(1744,117111008805013),(1745,9150575970139999109316),(1746,13208949749344904855720),(1749,8707921659766834151599),(1750,138546586026044),(1761,136901479956628),(1762,986405430275440794),(1765,76171477256712379035877500),(1766,1144030867007455301),(1768,1053944575909773375),(1769,873798943896707223),(1770,139104060408012),(1773,990912328102264981),(1774,1058464122952671383),(1775,8670942610373790417079),(1776,129206912041109),(1779,120960574849171),(1781,195721459048525),(1784,1058458075168858268),(1785,139654890127590),(1786,1612358492499599401),(1787,208919692550236),(1790,873799494055248023),(1796,116561655308396),(1797,208919692550252),(1801,15704399981),(1802,15772328085),(1805,69827109462123),(1808,129207113523396),(1812,106663500783765),(1816,414377900465791026),(1821,116558635663509),(1822,4685864852973743955993),(1824,140754200363191),(1826,103366442295443),(1827,14363033683),(1833,14462756321575989264414),(1834,25637666875),(1835,1148554810352017561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c02c849b1029 0x340a084d10352 0x9346f38dd50756 0x2b4404080050c16) (w 0x376c44385ef0bd6 0x5c24f83db173e 0xac45f2846708c6 0x7d42f78c0080b3)) (q (w 0x2e7c6ed83d10abe 0x221c24f80590c32 0x2041588be507b6 0x3752126ca4900b3) (w 0x38f2158c021061e 0x200c3c287b71aa2 0x25821d5c8370f9a 0x248444f43d18f36))) (q (q (w 0x230a1edc00511d2 0xddc023850103d2 0x14229829107b6 0x30f43c84047800e) (w 0x10740cd41e98fbe 0x114c0408819103e 0x207a0cdc00500b2 0x11c0cd43d187a2)) (q (w 0xf6e02c800f049a 0x11b2203cb2b102d 0xa6c28080170436 0x16400783db17fe) (w 0x73c72381d68437 0xeac20387690dda 0x86c40f829b030a 0x934023841d07b6)))) (q (q (q (w 0x1642298081001e 0x13fc0534047800a 0x3a053c059001e 0x34d20e7c0591666) (w 0x10e43de823f1b9a 0x75e41888370fa6 0x86e3d8823f0f8d 0x107440c8aa3080d)) (q (w 0x1422981d70436 0x20402c8047039e 0x200420980d28437 0x1da438487ed0826) (w 0x75c10d8d51080e 0x1640028453083a 0x34e02381cf0102 0x10743f38b2d03d1))) (q (q (w 0x22ec595881e83af 0x1fb20f4c41d0e0a 0x205c40c81e903ae 0x20400780a3039e) (w 0x164229804701a6 0x248413840d3800a 0x145a1807d04de 0x3c0028453052e)) (q (w 0x11e069804700b2 0x3c16f8e451685 0xa74023886300b2 0x32c4268886880fb) (w 0xcc1e8829102ea 0x3c00284b9096a 0x29c02c807d0102 0x29c139819a814f))))) (q (q (q (q (w 0x164007800508a6 0x17ac2a3405980fa 0x2b7203ec2df0be2 0x218c16f805902a2) (w 0x18d44d54047808e 0x2e9a053c50100b3 0x13da069c467053e 0x28245a1419b9a22)) (q (w 0x75e57c84e0839f 0x1428084c500b1 0x116425d4059808e 0x140238df283d3) (w 0x2bb440f405980b2 0x118c050421b902a 0x9ce0318b84849b 0x17ca1d5c0590a21))) (q (q (w 0x12a456b43d18c56 0x28ec30843db8c2a 0x104e1ed82db0cce 0x2ada229c4670bf1) (w 0x20c087449b80c6 0x5045e240838032 0x109c26c410f84e2 0x79c2a044278bfa)) (q (w 0x3ec51d849f00ba 0x1ffc5b187c280bb 0x1dda07dc7ad100e 0x2bec224896f00e6) (w 0x2b0441e44b797be 0x1de03b8ad88977 0x131e018802d0659 0x2422a0c5311a15)))) (q (q (q (w 0x1c06a4091800e 0x2600480d4800f 0x3201ac0350019 0x15c0064045808a) (w 0x32e065800c80af 0x292006c0c50019 0x32c56d40a5898a 0x3561d58198818b)) (q (w 0x16fa04ac5910129 0x110c25b41998102 0xd2602783488757 0xe1210bc005042d) (w 0xa14111438584b2 0x12de31586288447 0x151e26784d10199 0x216149845f0109))) (q (q (w 0xee462803b1765 0x117e2ba82f10c3d 0xe922bacba11a8d 0x11dc01c80bf0052) (w 0x14d2014c41508f2 0xe622e88fd002a 0x2fd229accab18a1 0x30321c3c3db070e)) (q (w 0x46c04845798c5e 0x5cc136889f0b23 0x46c650459b8522 0x16a6148826d113e) (w 0x16fe17681230635 0x1c0a2e4cb330105 0xf641a345db852e 0x356c08a80088bcf)))))) (q (q (q (q (q (w 0x17b408a80068bdb 0x8fc1408842822b 0x119c05a8b848503 0xcbc45640b580c6) (w 0x17ce12086f48bdb 0x40201dc48d0075 0xe042e846078522 0x344410780b102e2)) (q (w 0x28fc67f811b0066 0x2c60b78ce109f6 0x13da0b8cd111461 0x28aa1c0c4fd02de) (w 0xfc42cb460f9af6 0x10544df46278c5e 0x193e3658a2a8c63 0x139a32bc28f16e9))) (q (q (w 0xe3a103c4eb040e 0xa64139438f86be 0x197e20d8c3084e7 0x24f428380190169) (w 0x198e23382970bf2 0xcbc04546678f62 0x242c46f84d90bfa 0x19be3b1861c8117)) (q (w 0x57c2304675936e 0xdcc2d984d882bf 0xdce19c83571262 0x394a230c41b182d) (w 0x3b408a45b38ae2 0x19de045876681db 0x32cc5b983470879 0x1a1643c886c8cf3)))) (q (q (q (w 0x28aa347c1af0f8d 0x2432350c6290606 0x15fc30e45738ae6 0x117425746af989a) (w 0x207c4fa88508d6b 0x47c2e546bd8f62 0x113c2438b7b0066 0x172e26984d51b0a)) (q (w 0x27d2363c8b31b85 0x13fc44446cd800a 0x106c09e46cf9032 0x265464984b08dbb) (w 0x1ba65688741028a 0xda05ac29d0169 0x19cc42487038246 0x1c5e0a486490c82))) (q (q (w 0x19ec32a8c2716ae 0xce43ad87610e12 0x8ac60f896d066e 0x309a19bc011050a) (w 0x1d6c384867b0e2e 0xda38bc011050a 0x13c45a440378cf6 0x16fc18d87b105ca)) (q (w 0x48c2808799050a 0x19ec01b86b88cf7 0x190433988490246 0x1c5c4c282d10c92) (w 0xcdc24684930922 0x8ac40582850022 0x307a01bc5010f32 0x1dfc05a8389109e))))) (q (q (q (q (w 0x15ac40e87db006e 0x1b3c28080190ad2 0x1b3440b881915de 0x1b1c315858a806f) (w 0x18ac2598a2b0a22 0x311c048889e866f 0x118c03e8c6902a6 0xcdc27f82911222)) (q (w 0x18ac2598a2b0bae 0x135a03ec0370ac6 0xcde4d685a90122 0x208c40786dd1005) (w 0xcdc0aa88890fc2 0x11c03e8c0b0a02 0x18ac2eb84b31456 0x18f203ec563006e))) (q (q (w 0x1fb4427852f01d2 0x140426880e9902e 0xa5c55d84391112 0x28ac03e8ab11032) (w 0x27d401b862b0966 0x10c033407d8ac6 0x175c196807d066f 0x27d42b180370c56)) (q (w 0x32cc27784548967 0x194c35c458b8be2 0x1aec3c9463d862e 0x206411585b50c2e) (w 0x332c55982c50c7a 0x11c2f8858b011e 0x276c3ac84ff05ca 0x175c27784d10a02)))) (q (q (q (w 0x12dc259862b00fa 0x162e01b856313ea 0x3a42dac4150fd9 0x162c2c78da11032) (w 0x133c268850109fe 0x1c3c32a870081d3 0x20643cc87b1095e 0x17c4559808f058a)) (q (w 0x3a402587371996 0x276c3e384ff1016 0x13bc26880470a02 0x12cc31586a100fa) (w 0x1f6c01b856313ea 0xde5758aef09fe 0x242c462836309b9 0x3a61a78a56811f))) (q (q (w 0x12dc2eb84bf1465 0x158c4fa83d10c56 0x10f21b1caef006e 0x14dc1a344b38bce) (w 0x10f40b683d9002a 0x13d40bd8a2b1446 0x10f20bdc4d108b2 0x13be22c8a231a76)) (q (w 0x5ec27b83651b42 0xdc2b184cf09a2 0x5ee4fa829d15de 0xa745778039095d) (w 0xe246b98ce502f6 0x27d41b1800502f6 0x237435a85f882f7 0x35cc672803702f6))))))) (q (q (q (q (q (q (w 0x27d4002862b0712 0xdc0bd88dd0bea 0xd8e6d0825082f7 0x257413681ed178d) (w 0x14de59e816f052a 0x13da14bc29708a5 0x17d4019826507f2 0x12dc3158307023e)) (q (w 0x5c29b86c68b17 0x179e01b8aef052e 0x17c63f6884f108d 0x20641c4881d102e) (w 0x2bac21c89f5000a 0x158c2c5817b0bce 0x179e4fa8aef006e 0x18ac08f83370659))) (q (q (w 0x143064337896e 0x1dfa306c17b13ea 0x1d6c37687b11372 0xb4424886588c2f) (w 0x19944c2896d05a6 0x2f8452c463d8cbe 0x32ac1768bd905a6 0x98c4c2896d184e)) (q (w 0x133c0aa8141006a 0x14c41a7835109ee 0x90c0298bdc86a3 0x19c43328b3f0246) (w 0x1cc13d865d0cb2 0x32544c282d305a2 0x1b4433f86a906a2 0x1bbc379890b0e62)))) (q (q (q (w 0x9ec039863d0dd6 0x1ec43bf856b0ad2 0x2bbc3ed8617102e 0x20643068563006e) (w 0x27d4002880b0bce 0xe246564053884a 0xcdc40e80530c2e 0x142f3817b0ac6)) (q (w 0x14e40c860d13ea 0xa7422983890be1 0xcdc3068053102e 0x142f3803702f6) (w 0x20742b1881913ea 0x5ec4fa85e7066e 0x14e0bd87fd0ac6 0xd2a19bc391162d))) (q (q (w 0x19c1c984ab16da 0xfc42688177032e 0xc41fc85a1099e 0x118c08f85f5065a) (w 0x27d41e884b70c56 0x2bbc0bd8053103a 0x34320cbc563006e 0x162c40e434b8226)) (q (w 0xdc2b1819713ea 0x17bc299419795de 0xd4613a826f09ea 0x18a41a885471b85) (w 0x158c01b85db002a 0x17d21a8caef00a6 0xcc2d082650c4a 0xdc1a883070612))))) (q (q (q (q (w 0x2bac40f805315de 0x1bb40bb8a6e86a3 0x27cc039875b09a2 0x131c40b87b10efe) (w 0xdc2b1843918f2 0x20640bd8aef15d6 0xd444fa8005032e 0x12ae37684488723)) (q (w 0x1d6c376897b0a65 0x1dfc4f9841b00e6 0x1440b87b11016 0x20640cb8053006e) (w 0x16fc62785fe89eb 0x1ada2c5c6b90eb6 0x168629885bf0eae 0x90442481490665))) (q (q (w 0x168426c84db0486 0x124c2c587090cda 0x15a420d84f50922 0x1ec4405877f0ad6) (w 0x1440c822b102e 0x541a8875913ea 0x14c1c88d7308c6 0x2bbc59981970bf6)) (q (w 0x1d6a0a4c79900a6 0x3dc63c89f30956 0x106c40b87b100e6 0x14552877f1016) (w 0x44e08989a08667 0x206401b89f50666 0x5240cb805315de 0x212a01bc17b0ffa)))) (q (q (q (w 0xaea029c07100da 0x19bc2dd406d9a32 0x15e02b843a80e3 0x116422a811d0cf1) (w 0x5ee31a8e408293 0x65e2a489671bd5 0x37d42c182f10e29 0x20444c6868e85e3)) (q (w 0x1cc3b484ed0d4a 0x12ec3dd88070c3e 0x32643b343338f12 0xccc0d787c71286) (w 0x133457541af903e 0x1a740bd8819035e 0x207c00784ff1666 0x279c40b417b8c6a))) (q (q (w 0x207c40e84cd15d6 0x5ee6f9817b0712 0x3e406183b112d1 0xc8423b40c381fa) (w 0x27120d7c65d0c86 0xf9c23b4333848a 0x22dc2de435186ba 0xb2c470435d8bbe)) (q (w 0xec62318b808723 0x29a1f3c49311c1 0x18411944ab814a 0x2dd4609871b087a) (w 0x266a030c29f00c6 0xb1456e4233865e 0x1d5426d85ff028a 0x152433044bb8e0a)))))) (q (q (q (q (q (w 0x13b630085fd05a6 0x13b424984910cc1 0x13d61a0843689db 0x2d822c1c0190169) (w 0xbbc0e545658aca 0xbc03683128b17 0x32ec4de4313805a 0x32a2d0c8190f32)) (q (w 0xc1415e8a4509a6 0x24542a382508bb7 0x83c47145e7851a 0x255a2f7c4fb12aa) (w 0x171451545f18482 0x185e2448b948c1b 0x22626784d10111 0x227c5a483090121))) (q (q (w 0x9c42c8826c8123 0x1b043af8bca8b23 0xe942d184770a96 0x168e2468359032e) (w 0x2c5c19b81070dd5 0x192c36b85a3126e 0x18845238191189a 0x98a083caf5091a)) (q (w 0x196a131c07304fe 0x237c3b58c35189a 0x2eea13fc71310ee 0x162c40543378dda) (w 0x96c225458b80e6 0x1d0c49a874b10ee 0x271c5b884e684b7 0x2f6461a86588b47)))) (q (q (q (w 0x14f429d86588c7b 0x9bc0aa833e8a77 0x30c012433f84e2 0xaf45b283ad032a) (w 0x50c06240c3819e 0x33e08f80cf0586 0x4745ed80c31615 0x33e06780c3823e)) (q (w 0x16aa08fc2ff152d 0x2e06180cf0016 0x14a061c11f0065 0xaba067c1b3036a) (w 0x1cc40fb411f8172 0x34aa0cac98d0d4e 0x53458a41b38532 0xc46011831083ef))) (q (q (w 0x29a229ec56d0ce9 0x115c195838f034a 0xcb463885d68b57 0x194e0cc862b0102) (w 0x118c04083790e15 0x1a146c0437981ee 0x19d66cd8bc48cdf 0x2852046c08d07ad)) (q (w 0x2bdc171811d0232 0x1d04258411d8602 0x114a171c45915a2 0x234511429f853e) (w 0xca41be408d95a2 0xdf65688a2307ae 0xf5e29f822b1785 0xc3e309830f063d))))) (q (q (q (q (w 0xc7e55885111551 0x390423186c70a21 0x17bc68744539222 0x6aa2f7c4fb0b26) (w 0x1a7a0d4c1a903da 0x17c13941ab8cc2 0x138202fc0130532 0x7b60a285e110fa)) (q (w 0x9ce1498dd304e1 0x2932149cbf31031 0x28ec24f8ceb01b2 0x9f43db40d9894e) (w 0x1e643888da489c3 0x2cbc0ab46619032 0x19ee2668ad28cf3 0xc0448b80ed11d1))) (q (q (w 0xb1416583fd0f8e 0x19fe077811481db 0xafa1c6c38d0881 0x12c215fc4ef09a6) (w 0x71c5f5852b079e 0xb8a220c0050606 0xf6471042e3943a 0x141be82e308b2)) (q (w 0x18bc47142e39ae6 0x4e609c817886fb 0x14aa342c4691865 0x16a46fe468f8766) (w 0x14ac2278d888d6b 0x1ade52f81c31b0a 0x1b363fb83891369 0x217a367c4cd006d)))) (q (q (q (w 0xe740da86dd8362 0xe7436e46ef8742 0x146c28e82450742 0x28321cec71d138a) (w 0xf236ec48d082a 0x12ac40c879916ba 0x213c2fd881f014a 0xa742364701884a)) (q (w 0x18bc3cf8a351226 0x1440586dd1032 0x1ff2380c4250e02 0x7417d471190ca) (w 0xd242a4854b0da2 0x4414289650dca 0x1e644ed877f097a 0x1094427862f111a))) (q (q (w 0x1f6c3888819082a 0x2d1c178866485f7 0x24946268c350c7a 0x152c09988bb0eb6) (w 0x194471886df0dc6 0x109442784bd12ca 0x207c3ed8197082a 0x202c63c86dd05f6)) (q (w 0x1094380800f102a 0x109430d80a485f7 0x8646b181768693 0x22c431484d104ca) (w 0x5de31785930f3e 0x5dc1bf888d0bdd 0xd2440f862f1226 0x162c3d8417785f6)))))))) (q (q (q (q (q (q (q (w 0x41c4df876684cb 0x391c3bf82650522 0x10940078c791016 0x41e0bb88150ffa) (w 0xbec083829d1279 0x90434080be820f 0xbb4026804f0642 0x26c423b847904c2)) (q (w 0x1bc43548263018e 0x1bcc3cc8cbb118a 0x2eec349888d0dd6 0x202c72387b100e6) (w 0x1dfc3fe8425001e 0x395c2fa82770522 0x3c63c82fb0a0a 0x207c317842502ee))) (q (q (w 0x9fc2754073820e 0x263c0cb8581069e 0x10941788c41108a 0x20543cc8cbb18f2) (w 0x2945fd829b001e 0x28a440f84250f62 0x141403989d508ba 0xa444ea40a585f6)) (q (w 0xbec0398505014a 0x10940bd82fa80e7 0x29603985fb000a 0x1cc44db829b0f31) (w 0x27542fe80370eba 0x206429f82fb099a 0xcdc48340bf80e6 0xdc5ff8b330efe)))) (q (q (q (w 0x14fc17d87b1099a 0x2fc3fe80731032 0x24a421280a518f2 0x1dfc3268bba817f) (w 0x1cdc08984aa820f 0x1d6c37180c70096 0x17ec148859b0bfa 0x256423481070f62)) (q (w 0x31e417d80bf08ba 0x206429f8425014a 0x4cc02940a580e6 0x1bb447c88a515b2) (w 0xcd43368d1f0e12 0x17f460f80ed0eb6 0x24a434289590efe 0x109463c853f05f6))) (q (q (w 0x202c20a80731032 0x16f41148a6a80a7 0x15bc3448401141e 0x272c398863b0db6) (w 0x90412185f10e12 0x1d6c3ae83350676 0xdb42fe8c1f1906 0x1cc40c853f05f6)) (q (w 0x105402987b1017f 0x20546f9880b18f2 0x10942fd80a5001e 0x31e405f405380e6) (w 0x3c4058415102a 0x109417d805309fe 0x27a46b38888814b 0x2943d880ed0456))))) (q (q (q (q (w 0x13fc3cc800f1be6 0x10942fd80530a16 0x14e039881905f6 0x205c01b85310cc1) (w 0x18bc08e40739032 0xd943178532814b 0x2fe27f869d08ba 0xcb2063ca2f1455)) (q (w 0x19e31780670bae 0x13442678e290b1d 0x41e62c859081db 0x47662689250cc9) (w 0x134c25686b719b1 0x2c26a8ce30b96 0x5ee333800e82ef 0xc720cbc59f1455))) (q (q (w 0x972082c317020a 0x326a0b1c16305d6 0x164c471838107f2 0x14ac159861284c7) (w 0xcc2cc854d07ee 0xa7a132c3050606 0xcc426c427f8a0e 0x1bd4123839c853f)) (q (w 0x10b441d805085f7 0xfac51c8b60860b 0xaea19bc743126a 0x90412e43498cfe) (w 0xbb4424425d8e52 0x119402f8d3885db 0xd3e492857480bf 0x17921bfc8e51add)))) (q (q (q (w 0x19fc161425b84b6 0x6821f5c06d073b 0x231c54a82ad02aa 0x1ab4173823f0596) (w 0x19543a1885b0e8a 0x13d46b741a18e9e 0x4260848ad8885b 0x136c4b9897d08fd)) (q (w 0x48c037809c88d3 0x12ae31688e2813b 0x1a256c1190e41 0x12a406c44f581de) (w 0x142e0e38a2a81b3 0x2fac4604533969e 0x189451581c70882 0x10dc1c445758d42))) (q (q (w 0x99431444378912 0x362a132c58d0c5a 0xcd420b458b80c6 0xc122c7c08f0666) (w 0xc1632e8b7f0ce2 0x170448b811504dd 0x326a2ccc28f0602 0xf922cdc1f3097e)) (q (w 0x2f121f2cb6f0b82 0x2d3a2ebc27118b2 0x15ac63a45ef98ca 0x1da44e58a8a8ad7) (w 0x20431582168be3 0x207402987ec842f 0xdf4052463d8086 0x22c44a40a58602)))))) (q (q (q (q (q (w 0x18d40fd86c686fb 0x7ee2fd863d0c0e 0x130a31ac2b512d1 0x18f42698de109de) (w 0x17ec31e8291049a 0x207c10d861c8987 0x2a2c148824c89df 0x13bc3b489cb0436)) (q (w 0xdf440a44ef8bf6 0x130c27785ad102e 0x7ee40f81fb0c7a 0x20721bec4d31bb9) (w 0x7ee0fd84c38086 0x2d2202bc46700ad 0x5ce0fd830102e6 0x2d2409f839d14a1))) (q (q (w 0x1a1cec1fb0602 0x294450a80ef0232 0x5cc1ce82750732 0x23a2003c1fb0602) (w 0x2a5a0b9c1fb0602 0xca468e439d898e 0xe761ce8d5b17ae 0xe746cd832915a1)) (q (w 0xc0431e800702e6 0x13346b3417383f6 0x7320b9c173073b 0x9d41098179099a) (w 0x2d3c48b80f1022a 0x133454b44ef8602 0x454161821302f2 0x13bc07e8b4911d2)))) (q (q (q (w 0x5cc0fd83010622 0x6f401944ef800e 0x104c1fd84ad05b6 0x13bc31584b71476) (w 0xc0431e8173000e 0x104c10b400783f6 0x1c4d0863d0c56 0x1ff20b9c1fb0602)) (q (w 0x18043ad86ed153e 0x6f6162880b0912 0x51440c853f03ad 0x10ec19785eb035a) (w 0xb1431481bd087e 0x245c00b830d0d66 0x374c04380cd0586 0x33ec269837d1ab6))) (q (q (w 0x9bc034863d0d36 0x2941808007052a 0x2960b9881d03f6 0x5ce00f80ef02f9) (w 0x9bc0528a97022a 0x1c14a88990d36 0x2f5a003c1fb0602 0x2a5c02c8ae102f6)) (q (w 0x9644d08c5b04de 0xa54003863d0016 0x140406a40a59132 0x6a46e2417b8a0e) (w 0x350a0bec26b17ae 0x2dec15a85ad10b2 0x35243828047103a 0xa5c00b817d19fe))))) (q (q (q (q (w 0x1440f800b11a2 0xa54003817b11ba 0x294172863d19f6 0x29418a8cd8814b) (w 0x2652052c0070c7a 0x1c1416284db028a 0x16b440f8d4906d2 0x1c023881d000a)) (q (w 0xa5c33180d482f7 0x9b40a084d71942 0x2c087817b05ca 0x29605280070c7a) (w 0x351206acb35152d 0xcc5bd84890dfa 0x361406a82e505fa 0x2c05284d1099e))) (q (q (w 0x207431e8005103e 0x2f6a052c007008e 0x1c0058ae105fa 0x23740d38ad10c7a) (w 0x934003863d014a 0x1c023863d000a 0x5dc6f9400b8522 0x2c2e584cd093e)) (q (w 0x1e31e8007000a 0xb5c1e783cd087d 0x2eb2005c5290582 0x330c16b40a5861a) (w 0x2aca06ac2c10a56 0x29406a81c30566 0x37844b4811b0016 0x2e269800709aa)))) (q (q (q (w 0x15a06ac4590905 0x35404984670b2a 0x43e31584128127 0xecc19383cf087d) (w 0x297c29583f702ef 0x13344418df282f7 0x3408b80a502f6 0x134c26a8d85008a)) (q (w 0x5ee003800b0572 0x10ec21f84630821 0xea4661852a82fb 0x346c2817b0962) (w 0x1c08b80a502fa 0xae426a84d3008a 0x154347417b8016 0x5ec0878853094e))) (q (q (w 0x11400680a502fa 0x45c26984d51b0a 0x2e003800b0572 0x9452e84b102f9) (w 0x2c0be8beb0016 0xf741e7852a814b 0xb0a052c17d014a 0x135405284d3008a)) (q (w 0x134c58740a58016 0x29600584d5014a 0x70c02282b71565 0x43e05284d509a6) (w 0xbc6f0809312d1 0x3f401284d3000e 0x2940e1810f057a 0xd6a017c00b09aa))))))) (q (q (q (q (q (q (w 0xbc70a896901aa 0x2940e180fd004a 0x43c15e84d509a6 0x15c544402f8016) (w 0x135400384d3005e 0x37844b4405788b2 0x1354269810f00ae 0x1354269802f1ade)) (q (w 0xbc0058526805f 0x13340218df28017 0x134c065830d19c6 0x2e01784d50016) (w 0x1a82017c67b0c3d 0x2c3f64057832e 0x2e021881d00a6 0x17541fc819309ed))) (q (q (w 0x165c3138d0f0f3e 0x13e42c9862f0d96 0xd1c19281488127 0x29622c80d5087a) (w 0x1dfc2ff827b0889 0x73c0aa82c50ffa 0x16b400b84c70472 0x3dc262881d08b2)) (q (w 0x14040218bff0536 0x2c00387b101a6 0x27b43fe40d58c7a 0x52645980a4821f) (w 0x35ac39786ed021e 0x2064002880b0f62 0x223a087c5c90efe 0x17cc38f824312c6)))) (q (q (q (w 0xb4439687310cd6 0x15744db841b05a6 0x8ac08780390ffa 0x205c40c87990a62) (w 0x35431e85c90f62 0x14405881d000e 0x10c049800b006e 0x14c41778a668073)) (q (w 0xdc40b88190f32 0x1ec401c881f02b6 0x207400380d50016 0x116408640398086) (w 0x2e2c60f40938c7a 0x2343ed85b70912 0x23f4389872d00c2 0x1c40c88150116))) (q (q (w 0x16c40e85ad08b2 0x24c01b80390c7a 0x1c03940938016 0x130c04980390016) (w 0x207c0498cb880e7 0x14c01c80070c9e 0x2c0398081103a 0x8ec33b861e81ab)) (q (w 0xe4003864f103e 0x207406a800b0b5a 0x2d1a086c0730102 0x147426f80eb0262) (w 0x1c7c19785ff17b2 0xeec568870911be 0x292c24487690ece 0x31044ce893f0c3e))))) (q (q (q (q (w 0x207c04987b105de 0x16b401c80070c9e 0x20440e80d50016 0x22e2049c10d00e6) (w 0x1c2bb808b0ece 0x354040881d0b5a 0x1cc327881f0126 0x22c57340938016)) (q (w 0x20440e80d50b5a 0xe400380930476 0x2c039864f103e 0x24e01c881480e7) (w 0x2c01b80070cc1 0x10c6b940d58072 0x35600580d5021b 0x182086c00b0219))) (q (q (w 0x12ec49a83ab08ce 0x106c021881d01ee 0x4344058039000e 0x1ff400580d500b2) (w 0x1c643404380e6 0x1bda02cc0930016 0x1e6412183310926 0x1bd453e89911a8a)) (q (w 0x1862d6890b11be 0x1843898cbb09d5 0x14405841b102e 0x1c3d8835700b2) (w 0x207400580930072 0x1f6a01cc0430102 0x1c01c8c8719ee 0xe6021800b0126)))) (q (q (q (w 0x16601c80f70fb5 0xd5c4468269103d 0x1c3d8803900b2 0x1ff400580430126) (w 0x342003c63d00e6 0x16b4302400b8276 0x234c16586a311be 0x96404b808d0912)) (q (w 0x1dfa01cc0070f8e 0x9643fe80390106 0x1d4337403982fe 0xef2021c259102e) (w 0x1660bf80810c56 0x1640cc81fd0ca5 0x9640038039103a 0x2c043a08a5e8073))) (q (q (w 0x28ac10a820f0822 0x19c25f862908b2 0x166003862f0b1a 0x18615f8e150149) (w 0x3ec162862b07b5 0x1640308803155a 0x96400387c70072 0x141c3cc403982fe)) (q (w 0x2e202cc4591452 0x278406082af06a6 0x272c39886ab138e 0xffc3ad875d0eaa) (w 0xb9c11f867902ae 0x2b42033c5310596 0x206403384890466 0x1f1c40e82cb102e)))))) (q (q (q (q (q (w 0xdc002880b000e 0x14441e8406780b2 0x16422c806700b6 0xe601c87fd0fb6) (w 0x96401c80610ff9 0x20740038df68073 0x96404684890102 0x1f1c17a8ae711be)) (q (w 0x207c12c8083000e 0xa443d8803900b3 0x1643d840618886 0x16603088db0c5e) (w 0x20746b385ad0115 0x1ce6b3881680cf 0x207c02c8067112a 0x20403088db0c5e))) (q (q (w 0x207402987ed102a 0x138c18f40598102 0x1c2a030c62b0102 0x19e315808109c6) (w 0x213c26c89b31361 0x19c1da8aa50fda 0x18ac3fe890b118a 0xed455280fe80cf)) (q (w 0x22c030818a8117 0x18ac03386a30dd6 0x1863bf84e3000e 0x1414033c92f1031) (w 0xa7405a85f90032 0x119c00387c711be 0x22e3bf80530fda 0x641fe8cb70719)))) (q (q (q (w 0x1c05a80630936 0x62c00cc29708ce 0x138c003808b0d46 0x1dfc40e80530fda) (w 0x136419788408117 0x24bc29f875b0e12 0x1c3e3827f1032 0x207402987ed08ce)) (q (w 0x64041408d8efe 0x23404588151666 0x1dfc40e80530fda 0x160c59983788033) (w 0x42a041c0190efe 0x2f45b88afd0242 0xf0c2a180690172 0x329c0ac8d59048e))) (q (q (w 0x1c429e8a01067e 0x1ff44e5866d0de2 0x169c3b487670eda 0x15b44ff8c3d05e2) (w 0x18ac40f89d105d2 0x1dfc14e822b0e16 0x20440c8799102a 0x105400387c70032)) (q (w 0x20c3f6800f1016 0x6d42478d2e80e3 0x14744d883a10362 0x1c7446583b70a36) (w 0x1c14386852f16de 0x205c3fe884f061e 0x13344ed8037095e 0x1f1c002880b0c56))))) (q (q (q (q (w 0x20c3f68819000e 0x2043bf80711666 0x30f401e40838032 0x1e6440c808b85d2) (w 0x207c00c808100e2 0x1c600387c70106 0x19b411f85a70f61 0x105456989ff0ed2)) (q (w 0x1fb4315880b103e 0x28c02d8b89001e 0x2043bf80070f8e 0x35b2041c0710032) (w 0x207c1748ad30be2 0x1c3e3881500c2 0x1dfc0388aa50102 0x12ba030c0830032))) (q (q (w 0x34c0408709099a 0x1dfc0388aa500c2 0x1b3c4ff40838032 0x18ac40f80830ed2) (w 0x204038806105ba 0x1c3e3877f0032 0x72c0348cfe8033 0x1da43528129052a)) (q (w 0x133402384071016 0x6404b80811032 0x207c00387c705d2 0x181c05340618ffa) (w 0x2a143b486a50252 0x1c3e3881f00c2 0x1863fe8019012e 0x140408980170a6d)))) (q (q (q (w 0x6404b800708de 0x1ff4002880b0836 0x15e4237401780c2 0x6404b8007002e) (w 0x184002880b0836 0x11843fe40178ffa 0x1ec413d823f00ea 0x1f1c002880b0032)) (q (w 0x35b440f4061800e 0x4a4352876900c2 0x6404b800700ea 0x227a038c0170ffa) (w 0x1ff40e580691632 0x272c0388819102a 0x207c1748d6d0ed2 0x20e00b80070f8e))) (q (q (w 0x202c0578cfb1515 0x2b4c03885dd0106 0xba46b687691396 0x5c00387c7103e) (w 0x25bc64c86ea8107 0x14c3f68cfb0fb6 0x2363fe80070f8e 0x2a0422583a1019d)) (q (w 0x1c6438f86bf1126 0x2a2c29683e10e26 0x33d403e88170ca6 0x1f1c30d8819070e) (w 0x14405841b000e 0x20543ed83570c56 0x17d42fb846d0ffa 0x23440e862b1816))))))))) (q (q (q (q (q (q (q (q (w 0x20c002880b0836 0x25c40c8071052a 0x1ff400b88150032 0x37c0cf896e80e3) (w 0x1d9c24c86ed0d5a 0x7242a4854b0ed2 0xba41b48a851912 0x18bc3ed881f06ae)) (q (w 0x5c40a85f50762 0x1f1c16585070ffa 0x207402987ed000e 0x5e14d80710102) (w 0x205c24485cf0aa5 0x1f1c296852f0c22 0x20440c862b000e 0x8243ed805b0fda))) (q (q (w 0x1bbc54040718c36 0x1c7440b80370a3a 0x13c244870517ea 0x1aec4b284d9009a) (w 0x1f6c427881500e2 0x82440c87ed0706 0x186c040805b0c56 0x1c3e380051016)) (q (w 0x23e419786e880e3 0x1ec43ad870909b2 0xb8c40c80390bfe 0xec45d38507102a) (w 0xb2c3f6845911ba 0x1c3e3881d00a6 0x1414d80170886 0x16c2da80708073)))) (q (q (q (w 0xa6c00b80190072 0x7a201cc0051016 0x91c0c0405b80b6 0x19b439884bd1232) (w 0x1dac38486e31396 0x202c4ff84150ed2 0x1f1c40a800f15a6 0x20740408819000e)) (q (w 0x1af2007c7ed00a6 0x20437a8767099a 0x1ec400387c7047e 0x20740c2800f089a) (w 0xa6c02d87ed00a6 0x5c01c881f02fe 0x202c266804680e3 0x6140078071082a))) (q (q (w 0x16c3f68053103a 0x5c14d8039103e 0xba461e400f82fe 0x1c3e3862b103e) (w 0xb2c6b84017902e 0x205c01b8017103a 0x1c3e385f5099a 0x3c3cc88190456)) (q (w 0x1ff431588da802f 0x15444ff841b103e 0x1cac02388bb1016 0x14bc68589b7103a) (w 0x1c3e38817006e 0x13fc26688190bb2 0x4040078799002e 0x1ec45a88072802f))))) (q (q (q (q (w 0x1643fe824b06ae 0x207c12682e90fb6 0x1e6400c80070f8e 0x1fb400b8815001e) (w 0xe6040881d00a6 0x18bc20d88db0ff9 0x1fb401c80051016 0xe6040881d00a6)) (q (w 0x1f1c40b80370a81 0x359c023c819000e 0xb2c55687b100b7 0x1fb446d862b103a) (w 0x202c20d84150ffa 0x206400387c7000a 0x205400787990072 0x48c4244071802e))) (q (q (w 0x5741f183c30082 0x26dc2dd83170636 0x1cc432a84e709d2 0x1da43b5876f1396) (w 0x207c1748ad313fe 0xe440c822b00e2 0x1e6414280070f8e 0x5c40a8019001e)) (q (w 0x227c04886b4802f 0x1c3c1628c048073 0x1484257830f05ca 0x11740408005099a) (w 0x14c40e862b0bee 0xa1422e85110fda 0x18ac2fb85f50032 0x207404088190456)))) (q (q (q (w 0x3c3cc87ed00a6 0x175c08383768083 0x10423684ff00c2 0x207431585f50bee) (w 0x6404b87ed00a6 0x114c0304041801e 0x1c600780810c56 0x1ce231813d0fb5)) (q (w 0x1cc2fb862f00b5 0x57c3d8803902aa 0xa1404b8071103a 0x5c00c800f0f32) (w 0x205402080070f8e 0x6543d8405b8ffa 0x1c3e3852f0072 0x133401b8817012e))) (q (q (w 0x206400780190ffa 0x4a201bc05b0f3e 0x26f4348885b0d8e 0x1f6c008803702aa) (w 0x16c3cf87251032 0xa1404b80070ffa 0x10400c800f0f32 0x11c1ce80748023)) (q (w 0x206440e82cb07ae 0x4446d862f0c56 0xa1400387c70082 0x4600c800f0f32) (w 0x1e64003808b0f8d 0x3c0808819006f 0x28201cc011103e 0x106040805908ba)))))) (q (q (q (q (q (w 0x7641f181230cc9 0x26dc2dd831b01c6 0x272c39886551236 0x27fc3b4876b0ede) (w 0x10440c8ad30456 0xa1401c881505e2 0xba400c800f0f32 0x1c3e38011103e)) (q (w 0x16a42c880cc8073 0x5140c18155113e 0xc5c16283fd132a 0x1a5435286550252) (w 0xa1404b87690ede 0xe43fe82e90032 0x1f1c008881f0456 0xbc0078799000e))) (q (q (w 0x1e642d88c3d102e 0x1c3e382e9001e 0x25ba020c011103e 0x9343b487db0dda) (w 0x56c3f68815150a 0x2064040881d00a6 0x207c01c87fd0082 0x1c3e380170022)) (q (w 0x1a9414881288023 0x1c0088019012e 0x39543e340178ffa 0x11ba020c0070073) (w 0x14405841b0522 0x1ff400b87690082 0x4400c8097000e 0x33dc51a8058802f)))) (q (q (q (w 0x2040ad881c8083 0x48c2a48222808f 0x89c18c83950b02 0x8fc37d838512fe) (w 0x205414887b11976 0x10440f82e9008e 0x14c16587ed002e 0x1c3e38081103a)) (q (w 0x640078799050a 0x32ec1ba40178022 0x641428037102a 0x3c3cc80171032) (w 0x4414887b1047e 0x12ba01bc0070f8e 0x1e64266881716b6 0x207c05f80171032))) (q (q (w 0x25c0078015006e 0xa440a440418032 0x5c3678040808f 0x3c00a80bf008e) (w 0x207c0088019012e 0x12241e04041806e 0x26c1c386150fda 0x20742d0831b0c56)) (q (w 0xb2c46286970d72 0x1a8c35386a5058a 0x20540c58043155a 0x207c002880b0082) (w 0x8ac00c8285006e 0x3c3cc80171032 0xa443d8823f00ea 0x3e00387c70022))))) (q (q (q (q (w 0x1d440f802f080d 0x1ff409486a50ed2 0x1c00c8097001e 0x4414880171032) (w 0xa440078060800f 0x202a003c0070022 0x346413a400f800a 0x32c26440118282)) (q (w 0x4600889691b0a 0x32da00bc0071035 0x162c6338d2d05ae 0x2e3200cccd707b2) (w 0x2dfa017c0070b16 0xde214842b009e 0xa0a020c5930701 0x36c2d14043800e))) (q (q (w 0xaec27a82c2808f 0x1fdc1c481d480a7 0x14a02cc0051016 0x7c08a405b9a6e) (w 0x174200fca97039a 0xcc1f8804303de 0x13c426784f3018a 0xc0413a814102f2)) (q (w 0x1d7c2ff81b680c3 0x11e437c86c10dc6 0xc2c21c83890156 0x92416b80151986) (w 0x3494515832d051e 0xaec2e185c7058a 0x5e452d80b711c6 0x14405861b152e)))) (q (q (q (w 0xc04137827704ea 0x1c030855b0a5a 0x14c08c82c280c3 0x9d40028061027e) (w 0x5cc00440538602 0x59c54b811909ae 0x1413a805302de 0x7c1a440538602)) (q (w 0x50c02d401f952e 0x141808053003e 0x1782029c4c7003f 0xca400b843706d6) (w 0x9dc0298d9b08a2 0xfac10981c518da 0x7c0188301000a 0x135c077800880a7))) (q (q (w 0x84c0ba82bb0586 0xb402982750732 0x7e1808005003e 0x1ee2029c0070c71) (w 0x16e0038773046a 0x2f42030c35704b5 0x1c634c863b0372 0x116a039c2070b0d)) (q (w 0xf3c65440198032 0x184c5fa8b6f0c52 0x18b4132858d0ab2 0x189452a407d8a9a) (w 0x103426d40819456 0x237c2fe838900ca 0x20e2ef87451216 0x20c045c07d1039))))))) (q (q (q (q (q (q (w 0x14b403e8005002e 0x382a041c54f14be 0x20c40d881d129a 0x20e003807d0a5a) (w 0xecc1e586251a25 0x141818dab09a6 0x23651580310106 0x17843e381a10f61)) (q (w 0x1c6e5881b107e 0x10fc28980948123 0x134c6b78de108ae 0x28ac04184d5099a) (w 0x1f400283890912 0xa241c84093800e 0x1dfc40d881d0f8e 0x1f4048809303e6))) (q (q (w 0x16340468a2b099a 0x180441c4091800e 0x1b04480875f0bc2 0xe2413b847b0df2) (w 0x1140a9817704a6 0xecc5d58023016e 0x14ac16284d30736 0x23404881c70576)) (q (w 0x202c515803109aa 0x20c03e858d000a 0x3cc23d4045800e 0x14ac05b86010736) (w 0x2040e38bab058a 0x236002880b1456 0x9bc12881171a51 0x134c6cd8de112d2)))) (q (q (q (w 0x24626a8005051a 0x237c47386310f81 0x2074146894b0712 0x246002880b0122) (w 0x1a7c18b81630459 0x13b4165823f04fa 0x152c3e380750f62 0x195440a808b1c16)) (q (w 0x1d0c3a788df10b6 0x1440585df0e8a 0x11400b809102fe 0x1162d8807d099a) (w 0x12fc21684410065 0x22e26084d508ae 0x15d2048c4b31add 0x1142c6807d000a))) (q (q (w 0x10fc28584108127 0x134c6f0808b0126 0x1142c6808300fa 0x1644a386f88117) (w 0xcc5d580b7011a 0x12fc00283890982 0x114063801700fa 0x116045858d0106)) (q (w 0xc4421f8d39068d 0x13540bb81530752 0x195c0178c650a56 0x3684048402f80c6) (w 0x14542f7825480b3 0xbc0df84d51b42 0x1c0028b95058a 0x9c2c3402f903a))))) (q (q (q (q (w 0x9e32181dd02b2 0x1ce1ac8073194d 0x1cc01384d50069 0x2c1c276865d0e4e) (w 0x124c2488799050e 0xbc3fe88a5103a 0x237c34b8877126a 0x1d143a587431216)) (q (w 0x205430d85170bbe 0x1c40d80051016 0x25a46948250804f 0x59c18083091b42) (w 0x1a4146827104de 0x202c4f68a9f0f62 0x177c3a18935000a 0x9c00b87fd0efe))) (q (q (w 0x20c02284cd0b62 0x10fa017c58d00fa 0x36b4244803590fe 0x5142ef87451216) (w 0x18c2c58c67058a 0x16c40138017005e 0x133402280830b1a 0x11da013c4d300fa)) (q (w 0x228c369802f874a 0xcec37889350cb2 0x1d0c16982d1066a 0x177c5ca8b830e8a) (w 0x20743f687fd102a 0x10e400283891016 0x114013881b0c36 0x1c28b807d099a)))) (q (q (q (w 0x1160038512804f 0x11c2039c0070a1d 0x1c319407d800e 0x22e00388328107) (w 0xa82046c0070c6d 0x1c4ee4091800e 0x2560038b8c8127 0x83204dc0071b45)) (q (w 0x1c28a40a1800e 0x28e2538b22800f 0xe3a045c4e10115 0x140c1a540a588ae) (w 0x2ae14783e4814f 0x16fa011c0230fa9 0x9ec04e40af84f6 0x160028598813b))) (q (q (w 0x23b205ac4730d99 0x123401440bd8c5a 0x2fe1d6880a8053 0x202a060c4b51015) (w 0x12e440540c5875e 0x33e251880a818f 0x202a068c49f1015 0x129440540c98192)) (q (w 0x356250880a81a7 0x202a06fc49d1015 0x121c40540e39b0a 0x35e23980d681e7) (w 0x2207bc4730765 0x11cc264400988e6 0x3fe316826281f7 0x406635821903e5)))))) (q (q (q (q (q (w 0x179a083c16d0335 0x32d4012856105c2 0x42e14684cd0162 0x2c408585571925) (w 0xcc6fe825105fa 0x338408d84cf0a8e 0x2c6268827104da 0x42e2ef848d0e8d)) (q (w 0x4363a282fb0e85 0x182087cbbd0af5 0x18b430640618836 0x45626681d28227) (w 0xa3c6e98cff01d9 0x265a076c4d1099e 0x45e08a84cd0956 0x18b405e8519046d))) (q (q (w 0x133470940bd81fe 0x326c18380bd1032 0x2f62968115022e 0x9c2d681131039) (w 0x35cc02985ce81ff 0x18641248968822b 0x3dc01083cf01ae 0x9d41098c090a56)) (q (w 0x13542698d9b0cea 0xb4018800f0b3e 0x265c010c3071a12 0x3fc2968a2b022a) (w 0x13c0c34031817a 0xb1446a8477021e 0x269429c87ed0912 0x207440b8d271346)))) (q (q (q (w 0x106c296865f102a 0x21dc3a286f1001e 0x19543a189350e96 0x13e3bf85df0e9e) (w 0x13c05ec2890efd 0x63c09c404f8b5a 0x1a455b8271015a 0x24d44d484490096)) (q (w 0xa3c3a28743118a 0x75412280b880d3 0x177a05cc6f10dea 0x1714007841b00d2) (w 0x3f45bc862d0912 0x1fb429689a3134a 0x16b4027881d1a4e 0xe8423b404f8ffa))) (q (q (w 0x30a034c6f10172 0x346c26780c101c6 0x46406b40b989a2 0x31c06080328187) (w 0x9541468c648183 0x30244778e3b04a2 0x2c18940d785b2 0x8f4005402d805a)) (q (w 0x38c079400b8582 0x3fe5e58bd281fb 0x3fa087c333082d 0x3ca07fc75b0ed2) (w 0x135407140c98192 0x134c1b1411589a6 0x33cc6d0411789aa 0x14742be83a28243))))) (q (q (q (q (w 0xaa423c41238a3e 0x3e430c41298bb2 0x4ee0128a3b0876 0x188c0b2838b09ad) (w 0x135a09eca2b0c4a 0x8bc1c5813d0376 0x93a09ec6231456 0x2941af8a69034a)) (q (w 0x115c09e8b6f02a2 0x2dbc3b2413d8146 0x1cc04980a51b42 0x12fc051840f027a) (w 0x2962af813a8127 0x2dbc0a8809304a9 0x29622b80a3014a 0xbb209dc293102d))) (q (q (w 0x9f43d8413d85d6 0x6ca0a1c017027f 0xb4004414985be 0x194484808c805b) (w 0x55630a861902a7 0x18520abc1670b21 0x6740224159811a 0x1dc20adc5cd0ba6)) (q (w 0x93c032802502a2 0x9dc5b7865704a2 0x7920aec0170286 0xa1c3cc415f868a) (w 0x9ca0b2c01702c7 0x25a407a80ad031e 0x53421f83431ba6 0x126c031865702ca)))) (q (q (q (w 0x574253814304ee 0x336a056c017017a 0x84413740f599c6 0x10b426880a482bb) (w 0x1d92052cd2708ae 0x115c21680a50122 0x22ac51540a58c2a 0x28aa0b2ccd7164e)) (q (w 0x7c40a08623043e 0x157c64d842d03d6 0x50605184bf08ae 0x25d45f48065087d) (w 0x30c4b441678c32 0x366c1b0801102db 0x115c2698de11bbe 0x860108a2a8023))) (q (q (w 0x18c0af4173899a 0x54e0a9843e82bf 0x14b40a9832f12e1 0x54e00b86150c32) (w 0x2a146e889af0f99 0xdbc2b241758c42 0x1f6c40c881513c2 0xcbc04d4177902e)) (q (w 0x5dc09d41798276 0x10fc0bdc8b302ef 0x14b42f4874b10ee 0x17a43a2890b13e2) (w 0x14b46938017015a 0x59a0a9c1530c32 0x2aaa0a9c15309a6 0x178c3a188bb083a)))))))) (q (q (q (q (q (q (w 0x5f610d8a8a82cf 0x1e12a8151000d 0x207c10d88bf0f61 0x60e00b88b30303) (w 0x1e12a814f000d 0x6160a98a3b0306 0x1d2c43b88b302f9 0x5f605680170bd2)) (q (w 0x349413380090579 0x3684127832b08aa 0x12a406880d900ba 0x22cc02ec8cd0862) (w 0x17a43a188bb02fa 0x5c0568153030a 0x68c1728aaa81b3 0x1d0c45d803882fb))) (q (q (w 0x22ec06c817d0073 0x5c51d85e90e86 0xa0206cc0ad02a6 0x20243e987a50836) (w 0x5f420e86210f7a 0x5f62f487431176 0xb61a6802d0045 0x1e643e388bd1889)) (q (w 0xd1c016881f0f62 0x195c0a4817d19ae 0x5c05680d900c6 0x129c2548a3b01a2) (w 0x265c0bd402d82a6 0x349c2f4874b10ee 0x36600b80ad005a 0xd9a0bdc0071475)))) (q (q (q (w 0x5c06c817d932e 0x3854016c02d1a4e 0x1f450e843c81b3 0x3640bd4185894e) (w 0xfdc07a417b82a6 0x30c036c31300da 0x134c0f38d9b12d2 0x3640c2817b04aa)) (q (w 0x28ec26a84a901a2 0xb41c38153011a 0x2407b80f48187 0x70c011831300aa) (w 0x18c32b816714ba 0x5c056808d0186 0xe1c25384a901a2 0x260a98a3b005a))) (q (q (w 0x5cc269807d00b1 0x28ec2aa84d502f6 0x156004802d02a6 0xe6c3fe841b08f9) (w 0x8c18680b70a56 0x18c06884890bb6 0x5942f487450de2 0xb400b80ad0aaa)) (q (w 0x15462e81e70012 0x13340c581531476 0x216c03181490cae 0x28ec02a85e90e86) (w 0x5c0568153005a 0xb620d8b9c8013 0x1d0c37888bb0ffa 0x2b42f480558e8a))))) (q (q (q (q (w 0x55424480d1103e 0x215c2f14059802e 0x5c056881f00b2 0x22cc03983ee80b3) (w 0x1d0c45d805c811b 0x60c0aa88b30bc2 0x166056801700b2 0x135a02ec9c101e5)) (q (w 0x2440a6818d09ee 0xd041bd825504a2 0x9e205bc43b087e 0x2dc12a8251051a) (w 0x56430c825f19aa 0x5a205bc00900b2 0x30e2f1874310b6 0x11e44e282a90f8d))) (q (q (w 0x22ec31087fd0836 0x1543a287430de2 0x5c056881f0bc6 0x15605b80d10912) (w 0x25a41b0811901f5 0x1c0a78d9b1142 0x115c21e834104aa 0x2dc0688a3b00aa)) (q (w 0x22d202ac00900b2 0x31740a2843d065e 0x2b402a806308ca 0x11a02ac009002e) (w 0x2c6c04e88890486 0x1ff43bf88151032 0x17a43a2874d0cfa 0x12c155889b001e)))) (q (q (q (w 0x1ec469380ad1166 0x572023c055002e 0x185414681210c4a 0x1e64566881880b3) (w 0x1d2c3988817102a 0x22cc69380ad0bd2 0x164296801700aa 0x16602a8619008e)) (q (w 0x186402c81410149 0x15469380090c2a 0x327c00a808c80b3 0x1084323408d9a4e) (w 0x1b145a684770846 0x136c26c814b0d1a 0x368448586f1025a 0x17840bf85ab0e8a))) (q (q (w 0x14b40fa8095049e 0x12fc049840f19ea 0x74404688b3008e 0x28ec25384350862) (w 0x2b421280590912 0x3c004836d002e 0x5c0be80551a4e 0x10f2023c0551a4e)) (q (w 0x119462e81450bda 0x5c023805580c6 0x7b412a40478012 0x5c056843f065e) (w 0x25d403286190a5a 0x38540234059808e 0x1e02c8a3b000e 0xe6c29581e70165)))))) (q (q (w 0x106c30e84770ac6 0x2400887fd103e 0x135425480d10912 0x1d1437883870c12) (w 0x28ec2f087431176 0x5c02c8047000e 0x1674295408d815a 0x27620783ed0127)) (q (w 0x24e60883f50125 0x24c050842f072d 0x1cc05981e7013a 0x540468d2702e6) (w 0x18240038c9f099a 0x2402c8a3b094e 0x2402a8047070e 0x7802e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1148521271623344281),(3,16980287676),(5,1053945679448416410),(6,873801142919995547),(7,2089050),(8,5152313936133610438997664112803931),(11,120),(12,118211795558553),(14,224855228514332),(15,1148556459149582519),(16,77078356115912627033137335),(17,102815948292244),(19,17114734827),(20,3858478138927955857346986421497822238285725717),(21,222656339492894),(22,945890769034245210116815806551),(23,7018530795329335148237069356728386),(24,140202162446445),(26,1603402427918352420),(27,841827035144225535294028587026),(28,25302122682),(29,1878069770197835800),(30,1892458),(32,9408924972108949676201),(33,1148556459552653502),(34,128108541313192),(36,102266796187730),(39,631422266450287893676720857197),(41,17249042672),(43,1153061708111732923),(45,12215058489),(46,1053963272305459290),(47,117111478624409),(48,36573806482497116448423991),(51,208923316428859),(52,8458029751699805179573771759476780),(54,628950013407452897751135084714),(56,963224948873010087558943883282),(58,12483739711),(59,1540278907021221919),(60,23576045938027306682605586),(61,119998431797099968550330419),(62,119311374549144),(63,7342970121430263846237767754678306),(64,9482775000998735216827),(65,17249059068),(66,968384433085554841),(67,873798943896756375),(68,127008022716567),(69,131953610063929),(71,1878102205388177476),(72,101717040758936),(74,959370086938116260),(77,990909580061507780),(79,9372081028507381202968),(81,1139528917520589001),(83,1148544912062865577),(84,61151384105179070044943191091162890268),(85,1139522868193075353),(86,16980287545),(87,1441182120549802009),(88,8892371085555194585254),(89,129206911991972),(90,12544920993785147252809),(92,70730683811596246573310042),(94,10201538617),(95,129206375243866),(96,14429831258),(97,7896044233144138670136),(98,129206509461594),(99,14429708378),(100,990902981246558298),(101,873801142920011931),(102,106663500767381),(103,139103053652058),(105,139103053258842),(106,121510330343514),(107,9335007368884191158424),(109,1612350795918270511),(111,121510330736730),(113,873801142919979098),(115,563016481055899684),(116,188029843759191),(118,15503646873),(121,120959836307546),(125,139651802447963),(126,8117477226222110130266),(127,8518926508086559994754101569749036),(128,118209782341785),(130,1441184869865881631),(131,72846340961471986327167134),(132,1540278907021287455),(133,563016481123295317),(134,933440039066194784690918350876),(135,15238762551873884405819),(136,66497967581803813602001044),(137,1148557009375387831),(138,129205166891098),(139,129206911991992),(142,1752110270291697710),(143,52174044722018715848550963038495539234),(145,7343049355335212795869379200303146),(148,12765561280204735209523),(149,128655343722617),(156,1035923583082487973),(157,1080992561550098488),(158,215509514051639),(159,12214804537),(161,1491001),(171,7896035226495780937880),(173,633898146676459637211731132581),(175,990909029768831129),(177,11275280441),(179,1144016572148293688),(180,1396233544712765592),(181,8855491114249071943764),(182,58639765169773846534979675),(184,72846340961476385917362334),(186,1720507014755860607),(187,886437612311621318947904520248),(188,594281949134961267622171058232),(192,1144042963649085561),(200,25636626479),(213,167680623869980),(215,57490977024711020390225840203643453458),(224,10920981420936486223897),(231,127007888736440),(233,16913350765),(236,213312839983132),(237,11216124833512066236456),(249,118210252169369),(251,100616656674964),(252,16107151469),(255,1914091971288031279),(256,6491123774565774360724352868352029),(261,8855491066420986871864),(270,129207381958852),(272,940945655644488539371551129641),(280,7890798281476144283454302411104286),(286,103366643802266),(299,1396218151280508966),(302,107605835413450544845873187),(325,4464440851152175808532),(335,195720318099523),(344,1139542662825345181),(358,109416420715180136038219818),(363,13691756731),(376,69825900961833),(379,1720444883556589615),(380,38386272807148185243189276),(386,56494644202895558912453120591285911570),(390,140203773485214),(401,15680101798509191659587),(406,14362984606),(409,227054654545955),(411,933443363796670667058848587832),(423,8458710699116307488826641302667292),(424,7018520887577743580537522093613122),(426,954852741670437013),(430,544997684567212080),(441,886472674627851054566368518217),(446,129207046168727),(447,990910679573176482),(476,1486237360290619461),(479,1531271707766693965),(499,4612231004014105788445),(500,218259165700130),(505,13355929156956256428111),(513,127007888736420),(514,886468435086348482206123966519),(524,229253879095315),(526,139650460467263),(527,213860850753570),(531,14021128846213328314451),(537,1135009372893061174),(540,117661972283475),(547,995364245246672952),(550,127008022913193),(551,1058448729051619482),(557,120960709206169),(559,210015244656687),(564,59157136450922666026787890048545521692),(565,207273646833789),(575,2988723862498156314652),(576,9371900821843076685915),(578,15503171693),(588,3431499767861028945948),(589,117110270623897),(613,77380144848956864553656488),(630,1824166764683681836),(646,1032549597935337824152220696616),(657,1153061707843297467),(658,229260388876347),(665,9408897941714421375159),(666,1603347993502302285),(669,1747465382212231196),(693,1657386792527945775),(695,13578415989046484197455),(697,572023680713482296),(703,1751970081485447198),(706,33854018603831621241389086),(708,38085258972482823352860702),(709,117110606209177),(711,126045755457431391374557243),(717,140202162446489),(722,9371914365631267791001),(726,15704498285),(727,208922913775676),(729,1765473183786131486),(736,103366375219353),(743,1153061708111732919),(749,1148547110213738655),(769,170980165738546),(775,140203236450487),(779,121504424468540),(794,58639949758828816805052564),(797,213859441066002),(799,216058464321554),(800,216059135492124),(801,218257487577106),(802,220456510832658),(804,220457182003228),(805,224855362748446),(810,3547457),(811,117110606323865),(812,213310356422684),(813,2878034374362090684444),(814,217708402933788),(815,1540281106178498585),(818,213860246470686),(820,217708537167902),(824,3252501),(830,3514649),(837,3252517),(843,3481897),(844,3186987),(848,1153061708313059515),(854,3416379),(855,213880648228971),(856,12483289151),(865,3252549),(868,3252551),(872,3481929),(873,3187019),(880,544986138151632969),(883,113262516822174),(888,3416411),(890,27985068082),(895,2804134806976788209692),(897,693329840980671586363211194376),(899,66527701696548),(911,3416427),(920,3481969),(923,101166345371796),(924,127007888703656),(937,195720653922372),(952,92369178271801),(1055,100066833408057),(1057,66525956866098),(1058,8388976681),(1060,215509513912350),(1061,2877989338365145890834),(1063,14228717637),(1065,139104127639708),(1068,23892107372),(1069,3383607),(1082,1531305793096949842),(1083,3481959),(1096,12617678885),(1105,1540287703248683087),(1106,1540287703517159503),(1111,1040449725718405270),(1113,15503892629),(1117,3383679),(1119,69827109437495),(1122,3416405),(1124,25233924121),(1127,25703686200),(1130,4464526444837890097172),(1135,3416445),(1136,563016480049299512),(1141,544996034964021289),(1145,1860056470931521615),(1149,139650796011694),(1151,25703686199),(1152,3449209),(1156,139104396091548),(1157,3416421),(1159,544983389372350486),(1162,127005875314838),(1170,210015244574799),(1178,3383639),(1181,25636626487),(1186,544986138151632964),(1188,8523817022),(1190,3121273),(1192,8121057316),(1201,32342123319906909152313362),(1204,873787398487720084),(1205,4464526443738177142804),(1208,8121057348),(1209,195720318197833),(1220,195720318197837),(1225,1612358492768493606),(1227,16108044397),(1228,1396148323836420118),(1231,1612358492768493638),(1239,210015244656747),(1240,1531274456680013892),(1243,1657386792662171689),(1245,544983389372465174),(1250,27716632626),(1251,1612349146650828835),(1260,8523817070),(1266,563016481123303480),(1269,563016481458847800),(1281,8855491114250145751124),(1287,1657386792527724585),(1289,195720653414436),(1294,13691846853),(1313,1080980467190964308),(1323,188022595969094),(1327,132507057873052),(1328,963886874597425235),(1330,563016481123041336),(1333,107605171330660042675683368),(1340,1711499815500619836),(1346,25636626491),(1347,25637077119),(1349,1612415124798767214),(1350,819747501359702073),(1360,1531273906789957709),(1363,195720250761257),(1377,1657386792661942313),(1380,11806461204855593074729),(1385,131956831412335),(1386,8120844338),(1388,188022327517206),(1391,1040449724912951449),(1409,208915598368813),(1411,195721458720809),(1417,161082882932754),(1418,100616656683156),(1421,229254282010674),(1424,990910129816936596),(1425,990910129817362633),(1426,1531274456948449348),(1427,13624737989),(1442,100065961246871),(1443,2804103279580172009500),(1455,8744810636617775857818),(1463,16980213949),(1464,31133049908326391303356434),(1471,3136257265096450080786),(1479,68727597793340),(1482,68727597662268),(1488,27985420365),(1497,1531292598890307604),(1499,1711436583985127484),(1500,139100771614868),(1508,210015244001311),(1513,1720444883825385534),(1514,1711436583984922653),(1516,25502392365),(1520,2804202359321729925138),(1526,4169315483214023999516),(1530,140754468823260),(1532,70125372288515545213763736),(1553,1697978020294991980),(1554,1711436585126027341),(1555,195721459228708),(1558,66528037658660),(1562,208915598581789),(1563,14094852773211485650975),(1564,1697925783156621341),(1571,94569275646117),(1572,12348530725),(1573,1711563583819587691),(1574,25636626463),(1579,1720571878760570927),(1582,117110606168217),(1583,103912238424172),(1585,139104060407995),(1586,11476992165),(1587,117109331099801),(1589,118209782268057),(1590,1148520721666203814),(1599,1657386792662163497),(1609,138552223965370),(1616,963877533245440151),(1617,64685132308770366667554967),(1621,23891517517),(1627,1135028614817333413),(1633,130306423758996),(1649,132507192090782),(1653,139101912670395),(1656,140754468872412),(1670,127006345191593),(1672,132507192058014),(1675,1040449725718405303),(1683,140204713058517),(1689,1612347497383321641),(1697,103366375317668),(1698,208922913775708),(1705,14832402589),(1708,1612358492499927119),(1712,139651869827258),(1716,206720401080441),(1733,103365435662484),(1735,1085496715363328169),(1741,968380584794800279),(1742,8633923006041897058458),(1744,117111008805013),(1776,129206912041109),(1784,1058458075168858268),(1785,139654890127590),(1796,116561655308396),(1805,69827109462123),(1821,116558635663509),(1827,14363033683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5c00382d902cd 0x28c0614009815a 0x97411f811e802b 0x1f1c09d89970662) (w 0x206411487db0f62 0x1d14356890b062e 0x1d3c32a874310b6 0xedc16280750bd2)) (q (w 0x8fc3014047801e 0x1ec43e381690ffa 0x5c05680470146 0x3c0038b6f05b2) (w 0x1c2023c0091a4e 0x196403582ad026a 0x95c0928999047e 0x8a43ed877f0f8e))) (q (q (w 0x145c18b8319044a 0x216c3a286ad1216 0x17a43a786550e86 0x1d41db87b11032) (w 0x5c1628b6f008e 0xb640048d27015a 0x5c0568015000e 0x260038b6f05b2)) (q (w 0x2b400ac0390bc5 0xe600382d9002e 0x5b2023c6b1103d 0x13542698de11b36) (w 0x5e202ac2e105b2 0x2b403e837f09aa 0x349c5b784a7002e 0x271202cc0070072)))) (q (q (q (w 0x30b4092841b0dfe 0x1d0c40b877f0ffa 0xc5c1148ac90632 0x2b410e874f0caa) (w 0x1641a2800f076e 0x129c01c8d271032 0x5c00382c516de 0x190c1d0851e80d7)) (q (w 0xcdc12382a70cd2 0x30b420d89c50266 0x205c3fe865f0ad6 0x1c7c3bf88190f8e) (w 0x24d43a587310e8a 0xb644cb85e90e86 0x349c2f4806b001e 0x5c05680070072))) (q (q (w 0x129c02c8345043a 0x5da02cc00716de 0x183c2f1874b10ee 0x164051803100aa) (w 0x2401c800f1a4e 0x1c5b78017015a 0x3c20d80488013 0x1c00b803905b2)) (q (w 0x129c004845b0ffa 0xd201cc00716de 0x242c01c849b028a 0x2403185e90e8a) (w 0x5c0038b6f094e 0x17421f4007815a 0x22ec0ba881e8013 0x3ca01ac5df0e86))))) (q (q (q (q (w 0x3bc01cc43f164e 0x454079405581f2 0x233c5434059817e 0x1c6023862080d7) (w 0x1ce1aa8e3b16bd 0x243a03ac1f301ad 0x2fb42de408d8206 0x105455040938802)) (q (w 0x2860ec8092813b 0x28e50188bf0f55 0x1ca050c6d90141 0xb645dc824f0532) (w 0x29619a884a80e7 0xd7450782290295 0x2de05f83de815b 0x30e1e383c91361))) (q (q (w 0x199432081d91311 0x23418d40d19092 0x6c050408d8212 0x2352068c66501a2) (w 0xb2418e80e101ca 0xc6c0ed831881b3 0x3961df847e81c3 0x196407280c3141d)) (q (w 0x26427289ba8187 0x78409381890382 0x6c1638093063a 0x199434386d90186) (w 0x231411580d9011a 0x1d2c34b87310e8a 0x24d4452874f0caa 0x6e2b885e30e86)))) (q (q (q (w 0x184a046c0070fd9 0x26bc40b409385b2 0x207c40c87431176 0x26626680170bbe) (w 0x26440f8ad313b1 0x23fc5434099802e 0x25c06b40c38f62 0x1f1c172803f00f2)) (q (w 0x2a14626862115b2 0x1d0c37a88bb126a 0x96400387ed0e8a 0x1c72387fd0bbe) (w 0x1e403a804680f3 0x188417280070f62 0x18742be81911276 0x177c40b87431176))) (q (q (w 0x37c203ac017103e 0x318c16080d3019e 0x1e62a6811505b2 0x252203dc5d900f5) (w 0x26403a8079083a 0x34c0644079903e 0x70c0198025018a 0x33ac15e82c105fe)) (q (w 0x33c02c4033889e 0x2522019c1150066 0x1d403c8033008e 0x207a019c017103e) (w 0x1b2023c0170186 0x9445dc828d18ca 0x318c244896b0096 0x26403a854d05b2)))))) (q (q (q (q (q (w 0x1c40198415008e 0x178c3f687431176 0x3a41c9406d800e 0x4c042840b0ffa) (w 0x24d4197884f0a12 0x177c3a28743011e 0x9dc3cc877f0156 0xa1c3f684150512)) (q (w 0x1c04c804700da 0x4e00b881f0066 0x1b64019c4010159 0xccc616810f0d12) (w 0x91c19a8b12808f 0x30b456a87530296 0x2c54247887480db 0x1e7426d8145168e))) (q (q (w 0x10544db822900da 0x1b62dc800f013a 0x318c5f080730f31 0x122424784190562) (w 0x2ee4025842b0f62 0x30b40a288c5013a 0x1d144858753066a 0x206404684150bbe)) (q (w 0x1240038013001e 0x4c007808d082a 0x3c40054049902e 0xb6404989091aa6) (w 0x1054292400b99e2 0x1f1c2ef8745001e 0x2c038c08d0026 0x2e00980490c5a)))) (q (q (q (w 0xb64180800501ad 0x11a002c013000e 0x1d4c03683350ad2 0x265c4b9809d1032) (w 0x1f1c00784150666 0x1d2c398890b0e86 0x1fb42ef8745118a 0xa2418b4047902e)) (q (w 0x2124339820300a2 0x18fc3228539021a 0x37405d82a5073e 0x4a41238069066a) (w 0x10a4215847908ee 0x1bd41998655013a 0x1d0c3a788c50de2 0x3c3e385df0e8a))) (q (q (w 0x1c30d81130872 0x4c3168cf10912 0x1c0098047011a 0x1e40b800b000a) (w 0x2e13e82eb08d1 0x2c2c4837301a1 0xcdc0548bed0b7a 0x242c13e841500ee)) (q (w 0x1b443988745118a 0x1d0c49a874b10ee 0x1ff2005c74f0caa 0x14b42ef800b0102) (w 0x2fd463188190f62 0x186c244848f0916 0xb640138517001e 0x2e04680070026))))) (q (q (q (q (w 0x228c56a807b0cd1 0x1dc266881501b6 0x1d0c4628877126a 0x1ff42ef87450e96) (w 0x105400588190f62 0x4c0038027001e 0x204350400b811a 0xb642ed830d0016)) (q (w 0x2e0388013000e 0x8a416381050141 0x11e19a8b7f0c76 0x3945a3801b1585) (w 0x11c26c84dd0a86 0x7640198a128037 0x163c18286890db2 0x91c00d82770512))) (q (q (w 0x20541b988a31636 0x122c24787fd099a 0x1cc43a288c51216 0x24d43a588770da2) (w 0x1f1c20a87430666 0x177c3a78655000a 0x3c04688190016 0x6e0098007004e)) (q (w 0x350c1238771008d 0x51419c85c10dea 0x15bc4b8860b10a6 0xc4010881512a2) (w 0xccc32a801b099a 0x20643e3873110ee 0x1d143a587430e9e 0x10542ef848f0916)))) (q (q (q (w 0x3c2448bf5011a 0x140098007004e 0x1b54017401b8016 0x228c58d82470c86) (w 0x145c3fe84cd102a 0xcd404e89350de2 0x1f1c19988c50852 0x4c0078415000a)) (q (w 0x25443058890800b 0x173c26680310042 0x10ac0258743000a 0x2c2ef8745118a) (w 0x3c20a801b000e 0x23aa002c08d0026 0x1e3f7879302d6 0x2d1406680231b39))) (q (q (w 0x1600280168017 0x31aa009c41514c1 0x1eaa00dc1010272 0xec3a24007800e) (w 0x8145b840218bbe 0xbe4cf899317a6 0x1262018c0051039 0x3ac26d8cab03be)) (q (w 0x11e23a851e8067 0x23cc61b81910b09 0x24d445d841b0c3a 0x22408380c08093) (w 0x14627e8365115e 0x1a62a2849113c9 0x19644b1869900fd 0x18fc1d3832280db))))))) (q (q (q (q (q (q (w 0x192c4248a570dae 0x17641238c3716e2 0x196416983e680e3 0x17843a188bb023a) (w 0x2e8417c862080e7 0x1d646f8b03124a 0x152c2ff81df09b5 0x1a7c10088e080ef)) (q (w 0x315c1a7802b05a6 0x6ac070402b924a 0xac5e482f31872 0x237c03b874f0caa) (w 0x315c3a28ba11216 0x1d0c45d874b10ee 0x37c02c402b8bc2 0x1ee00287a280f3))) (q (q (w 0x1e2203fc0050fc9 0x140294081800a 0x22600287ba80a7 0x324a041c0050105) (w 0x146f9408d800a 0x24e0028432811f 0x32da04cc005013d 0x140e9409d800a)) (q (w 0x28600280b4813f 0x7a021c0050085 0x37c0124005800a 0x309432c401f81aa) (w 0x264c40040a98a76 0xb3c5ea40ab8ffe 0x98403785b2815b 0x196a037c161138e)))) (q (q (q (w 0x1fb205ac57300d2 0x3162fe80bb891a 0x207a064c05300ad 0x126a03ac81500ea) (w 0x37c591401b8036 0xbc0528070819b 0x91c61b853505ee 0xbe19988771ab2)) (q (w 0x1c63e089730f7d 0x54013846b0bc1 0x2960108778802b 0x1fa00ac0150061) (w 0x1843d8407f8142 0x1863ed88150ffa 0x237c033c0670f8d 0xc400a85e10e8a))) (q (q (w 0x2861468156802b 0x2c60b7828d0161 0x33e1b28adf17f1 0x2a2068c4250065) (w 0x1c2069c6af05a2 0x242c46f85ff0596 0x313405a40718b5a 0x1f1c0568074816b)) (q (w 0x154012407591be 0x126c046809d02a2 0x5405e805f0cae 0x2f408080c080ab) (w 0xbc56a40ad802a 0x1f1c3fe87ed1c8e 0x24d445d874b1216 0x207c2ef87450e86))))) (q (q (q (q (w 0xbe02a80ad102a 0x1d143a188bb00e9 0xbe018802f0bbe 0xbe01781630029) (w 0x1e4a02ac28700f5 0x4fc00a4075850e 0x22613e808880f7 0x1dc2017c02f00f5)) (q (w 0x5413b844d0b4a 0x3b4651407b805e 0x24546b0811b02e2 0x58c27e80b11a1a) (w 0x1ee03d8015005e 0x26a056c94d0189 0x50a062c3d507a6 0xba03dc01500f6))) (q (q (w 0x9f4049402f81da 0x22e045853f171e 0x54017808900f6 0x24e1448098805f) (w 0x1ec04984cd0069 0x2542017c015005e 0x101201acb8f1892 0x7e43d887fd053e)) (q (w 0x1f6c485874b10ee 0x177c3a189350e8a 0x16b4056407b902a 0x17c056800e8133) (w 0x166c0538027009e 0xc2053c031005e 0x177c3a288df00ce 0x13c4a840a7814e)))) (q (q (q (w 0x26c1a383250082 0x640a2808d013a 0x9c053849b0cae 0x1c403f4041805e) (w 0x1042ef8745118a 0x29c017800f004e 0x27450e809a8083 0x126c32b8019011a)) (q (w 0x19c03f404f814e 0x177c3a288c511be 0x3c0538041009e 0x4ac0444041805e) (w 0x1040178027002a 0x10400a80890116 0x15462f86568083 0xbc013809f107e))) (q (q (w 0x3a027c0150082 0x9c04f80550216 0x1040278075005e 0x2534033404f802a) (w 0x13c00a805500cf 0x9c09540418082 0xa24040402f805e 0x19a00ac041002a)) (q (w 0x16200ac015005e 0xb5c5ca85af0912 0x1d1446f8015058a 0xb944a4402f8bbe) (w 0x10600a8115057a 0x1ff403b8d5901fd 0x351440b8495102a 0x237c480802f0082)))))) (q (q (q (q (q (w 0x1d14485874b10ee 0x2c43f6881f0bbe 0x1fb2027c05f010a 0x23ec15e405580be) (w 0x13c02cc02f047a 0x309a033c015022a 0x9f4177825d168e 0x12543d8881717b2)) (q (w 0x19c2d68d45092e 0x1d0c48588df10b6 0x5fc02a85df0e8a 0x38a027c81f009e) (w 0x37c21f805d0686 0x195c0fb82d700f2 0xbc020405d80c6 0xbc2d68e08805f))) (q (q (w 0x5402e8041903e 0x16b45c7404f809e 0x5408a805880bb 0x309c6558b4680b3) (w 0x205c13e82ef04ba 0x351416982d10f62 0x1d0c48588df10b6 0x16b42ef8b8f0e8a)) (q (w 0x13c40f805900cf 0x152027c03102fe 0x15602780970042 0x56c43b85631515) (w 0x3142ef852d0e96 0x6416282d7171e 0x54076849b0cae 0x8601087ec80e3)))) (q (q (q (w 0x20c027809700e2 0x25c010404f80aa 0x207c02780c280ab 0x1c635780a8809f) (w 0x205a027c04f0061 0x242c46f802f1896 0x1fe14785df0e8a 0x1fc040c83f00d5)) (q (w 0x185c0af407f809e 0x5432b82c505ae 0xd3a040c08100aa 0x20403f408585a6) (w 0x17203fc81f009e 0x195c39b82c509aa 0x132a02ec063051e 0x330c08c832d07e2))) (q (q (w 0x26c59380f3143a 0x114031808308b6 0x9408a80228103 0x122406a80df1a8a) (w 0x17fc06889e48113 0x20fc0448081090a 0x1d1448588df00ba 0x13c03f80630bbe)) (q (w 0x10603f8041002a 0x17441f806b103d 0x25c0208021009e 0x10649280fe8043) (w 0x13e42282f100e5 0x12443c980750fde 0x31341a7405d891a 0x1fbc626808480d7))))) (q (q (q (q (w 0x86010803080e7 0x64590883f088d 0x317c2c5407580c6 0x514073881680ff) (w 0x20fc53282c518ba 0x16b400a800500fe 0x16b40568021004e 0xc40108027001e)) (q (w 0x6c0fc80748043 0x23a00cc0210032 0x1d6010801b801e 0x262040c021011d) (w 0x6403a808100ae 0x660108053002a 0x1fa02bc34301f9 0x202042c02103f2))) (q (q (w 0xb540428c4718da 0x54147849b0cae 0x37c02b80b68103 0xb5c03d80c5017e) (w 0x319c0a6852d132e 0x5403f8d8b00be 0x20403180190042 0x20542b7822080af)) (q (w 0xdb43cc881903f2 0x1cc43a288df00c2 0x178c00d874b10ee 0x640408057107e) (w 0x15403a40198042 0x6e07680198032 0x7e011801f0071 0x3172011c02103f1)))) (q (q (q (w 0x8c5c782c510b2 0x20fc2f087451216 0x19a011c01b010a 0x6c00c817f099a) (w 0xf201cc00f103e 0x17843a188bb135e 0x6c00c8039107e 0x8440c800f103e)) (q (w 0x6401180548033 0x2d1c09e825c8033 0x22ec05a401b8c82 0x1fc2010c5e10e86) (w 0xc2011c7f91c36 0x35408840198032 0xb5c01282bd00ca 0x646c78079022a))) (q (q (w 0x378431a4025802a 0xdf4269811704de 0x207a01cc28d09aa 0x20540bf803d8056) (w 0x1ffc024882880ab 0x6405e80548093 0x15e144802a80ab 0x17e00a80270191)) (q (w 0x16b402a80271031 0xf440a40618a7e 0x6400a803900b6 0xd201cc5b102fe) (w 0x12246114035851a 0x60201ec9e50bc2 0x23c0308039006a 0x136c1f9801a8073)))))))) (q (q (q (q (q (q (q (w 0x17fc40a881705a2 0x237c38f885b0f62 0x1d0c24884931216 0x3c6b489e50e8a) (w 0x6400a800500b6 0x1840bf803900be 0xe603080348037 0x197420d868b0a19)) (q (w 0xac16888090f7a 0x242c46f80490bfe 0x1d143a184910926 0xe402d8d6913ca) (w 0x5fc00c85b1004a 0x23c28b801b00c2 0xc1b6833c804b 0x19745a3807d0d86))) (q (q (w 0x1dc26c84db007a 0x17fc07584250032 0x2ac404402b93ca 0x4cc4e280330836) (w 0x1dc26d8b47025e 0x21dc2ff80eb1956 0x1d2c3a1890b11be 0x16c6b489e50e8a)) (q (w 0x9401a84250032 0x9600d806102fe 0x9bc02180870619 0xa3426a830109a6) (w 0x1bc3ff4035804e 0x106c3d8877b1006 0x2d1c3208133138a 0x216c00c84db00ee)))) (q (q (q (w 0x3c4f284930922 0x1d0c3a5887711be 0x35a43a2890b00b6 0x5401380350032) (w 0x9400d806102fe 0x106c23a82cc806b 0x2d1c0998131138a 0x124c24884db00ee)) (q (w 0x242c46f871f0073 0x35a44f287450e86 0xd4002803d80b6 0x1840bf8019002a) (w 0x6e012800f0036 0x45402c844f0181 0x15c3f74025802a 0xb1412840358ff2))) (q (q (w 0xd45d98bb70096 0x1d1446288df014a 0x5fc00c828d0bbe 0x10e01285b10036) (w 0xd600c80350ef1 0x9041a884eb0f65 0x1bd419a81370d92 0xf1c01b865d0dc2)) (q (w 0x2ecc5928c35009a 0x2edc2fe81e30076 0x21dc01a848d082a 0x1d2c46288df0de2) (w 0x940218d690e8a 0x6c0bf80190b62 0x207a012c08f0886 0x1a0c014402f805e))))) (q (q (q (q (w 0x7432480030dae 0x17f402683c7035e 0x29461a82d10852 0x4c2468bb3176e) (w 0x237c46280150546 0x642ef87450de2 0x5fc2d88035005e 0x23c00d80250a2e)) (q (w 0x4cc21389c4804b 0x12545a3890b11be 0xb4c16887450e86 0x178410589e50e0e) (w 0x1542d880230126 0x5fc00c80250b5a 0x14cc3d540238036 0x4cc4e2806f0026))) (q (q (w 0x1dc1628641168e 0x237c43b885b0bfe 0x1d2c3a184931216 0x1a44f587070e8a) (w 0x290c3f788c90512 0x6400a87790fe6 0x8c013800f02fe 0xc8401440138036)) (q (w 0x192436b868308ee 0x2ecc2fe83c7003a 0xb4446288df0de2 0x2e544a2874505a6) (w 0x123400a82a30bbe 0x145c009801d882a 0x3512009c023001e 0x3a012c5ad0072)))) (q (q (q (w 0x6c01180130132 0xb5c11e80c08027 0x3ea00dc079022a 0x338c02285cd07e2) (w 0x340658a5f0022 0xdf42698da112d2 0x20c00a801b09aa 0x23841628116801b)) (q (w 0x4c00c80910ee2 0x1e64027881e8023 0x340088491102a 0x6c00980190ee2) (w 0x3194059400d802a 0x1e408a82d70582 0x3134583834e8023 0x242c2498799103e))) (q (q (w 0xb14016881e8037 0x5400d88e10ffa 0x22ec3a588770de2 0x1dc42f087450e86) (w 0x4402480130032 0x1dc42f08743001a 0x5428b80190026 0x174240400d8b62)) (q (w 0x7403987f88023 0x444f288e103c6 0x1d0c43b88bb005e 0x1dc42f087450e96) (w 0x3428b80130032 0x242c019400d811e 0x17944f28b8f0e8a 0x4c00c84250ee2)))))) (q (q (q (q (q (w 0x205200dc00d0b5a 0xb4440b87ed0082 0x22ec48085ad171e 0x643b885e50e86) (w 0x2794655881f0026 0x1dc42f287451216 0x342d6801b0032 0x1abc410401b8026)) (q (w 0xa2c19e402380d6 0x1b44218001007e 0x20c40a38d3307d2 0x8c3d288290f16) (w 0x95426c86c30096 0x21dc45d86590cba 0xb440a2890b0e3e 0x1d0c2488493058a))) (q (q (w 0x29944a887450e96 0x10943b885e513ca 0x4c00c80150546 0x600d800d0b5a) (w 0x43b8801113c9 0x16b400980190036 0x216404a4001801a 0x17fc162890b001b)) (q (w 0x2a342f0874511be 0x4c00c8015000a 0x2ec00080270b5a 0x16b40028a8d13ca) (w 0x4c00c8015004e 0x7e4008c001001e 0xb1442c80b28037 0x242c46f801b0bfe)))) (q (q (q (w 0x290a00dc5df0e8a 0x19c4381401d803a 0x197411083711092 0x136450781ff0c82) (w 0x1fbc3c982d10ade 0x124c24687f30ef2 0x744f285ff0922 0x237c39888770cfa)) (q (w 0x1d143a5874d1216 0x145c00d87710bc2 0x400780130032 0x34003401b8022) (w 0xb143a2848d1216 0x2a3410585e113ca 0x4400d85ad000a 0x3c0098019002a))) (q (q (w 0x38c00f40018002 0x1e45984d1099e 0xaa006c4cd0001 0x16c4f284d9078a) (w 0x35a43a2890b11be 0x2c4008c5ad0032 0x5fc006800100a2 0x4e0008015000e)) (q (w 0x124c40b80d3103d 0x1d0c46f88bb1a8a 0x16b42ef8b8f0e8a 0x22009c013001a) (w 0x134445984cf01c6 0x1dc44f284890013 0x16b400c80130037 0x7600a8001001a))))) (q (q (q (q (w 0x205c40f8aa700e1 0x242c3a188bb0f32 0x1d1446f85ff01d6 0x1dc44f2801d0bc2) (w 0x342d680190026 0xc09881228027 0x32ac32c8b470da6 0x205c40f8c2703be)) (q (w 0x5fc001c0eb0b5a 0x237c6a2890b0e3e 0x16b45c785df0e8a 0x1024373401d801a) (w 0x33c68884f70172 0x213c27d80c706ca 0x7e3d8832f002a 0x15fc47983b90a35))) (q (q (w 0x7c3fe8c4d083e 0x51c65586590da6 0x309c26c893b154e 0x1c7c40b881f0006) (w 0x3ac48587431176 0x177c3a288df1a8a 0x16b40008013171e 0x196200fc01d001a)) (q (w 0xb443fc87f10d5e 0x3ac00f8491091a 0x1d0c46f88bb1a8a 0x4c2ef8b8f0e8a) (w 0x82009c00d0b5a 0xb5c005401f88be 0x345c45780cd099e 0x5400c800709a2)))) (q (q (q (w 0x73c06f82d6800f 0x42004c28d0012 0x5fc0048001000e 0x1e000800d002a) (w 0x16b400080190035 0x1e0068007002a 0x2062004c44d0001 0x82c168800b803e)) (q (w 0x16b402d89e50926 0x1d0c45d8007001a 0x207c00980191ad2 0x317c12840118012) (w 0x28417f8ca11b42 0x5414689151a1a 0x5fc008803d0032 0x342d680010032))) (q (q (w 0x2c40f4011800e 0x1d0c24988bb05a2 0x1dc42f089e50416 0x342d680130032) (w 0xa003c011000e 0x4c53c890b0e3e 0x177c3a288df1a8a 0x123405187f88007)) (q (w 0x240068d450006 0x177c3a288df0026 0x72001c17f000e 0x5fc001800d004a) (w 0x1c7c46f890b0e86 0x31fa001c5df0e8a 0x205c3cc88190ace 0xc3a58731103e))))))) (q (q (q (q (w 0xe2ef800d0026 0xb1461381450805 0x242c46f85ff102e 0x16b40028d690e8a) (w 0x400c8015004e 0x148c01c40078006 0x237c485874300a6 0x27946b487450e3e)) (q (w 0x16b4002801900b6 0x540008007099a 0x1ce2003c003001e 0x64003817f0122) (w 0xc00084cd000a 0x9c04c4001802a 0x1e0008003001e 0x52c4218131008d))) (q (q (w 0x30b43d5871f14d6 0x13b434687f10fe6 0x1d1446f890b091a 0x16c4f282d11ad2) (w 0x540078b8f000a 0x6400080070006 0x8c2004c00d0b5a 0x2a4004822b015e)) (q (w 0x1fcc3f887ab05a2 0x195424684910ef2 0x279407588df0e62 0x2e3c3a2874b0e9e) (w 0x16b40028d6900b6 0x3c0008007001a 0xc400c80150006 0x2e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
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
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),(R (R Z2033 u8 8) u48 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z506,Z1384,(R u111 Z2304 111),Z3445⟩,⟨(R u7 Z688 7),Z1573,Z2682,Z3756⟩,⟨Z952,Z1832,Z2823,Z4026⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4153,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u57 Z2081 57),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z552 u44 44),(R Z1426 u96 96),Z2362,Z3572⟩,⟨(R u32 Z742 32),(R u1 Z1647 1),(R u113 Z2733 113),Z3806⟩,⟨Z993,Z1869,Z2849,Z4045⟩⟩,⟨⟨(R u1 Z383 1),(R u57 Z1231 57),(R Z2169 u122 122),Z3320⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),(R u111 Z2427 111),Z3629⟩,⟨(R u113 (R u65 Z834 65) 113),Z1721,(R u50 Z2765 50),Z3854⟩,⟨Z1035,(R u6 Z1920 6),Z2890,Z4079⟩⟩,⟨⟨Z460,(R Z1346 u59 59),Z2259,Z3378⟩,⟨(R u6 Z644 6),(R u90 Z1526 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3708⟩,⟨Z913,Z1777,(R Z2804 u114 114),Z3879⟩,⟨(R u6 Z1076 6),Z1958,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),Z2043,Z3198⟩,⟨Z513,(R u32 Z1394 32),Z2329,Z3488⟩,⟨(R u7 Z703 7),Z1579,Z2692,Z3778⟩,⟨(R Z977 u52 52),Z1839,Z2832,Z4030⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4157,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1178 32),(R (R Z2138 u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨Z567,Z1440,Z2374,Z3579⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u113 (R u65 Z1676 65) 113),(R u113 Z2745 113),Z3825⟩,⟨Z1001,Z1881,Z2855,Z4065⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u90 Z1307 90),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3327⟩,⟨Z616,(R u32 Z1484 32),(R (R u111 Z2432 111) u112 112),Z3645⟩,⟨(R u50 Z858 50),(R (R Z1743 u66 66) u114 114),(R u50 Z2770 50),Z3861⟩,⟨Z1048,(R u6 Z1925 6),Z2902,Z4084⟩⟩,⟨⟨Z474,Z1356,Z2269,Z3385⟩,⟨(R u6 Z651 6),(R u32 Z1538 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3716⟩,⟨Z928,(R Z1795 u67 67),Z2809,Z3883⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨Z161,Z4138,Z161,Z161⟩,(R u71 Z1146 71),(R (R Z2062 u72 72) u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z522 u67 67),(R u90 Z1405 90),Z2337,Z3508⟩,⟨(R u71 Z720 71),(R Z1584 u96 96),(R Z2696 u114 114),Z3784⟩,⟨Z981,Z1847,Z2836,Z4036⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4161,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,Z2156,Z3301⟩,⟨Z577,(R Z1452 u61 61),(R Z2379 u112 112),Z3596⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),Z2755,Z3829⟩,⟨Z1013,Z1895,Z2859,(R (R Z4069 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u111 Z2203 111),Z3335⟩,⟨Z625,(R u32 Z1496 32),(R u121 (R u113 Z2529 113) 121),Z3656⟩,⟨(R u90 Z882 90),Z1748,Z2783,Z3866⟩,⟨Z1057,(R u70 Z1941 70),Z2908,Z4088⟩⟩,⟨⟨Z481,(R (R Z1372 u89 89) u123 123),(R Z2274 u112 112),Z3415⟩,⟨(R u70 Z668 70),(R u32 Z1543 32),(R u113 Z2624 113),Z3722⟩,⟨Z935,Z1812,Z2813,Z4015⟩,⟨(R u70 Z1099 70),(R u111 (R u71 Z1993 71) 111),Z3098,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4143 u48 48) u112 112),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1153 71),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨Z532,(R u90 Z1415 90),(R Z2351 u48 48),Z3517⟩,⟨(R u111 (R u71 Z727 71) 111),(R (R u32 Z1610 32) u64 64),Z2703,Z3791⟩,⟨Z986,Z1851,Z2840,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4165,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1213 u72 72) u96 96),(R Z2165 u105 105),(R (R Z3316 u96 96) u112 112)⟩,⟨Z590,Z1468,(R u111 Z2421 111),Z3616⟩,⟨(R u65 Z821 65),(R u50 Z1707 50),(R u50 Z2760 50),Z3837⟩,⟨(R Z1027 u5 5),(R u6 Z1912 6),(R (R Z2881 u52 52) u64 64),Z4074⟩⟩,⟨⟨(R u90 Z453 90),Z1322,Z2252,Z3372⟩,⟨(R Z631 u69 69),(R u90 Z1514 90),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3689⟩,⟨Z902,Z1760,Z2794,Z3875⟩,⟨(R u6 Z1069 6),(R u70 Z1949 70),(R u57 Z2928 57),Z4104⟩⟩,⟨⟨(R Z495 u3 3),(R u32 Z1380 32),(R (R Z2299 u47 47) u61 61),Z3433⟩,⟨(R u70 Z676 70),Z1550,Z2678,Z3737⟩,⟨(R Z947 u67 67),Z1826,Z2818,Z4021⟩,⟨Z1105,(R u111 (R u71 Z2002 71) 111),(R (R Z3102 u122 122) u123 123),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4128,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1120 7),(R (R Z2035 u8 8) u48 48),(R (R Z3182 u61 61) u64 64)⟩,⟨Z507,Z1385,(R u111 Z2306 111),Z3446⟩,⟨(R u7 Z691 7),Z1575,Z2683,Z3763⟩,⟨(R Z973 u52 52),Z1836,Z2824,Z4027⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4154,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1168 32),(R u57 Z2083 57),(R u111 Z3245 111)⟩,⟨(R Z553 u44 44),Z1428,Z2363,Z3574⟩,⟨(R u32 Z745 32),(R Z1661 u49 49),Z2736,Z3821⟩,⟨Z995,(R Z1874 u5 5),Z2850,Z4046⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z1232 57),Z2170,Z3321⟩,⟨Z610,(R (R Z1480 u89 89) u125 125),(R (R u111 Z2429 111) u112 112),Z3635⟩,⟨(R u113 (R u65 Z837 65) 113),Z1724,(R u50 Z2766 50),Z3858⟩,⟨Z1039,(R u6 Z1921 6),Z2896,Z4080⟩⟩,⟨⟨(R u90 Z463 90),(R Z1347 u59 59),Z2263,Z3380⟩,⟨(R u6 Z647 6),(R Z1531 u96 96),Z2594,Z3710⟩,⟨Z916,Z1778,Z2806,Z3880⟩,⟨(R u6 Z1077 6),(R u7 Z1965 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4132 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),Z2049,Z3199⟩,⟨Z516,Z1395,Z2334,Z3491⟩,⟨(R Z709 u47 47),(R Z1581 u96 96),Z2693,Z3780⟩,⟨Z978,Z1840,Z2833,Z4031⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4158,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u32 Z1181 32),(R (R Z2140 u44 44) u58 58),Z3291⟩,⟨Z569,Z1449,(R Z2376 u112 112),Z3589⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u113 (R u65 Z1682 65) 113),(R Z2750 u125 125),Z3826⟩,⟨Z1002,Z1883,Z2856,Z4066⟩⟩,⟨⟨Z421,(R u90 Z1309 90),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨Z618,(R u32 Z1485 32),(R (R u111 Z2433 111) u112 112),Z3652⟩,⟨(R (R Z866 u2 2) u26 26),(R (R Z1744 u66 66) u114 114),(R u50 Z2771 50),Z3862⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),Z2903,Z4085⟩⟩,⟨⟨Z477,Z1365,(R Z2270 u112 112),Z3386⟩,⟨(R u6 Z653 6),(R u32 Z1539 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3718⟩,⟨Z929,(R Z1798 u67 67),Z2810,Z3884⟩,⟨(R u70 Z1093 70),(R u7 Z1977 7),Z3095,Z4114⟩⟩⟩,⟨⟨⟨⟨Z187,Z4139,Z187,Z187⟩,(R u71 Z1148 71),(R u57 Z2067 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z525 u67 67),Z1409,Z2339,Z3509⟩,⟨(R u111 (R u71 Z721 71) 111),(R Z1585 u96 96),(R Z2697 u114 114),Z3786⟩,⟨Z982,Z1848,Z2837,Z4037⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4162,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1196,Z2158,(R (R Z3313 u96 96) u112 112)⟩,⟨Z578,Z1456,(R Z2381 u112 112),Z3613⟩,⟨(R u1 Z800 1),(R u50 Z1699 50),Z2757,Z3830⟩,⟨Z1019,(R Z1900 u69 69),Z2862,Z4071⟩⟩,⟨⟨(R (R Z446 u2 2) u26 26),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u111 Z2214 111),Z3337⟩,⟨(R Z627 u69 69),(R u32 Z1497 32),(R u121 (R u113 Z2531 113) 121),Z3661⟩,⟨(R (R Z894 u66 66) u114 114),Z1749,Z2787,Z3868⟩,⟨(R u6 Z1060 6),(R u70 Z1944 70),Z2909,Z4089⟩⟩,⟨⟨Z484,(R Z1373 u123 123),Z2276,Z3417⟩,⟨(R u70 Z670 70),(R u32 Z1544 32),(R u113 Z2633 113),Z3724⟩,⟨Z939,(R (R Z1820 u44 44) u52 52),Z2814,Z4017⟩,⟨(R u70 Z1100 70),(R u71 Z1994 71),(R (R Z3099 u122 122) u123 123),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4144 u48 48) u112 112),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1155 71),(R u57 Z2076 57),Z3211⟩,⟨Z538,(R u90 Z1416 90),(R Z2353 u48 48),Z3521⟩,⟨(R u71 Z729 71),(R (R u32 Z1612 32) u64 64),(R (R Z2721 u49 49) u61 61),Z3792⟩,⟨Z989,Z1852,Z2841,Z4042⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4166,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2166 u105 105) u122 122),Z3317⟩,⟨Z596,(R (R Z1476 u89 89) u125 125),(R u111 Z2422 111),Z3619⟩,⟨(R u65 Z824 65),(R u50 Z1710 50),Z2761,Z3839⟩,⟨Z1031,(R u6 Z1914 6),(R (R Z2884 u52 52) u64 64),Z4075⟩⟩,⟨⟨Z454,Z1336,Z2253,Z3373⟩,⟨Z633,Z1516,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3691⟩,⟨Z903,Z1763,(R Z2800 u114 114),Z3876⟩,⟨(R u6 Z1071 6),(R u70 Z1950 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z501,(R u32 Z1381 32),(R (R Z2300 u47 47) u61 61),Z3434⟩,⟨(R u70 Z677 70),Z1553,Z2679,Z3739⟩,⟨(R Z948 u67 67),Z1827,Z2819,Z4022⟩,⟨Z1110,(R u111 (R u71 Z2004 71) 111),Z3158,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4129,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),Z2038,(R (R Z3183 u58 58) u61 61)⟩,⟨Z510,(R u32 Z1392 32),(R u111 Z2317 111),Z3465⟩,⟨(R u7 Z694 7),Z1576,Z2690,Z3775⟩,⟨(R Z975 u52 52),Z1837,Z2829,Z4028⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4155,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u32 Z1172 32),Z2117,(R u111 Z3247 111)⟩,⟨Z557,Z1434,Z2365,Z3575⟩,⟨(R u32 Z751 32),(R u65 Z1670 65),(R u113 Z2738 113),Z3823⟩,⟨Z997,(R Z1875 u5 5),Z2853,Z4047⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z1234 57),Z2185,Z3323⟩,⟨Z612,Z1481,(R (R u111 Z2430 111) u112 112),Z3639⟩,⟨Z845,Z1730,Z2767,Z3859⟩,⟨Z1041,(R u6 Z1923 6),Z2897,Z4081⟩⟩,⟨⟨(R u90 Z466 90),Z1353,Z2264,Z3382⟩,⟨(R u6 Z648 6),Z1534,Z2613,Z3712⟩,⟨Z925,Z1780,Z2807,Z3881⟩,⟨(R u70 Z1086 70),(R u7 Z1968 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4134,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),(R (R Z2059 u72 72) u112 112),Z3200⟩,⟨Z519,(R u90 Z1403 90),Z2335,Z3495⟩,⟨(R u71 Z714 71),(R Z1582 u96 96),(R Z2694 u114 114),Z3782⟩,⟨Z979,Z1841,Z2834,Z4033⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4159,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1186 u8 8),(R (R Z2141 u44 44) u58 58),Z3292⟩,⟨Z574,(R Z1450 u61 61),(R Z2377 u112 112),Z3591⟩,⟨Z792,(R u113 (R u65 Z1685 65) 113),Z2753,Z3827⟩,⟨Z1003,Z1886,Z2857,Z4067⟩⟩,⟨⟨Z425,(R u90 Z1312 90),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3331⟩,⟨Z619,Z1490,(R u121 (R u113 Z2525 113) 121),Z3653⟩,⟨(R u90 Z873 90),(R (R Z1745 u66 66) u114 114),Z2781,Z3863⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),Z2906,Z4086⟩⟩,⟨⟨Z478,(R (R Z1370 u89 89) u123 123),(R Z2271 u112 112),Z3388⟩,⟨(R u70 Z664 70),(R u32 Z1540 32),(R u113 Z2621 113),Z3719⟩,⟨Z931,Z1799,Z2811,Z3885⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),Z3096,(R (R Z4115 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4141 u48 48) u112 112),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z526 u67 67),Z1410,Z2346,Z3510⟩,⟨(R u71 Z723 71),(R u32 Z1595 32),(R Z2699 u114 114),Z3787⟩,⟨Z984,Z1849,Z2838,Z4038⟩⟩,⟨⟨⟨Z368,Z4163,Z368,Z368⟩,Z1202,Z2161,(R (R Z3314 u96 96) u112 112)⟩,⟨Z579,Z1457,(R u111 Z2419 111),Z3614⟩,⟨(R u1 Z804 1),(R u50 Z1701 50),(R u50 Z2758 50),Z3833⟩,⟨Z1022,(R Z1901 u69 69),Z2863,Z4072⟩⟩,⟨⟨(R u90 Z450 90),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨(R Z628 u69 69),(R u90 Z1512 90),(R u121 (R u113 Z2532 113) 121),Z3665⟩,⟨Z898,Z1752,Z2788,Z3873⟩,⟨(R u6 Z1063 6),(R u70 Z1946 70),Z2910,Z4102⟩⟩,⟨⟨Z490,(R (R Z1374 u89 89) u123 123),Z2281,Z3427⟩,⟨(R u70 Z673 70),Z1547,(R u113 Z2636 113),Z3733⟩,⟨Z942,(R (R Z1823 u44 44) u52 52),Z2815,Z4018⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),(R (R Z3100 u122 122) u123 123),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4145 u48 48) u112 112),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1156 71),(R u57 Z2078 57),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z550 u44 44),(R u90 Z1417 90),Z2360,Z3522⟩,⟨(R u111 (R u71 Z730 71) 111),(R (R u32 Z1613 32) u64 64),(R (R Z2722 u49 49) u61 61),Z3801⟩,⟨Z990,Z1860,Z2846,Z4043⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4167,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1215 u72 72) u96 96),(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),(R u111 Z2424 111),Z3620⟩,⟨(R u113 (R u65 Z828 65) 113),(R Z1715 u2 2),Z2762,Z3840⟩,⟨Z1032,(R u6 Z1915 6),(R (R Z2885 u52 52) u64 64),Z4076⟩⟩,⟨⟨(R u90 Z457 90),(R Z1344 u59 59),Z2257,Z3375⟩,⟨(R u6 Z638 6),Z1517,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3696⟩,⟨Z905,(R Z1768 u3 3),(R Z2801 u114 114),Z3877⟩,⟨(R u6 Z1073 6),(R u70 Z1951 70),Z3052,Z4107⟩⟩,⟨⟨Z503,(R u32 Z1382 32),(R Z2301 u61 61),Z3437⟩,⟨(R u70 Z679 70),Z1571,Z2680,Z3746⟩,⟨(R Z950 u67 67),Z1828,Z2820,Z4023⟩,⟨(R u7 Z1113 7),Z2011,(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4124 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),Z2040,(R (R Z3184 u58 58) u64 64)⟩,⟨Z512,(R u32 Z1393 32),(R (R Z2327 u105 105) u125 125),Z3469⟩,⟨(R u7 Z700 7),Z1578,Z2691,Z3776⟩,⟨(R Z976 u52 52),Z1838,Z2830,Z4029⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4156,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1174 32),Z2122,(R u111 Z3257 111)⟩,⟨Z561,Z1439,Z2372,Z3577⟩,⟨(R (R Z761 u8 8) u48 48),(R u65 Z1673 65),(R u113 Z2739 113),Z3824⟩,⟨Z998,(R Z1876 u5 5),Z2854,Z4063⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z1235 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3325⟩,⟨Z613,(R u32 Z1483 32),(R (R u111 Z2431 111) u112 112),Z3641⟩,⟨(R u50 Z849 50),(R (R Z1742 u66 66) u114 114),Z2768,Z3860⟩,⟨Z1045,(R u6 Z1924 6),Z2900,(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨(R Z469 u66 66),Z1354,Z2265,Z3384⟩,⟨(R u6 Z650 6),(R u32 Z1535 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3713⟩,⟨Z926,(R Z1794 u67 67),Z2808,Z3882⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R u71 Z1144 71),(R (R Z2061 u72 72) u112 112),Z3204⟩,⟨(R Z521 u67 67),(R u90 Z1404 90),Z2336,Z3496⟩,⟨(R u71 Z717 71),(R Z1583 u96 96),(R Z2695 u114 114),Z3783⟩,⟨Z980,Z1846,Z2835,Z4034⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4160,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,Z2154,Z3295⟩,⟨Z575,(R Z1451 u61 61),(R Z2378 u112 112),Z3593⟩,⟨(R u1 Z795 1),Z1693,(R u50 Z2754 50),Z3828⟩,⟨Z1004,Z1892,Z2858,Z4068⟩⟩,⟨⟨Z434,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u111 Z2201 111),Z3333⟩,⟨Z622,Z1491,(R u121 (R u113 Z2528 113) 121),Z3654⟩,⟨(R u90 Z876 90),Z1746,Z2782,Z3864⟩,⟨(R Z1055 u69 69),(R u70 Z1940 70),Z2907,Z4087⟩⟩,⟨⟨Z480,(R (R Z1371 u89 89) u123 123),(R Z2272 u112 112),Z3390⟩,⟨(R u70 Z667 70),(R u32 Z1541 32),(R u113 Z2623 113),Z3721⟩,⟨Z933,Z1800,Z2812,Z3886⟩,⟨(R u70 Z1097 70),(R u71 Z1991 71),Z3097,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4142 u48 48) u112 112),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1152 71),(R u57 Z2072 57),(R Z3208 u125 125)⟩,⟨Z527,Z1411,Z2348,Z3512⟩,⟨(R u71 Z726 71),(R (R u32 Z1609 32) u64 64),Z2700,Z3789⟩,⟨Z985,Z1850,Z2839,Z4039⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4164,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2164 u105 105) u122 122),(R (R Z3315 u96 96) u112 112)⟩,⟨Z580,Z1462,(R u111 Z2420 111),Z3615⟩,⟨(R u1 Z806 1),(R u50 Z1705 50),(R u50 Z2759 50),Z3835⟩,⟨(R Z1025 u5 5),Z1905,(R (R Z2880 u52 52) u64 64),Z4073⟩⟩,⟨⟨Z451,(R (R u90 Z1321 90) u122 122),Z2251,Z3341⟩,⟨(R Z630 u69 69),(R u90 Z1513 90),(R (R u113 Z2537 113) u114 114),Z3670⟩,⟨Z900,Z1754,Z2793,Z3874⟩,⟨(R u6 Z1067 6),(R u70 Z1947 70),Z2911,Z4103⟩⟩,⟨⟨Z493,Z1375,(R (R Z2297 u47 47) u61 61),Z3432⟩,⟨(R u70 Z674 70),Z1549,(R Z2645 u123 123),Z3735⟩,⟨(R Z945 u67 67),(R (R Z1825 u44 44) u52 52),Z2817,Z4020⟩,⟨(R u70 Z1103 70),(R u111 (R u71 Z1999 71) 111),(R (R Z3101 u122 122) u123 123),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4146 u48 48) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z551 u44 44),Z1421,Z2361,Z3550⟩,⟨(R u111 (R u71 Z732 71) 111),Z1640,(R (R Z2725 u49 49) u61 61),Z3803⟩,⟨Z992,Z1866,Z2847,Z4044⟩⟩,⟨⟨(R u1 Z382 1),(R u57 Z1229 57),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),(R u111 Z2425 111),Z3627⟩,⟨(R u65 Z830 65),Z1720,(R u50 Z2764 50),Z3841⟩,⟨Z1034,(R u6 Z1918 6),Z2887,Z4078⟩⟩,⟨⟨(R u90 Z459 90),(R Z1345 u59 59),Z2258,Z3376⟩,⟨(R u6 Z642 6),(R u90 Z1525 90),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3707⟩,⟨Z907,Z1774,(R Z2802 u114 114),Z3878⟩,⟨(R u6 Z1074 6),Z1952,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4108⟩⟩,⟨⟨Z504,Z1383,(R (R Z2302 u47 47) u61 61),Z3439⟩,⟨Z682,Z1572,Z2681,Z3749⟩,⟨Z951,Z1830,Z2821,(R (R Z4024 u48 48) u112 112)⟩,⟨(R u7 Z1116 7),Z2023,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
