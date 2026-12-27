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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 102265856147496) (lf 548899) (lf 548899)) (lf 1053937981860438178) (lf 44535120453701) (lf 61030076833871)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 7449862223) (lf 141304359002361)) (node (lf 6241361947) (lf 1116994424628641944) (lf 136903761928345) (lf 3309867)) (node (lf 3557138469) (lf 140200551866543) (lf 61029808136231) (lf 3424613))) (node (node (node (lf 630829) (lf 126455917625396) (lf 630829) (lf 630829)) (lf 11879686309) (lf 8560226109437932765320) (lf 1657385143260282928)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 6107603027) (lf 3514795)) (node (lf 14832607389) (lf 103366643761306) (lf 121510733373595) (lf 3391803)) (node (lf 56628540203047) (lf 1597507) (lf 136355080093896) (lf 3408241))) (node (node (node (lf 1812127763) (lf 109963645616186) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 129207314800843) (lf 140754200363224)) (node (lf 119307280507029) (lf 3825655861) (lf 12544200348022960848916) (lf 3326223)) (node (lf 12819112095) (lf 68723570810909) (lf 139103053766869) (lf 3162443)) (node (lf 10920724719606218145828) (lf 5704851525) (lf 1071986469458493610) (lf 3506553))) (node (node (node (lf 10182836931263069331474) (lf 117661971955796) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 401455) (lf 15906480331) (lf 140754468831420)) (node (lf 10404368998033204142098) (lf 8120639529) (lf 1540282755446259734) (lf 3178789)) (node (lf 2886000675) (lf 4228341791) (lf 69825364418639) (lf 3408215)) (node (lf 8560118009301034123400) (lf 56630687948871) (lf 139104127639725) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 1376296) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 128106595147973) (lf 140203773485287)) (node (node (lf 47830836387863) (lf 2031736) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 13893198023) (lf 3162371)) (node (lf 4093878293) (lf 34638576050203) (lf 1117012018828214424) (lf 3391797)) (node (lf 99517413499043) (lf 860289795624386718) (lf 16040927463) (lf 3359079))) (node (node (node (lf 1679533) (lf 139650057355316) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 1663051) (lf 679987)) (node (lf 963870386419859607) (lf 11437260579666835947542) (lf 5839151171) (lf 3211529)) (node (lf 2214846487) (lf 4094124077) (lf 120960977551514) (lf 3408193)) (node (lf 100616656707747) (lf 5570617411) (lf 1630363545496281162) (lf 3359091))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 1679437) (lf 1153058409375531192)) (node (lf 119309428007061) (lf 3825655849) (lf 121510330671253) (lf 3277077)) (node (lf 855771900802187414) (lf 139100906021037) (lf 139103053717709) (lf 3211601)) (node (lf 128104447402149) (lf 117111747289283) (lf 7315742765) (lf 3375485))) (node (node (node (lf 117108257235091) (lf 128657088397396) (lf 117108257235091) (lf 117108257235091)) (lf 11879694508) (lf 14832738501) (lf 2089087)) (node (lf 120409073885339) (lf 101717107974297) (lf 118761685827734) (lf 3162407)) (node (lf 11476967587) (lf 8523341879) (lf 1925351) (lf 3539287)) (node (lf 58827831894059) (lf 127007083520195) (lf 138554371571884) (lf 102264782405656)))) (node (node (node (node (lf 145140366901257) (lf 138549740404776) (lf 145140366901257) (lf 145140366901257)) (lf 4094009381) (lf 128107132035269) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 136354877866086) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 1712209) (lf 3227907)) (node (lf 10537361557) (lf 11584825526706189451290) (lf 51133398278219) (lf 3522869)) (node (lf 98967590576290) (lf 1144019320927797406) (lf 16040911015) (lf 3506535))) (node (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 12175256455500821782594) (lf 25233924152)) (node (lf 18143619768329) (lf 105015777091735) (lf 102157552558725185994768402) (lf 3260685)) (node (lf 4228112411) (lf 33539064504349) (lf 68725718605909) (lf 3178821)) (node (lf 100617059360931) (lf 13624729795) (lf 1630363545428901930) (lf 3506547))) (node (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 6241787981) (lf 208915598639164)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 120960574849172) (lf 3522841)) (node (lf 1297054836638056472) (lf 851282596235411612) (lf 1135028616763703452) (lf 3342675)) (node (lf 128105521160357) (lf 116561924366530) (lf 1024109) (lf 3473789))) (node (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 1695823) (lf 210015244501054)) (node (lf 120409073868947) (lf 136901614297241) (lf 136903762043093) (lf 3375401)) (node (lf 1400995) (lf 34638576148511) (lf 1925283) (lf 3342685)) (node (lf 102816082665643) (lf 118211393151171) (lf 7449960527) (lf 1245208)))) (node (node (node (node (lf 13423018121) (lf 109963242962996) (lf 13423018121) (lf 13423018121)) (lf 11879686315) (lf 119311039013001) (lf 1144045712428351662)) (node (node (lf 118208171548823) (lf 138554169589866) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524836) (lf 14027440332) (lf 3350935)) (node (lf 12684894365) (lf 105015911211163) (lf 12765570287955625001034) (lf 3473719)) (node (lf 56628003282983) (lf 1441185969646010400) (lf 136904835915977) (lf 3441003))) (node (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 120410282221763) (lf 141303956185305)) (node (lf 10330428900450345598984) (lf 101167352037526) (lf 51132995510293) (lf 3211535)) (node (lf 6375858207) (lf 8389107765) (lf 68725718556701) (lf 3211591)) (node (lf 1035923583082487970) (lf 4899512387) (lf 16040943819) (lf 3408249))) (node (node (node (lf 29139004497941) (lf 126457259802696) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 7315628109) (lf 141304224653533)) (node (lf 50031738724379) (lf 8120639541) (lf 47834326425623) (lf 3408159)) (node (lf 1335331) (lf 1135011022027194524) (lf 69825364451415) (lf 3473749)) (node (lf 6789194545579406164104) (lf 56629748359235) (lf 8389500973) (lf 3408255))) (node (node (node (lf 810733705035423890) (lf 136353804124246) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691405347) (lf 5302214727) (lf 140754603065534)) (node (lf 981886983818403986) (lf 136901614182553) (lf 136903762043033) (lf 3522857)) (node (lf 3557072931) (lf 69823216672799) (lf 23891640356) (lf 3342687)) (node (lf 102816082649251) (lf 1035941177416278210) (lf 7449927727) (lf 138548666662936))))) (node (node (node (node (node (lf 141841429446674) (lf 109962437656616) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064422562) (lf 44535120437257) (lf 69826438324303)) (node (node (lf 30238247673875) (lf 138553095848026) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579237) (lf 14027448523) (lf 17249059068)) (node (lf 2214830101) (lf 1116994424494424216) (lf 977398781112287384) (lf 3457325)) (node (lf 10773132750418941878306) (lf 140200551866527) (lf 196819964190790) (lf 3457381))) (node (node (node (lf 147339658756124) (lf 128654940913716) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 8560262138234951729288) (lf 1657385143260282928)) (node (lf 118209782210711) (lf 1499191) (lf 5704933443) (lf 3547567)) (node (lf 8117414157133615939732) (lf 104466155389082) (lf 14765744330) (lf 3522875)) (node (lf 10846928735012546469922) (lf 4765294659) (lf 136355080093864) (lf 3441009))) (node (node (node (lf 3422773267) (lf 116560715481146) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 129207314768067) (lf 140754200363192)) (node (lf 101715094462601) (lf 31339772813353) (lf 1531274456545656852) (lf 3391763)) (node (lf 10671579287) (lf 103916399665325) (lf 121510733455517) (lf 3195211)) (node (lf 10920724719606218145800) (lf 5704884293) (lf 1941613) (lf 3539321))) (node (node (node (lf 10182981046451145187346) (lf 119860995244116) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 401453) (lf 14027432133) (lf 140754468700348)) (node (lf 120407194837147) (lf 8120639513) (lf 119311441649815) (lf 3227941)) (node (lf 3422871587) (lf 8523341883) (lf 69825364418591) (lf 3424599)) (node (lf 8560118009301034107016) (lf 12027664488512367419458) (lf 138554371817676) (lf 92369177608216)))) (node (node (node (node (lf 13020446866) (lf 126455112319016) (lf 13020446866) (lf 13020446866)) (lf 3288703013) (lf 128107668906183) (lf 140203773485263)) (node (node (lf 47832447000599) (lf 2064508) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 16040714443) (lf 3187075)) (node (lf 6241361941) (lf 11584834534455804051498) (lf 1794139) (lf 3424565)) (node (lf 99517413531813) (lf 1144019321196298414) (lf 15638257863) (lf 3408231))) (node (node (node (lf 13691617436) (lf 102266795671606) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 58829979623499) (lf 24830951474)) (node (lf 963870386419851410) (lf 11437233557518980268054) (lf 5839151123) (lf 3178765)) (node (lf 4228128799) (lf 4094124061) (lf 14698496154) (lf 3440961)) (node (lf 100617059377319) (lf 13356277955) (lf 1630363545496281130) (lf 3391859))) (node (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 5436448843) (lf 2072701)) (node (lf 6789122479188201341064) (lf 3825655833) (lf 120960776315076) (lf 3375385)) (node (lf 2214846493) (lf 139100906021021) (lf 139103053717661) (lf 3244369)) (node (lf 101716168335497) (lf 117111747322053) (lf 8389501035) (lf 3391869))) (node (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 11879694504) (lf 15906480325) (lf 69826438225983)) (node (lf 102815008776339) (lf 136901614297269) (lf 118761685827734) (lf 3211559)) (node (lf 1351843) (lf 8523341871) (lf 1892547) (lf 3359067)) (node (lf 58827831861283) (lf 118211393167559) (lf 1957999) (lf 109961363914776)))) (node (node (node (node (lf 145140367032329) (lf 139649252048936) (lf 145140367032329) (lf 145140367032329)) (lf 7315234853) (lf 128107668906181) (lf 1144045712696983758)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608667668) (lf 5436448841) (lf 3260675)) (node (lf 12684861595) (lf 105016045559979) (lf 52232909905995) (lf 3359031)) (node (lf 1368103) (lf 4228358193) (lf 15503777959) (lf 3539303))) (node (node (node (lf 1695919) (lf 119858981978166) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 12175328513094859710530) (lf 25233924152)) (node (lf 18143619751945) (lf 105015642742935) (lf 1744981) (lf 3293453)) (node (lf 6375596059) (lf 68723570860085) (lf 51133398294557) (lf 3227973)) (node (lf 127005875298467) (lf 1630403) (lf 131407546245323) (lf 3539315))) (node (node (node (lf 29138736029715) (lf 116561655005256) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 7315529805) (lf 1711436585126035516)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 990910679573102740) (lf 3195163)) (node (lf 10805821596) (lf 1135011022429913260) (lf 1135028616763637916) (lf 3375445)) (node (lf 101716705222793) (lf 116561924391109) (lf 893005) (lf 3539325))) (node (node (node (lf 117108525703317) (lf 1753174) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 5436465227) (lf 1720444884026638398)) (node (lf 837756402579759250) (lf 101716973658265) (lf 119311441764505) (lf 3408169)) (node (lf 1351717) (lf 69823216705591) (lf 128658297077922) (lf 3162463)) (node (lf 129204361732267) (lf 127008023044291) (lf 7449960495) (lf 126454038577176)))) (node (node (node (node (lf 13423149193) (lf 116560312827956) (lf 13423149193) (lf 13423149193)) (lf 11611234469) (lf 128107668906121) (lf 7449976913)) (node (node (lf 118209782161559) (lf 139653681234026) (lf 118209782161559) (lf 118209782161559)) (lf 103366442524820) (lf 14027440328) (lf 3416479)) (node (lf 14832378013) (lf 104466222637226) (lf 12765570287955625000986) (lf 3506487)) (node (lf 56628540153895) (lf 1441185969645944864) (lf 136904835915945) (lf 3457387))) (node (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 129206375243971) (lf 141303956185273)) (node (lf 10330428900450345582600) (lf 855785096552431766) (lf 1531274456545771588) (lf 3244303)) (node (lf 86441664369572614550798358) (lf 8389107757) (lf 12839352759550854397980) (lf 3227975)) (node (lf 1035927981531652258) (lf 5167947843) (lf 16040943787) (lf 3424633))) (node (node (node (lf 46731190542357) (lf 128656283091016) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 14027432139) (lf 141304224653501)) (node (lf 50031738740763) (lf 66524279119913) (lf 1540282755446358086) (lf 3490079)) (node (lf 2617548835) (lf 1564735) (lf 52232909938719) (lf 3490133)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 8389501005) (lf 3441023))) (node (node (node (lf 954848893111279762) (lf 138552827412566) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691405331) (lf 7449731147) (lf 17181958334)) (node (lf 1286173) (lf 833265998702641304) (lf 136903762026697) (lf 3162411)) (node (lf 29140078370853) (lf 105015911309487) (lf 23891312676) (lf 3514795)) (node (lf 129205167055019) (lf 1035945575462789314) (lf 8523735119) (lf 139648178307096))))) (node (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1477224663142154308) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 1884262) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 14027448519) (lf 17249059064)) (node (lf 4093911069) (lf 1531963) (lf 1117012018962530456) (lf 3440943)) (node (lf 95119098552483) (lf 140200551833775) (lf 196819964190758) (lf 3506533))) (node (node (node (lf 1417373) (lf 136351522422836) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 8560262142083443769480) (lf 202317522141232)) (node (lf 819742003801809042) (lf 30239992635415) (lf 5704933395) (lf 3383707)) (node (lf 1302559) (lf 1548349) (lf 14765744282) (lf 3350935)) (node (lf 10847144907794660253730) (lf 5033730115) (lf 128108541313192) (lf 3457393))) (node (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 91277957943850287122169894) (lf 981897982156300482) (lf 140754200232120)) (node (lf 119307280507017) (lf 31339772813337) (lf 121510599237829) (lf 3178773)) (node (lf 12819095707) (lf 103916399665309) (lf 139103053766861) (lf 3244363)) (node (lf 10920724719606218129416) (lf 11953868503918762827842) (lf 893035) (lf 3187075))) (node (node (node (lf 10182981059645553156114) (lf 1736788) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 401449) (lf 14832771277) (lf 1153060608667254972)) (node (lf 102814874558611) (lf 66524279021593) (lf 14497276102) (lf 3309861)) (node (lf 3422904355) (lf 4228309039) (lf 12913148743045081579550) (lf 3473751)) (node (lf 1400875) (lf 12027736546106405347394) (lf 138554371817644) (lf 98966247473176)))) (node (node (node (node (lf 1122313) (lf 128654135607336) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 119310502125705) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 2080894) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 16040714439) (lf 3195139)) (node (lf 6241624093) (lf 11584834534455804051482) (lf 52233044189259) (lf 3473717)) (node (lf 94569275629730) (lf 1144019321196298398) (lf 15638257831) (lf 3424615))) (node (node (node (lf 148439304618014) (lf 109963377180726) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 58829979639883) (lf 2039929)) (node (lf 1253401) (lf 11437260579666835849238) (lf 6107586627) (lf 3195149)) (node (lf 6375612447) (lf 8389107771) (lf 1810525) (lf 3522881)) (node (lf 127005338443943) (lf 13624713411) (lf 13355938164705535279146) (lf 3424627))) (node (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 5167996997) (lf 208915598770268)) (node (lf 7969714099905612644488) (lf 8120639543) (lf 120960776315028) (lf 3424537)) (node (lf 2214846489) (lf 139100905971885) (lf 1135028616763703500) (lf 3293521)) (node (lf 128104447402121) (lf 112163609419970) (lf 7315742797) (lf 3416479))) (node (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 11879678120) (lf 15906611405) (lf 210015244632158)) (node (lf 120407194820755) (lf 101717107875993) (lf 14430027926) (lf 3227943)) (node (lf 11476983971) (lf 8523341855) (lf 1892515) (lf 3391835)) (node (lf 10994520702001000833058) (lf 127007486189767) (lf 7449960551) (lf 116558433779736)))) (node (node (node (node (lf 110512261243017) (lf 100067638165556) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 119310502109321) (lf 1144045712696983726)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447573) (lf 1513254010252525640) (lf 3293443)) (node (lf 14832345243) (lf 105016045559963) (lf 52232909905947) (lf 3408183)) (node (lf 56627600613411) (lf 4228259873) (lf 131407143297191) (lf 3359083))) (node (node (node (lf 13825851550) (lf 1490998) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 120410416455883) (lf 25233924152)) (node (lf 10330428900450345598996) (lf 104465954168998) (lf 51132995625029) (lf 3326221)) (node (lf 4228112407) (lf 4094074925) (lf 68725718605901) (lf 3342661)) (node (lf 127005875364007) (lf 1663171) (lf 15906726091) (lf 3252619))) (node (node (node (lf 46730922074131) (lf 117661166649416) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 6241755205) (lf 1711436585126035516)) (node (lf 1269787) (lf 3825639465) (lf 1761367) (lf 3244315)) (node (lf 10805821592) (lf 1135011022429913244) (lf 1135028616360984732) (lf 3391829)) (node (lf 128105521225897) (lf 1630279) (lf 892973) (lf 3359103))) (node (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5436465223) (lf 141304358887615)) (node (lf 981871590655615122) (lf 136901614280873) (lf 136903762043081) (lf 3424553)) (node (lf 29139809902627) (lf 69823216705583) (lf 7315431461) (lf 3211615)) (node (lf 102815948431523) (lf 127008023109831) (lf 8523735143) (lf 128653061865496)))) (node (node (node (node (lf 368669) (lf 117659824472116) (lf 368669) (lf 368669)) (lf 12684992683) (lf 8560262142083443769540) (lf 202317522370640)) (node (node (lf 100615985488019) (lf 138555109113976) (lf 100615985488019) (lf 100615985488019)) (lf 101167217803412) (lf 14027423944) (lf 3449251)) (node (lf 12684861589) (lf 104466222637210) (lf 12765561280206010400794) (lf 3522871)) (node (lf 56628003266595) (lf 1441185969377509408) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 129207314784459) (lf 141303956054201)) (node (lf 84122774184073) (lf 104465886920854) (lf 1531274456545771540) (lf 3260687)) (node (lf 10805829787) (lf 8389107741) (lf 12839492372788972978204) (lf 3342663)) (node (lf 1384489) (lf 5704818755) (lf 131407411765419) (lf 3449251))) (node (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 13758980293) (lf 141304224522429)) (node (lf 50031738707987) (lf 66524279119897) (lf 1540282755446358038) (lf 3178785)) (node (lf 2885984291) (lf 4228341815) (lf 69825364451407) (lf 3539285)) (node (lf 8560081976655523119240) (lf 56630687899719) (lf 8389500973) (lf 3473791))) (node (node (node (lf 954862087519248530) (lf 139652339056726) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959840803) (lf 6375989319) (lf 140754603065534)) (node (lf 2214830107) (lf 1116994424628740264) (lf 119311307448473) (lf 3195179)) (node (lf 3020234789) (lf 105015911309471) (lf 195720318058532) (lf 3375461)) (node (lf 129205167022243) (lf 1035945575865442498) (lf 8523735087) (lf 98967321215016))))) (node (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 119310502125765) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 1917034) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 16040730831) (lf 17249042680)) (node (lf 6241394717) (lf 34638576115755) (lf 1117012018962432152) (lf 3375413)) (node (lf 99517145063587) (lf 140200551833759) (lf 196819494158374) (lf 3539301))) (node (node (node (lf 1679517) (lf 138550545711156) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 8560262142083443753096) (lf 202317387923504)) (node (lf 963857191877664914) (lf 11437260579666835947558) (lf 6107619411) (lf 3178761)) (node (lf 2214846491) (lf 4094124085) (lf 120960977551514) (lf 3375425)) (node (lf 96218610196643) (lf 5570601027) (lf 1925227) (lf 3482023))) (node (node (node (lf 82814444134824463330082835) (lf 1523770) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 1053955576194228418) (lf 136904768684216)) (node (lf 119307280490633) (lf 66524279136309) (lf 121510599237781) (lf 3227925)) (node (lf 12819095703) (lf 139100906021045) (lf 139103053766813) (lf 3178833)) (node (lf 92919941079177) (lf 117111478853827) (lf 8389501035) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 126458065109076) (lf 99516071190675) (lf 99516071190675)) (lf 97318524526761) (lf 15906513101) (lf 139104060407996)) (node (lf 120407060603027) (lf 101717107974313) (lf 14497276054) (lf 3326245)) (node (lf 11208532131) (lf 4228309023) (lf 12913288357382577569822) (lf 3490135)) (node (lf 58827831877675) (lf 118210990497987) (lf 130307833036972) (lf 100065759117336)))) (node (node (node (node (lf 40134926082057) (lf 136350717116456) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 128106595147913) (lf 140203773452495)) (node (node (lf 47832447049751) (lf 128658296356966) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 1071971074416656582) (lf 3219847)) (node (lf 10805813403) (lf 11584834534455803985946) (lf 52233044189211) (lf 3506485)) (node (lf 98967322140834) (lf 1144019321196232862) (lf 16040911047) (lf 3457383))) (node (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 58829979607107) (lf 3080313)) (node (lf 18143619768341) (lf 105015777091751) (lf 6107586579) (lf 3244301)) (node (lf 2080595991) (lf 33539064504365) (lf 51133398294605) (lf 3547567)) (node (lf 127005875314855) (lf 1614019) (lf 1630362445917274154) (lf 3473779))) (node (node (node (lf 84672462880915) (lf 138550948364346) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 5436448837) (lf 208915598770236)) (node (lf 7969822186296669536392) (lf 31339772715033) (lf 118761551593620) (lf 3490073)) (node (lf 2214830105) (lf 139100905971869) (lf 995415378645057692) (lf 3342673)) (node (lf 101716168319113) (lf 116561655931074) (lf 7315742765) (lf 3441021))) (node (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 8707854109071898132676) (lf 210015244632126)) (node (lf 120409073901723) (lf 136901614297257) (lf 119311441764553) (lf 3309863)) (node (lf 1368227) (lf 34638576148527) (lf 1925315) (lf 3277149)) (node (lf 10994736874783114616866) (lf 127008023060679) (lf 8523735147) (lf 117657945423896)))) (node (node (node (node (lf 11275534473) (lf 102266661453876) (lf 11275534473) (lf 11275534473)) (lf 90673421238059478307651620) (lf 128106595131529) (lf 1076488969238724782)) (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 114912858317001) (lf 3326211)) (node (lf 10805813397) (lf 103916399583387) (lf 52232909840411) (lf 3424567)) (node (lf 30239724216359) (lf 1441185969646010416) (lf 1071984270166769830) (lf 3391851))) (node (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 129206509478091) (lf 25233924152)) (node (lf 10330428896601853558792) (lf 104465954168982) (lf 46734814781461) (lf 3162383)) (node (lf 6375596055) (lf 4094074909) (lf 68725718605853) (lf 3162439)) (node (lf 819750800968704162) (lf 1613893) (lf 15906726059) (lf 3375481))) (node (node (node (lf 46732801122323) (lf 1638472) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 7315497029) (lf 1711436585126035516)) (node (lf 50029859676187) (lf 3825639449) (lf 52232641470535) (lf 3277083)) (node (lf 10805805208) (lf 1135011022429847708) (lf 52232909938767) (lf 3424597)) (node (lf 128105521160329) (lf 47833655337027) (lf 8389501005) (lf 3383707))) (node (node (node (lf 117110136348821) (lf 128657222615126) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 6376005711) (lf 17181958382)) (node (lf 981886983952629915) (lf 136901614280857) (lf 119311441666201) (lf 3457321)) (node (lf 2751766563) (lf 69823216672815) (lf 23891640388) (lf 3318163)) (node (lf 129205167038635) (lf 963883583378350274) (lf 7449927759) (lf 136349643374616)))) (node (node (node (node (lf 630813) (lf 1474612) (lf 630813) (lf 630813)) (lf 15906218155) (lf 7969930299079227113608) (lf 202317522370608)) (node (node (lf 118208171532435) (lf 139654620758136) (lf 118208171532435) (lf 118208171532435)) (lf 103366241058964) (lf 5839167571) (lf 3482023)) (node (lf 14832345237) (lf 855787295844155546) (lf 12765570287405265141786) (lf 3359035)) (node (lf 56628540137507) (lf 1441184869865881632) (lf 136904835670185) (lf 3375473))) (node (node (node (lf 5570207763) (lf 139650191573046) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 120410416439491) (lf 136904835801273)) (node (lf 101715094462613) (lf 1515577) (lf 1531270608053633044) (lf 3293455)) (node (lf 10805829783) (lf 68723570810925) (lf 121510733455565) (lf 3457353)) (node (lf 26940786663461) (lf 5167980613) (lf 15772246187) (lf 3473785))) (node (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 14832738507) (lf 140754468831452)) (node (lf 10404224882845128286226) (lf 3825541145) (lf 1540278906820018198) (lf 3277089)) (node (lf 3422855203) (lf 4228341807) (lf 69825364451359) (lf 3359063)) (node (lf 8560118005452542083208) (lf 56630687883331) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 954862087519273109) (lf 1785946) (lf 954862087519273109) (lf 954862087519273109)) (lf 3959840787) (lf 7449731143) (lf 17114710206)) (node (lf 1946378261) (lf 1116994424628740248) (lf 136903762026649) (lf 3244331)) (node (lf 3557105701) (lf 140200551866551) (lf 1892455) (lf 3391845)) (node (lf 837765199746654370) (lf 1646665) (lf 69826438324327) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e16682d91029 0x1ffa452c2bf0532 0x1d426748a785c2 0x22ae04d84e89153) (w 0x18c43d487d70f6d 0x1a743e748ad8c56 0xb2458c64d115f 0x1f1c35c48b38d72)) (q (w 0x22d6001802d0d1a 0x215a45bc19f0342 0xfbc27248b98782 0x22f619c864e9177) (w 0xdcc33748bf8ba2 0x230e22085229183 0x23162f085df0055 0x1d04463c7c50e8d))) (q (q (w 0x1a943db862e9193 0x231e46386b69197 0x1c4a466c1730af1 0x1f1435548cf8fae) (w 0xc468c0230d12 0xa46ac05f11a7 0x17b42c246898d12 0x8c34786ac91af)) (q (w 0x2312356c6b90d1f 0x151401548d98696 0xc0c088d091b7 0x2376352875291a3) (w 0x237e34d8709051d 0x1d7a45cc8b910c9 0x66c15348e191ba 0x239604582a891c7)))) (q (q (q (w 0x15dc473c69f0f05 0x1492475c7bf11d3 0x48418e48ed81e2 0x23c61c1867e91df) (w 0x1e3a479c0510979 0x23d638c878f8f4e 0x23de3f8805d103d 0x23e6047808d116d)) (q (w 0x1dfc47dc7cd0f71 0x23fe1db857a91fb 0x24061c183810069 0x1bc2481c4610cbd) (w 0x24160e087890fae 0xaa483c5ed1109 0xd2484c461043e 0x1f5c3ca490b84b2))) (q (q (w 0x16a2487c7c9121b 0x5cc14f49118b96 0x24562e285aa9227 0x1cc248bc48d1215) (w 0x7b248cc7410f8a 0x13c427342318462 0x240e22f89029237 0x15ea48ec4a10c55)) (q (w 0x1f5c3c4491f8782 0xa442c387071243 0x248e13782c30336 0x249613883330519) (w 0x249e1f784f509d1 0x1c22494c2eb0571 0x24ae31a88fb91f6 0x136a496c4ef09d1))))) (q (q (q (q (w 0x24be253855707c2 0x1f6a39dc7b50e75 0x24ce3b189318f7a 0xf8426d84810b05) (w 0x24de3bf857a926b 0x1c7a496c3ef1259 0x1ed4376471f8d4a 0x1ee434d89368ddb)) (q (w 0x160a49cc635126f 0x1ef43d1493b87b6 0x24843db493d8f76 0x1f5c3ea493f8b06) (w 0x19bc4a1c7b71283 0x251e2fa89458c6e 0x15ec386c8e70e19 0x252e17a86469293))) (q (q (w 0x1d624a6c7cd0ea9 0x12fc4a7c7830f4e 0x1d6e350875a92a3 0x18ca4a9c2e70571) (w 0x1ee431949439286 0x1c424aac7550d36 0x24ac14647118d46 0x256634d878a92af)) (q (w 0x19024adc8cf0e0d 0x13c4322495d89ea 0x2586278864692bf 0x1f2a4b1c9410e0d) (w 0x259e3dc89658f9a 0x14aa4b4c3c90995 0x1f5c3d4496b8882 0x1bda4b6c62b0e0e)))) (q (q (q (w 0xcb432846f78d3e 0x25c617582b692df 0x16124b9c49f097d 0x187a4bac7bf0f1e) (w 0x25de3ea86a50f3e 0x19b24bcc3470639 0x15e24bdc4db08fe 0x1f1c369497d8ba2)) (q (w 0xb407086b90da7 0x19c4240866e8d73 0x26062cf894a92ff 0x260e34e87bb0c61) (w 0x1c9a4c2c69d0f75 0x132a389c7130fae 0x24c433749878796 0x1b3e3bd86ce9313))) (q (q (w 0x1dfa4c5c8cf0de1 0x250c336498d8f9a 0x1c263e68708931f 0x1a8635087c10c65) (w 0x19124c8c7090e51 0xf542c1499385d6 0x237646e87d4932b 0x254a4cbc2550069)) (q (w 0x232c3ea4953835e 0x266e30786769333 0x16124cec37f0639 0x17d42c1499f8bea) (w 0x268e457870a9343 0xe3a4d2c951123d 0x25043be49a784aa 0x1bd63de86f49353)))))) (q (q (q (q (q (w 0x1be24d5c6050cd9 0x3c419146f98d46 0x26be1758646935b 0xfe24d8c5d10c99) (w 0x18a425f49b38756 0x26de078852a936b 0x1b024dcc3330619 0x1de434cc02d0d32)) (q (w 0x1dce3e287728d83 0xcb44ddc5d10c9d 0x26fe1ee8582937b 0x1d7a4e0c9210ef9) (w 0x1ef43b149c38fae 0x271649984da8ec7 0xa4a4e3c3690ce1 0x1f3c45f49c98e1a))) (q (q (w 0x27364a087c89397 0x1e0c2bd49cf8c9a 0x190a34fc7590d3e 0xbdc322478385ee) (w 0x274e1b4866e93a3 0x1cfa4eac94d0f71 0x1ee4317473f8f4e 0x1d544ecc69b13af)) (q (w 0x23f431749db897e 0x277e16c863293bb 0x1ea42d485130c55 0x19543e486a50f2a) (w 0x1e562a388da8cab 0x13b4026854701e5 0x21ba46dc52b0a46 0xf424f0c87d09e2)))) (q (q (q (w 0x13d443949e388d2 0x7824f3c85713cb 0x941a949e9835e 0x11741e8435386aa) (w 0x1f143a04355875a 0x27ae38685788e83 0x27b6217842b11a5 0x146c28c80d901ba)) (q (w 0x12ea4f7c1e703d6 0x253e1e08577129e 0x19344ecc9d90f95 0x15dc458878093e3) (w 0x27d602e828e93e7 0x12f24fbc3390ca1 0x19324fcc7c10eb6 0xf7426d49fb8b96))) (q (q (w 0x1a26345868893fb 0x1a2e02e89510aed 0xd6c18d49ff893e 0x280e4ee85769403) (w 0x12f2502c3c10aed 0x282624f8a0780ba 0x18ca3ddc8b10f75 0x1aac0114a0b85ba)) (q (w 0x9c4193828c8d57 0xc9c1cc4a0d85b2 0x232e4658788941f 0x274a4b9c05d12e5) (w 0x9bc1544a118bfe 0x285602a80b69427 0x137a50bc08b09bd 0x82c1cb4a1987aa))))) (q (q (q (q (w 0xb250ec2111437 0x1f1c34646ad8d5a 0x287e00186eb0d1b 0x1c5a510c5c50aed) (w 0xda4511c2a71312 0x289e1928298944b 0x193a514c2770c55 0xf0c2bb4a2b8b96)) (q (w 0x161a517c5cd145b 0xd741544a318336 0x15da51ac08b1467 0x17fc2c24a37877e) (w 0x28ee17582989473 0x187a457c8af0f01 0x9dc1544a3d837e 0x29064578a2a947f))) (q (q (w 0x290e34e87810af1 0x17fc2c14a458f9e 0x29263be8578948f 0x2542351c6a30e59) (w 0x14aa396ca050782 0x1dfc2bc4951888e 0x1dfe31987b90d36 0x15e2525c49f1159)) (q (w 0x127c25e49dd93ba 0x293e17a8642949b 0x19da528c2ef0571 0x17bc3364a538bd6) (w 0x295e24f84ba94ab 0x12ea52cc52d0cbd 0x99430f4a5b8782 0x1a943af84dc94bb)))) (q (q (q (w 0x1d9a3afc7530116 0x297e26e86a18d42 0x2812530c08b09b9 0x298e2e287bf11ce) (w 0x1eda4aac9551499 0x5fc1484a659386 0x29a613281c294cf 0xf0426d88e10975)) (q (w 0x1eaa535c49f07ba 0x15ca536c7610f9a 0x18aa537c005000e 0xc32352c6a50f52) (w 0x67c2c247a9864e 0x27e64fc863494e3 0x1ef43c64a7380ba 0x1c5a53bc7db14eb))) (q (q (w 0x25643d547178f7a 0x66c315858512b3 0x29ee0cd858494f3 0x15da53ec4f50c8d) (w 0x1d5452d4a7f8b86 0x1f6c33647558d36 0x19b234ec78d0d3a 0x13e44e84a5b8bea)) (q (w 0x2a0e2dd83229503 0x133a542c17f0af1 0x1d41804a87876e 0x1bc14f42fd85fa) (w 0x2a2e2f586789513 0xa32543c051150d 0x17b42c14a8d84de 0x2a460bf828c951f))))))) (q (q (q (q (q (q (w 0x1f3a549c2f101a1 0x1eec31849839306 0x2a5e4e6866c952b 0x34a54cc9cd0ca1) (w 0x1f5c3cf4a9b80ea 0xa323eac7d5153b 0x1f2254fc7d30e22 0x17443dd4aa19242)) (q (w 0x1932551c6310f77 0x194234dc69b0f96 0x129c5304aa58666 0x2aa604082a8954f) (w 0x15da555c90f0b55 0x3c44a84aad876e 0x5cc2bd4aaf800e 0x24fe49f862e9563))) (q (q (w 0x18ba559c3dd09bd 0x1aec01647bb8f76 0xaa447c82a68d77 0x18bc3aa87b8956b) (w 0xf744e2866c8eab 0x17142bc49c58bea 0x2ae61b1866e956f 0x275631789d50975)) (q (w 0xad23d2c7a70f49 0x29dc3384abb86b6 0x24c43d64abd9342 0x139a498c62b0cda) (w 0xecc1fc4aa99552 0x2b063c78764957f 0x2812561c3c10985 0x182433b4ac58ba2)))) (q (q (q (w 0x2b262e8861c958f 0x2b2e003804d12a1 0x25161b482cd1289 0xa6a38ec72f0e39) (w 0x1c5c1544acd80de 0x13bc45d4acf8f9e 0x27dc1608ace95a3 0x16fc2954ad384de)) (q (w 0x1b363de86cc95ab 0x1d9c3bd87df0cd9 0x1e063de878095af 0x1d5a522ca450c99) (w 0x2b6625d88b19162 0x1ef43ab4adb8782 0x2b6e2e88ada8eaf 0x19da56ec2650c4d))) (q (q (w 0x17542bc4adf8d02 0x1a7e34f84ba95c3 0x19da571c2710519 0x27042bb4ae58d0e) (w 0xeb42234ae78b06 0x2bae1ee8ae695d3 0xf32386c70d0519 0x23a43d74aed875e)) (q (w 0x1ade3e286b691d3 0xf7431589590b05 0x28a45368a6092b3 0x5fc3868a849453) (w 0xd41c3867a8e1b 0x2bbe160870c94db 0x23a61e088e91239 0x1c3248ec4f10999))))) (q (q (q (q (w 0x9bc4154af185aa 0xe1401a4af384e2 0x5fc1e0869e95eb 0x1eae3d5862a95ef) (w 0x9dc57cc35d054d 0x212a57ec2c915f7 0x47403d4aff865a 0xd42580c29d0532)) (q (w 0x136a581c0270052 0x73c2134b0588ea 0x152401541cf83a2 0x94c10041d18a96) (w 0x2c261be8916960f 0x211c1328363072d 0x1e32585c809111a 0x158c338478d9312))) (q (q (w 0xe34017838a9313 0xe360a3891a8717 0x2c3608989030055 0x2c3e29285230456) (w 0x179a588c5410cc6 0xc32589c027004a 0xad258ac27706e6 0x1f1439b4b17835e)) (q (w 0x178c01485e48e6f 0x193c4b287a08bc7 0x218a58cc61f0bcb 0x2a743c44863894e) (w 0x2a762e88b188f13 0x2c6e12e819303b1 0xb258ec1fd0635 0x17fc33648c7918e)))) (q (q (q (w 0x2c86304867e963f 0x193a591c21b0635 0xc943e5c7cd0f96 0x2c9e4e6864e964b) (w 0x342594c93314c1 0xc6a595c0150a02 0x540654b2d82da 0x2cc60b48190965f)) (q (w 0x19262cf85010c91 0x1cca599c5c510d1 0x1a3400147338f6a 0x17962f2861c8d1b) (w 0x2cd62ac84a709b5 0x1ace01187770d65 0x2cde1218241054d 0xb259cc21f0401))) (q (q (w 0x7dc18d46b78d6e 0x1e5e3e687969677 0x1e6a385c7bd0e15 0xb14472479b8f4e) (w 0x2cfe220848e967b 0x19ba5a0c4010c39 0xa41ac4b438faa 0x2d1e0908555168b)) (q (w 0x15e210cc21904d1 0x2d2e13c8b498306 0x2d360c3818b0401 0x18a450cca190b2d) (w 0x2d3e15682a90326 0x8c2574c45d15d1 0x86c5984207840e 0x2cae17c8b2a8463)))))) (q (q (q (q (q (w 0x26fa324c2f90c91 0xb745394b318bda 0x29162e88a4494e7 0xa348c6910005) (w 0x1a5400146938d26 0xe34b80028d2b 0x8a34bc6b10045 0x1ad401146af8d5e)) (q (w 0x1ac635e802c8047 0x11a016c6bf0059 0x1b6409d40478d86 0x4ee36d813a8d6b) (w 0x91210bc703042d 0x1d4425842458e0a 0x1af63d7862a8963 0x18aa35fc7ad0c55))) (q (q (w 0x1ecc31546c38f62 0x85e3d382168c57 0x4ea36cc77b0ecd 0x1cbc368413b8ef6) (w 0x1b6e39787228da3 0x1c82381c7d70ed5 0x1f343b647058f9a 0x11e3e680468e43)) (q (w 0x1afa391c7cd0f55 0x1f1437446bf8f7a 0x1bee3e286fa8dd3 0x1d0a37ec7c70df9) (w 0x1ed4363472f8f8e 0x1b8e3da86e28d8f 0x1a4a348c7b50d21 0x1e7434b46938f3a)))) (q (q (q (w 0x1ac63ce86b08d2f 0x1a523a1c7770e99 0x1ddc01646958eee 0x1b9e39286e6805b) (w 0x8a001c7250005 0x91c10c40238e4a 0x91e1378b4a8433 0xe5a392c17d0af1)) (q (w 0xb240cd82a70e26 0x2a42389c27706ba 0x191a3a6c27105aa 0x1d9e27d87518b32) (w 0xa7414d82270319 0x24923b6c06f0ed7 0x1364155477782fe 0x1dee4d1864e89b3))) (q (q (w 0x1dde19985d10eee 0xada3b6c0050ed9 0x47c265479d8142 0x15c400547a7899e) (w 0x1f9a3d6c56f0f57 0x1f8a3d7c2df0592 0x1ebe3d787ff0596 0x221a3d8c16b0531)) (q (w 0xf1c20f47b3920e 0x1ef61b986708f6b 0x15da3e2c9c71055 0x17b42d447c78b96) (w 0x1f5e2e5889a8f9b 0x1f14492c3630ce1 0xb4c16887e28f8b 0x1ffc17287e685a7))))) (q (q (q (q (w 0x22c27042d385a6 0x7ce0f985c085cb 0x21ca270c277054d 0x2a46446887f0ab2) (w 0x24923a6c3270e99 0x2d2e31987b71282 0x2d4617082d90ff9 0x22ca5a9c4a709b9)) (q (w 0x1a443a246d38da6 0x2d5e1e184ba96ab 0x1cf252cc5c314b1 0x1d3239ec3e50006) (w 0x2d66138862b0e22 0x190a5adc7230fb1 0x1a4436a4b5d85e2 0x1b4e36980de8dab))) (q (q (w 0x1c4a5afc2710e45 0x1edc4ef471384ca 0x14043224b618d4a 0x16643204b6385e2) (w 0x2d9e1ae883e96cb 0x19125b4c0dd11a5 0x7ba5b5c4ff05e2 0x1b225b6c6910dfe)) (q (w 0x18c2349c0630d26 0x17fc4984b6f85b6 0x99416a83969263 0x2dce35187e096e3) (w 0x1aaa5bac1210a9d 0x9943124b778e82 0xcbc0bd828c96f3 0xcbe04d82b682f7)))) (q (q (q (w 0x132a5bdc265072d 0x12b43914b7d89e6 0x2e0604d84e696ff 0x17b452e4b8389e6) (w 0x2e1e2788640970b 0x1a425c4cb510c61 0x12943444b8b895e 0x256c3a64b8d8946)) (q (w 0xa4425b857a971f 0x5ee138817a9723 0x2d5a5c9c5f51109 0x1c8c3dc4b578a5e) (w 0x1504588865e972b 0x2e5e46286609623 0x2c3e3318b0f0cbd 0x70a35cc23d0d71))) (q (q (w 0x17c1474b99801e 0xcc613883311737 0x13725cec49f0d7d 0x13d42134b9f893e) (w 0x2e8e2f788769743 0x27e25b2c4f516c9 0x7025d2c4a500ae 0xd25d3c2370482)) (q (w 0x1a945244ba987ea 0x2eae24f887c9493 0x1a32554c7151551 0x221a5d6c4a3094a) (w 0x17fc4434baf8bde 0x2ece2f788229763 0x136a5dac5f51041 0x15844bd4bb788fe)))))))) (q (q (q (q (q (q (q (w 0x2ee63c786bc92f7 0x2eee25280570979 0x193a5dec4f91701 0x17442bc8bbf915e) (w 0x14ec34b876e9783 0x1dbe5bb84328a77 0x34a5bbc9cd0ce1 0x17743274bc38236)) (q (w 0x1ee43848a66978b 0x2f1e37e81ee94cf 0x1ae25e4c4590d1d 0xc3418580570266) (w 0x2dba35cc271051e 0x12c03c4a6794ce 0x6c415a4b6f8222 0x2f3635886de9797))) (q (q (w 0x14925e7c37311c9 0x2f4e48e8bd196de 0x2f561d584090799 0x2dc25ebc4850931) (w 0x2f661b18b71864e 0x148a45dc4f51175 0x13e45494bdb8cb2 0xc941864a938136)) (q (w 0x1d46280875097bb 0x267a5efc09d056d 0x129c3914be18326 0x2aa64b28aa897c7) (w 0xa3a5f2c4a909b5 0x17bc5e349a39346 0x5d4099823d1166 0xc2c338897f0cde)))) (q (q (q (w 0x25040bd8ae3061a 0x1ca4393870b0e0a 0xc9c16a8b0b0e56 0x2024138830506c6) (w 0x5d65e681508267 0x13320bdc5410999 0x13bc265472789e6 0x2f1e1eb8be49617)) (q (w 0x13425e6c1331119 0x2fa62928be796de 0xf32392c7250d1d 0x132c5f5c3ad08ba) (w 0x6560ca858497db 0x207a5f7c19b09c1 0x28f42bc4bcd979a 0x2dea51ec99f0ba2))) (q (q (w 0x14bc4694bf1864e 0x147c28c80dd01b2 0x1254011874e97e7 0x2fde2f7866e97eb) (w 0x19ba5fcc3c11441 0x18721bac3750bfa 0x239c35e4bfb8f4a 0x28844d48a5497fb)) (q (w 0x29542fa888e97ff 0x5fc55b4c018cda 0x301653a89be9807 0xd422b2c6c10ac9) (w 0xb5c4fa46c18456 0x301e3ad86c293eb 0x1462604c6db0fa5 0x1dda605c7c90e06))))) (q (q (q (q (w 0x127c52f477785aa 0x30365fd87d094bf 0x8260ae820903dd 0x282c47dc8fb051d) (w 0x12403c4c0f80ba 0x304e250851a9823 0x26aa60ac3b70995 0xf2c5854c178aba)) (q (w 0x14c13a828e9617 0x6bc17781de80a7 0x12a41eb84de9833 0xaa411f82aa9837) (w 0x11f409c88b2983b 0x30862b6800a983f 0x50c0524c238ad6 0x309e307867e984b))) (q (q (w 0x8d44cf87890c3d 0x8d62fa85d1047e 0x307c086820d0d1d 0x19bc326864f046a) (w 0x1df447389410fa2 0x187c24984010aee 0x8362fa85d10c3a 0x8d4614c68f183d)) (q (w 0x19bc10883bf021a 0x15e42bb864d0c9e 0x1e7c3c089651282 0x17d42e887a30f42) (w 0x2d042bb420d841a 0x1f6c3ee87810f4a 0x17d42e8820d0cda 0x1b9445e8182841b)))) (q (q (q (w 0x56c22a810d0d66 0x28f4326864f0422 0x1e942bc8577133e 0x1f743c08a7512ca) (w 0x17d42e887db0fb2 0x11f42278494947b 0x193422884949683 0x2d042bb88e70fa2)) (q (w 0x174430e86b70e8e 0x83433782350272 0x17d451e866d08fa 0x2d0617582b4841b) (w 0x115408682111851 0x15e42bb864d0c9e 0x1e8c3d0878112ca 0x8d433685d1041a))) (q (q (w 0x8362fa8a3d0cde 0x1e8c32783930c3d 0x160c3c58a7512ca 0x17d451e866f041a) (w 0x9cc391420d8ba2 0xcfe19f8bc4846b 0x29a51ec1931575 0x5e44684abb870e)) (q (w 0x2f1613986be91a3 0xf12614cbfd0aed 0xdfc18d4c2b889a 0x1241be80a6985b) (w 0x30be1758929056a 0xcf419d845117e9 0x1ada618c64f0c9a 0x30761548c1d06ce)))))) (q (q (q (q (q (w 0x30ce19e814f073d 0x1c9624a87250e91 0x1e825fecbfd1805 0x15dc61aca5d131a) (w 0x30542bb4c378bde 0x30e60bf8a42982b 0xc7419082511671 0x8e40b081ec9877)) (q (w 0x187449e8630987b 0x31061968712987f 0x1c3613783390e19 0x310e18e821d0645) (w 0x1c52622c42310bd 0x45419048df91be 0xf541ee8c44988f 0x312604587fa988b))) (q (q (w 0x15da625c7230e29 0xff2626c7cf0f02 0x11ac32f4c4f8756 0xd241a581d10056) (w 0xd341a7802a98a3 0xf7c1f088b498a7 0x2e41ca82ac98ab 0x1bdc368871d0386)) (q (w 0x3c50b87650ed2 0x70e0cd808b07ba 0xa6a1cacac10b0d 0x315e17b8ac180ea) (w 0x281a62cc1810af1 0x1f22470ca6111c2 0xef44694a078d4a 0x5e402f8c5b8786)))) (q (q (q (w 0x191a62ecbbb0302 0x2f5c2134c5f8b3e 0x4fc0a94bd78846 0xa3a630c0d3019e) (w 0xce4147477b8ef6 0x319613281c098c7 0x13e4633c2f90c89 0x31ae200858298d3)) (q (w 0x34c067809902a5 0x2e34370818298db 0x22b625388ac98df 0x19ba638c369054d) (w 0xa321bbc377166e 0x193a639c181066a 0xcb43274c7593b2 0x98459b861e98ef))) (q (q (w 0x31e627b84e6966f 0x31ee08681091499 0xe6408381031499 0x114452b4c7b98f6) (w 0x4141cb4451889e 0x128425e4105873a 0x31fe1ad867e98fb 0xb444bac9750c61)) (q (w 0xc9433242d18336 0x320638e82aa8ccb 0xc72641c3a50861 0x321628d835b01aa) (w 0x15042684c878ce2 0x322e53284de9913 0xde61bc80870551 0x1a9c008805d0789))))) (q (q (q (q (w 0x15643af40118e62 0x27da3afc4a11412 0x3236147870b0f9e 0x159260fc68d183d) (w 0x191a647c67112fe 0x4fc0554c918b36 0xb041ae8a0e827f 0x299653289fc941f)) (q (w 0xaa25cdc3371735 0x9bc1608367011e 0x324e19c8396811f 0x32560fd83810645) (w 0x160a64bc2590721 0x7ec1914c9988fa 0xcd450d828c9937 0x32761c0831a9437))) (q (q (w 0x327e25085310979 0xa7a650c5310ca1 0x1d8c5a74ca3868e 0x22c5cf4b4f8e2e) (w 0x9ec2528722994b 0x329e1198396894b 0x32a60b1815b0519 0x1932653c23f194d)) (q (w 0x25943944cab8a5a 0x2c62656c3970c9e 0x6e2657c2650672 0x2c943c54cb184ae) (w 0x6e2592c5850636 0x1a8c3ae4cb384aa 0x32d61bf867e8ebb 0x19c265bc24b04d1)))) (q (q (q (w 0x19fa65cc12b025a 0x166c60c4cbb8c16 0x32f62ac86709833 0x15ea65fc55909b9) (w 0x17fc3374cc18772 0x32fe2538cbe9987 0xaf2662c5611355 0x6041494cc78146)) (q (w 0x1f3c45e4335866a 0x332e2ac8a549993 0x193a666c143014d 0x2d2667c5dd0676) (w 0x9cc1484cd18116 0x5dc4694cd382f2 0x2e9c2c2417782fa 0x8fc60f4ba78332))) (q (q (w 0xf0c1de88d0847f 0x335e19c865699ab 0x33662b1836d0ce5 0xa6c14f82f50319) (w 0xb1c137895699b7 0x337608a80f492af 0x3ca66fc21b03fd 0x88c1344ce18226)) (q (w 0x33965ca862e99c7 0x19b2673c4fd00f1 0x2fec3df4ce98ab2 0x33ae23583cc97f7) (w 0x2932676c8cb1661 0xb0c3864c5d98ba 0x48408a831e8e1b 0x2f961d18be499df))))))) (q (q (q (q (q (q (w 0x762678c2630d59 0x2112679c1dd0c7e 0x205a5f7c87517de 0x1ff441088150e26) (w 0x33de2f6882299eb 0x29a67cc11d00f1 0xb041534cfb828e 0x1dc07a4cfd84de)) (q (w 0x23f45104cff80de 0x2be441e4d018c62 0x8dc4594af9909e 0x340e337897f1972) (w 0x198a682c5db146d 0x1b4a683c8c5069e 0x147c28c81310202 0x37c13e87228203))) (q (q (w 0x1ac435d86d70d22 0x4c401d80ff0486 0x1464609867108f6 0x12b45c5447b8e42) (w 0x11b4090802a8a3f 0x2e2e27884ca8da7 0x1082684c0ed0a49 0xbdc00b4d0b802e)) (q (w 0x166c4a54d0d85ea 0xe04306867e9a1f 0x344e115802a9a23 0xd161a183450055) (w 0x4746894d158532 0xada689c29d0532 0xe5a68bc2b91966 0x18a426c4d198d46)))) (q (q (q (w 0x346e2e285a889b3 0x190a68ec3470635 0x27ac3a64d1f85de 0x1bbc0d149eb82fe) (w 0xecc1fe4d21805a 0x348e03a84cc87fb 0x34c06880490155 0x129c5ad8cbc9a4b)) (q (w 0x1c8c38a88e49a4f 0x34ae1d78cea9a53 0xf42696c0f10a51 0x171c56c4d2f875e) (w 0x34c62e889f295b3 0x3052532ca650c5d 0x172c2bc4d3391fa 0x34de07883209a6b))) (q (q (w 0xe5a49bc9370c5d 0x1342924d39841e 0x303c02e89b49a77 0x12458049b585ba) (w 0x17144ee4c0f853a 0x34fe22185229a7b 0x18726a0c5ef1571 0x19ba6a1c4770902)) (q (w 0x25ea6a2c36b0c0e 0x2eda4bdc9c31282 0x158c26e4bb78902 0x1de42b34d478112) (w 0x125431346998d32 0x352661c87ce8ef3 0x187a6a5c49f13a9 0x33c22ecc5d904c6))))) (q (q (q (q (w 0xbc43234cf184c2 0x353e02889f89a9b 0xcf46a8c5390ca1 0x1a6e34d87609aa7) (w 0x355619c826f051d 0xfe26abc50d0b51 0x59c0c84d598762 0x29726adc1e303c2)) (q (w 0x35762f78b439686 0xda40cd878d0b09 0x35862ea86aa9abf 0xa626b1c1670319) (w 0x28ac2bc832502e6 0xdb43384d658b96 0x35a619d868e9acf 0x2cf26b5c00700f1))) (q (q (w 0x26342bb4b3d84de 0x35be0b989dc9adb 0x68a6b8c7230ec1 0x56c2bc4a1f943e) (w 0xaae13782aa9ae7 0x35d600281671601 0x28fa386c5d10e19 0x6a415a4a3f86ba)) (q (w 0x35e603a829e9aef 0x13326bdc32518e9 0x265420f4d7d89fa 0x35fe1a38666932b) (w 0x2b6a6c0c1690319 0xce43bd4d83893e 0x1e4e64087929b0b 0x33f226cc4d914c1)))) (q (q (q (w 0x12448d4c8186d2 0x193a6c4c91d1b0f 0xbcc14e4d8b8666 0xb141474d8d80ea) (w 0xccc3bd4d8f80ba 0x303c0028d169b23 0x1403c4d939602 0x26c17482b89b2b)) (q (w 0x36661bf82b49b2f 0x3332546c2c11519 0x12142134ccd809a 0x13461244858846) (w 0x337e0b48cde984b 0x30aa6cdc4891ab1 0x19a40994c2b874a 0x70e16481c28267))) (q (q (w 0x15425f9c4a117e5 0x18522a6c54d004e 0xaa2a8c6130066 0x173c62c46138222) (w 0x30de2e28c368c2b 0x2bc26cec2570069 0x2bc640383390ba2 0xf426cfc147122d)) (q (w 0x3686211842508c6 0x185a46fc8df11c9 0x183433c4da384b2 0x369e30586769b4b) (w 0x2fc26d2c3851b49 0x6e25f8c74d1322 0x36a6177832302da 0xad26d5c11d06b1)))))) (q (q (q (q (q (w 0x2ee454741ab8356 0x45423485549773 0x36b61aa852b0a46 0x116e241845b0931) (w 0x148c08a84650aa9 0x2352241c45b0a56 0x76a6d7c4a302f2 0x14c443f41db84ba)) (q (w 0x33dc4104db190ca 0x19ec6cf867699ef 0x36ce02680f29b3f 0x15526dac05d1b21) (w 0x4540794db7804a 0xe226dcc52b0a46 0xcb467a4dbb828e 0xb543ff4dbd902e))) (q (q (w 0x5fc4004dbf8582 0x2004386882a9b83 0x3716503864c9b87 0x111a519c2c11465) (w 0x9dc40a4dc788be 0xf045754dc9902e 0x373649288169b97 0x7ba6e7c5ff1abd)) (q (w 0xedc698416582ca 0x35a66b488b29ba3 0x27ea6e9c4291221 0xf045734a97952e) (w 0x375e1ea8a469bab 0x273655c89cd18ed 0x13d46cd4dd9902e 0x37760f285aa9bb7)))) (q (q (q (w 0x5a6efc7a50c3d 0x51c02741d383a6 0x127c13b8b949bc3 0x378e0f2822c972b) (w 0x1b926f2c0150a09 0x91c59b46e58d2a 0x1aac35786b70dc6 0x124c1df8404966f)) (q (w 0xcec13183969bcf 0x66c0cf81829bd3 0x37b64b289bc9bd7 0x149257ac38715e9) (w 0xfac2724def828a 0x37ce19688169be3 0x36ca6fac1730459 0x184433f4db38286))) (q (q (w 0x37e600380a69bef 0x37ee24483b10889 0x2e5a683cd070cbd 0x15142a38dfd98a6) (w 0x15c412881fe9bff 0xd741668ab483ff 0x7fe0ff85c09c03 0x1612701c53f0a51)) (q (w 0x381e3398e0594ee 0x24a417580490ed5 0xe4c1464e09800a 0x1be438882a70382) (w 0x15ec3be8787119e 0xe4e161819b02fe 0x139c37cc0490149 0x382e08a8db28e23))))) (q (q (q (q (w 0x383629584ed0a46 0x13dc0524e0f8916 0x5a708c4e509da 0x1664210841d0a02) (w 0x8ac11482a09c27 0x89c09083569c2b 0x2a3c47a82a89c2f 0x20d40cd88849c33)) (q (w 0x11ac23684d09c37 0x387e114829e9c3b 0x2a710cc530cc2 0xb5c0294e238ad6) (w 0x389e11381909c4b 0x13325b0c27116c1 0x38a603a811b8236 0xaa715c4f3099d))) (q (q (w 0x165a716c5430a7e 0x51466e4e2f87da 0x35f266ec3210636 0x7d418d4e3180d2) (w 0xac0a283491c67 0x85469c4e3581ea 0x28ac2e58aaa9a73 0xa6417e829e9557)) (q (w 0x38de1a481d085fb 0x1ab271cc3691061 0xd240154e3b8856 0x3d271fc34b1c7b) (w 0x19e2720c321028a 0x61c14c4e438c22 0x17fc34e8a389c8b 0x391e1c28df68d3b)))) (q (q (q (w 0x198432f854918a5 0x392e0d4800a9c93 0x393617182cd0fcd 0x191a727c2e71a25) (w 0x39462cf84fb05de 0x1392729c3491675 0xbbc00b4e5589e2 0x26441464e5785e2)) (q (w 0x14042d24e59872e 0x2f224e8c78313a2 0x27dc1078d03020e 0x1f6c6498399117a) (w 0x83e19c872b0f9e 0x148c074843d0055 0x6bc15c4bc98a4a 0x127c645862e9a07))) (q (q (w 0x6d41c282b49917 0x1ec012818c9cb7 0xb9c0d54e5d9602 0x77c11082689cbf) (w 0x367433f4e6183c2 0x19ea731c035070a 0x2ea42764e658d0e 0x377a733c1b51753)) (q (w 0x99458c4ddf8b8e 0x39ae1738b169cd3 0x13b26eecddd0635 0x1aba2cac0a30b2a) (w 0x2842764e6d8dc6 0x39c60508c229cdf 0xdf401a4e73925a 0x39de1fa8e7586f6))))))))) (q (q (q (q (q (q (q (q (w 0x1dea663c387198d 0x25c15d4e7980ba 0x183c71742bb870e 0xe1c04e82bc9c5f) (w 0xd41f884ec9cf7 0x39fe0b88b389cfb 0xaea740c59d1c5d 0x30426542bb85da)) (q (w 0x1e9c03c4e8389a2 0xe1c01a4e85899e 0x3a262778df09d0f 0x132a745c3331455) (w 0x3bc01a4e8d875e 0x3026604830c9d1f 0x300c748c5c51869 0x3a562e38cae9d27))) (q (q (w 0x13a74bc94d0975 0xd542104e99812a 0x2dee1708b7a9d37 0x38aa5b4c0d916d1) (w 0x62c1504e9d80ea 0x11a40e88c530543 0x13cc74e8075099a 0x3a862798d229d3f)) (q (w 0x1a92751c09f09d9 0x24ac1474ea584fe 0x3a9e26880511257 0x13663b0871509b1) (w 0x2eec2618daf0975 0x26344a68a2f123e 0x1e5c3c544c38782 0xdbc1b888b29b5f)))) (q (q (q (w 0xdc62e28c2886df 0x2ae0a1804d0155 0x3aa60a381430645 0x2a72755c34b0055) (w 0x225c44e83390bda 0x3402756c8251122 0x8b2757c89905b2 0x3a468a802b03aa)) (q (w 0x36b429283cb0632 0x288443b4eb1830e 0x3ad631788889d67 0x197a75bc20d1109) (w 0xd542914eb98d0a 0x18bc2e88d329d77 0x3af475788269d7b 0x614116825d1d5a))) (q (q (w 0xedc2b685a31d62 0xac20984410cce 0x2421a83cd01d2 0x149418c83150a46) (w 0x9ac1164ead9d76 0x1c3441f4eaf8066 0xe4a758c8131052 0x20f4413839384de)) (q (w 0x3aba75ec8931022 0xf34015859f02d6 0xc640048523086a 0x3ab4292831501d2) (w 0x3abe17a82989d5b 0x227a75fc2f51c89 0x16144424ec1926e 0x3b1666188849d87))))) (q (q (q (q (w 0x3b264a08ec7910e 0x3b2e411817f1019 0x3b363c0857b0f8e 0x149a767c45d0a45) (w 0xf441aa802701e6 0x3ab40188009000a 0x104c20484e49da3 0x211424f88429da7)) (q (w 0x386e70d88089dab 0x33c068811700f9 0x208c598881880fb 0xf3276bc821103a) (w 0x288444c4ed98012 0x3b6c2e885769db7 0x104c2664edd931a 0x3cc0888ed91dbf))) (q (q (w 0x142918525086a 0x3ab67688ead0062 0x3ca768cbcd109d 0x8344244ed98222) (w 0x3b867688bcd10a2 0x3b8e0188033071d 0x2a72772c2771069 0x226c13285ed065a)) (q (w 0x204c450889510a2 0x3ba65c9866e9dcf 0x20bc4338dcf1009 0xafc14c4eeb90d2) (w 0x3bbe72686309ddb 0x3bc62e885c51131 0xf32779c3830069 0x1e0469a4edf9dbe)))) (q (q (q (w 0x3bde34186449deb 0x171c58c4ef98562 0x3bf631d87b09df7 0x15c47568ae90a45) (w 0x9c01483569d5b 0x3c064cc8ee89dff 0x1ee2781c8af18ed 0x222476ec62f1dba)) (q (w 0x1f4463b4f05876e 0x15dc61488e71daa 0x3c261d7800a9e0f 0x20ea76cc04b1db1) (w 0x3c22785c2d90582 0x66c46b4f0981e2 0x3c3e078800a9e1b 0x3b7a788c18f0459))) (q (q (w 0x3b64291845d075a 0x3b7e75d8525028a 0x2132789c2f30535 0x29a78ac84b1a02) (w 0x2840054f17809a 0x3c6e037800a9e33 0x28478ec3f10015 0x9c438f89b89e3f)) (q (w 0x227474588249373 0x205a745c84d112e 0x2fac2914dc19b82 0x3c2678485249e43) (w 0xe22756cedf1d5a 0xac40694edf8066 0x9c43d440cd819a 0x3c8e2e3884a8f53)))))) (q (q (q (q (q (w 0x1b41a9822d0055 0x9c41864f2580de 0x2022793c84d104a 0x221444388351e1a) (w 0x20c45f788069e53 0x3cae2fa884897df 0x3c7e2738f1f09c9 0x30925d9cbb31051)) (q (w 0x3cb627684e509f2 0x7fa797ca771985 0x2242798c25903e6 0x227c799c89d041a) (w 0x18c413888fa913f 0x133476c852491f7 0x3cd62918beb0826 0x2a79bc8c30069))) (q (q (w 0x2a79cc8ed1a7e 0xf1c0054f3b91da 0x3cfe1a2829e9e7b 0x3d0608a814501e5) (w 0x26344b2864d1db5 0x3d0e7a0852a9db7 0xd544f18f45800e 0x21ac52b88789e8f)) (q (w 0x239c3ad87bf0c5e 0x11a4697486b8f0a 0x22727a4cead1a5f 0x16643434f4b9a62) (w 0x14ac079867714de 0xcc017825915d2 0x3ab47a485410a86 0x514574852a9e9b)))) (q (q (q (w 0x3d4601a8f4f8062 0x122c7a9ca6f1e85 0x3b6a7aacae50c1e 0x3d2c4eb8edb9de2) (w 0x8b449483529eaf 0x5bc0b8816b014e 0x9ac066857314de 0x167c2cc838902a6)) (q (w 0x13947a68f511eaa 0x11a41e684170812 0x150426284c90a86 0x3d247a78ead1c5a) (w 0x1c1d68f42819b 0x2042066cead019a 0x213c41e88930e26 0x13ac6d9852a875b))) (q (q (w 0x8b43c08ab08813 0x264c77483530fb6 0x9441ad86831dce 0x167c2cc838b0496) (w 0x14b41db83cd1eae 0x13140668e2d0a82 0x3d147568f4908d2 0x2ac6756803315d2)) (q (w 0x3d165f58f450799 0x2ac40668f4f071d 0x2ac63418992819b 0x2fac2a184c50811) (w 0x13921e9c46907a6 0x11a45ea83d30826 0x11a47a243d39d5a 0x3d26027800a9e8b))))) (q (q (q (q (w 0x182c01a4f4d828a 0x3d4659f80349e9f 0xe1c1c28f559e9e 0x3d6e2dc852a9eb3) (w 0x3d7612c8389028a 0x3d7e2a086870cee 0x2a47b0c521009d 0xe240698f310016)) (q (w 0xc9c1d64f6382a6 0x3d360a38f4c9ecb 0x15c433b863b1ec6 0x3d647af8f5d0a86) (w 0x104c1e9846917aa 0xf1c2648411082e 0x3ab40668f451e8e 0x3d362b88f4c87a7))) (q (q (w 0x3d2a7accbcd108d 0x7640b98ec11e02 0x14842d1804f0562 0x92c798800b0ad2) (w 0x2cfc2b88f51132e 0xe3a760c52d06b6 0x3d82760cec104b2 0xe3c798800b1df2)) (q (w 0xe2c7a68ec10ae2 0x13242a083c707a6 0x104c20b84111e8e 0x11a45ea83b71e8a) (w 0xa72066c0cd1d5a 0x2cc444943d385d2 0x3b0644c885d10f6 0xa7a77cc2e70539)))) (q (q (q (w 0x1ea7a2c11f0242 0x3d1e14f829905d2 0x2a947a5c9fb1045 0x21b424f887a9e9b) (w 0x3d34791864c9ea3 0x3d365e688509e47 0x3d0e00384431e85 0x32ba7aecdbd104d)) (q (w 0x3ab27afc5c70bda 0x23ac3184f6193c6 0x3d9e07887ac9ec7 0x3d5a59fc60b167d) (w 0x10441c183811eaa 0x14b41db8bd5079a 0x3d84066854108d2 0x245c33b4f699d5a))) (q (q (w 0x2a845984f6b89ca 0x3dbe2b88f489edb 0xedc2d185691ead 0x3ab47b0852d0a82) (w 0x22347808f329ee3 0xf342ce854106b6 0x3d847b484691ee2 0x225a780c3af1d5a)) (q (w 0x21ac7598d4b1442 0x3acc51088689d67 0x1934445486b90d6 0x18bc3dc89651d67) (w 0x944125822c9e67 0x3da633a848e9ec3 0x22827b8c9f31d79 0x3b6c3ec8ee913e6))))))) (q (q (q (q (q (q (w 0x15ca4f9cef106b6 0x3dc276dcf3f0312 0x3bc476d89f306fe 0x1504716859f0b32) (w 0xedc1e883cd0992 0x11a478080cd0a5a 0xe0c7aa49f39d5a 0x26dc0054edb8702)) (q (w 0x3ac454c8ee8936f 0xc941a28e751d7a 0x26dc22085210642 0x16640fb8edb0ae2) (w 0x150471684110b3e 0xedc5ea83d1079a 0x3c04066852d06b6 0xebc4f98ead08d2))) (q (q (w 0x17d42f7888e819b 0x19444fd8afe93e7 0x3cd40188ae89d5b 0x15044f14eb18a46) (w 0x3c061b1884a9db7 0x148a7b8c5ff1571 0x3dce5f583cd08d2 0x3dd62918eb106a9)) (q (w 0x34c3b6813f019d 0xb347858814827f 0x3dde0da82bc9e17 0x37227bcc373105d) (w 0x1b40054af395e6 0x372678d84cc80db 0x3dee292804b0f55 0x1eaa7bec0a10f55)))) (q (q (q (w 0x1b40154f7f80de 0x3e0e07687aa9f03 0x15c400580ed0a55 0x1240054f858b72) (w 0x3e2676d8eba9f0f 0xa7a7c5c3691055 0x122c5744f8d843a 0x3e460c582989f1f)) (q (w 0x3e4e33f8f8f0a45 0x362a7cac363108d 0x39927cbc577115e 0x3b40054f99819a) (w 0x186601786189f37 0x222a7cecf7b0999 0x14b444f8f9f8f76 0x16846d684131f3a))) (q (q (w 0x227e78285691f32 0x3e227ccc3010ed5 0x3e2644f8edb1e6a 0x3e1a7d0c7b71ddd) (w 0x3dec5744fa38ae2 0x2fac209817b0062 0x3b6c7c4852306aa 0x9dc391489f913e)) (q (w 0x27527c4c8351ef7 0x20ba7d2c9db0216 0x39b40c14fa786ba 0x221c46b88849cdb) (w 0x20b44fe88369f53 0x20c41ae8bee9f57 0xf745184fad908a 0x20e467688309f5f))))) (q (q (q (q (w 0xaa7d8c82d106e 0x8ec0f740e381c6 0x1fc2188c311061a 0x2194439881f12e6) (w 0x211c5b0881e92e7 0x21d453087f29f67 0x22144df88569f6b 0x3ee617382989f6f)) (q (w 0x21ba7ddcab9108d 0xd8c4244bab9756 0x2d9e5b388509f7b 0x208a7dfc04d0015) (w 0x187a7e0c84b0266 0xd8c4204fc38b8e 0xad405f82bc9f8b 0x22147b888469f8f))) (q (q (w 0x2dce5b98ab89ee3 0x3f261968339102d 0x139433f848d07f1 0xcb44fb88169f97) (w 0x66c57e49f78ca2 0x375e6eb84e495fb 0xa7c14c82f700f5 0x3f3e1328a9c9f9b)) (q (w 0x209c0bf89490e99 0x1ddc40d49499022 0x278c75d4fd1900a 0x3f4e30680349d77) (w 0x104c7588f7f0999 0xa740b5876a9fab 0x14b46984fd785d6 0x222c1db8fd51fb3)))) (q (q (q (w 0x18ec68b4fd59ee6 0x16e42b886791f0e 0x3d742e88f969fb7 0xb544e44fdb9fb6) (w 0x370440b897d0672 0x1442918fdb1002 0x3f541db8eb1099a 0xedc7ec859f0826)) (q (w 0x272644f80cd1d76 0x167c4e48949109d 0x227c75d8fd5076e 0x27266e188169293) (w 0x197a4a4c9491ee5 0x227c3408b1113c6 0x370e2cc8f729b83 0x252644f8dc11292))) (q (q (w 0x22544098c41107d 0xc476c4dc190a2 0x148c2928ae91fab 0x1ff453d88149fb3) (w 0x2dc65b887fe9fb7 0x22827eec1b50569 0x3f7e75b8dc19b82 0x20f47f0c5f51abd)) (q (w 0x3f7c7f1c8931022 0x104c34189931b82 0x3b844a4889f0b3e 0x370644f859f1292) (w 0x3ade4468eb71115 0x3eea6e0cdc11ee5 0x15b43b54fdf93e6 0x205c2f78e929fcb)))))) (q (q (q (q (q (w 0x3f065e68fc11002 0x370644f8dc31b81 0x3b6c3338ecf18a5 0xe4c4154dc39b82) (w 0x3ac21c9c8011092 0x370c58183d11f3a 0x3b6c32f86670c72 0x20ea1e8c89f1b82)) (q (w 0x29043e3489f9f62 0x37064b289ba9483 0x2c1a28e330055 0x133403b806f1d9e) (w 0x370e1e88ebb019a 0x370e6e184131ee5 0x2c8e1a28b231e7d 0x370c23484c91c5a))) (q (q (w 0x370e1e880cd1d76 0x28aa758c1fd0645 0xda441b4ebb8672 0x29542f789769d9f) (w 0x14940788c209db7 0x3ec61a486669f3b 0x149422e80e90055 0x3347c94fe78a46)) (q (w 0x3fa475c8f049fd3 0x3fa62e588869e0b 0xf447f5c8ed0f55 0x3f9a782cf051fdb) (w 0xf440668f091c66 0x3af462689ba9c67 0x133467c816f1f8e 0xd5477884130b3e)))) (q (q (q (w 0x3f9c2b683491ee6 0xc9447685231e12 0x3341db8fed1c66 0x370e78283d11b86) (w 0x27f2453c2cd114d 0xf2471e4e33893e 0x3edc4394e3d8cce 0x370e1d78dc29e0b)) (q (w 0x221a784c1f50645 0x2bf44164fc793f6 0x3fb6420880310b2 0x3d3234fcecb0d3d) (w 0x1f447594ecb9f82 0x3a4c40d4eb391ce 0x25227a6c80510d2 0x11a45764949875e))) (q (q (w 0x3c3447a8afc9f83 0x204c44d883f10a2 0x3c3c6214fef912a 0xf447ab8e2d0ae2) (w 0x3341db85a1078e 0x3d5e6e185410a5a 0x370c7f8c5411d6d 0xf461d783d09fe7)) (q (w 0x3d527fac18b0539 0x1f3a688c0ef1a22 0xadc75e86571d9a 0x15cc0fa831b064a) (w 0x34c6888f171de2 0x167c62180ef02a6 0x2bb420b8411078e 0x131429683b71646))))) (q (q (q (q (w 0x150471684c90a86 0x3fcc066867b0c76 0x370c2348bd51caa 0x25944fb44119eae) (w 0x3fcc20889489a23 0x20140cd882e8823 0x3af61a28fcc9293 0x201c43a8a7b1061)) (q (w 0x2124508882a9d9b 0x2d9a78bc84b10a2 0x314c7a34f5586c6 0x10446978dc29eaf) (w 0x3c41d78c208823 0x310a7f9c4110a56 0x36b47168ff30a42 0x3361e88dc3019a))) (q (q (w 0x370c06685411a5d 0xd4077852a819b 0x83e107889887a3 0x802697c6910dfd) (w 0x370e18e832104a2 0x3fce295845f068a 0xd26dbc0291b6d 0x10fc0054ff7887e)) (q (w 0x134403a85069ff3 0x366c2764ffb8996 0x134467384ca9ffb 0x48422f855499cf) (w 0x310c18e852b1c5a 0xaa7ffc0f111da 0x149429180e90872 0x3c47f988eca003)))) (q (q (q (w 0x400e71684d09fe7 0x3a3a4e7c9cf0cdd 0x148a12dc32304b6 0x3c47a34ff99ff2) (w 0x3d1e0128c430686 0x3b3a802ce2d0a49 0x401e338866d0bea 0x2e20fec1fd0015)) (q (w 0x9c4185412d825a 0x4dc09650098666 0x400e03b9002825b 0x2f9e8028e2d17cd) (w 0x402e276840b09cd 0x2a258c0030961 0x13f4454500d8126 0x39a61968e68a01f))) (q (q (w 0x3c5a808c79b0fb9 0x10445b4f179572 0x9dc3d48a33025e 0x404e03784d0825f) (w 0x405617082e30fc5 0x2ae41328ddf0fb9 0x2841f3800a9bbf 0x14b46e98522a02f)) (q (w 0x374e3cb896513f6 0x2dba80cc10d0a75 0x406e26584d109fa 0xf8a80ec3370525) (w 0x135e23e84d70752 0x35964c689651ac9 0x68c26b81630e45 0xb435d86ef0e76)))))))) (q (q (q (q (q (q (q (w 0x284423e836b0272 0x1e3c4a08a471986 0x25d43dc87bf0f6e 0x15da016c5ff0c62) (w 0x360223ec3c30bb6 0x29fc20845db8436 0xd046a84411876e 0x17fe21e846e8683)) (q (w 0x2a53fc7951791 0x7dc0154d518ade 0x407e22c85769b03 0x40860cc86070b09) (w 0xc7418d80e91b01 0x408e62986669b03 0x36066c08e531d55 0x3faa755c4750b05))) (q (q (w 0x38b45e44feb9a7e 0x40960c982b49793 0x409e30283e10b05 0x19ba814cc530cc5) (w 0x378401a502b9d9e 0xcb44234de19ffe 0x40be5f584d0a05b 0x3a62818c3431f21)) (q (w 0x3ffc0054e9980d2 0x40d606a87a8a067 0x40de4238271103d 0x40e642282711039) (w 0x40ee19382d9072d 0xc8281ec28913b5 0x1ea81fc34903ee 0x2e443915041800a)))) (q (q (q (w 0xc6a5c8c98d0e12 0x9c4352504383e2 0x411e128831ca08b 0x632824c19312e9) (w 0x3a94344504b82d6 0x41363558ea5971a 0x18a827c4fd1a45 0x83443d4063807e)) (q (w 0x1fa44b787f8a0a3 0x45c08c829aa0a7 0x415e16c87e4a0ab 0x14f282cc2c71425) (w 0x1dc6011853d8ee2 0x15ea82dd0311c59 0x1b8c0c1505d8512 0xcec82fc6af02be))) (q (q (w 0x25943278d530e46 0x159c009812ca0c3 0x1aac34787730d52 0x1aa670a8e2c825b) (w 0x2c7a3b9c0f11d31 0x37fc683402d805a 0x3c5c1ad8d1c9bff 0x3bbc3db89411d8e)) (q (w 0x62c3308fb9043e 0x27cc2a2879518a6 0x1447104e999bfe 0x1edc4a08f16a0c7) (w 0x62c3178fb91a2a 0x3c5e2a2879518a6 0x18bc3db89411fbd 0xbcc78b8663068e))))) (q (q (q (q (w 0xd1c7ef4f179bfe 0x1edc4a08e990cc6 0x37fc4f98f170c5e 0x222475b85a30d0a) (w 0x1edc4a08fba9d33 0x89c5cb4f178c62 0x3adc34287950a8e 0x3c5e15f8f169fbf)) (q (w 0x1a14832c547172d 0x232c4cf50679d6e 0x2ae442448cb8326 0x2082465cb931196) (w 0x26144cf863105b2 0x64c46587db14ea 0x3eea465c01503b2 0x18c43db89411726))) (q (q (w 0xd2411188cb057e 0x168c3ca8fdf20ce 0x232e74c8eb70b42 0x23ea833c8c50ccd) (w 0x274c41548fb864e 0x10444ca49d39572 0x1a1433149958bea 0x1ae2834c8cb1d6e)) (q (w 0x250455c867112fe 0x1edc02f87090e0a 0x9c4318892b0f72 0x219c7de884905b2) (w 0x17d478b46b99042 0x89c11181d89e2f 0x232c32f8eb69f7b 0x3c5c58d506b8d0a)))) (q (q (q (w 0x1e943c7861f133e 0x18bc2fa80150f7e 0x1ae42d085a31ade 0x231446c811d1afa) (w 0x41a4192906b0b86 0x3adc2d0850b1196 0x198475b46b99d32 0x23142a386629197)) (q (w 0x232e75b86851196 0x2c6e71f85450cbd 0x1c040d182091519 0x58411c86950dde) (w 0xea4793830b008a 0x1afc382899f1342 0x1f6c3ec870b14ea 0x21341b182711572))) (q (q (w 0x2c6a1d4c5f5104a 0xc9434283a911b2 0x169c35c88911196 0x3a6475b85a3037a) (w 0x1ae62e288868753 0x1edc4a0802d110d 0x132a465c9df05b2 0x232c40f4b1b89fa)) (q (w 0x3a641d481bd07fe 0x222444285a30b42 0x14ac78784088753 0x26844ca83d508b6) (w 0x1ee43df898d0f1e 0x2d7c6c088468813 0x207c774849f06b6 0x10a429148cb90e6)))))) (q (q (q (q (q (w 0x26563dc87971a36 0x35f62a28e3f0cc1 0x39340d48f192015 0x10226c0c19312ea) (w 0x76415f86310ae2 0x151c3ca90650446 0x1a142fa8d811fbe 0x16841d4856f1d6e)) (q (w 0x103c27244098b46 0x1eaa204c5a10812 0x3ef417f8d819cde 0x15bc3ca85a30cc2) (w 0x267c0c98eb70d0a 0x102c31787bf0f1e 0x3a642d084090836 0x232c43244098752))) (q (q (w 0x25043dc85450a82 0x3adc204862f0f6e 0x13467044099d32 0x3ae2205c5252016) (w 0x10264428eb70812 0x232e3fa82d90059 0x2eb4600873909ad 0xb7402e8a7319a6)) (q (w 0xb6016886889af 0x268446582dd09ae 0x1efc3db878f1282 0x2eb631787b90e12) (w 0x35cc1de8239183d 0x245458f8cc31776 0x135c3fa85c51442 0x1e3c4a089a1133e)))) (q (q (q (w 0x26344a687090f2e 0x18bc3dc87bf0f6e 0x135e4f9881f10ca 0x18a466a87091735) (w 0x34f45d28d010f72 0x219c16e8a0b14e6 0x135c41087f3111e 0x16841ff852d0a82)) (q (w 0x10241d48e991d6e 0x208c4ca862e89af 0x300411f8ec69417 0x14c01689b5077a) (w 0x267c46582dd1952 0x1c243c789411342 0x1ee43df87b7129a 0x2fa4342866513be))) (q (q (w 0xb64f983ff1416 0xb7411fc9950c61 0xb441087f3111e 0x33420489f309ae) (w 0x3adc2d181bd0b42 0x207a016c3a91d32 0x178444281bd175a 0x102629685410f2a)) (q (w 0x2eea26bc47517e9 0xf0c66a80230a7a 0x60422784d68a7b 0x15e42bb861d1342) (w 0x1efc4c687a50f1e 0x18bc26bc5f50f72 0x170c46280fb103e 0xffc75b8e99005a))))) (q (q (q (q (w 0xd9c55a40fb8b42 0x68c1f18275059a 0x1ba439b86890d6e 0x11d424a83a30e8e) (w 0x26844cf81790466 0x15e42bb861f0c3a 0x1e943c788cf003e 0x1efc3db84d7131a)) (q (w 0x170c0de862f0f72 0x102407d89f31416 0xea42d183ff005a 0x7e2d08eb71d32) (w 0x14f2016cb6f0999 0x26343bf85770302 0x3ee31887b9129a 0x15da00fc01f1109))) (q (q (w 0x198a1d4c57919aa 0x23142a3840991b2 0x7e00f888889af 0x10c229ec12902a1) (w 0x15c66a466596aa 0x7e00f888c8dd3 0x17e42c282330c3d 0x2a119c78f0f4a)) (q (w 0x141420f473780ce 0x265604a800a9197 0x15c414f806f1aa1 0x282e0129002936b) (w 0x29ce0788ad51a6d 0x205a56aced909a1 0x402c7fe4b55917a 0x2d5663b8b54975b)))) (q (q (q (w 0x330e4238fe918ed 0x51c0a28bad0a55 0x3a664ec8eac975b 0x219c43089bf10a5) (w 0x3c5e62e8a0c9d73 0x2064793c49f2089 0x1a927efc85310aa 0x207a152c587054a)) (q (w 0x17ac65a5003917a 0x14ec25a9060a0cb 0x12d622a8211021a 0x28ac2e58d350f8e) (w 0x19f229dc965131a 0x9f482647c786b6 0x212c5ca8838a0c3 0x2e5643488770c5e))) (q (q (w 0x2bbe13b833315dd 0x3b6256acad50a49 0x41a629284d1028a 0x1a62835c45f0a55) (w 0xe0c8194137826e 0x3a662968e988d33 0x19fa79acf3515a9 0x14b44f85033828a)) (q (w 0x36cc1f38950a0db 0x13bc4a8d00b09ca 0x19fa837c53f0a86 0x51c06850718c2e) (w 0x9dc70050738282 0x245c70780349c03 0x148a83ac259175a 0x182c2458ef120da))))))) (q (q (q (q (q (q (w 0x149429687baa0db 0x9648368035028a 0x7c343867b0cee 0x41b6193892a8f77) (w 0x38061f083df1c01 0x222a83ad0750cf5 0xe1c73247bb8f76 0x14ac22f8524a0ef)) (q (w 0x383a83cc04d1596 0x33b44254e0f891a 0x33b64248841108a 0x41ee018802f0c2d) (w 0x111a4dcc9b90f91 0x34fc7c1507d9dfe 0x3e0e2a085251e6a 0x197483fc18b1f71))) (q (q (w 0xaa441a50818f2a 0x402c33f808106b6 0x19740c58f60a107 0x149429585b50f2a) (w 0x15c46dd800b009a 0x37fc2b7900b0cfe 0x421e7b08388a10b 0x232a844c18b0cfe)) (q (w 0xa7c14c806703ae 0x12641fe856f0016 0x3342b890890062 0x151432c865d0316) (w 0x75e6ff801f0f2a 0x148c21e85b52045 0x378a0ebd08503ae 0x40ec0b9830b04ba)))) (q (q (q (w 0x232e1388a0d064e 0x207a6f1c3bd20c1 0x418642388cb9196 0x1c243ca86590cba) (w 0x2bd2842c35b0e0a 0x19fc84290899186 0x1f0c35187b90cee 0x421600f87bb0c5e)) (q (w 0x2112841caf32105 0x232a845c8431496 0x19dc33f865d06b6 0x423e5258830a11b) (w 0x3e9e8458fa706ba 0x42363ca85e12119 0x424640d8a4b1039 0x423429280d50f52))) (q (q (w 0x3c2c841908b1f4e 0x1c247c1908515e6 0x1edc46787b90e0a 0x168431787c30d46) (w 0x19fa841c01f0f76 0x75c6ff90812112 0x1eec7c185a12106 0x115480f41d7803e)) (q (w 0x232e7d388ca9f07 0xd280fcaf50cf5 0x20ba841c56f1f0a 0x18a413b829f1a9e) (w 0x183430590829a9f 0xc320ebc01f03ae 0x1a8c83050839f4e 0x1ee43e187090e0a))))) (q (q (q (q (w 0x89c089802aa0c3 0x75e0eb85a2a10b 0x25d45d283bd143d 0x1efc1198d6d02f2) (w 0x171469e82d90f72 0x212c40b85ed13be 0x207a4efc8491086 0x17b468d4a1fa076)) (q (w 0x19fc1ad8a1e974b 0x97431787c30d46 0x15cc0b8816b045a 0x7c33b865d0f2a) (w 0x1eec2a082a313be 0x75c2d181bd0a5a 0x10fc079852a943f 0x34f221fc031000e))) (q (q (w 0x212c40b884518ba 0x1ba44344c5d9086 0x1c2457988caa113 0x31743e186a30e0a) (w 0x232e31887b9129a 0x10fc50f83890cfd 0x1eec2a3801f0062 0x422e1c3867e943f)) (q (w 0x2eec846cb9b0751 0x210c42588170b8a 0x424e5d6867e9777 0x38284ac3e1151d) (w 0xc3401f81eb0daa 0x40c5ca90450616 0x1ee438287b71256 0x1a8c1ad839915e6)))) (q (q (q (w 0x346a070c6310f86 0xe84070882319ee 0x5142958429088e 0x232c192865d0cfa) (w 0xd409287950a16 0x1c245dd87970a8a 0x18c43dc898d129a 0x21ac296854115e6)) (q (w 0xd48458f0b2126 0x14b40eb801f143e 0x19fa070c7bb0a82 0x2b2c052467d870a) (w 0x1b56805895109ee 0x219c4308c55151d 0x12dc01f81eb024e 0x4224822830b061a))) (q (q (w 0x1edc506892b0206 0x1e3c3dc87050e12 0x1f0c35183990f7e 0x19743e3803f8c62) (w 0x2eec84888cb064e 0x1ee44c6894d0e12 0x21ac579852d0c62 0x8bc33e8f0b0daa)) (q (w 0x7c0708033005e 0x150429681d70b42 0x1eec2a385450f2a 0x1f1e0188ede81c3) (w 0x40ec1308327007d 0x1a8c4358f0b2122 0x20ba01fc62f0f86 0x232e4338861156a)))))) (q (q (q (q (q (w 0x7c07086590ced 0x2c4c33340e18f76 0x29bc67080f312a3 0x102c4a84a1fa116) (w 0x149480590931b66 0x205c2e2908c8817 0xfa55ac8431096 0xfe5798f0b1f4e)) (q (w 0x1ee43828af32105 0x12e44954acb8c62 0x210c40b8f151776 0x25344c68af31596) (w 0x3c2c31887b90e12 0xa2c04680468973 0x211476a8ab50efe 0x263457988171056))) (q (q (w 0x11e31887b90e12 0x170c02383272121 0x102c25c83250cce 0x406c50f8af31e16) (w 0x3847ba852501aa 0x75c2d087bb003e 0x424c32c9086808f 0x2363ca86770cfe)) (q (w 0x219c43090951195 0x34f40cf8c6e81c3 0x127c8478875054e 0x3e9c39183a701c2) (w 0x233c3df878f0f72 0x2e546a7862f0f6e 0x219a070c281108e 0x3bb4070428b974a)))) (q (q (q (w 0x7c046886b01c3 0x150429681bd03ae 0xd340c58fb9040a 0x11c2d187bb0f2a) (w 0x12e62f68874811b 0x10a42e187b30b51 0x12e625c8d1a9057 0x64c46b8afb106d)) (q (w 0xa5c14a8ce303b2 0x221c423882b0cce 0x413c017841b1c9a 0x3dd479a84cb09a2) (w 0x2e9441b441b8a46 0xa2c525882b84ee 0x1ee43cb8b950972 0x20e2465c8470c5e))) (q (q (w 0x20ac3914ab5859a 0x2ad425c828b093e 0x233c20d88471196 0x1efc3db87970f1e) (w 0x287c214862f0f72 0x23429285230816 0x16843dd801f008e 0x111a023c5a303ae)) (q (w 0x1340138e1107ce 0x221a046d00b1b66 0x93411681731a7a 0x196432e861704a6) (w 0xa2e3ca90751c1e 0x208c4348f1710ed 0x24ac25b88648817 0x9c482282d9064e))))) (q (q (q (q (w 0x1b8220dc62f0f6e 0x17140ad8b491d4a 0x206c2c283bd1a7a 0x277c205841b1042) (w 0x1c244a6898d0f6e 0x18bc3df878f0f72 0x106e1a6907e8817 0x814145886b0816)) (q (w 0x7c29685410f2a 0x168c0de81d70f76 0xa2e15180470bd6 0x1e5c205cd1b110d) (w 0x148c214862f0f72 0x75c02385eb0516 0x12de70786d48517 0x2534435803f18b9))) (q (q (w 0x38201fc62f0f72 0x21ac01f834d0316 0x15142a38205096e 0x1eec29685410f2a) (w 0x41ec2d181bd0b42 0xfe14581d7008e 0x3934597810f02a5 0x2ac79a88cb057e)) (q (w 0x3b64214848b011a 0xa2c01f85250a46 0x11c83d85a30b42 0x368c33d403f83ae) (w 0x2362a08ad4808f 0x2a72070c48b088d 0x3022087c2610bf2 0x9dc1968c7706ba)))) (q (q (q (w 0xfe01f888883af 0x1492145c05f0dd1 0x14aa25bcd3f1f36 0x368a25cc5231c16) (w 0x42c3b846d59c1e 0x19dc36a867a8217 0x29d44df8fec8dab 0x366c25c46e98e2e)) (q (w 0x12fa415c4e50f77 0x3de4421410b8216 0x25340858a5690d7 0x246c3dd8e548217) (w 0x232e6e9878a8f77 0x15bc7c349df937e 0xbac2b88fd71a2e 0x20ae41584e6943f))) (q (q (w 0xa6402881731349 0x4fa4d2c3c10536 0x4fe03a82f709fe 0x2ad60b980510539) (w 0x20ba565ca1f007d 0x1afa597c8051882 0x20c25a4c49f1dca 0x2d247d688070592)) (q (w 0x174463b87cf0e2e 0x2b2e4238acb165e 0x174442b8f031589 0x2b2c2cf884710ca) (w 0x1ecc7344acb807e 0x2cbe5658ef11012 0x21cc44389df10ad 0x2cbc2cf8acb0f66)))))))))) (q (q (q (q (q (q (w 0x2b2e4458847007e 0x2cbe52e878914f5 0x1e2c2ea85d30215 0x127c1e089bf15d6) (w 0x21bc1e0885e8217 0x2d26106888c95d7 0x3bf25cacf870ed5 0x18ec5ca857120fa)) (q (w 0x12e41f583e71b3e 0x169427a900b09ca 0x369c4854bbb807e 0x19ec36a8677175a) (w 0x167c485c82b0c72 0x2d245d6c03f1776 0x20d2565c88b1596 0x1b525ddc8091882))) (q (q (w 0x302601f882b0c72 0x404c0378ff51c59 0x167c7b9800b1883 0xbac2b88a1f0ade) (w 0x21f42f689de98bb 0x3386443820d10be 0x222c67084f11561 0x13ec5584c5d98ba)) (q (w 0x182c7434ab198ba 0x317633d86771b4a 0x317431c8f1b099d 0x287c2b7859f1ee6) (w 0x12e44b84ce18ae2 0x353e21f83b515ea 0xa741c38075014d 0x5bc0b589291682)))) (q (q (q (w 0x3345058d4f0ae6 0x2eb467085e314de 0xfc1758acb1562 0x338603787ac9563) (w 0x3b5627d8e0b899e 0x1eaa76fc03f0b4a 0x17a411582291512 0x3b7c06683cb078e)) (q (w 0x17b444d4edf8b4a 0x8347f14ee593e6 0x2b2c5588edf1dce 0x8a4544800a9dbf) (w 0xf2c1e385e90456 0x3b562b88ed5019a 0x194c3e78a751e51 0x19fa1d6cef1075a))) (q (q (w 0xff420f4ee7a0f6 0x368a20fc43f0932 0x3bb633d86770f8e 0xc9420f800b1dfa) (w 0x14b429f806f075a 0x403c26584cf002e 0x3b542f180cd1416 0x169427d8edf175a)) (q (w 0xeb65588acb007e 0xbd42b78c410f55 0x132470a441f807e 0x33429183c90bd2) (w 0x107c5d6cbeb1ee6 0x385601f82f50b3e 0x217c43e8ee513bd 0x215c4ef90509dab))))) (q (q (q (q (w 0x221c4458ed513e6 0x167c5658e150f76 0x35424efc03f075a 0x5bc7de4e159882) (w 0xbc0794ed58f62 0xed47de852b0376 0x3b540058ed51f22 0x3bb431c88a90032)) (q (w 0x107c6208a0b1c5a 0xfc2cf82f5175a 0x2b2c55883ad13be 0x41a431c867a883f) (w 0x277c5d6841f0996 0xfc1d6859f05ea 0x1ba476643ad9596 0x174491441f94ea))) (q (q (w 0x11b42f446e982fe 0x186601886189247 0x36024efcb491115 0x2ac669f85231b36) (w 0x14942918d9b1e59 0x1e045628fde9597 0x174463b87cf0f92 0x222c4328847175b)) (q (w 0x36067e888429883 0x3b5624f90370d7d 0x3b5440e827115e1 0x17442cf8c770f9e) (w 0x167c6c0884715e3 0x3172620cc411116 0xfc604882b0c72 0x18ec1c28bca9813)))) (q (q (q (w 0xf9c6cf80350016 0x28405184e507d6 0xfc604900b09ea 0x277c01f83ad1882) (w 0xee41df88d09797 0x290c6c8803b01fe 0xb040eb87cf1e0e 0x206c4178853117e)) (q (w 0x211c5d685d115e6 0xee4458bcb075a 0x206c4028aef105d 0x27242e88af11086) (w 0x2be2429c03f0b3e 0x209c161819b171e 0x214c4278811107a 0x2bcc01f803b0b3e))) (q (q (w 0xfa01dc3ad1796 0x28cc3ff42c39216 0x1f3c3c08717150a 0x2bcc4e485d118ee) (w 0x3d9442748539eba 0x2047ae885311a3 0xec161859f2016 0xeb401f89df1796)) (q (w 0x1aec1b090088077 0x161446b847f03de 0x1bfc37581a30b0e 0x12a425586910d1a) (w 0x9c40bc81810d7e 0x8cc38f897d103e 0x1f443e4878114ea 0x17440de8c770f9e)))))) (q (q (q (q (q (w 0x11fe151884703df 0x21ca485ced912d5 0x11fe2d283ad08fe 0x40240bc818116d9) (w 0x17b433f835b103e 0x25f43e4871f0bd6 0x4ba577c7cf0f02 0x20b440c83e106ba)) (q (w 0x2bbc4df85830b0a 0x8cc38f84a90956 0x1f2438b8a750d7e 0x174463b87cf0fa2) (w 0x12c2097c84715e6 0xe9c02284b182f2 0x1afc0eb897d0aee 0xccc32787cf0f02))) (q (q (w 0x4bc422881d1062 0x142c2e8847f15e6 0xec4ef84b3075a 0x242c57a40459116) (w 0x17ac67b867f070e 0x2022097c7fd14ba 0x1044267812f150a 0x1f3c3e887810f4a)) (q (w 0x17442cf84fb18ee 0x30e44e5412f807e 0x17440978801102e 0xec022859f1dc2) (w 0x1dea097c03f075a 0x104426780511b7e 0x31dc19687cf0f02 0x4bc57989c91b7a)))) (q (q (q (w 0x167c01d84fb0ba2 0x222c1d6803f008a 0x133c7d1906e808b 0x3b4c74483e70996) (w 0x246c72a89df0586 0xfc01d804509e2 0x3b3447a8bee8077 0xee01d8884808b)) (q (w 0x22344048fe11069 0xeb601f8a1f025f 0x2972208c5c51ab9 0x221c404847f8b8a) (w 0x223455c87dd0f4a 0xeb61d68ee5108e 0x3d5a485c2290531 0x15142a387950316))) (q (q (w 0x18e46ff8b0f14de 0xfc2cf803b1056 0x17fe2ff902293bf 0x170c2ef88cd1c9d) (w 0xe3c019849b0bfe 0x64c4948b41028e 0x1f6c3c08a750b0a 0x37fc84085f51572)) (q (w 0xfc2cf888d108e 0x420469f83cf0076 0xfc01d859f1bfe 0x2fe442b43cf875a) (w 0x1e0453a8eb90937 0x22344238ab90fb6 0xf3c2ffcee5110e 0xfc1d6859f13be))))) (q (w 0x1e546298f90879f 0x167c01d8acb0a8a 0x1afa4efc03f05ea 0x84c0ad827718de) (w 0xf0448f88350aee 0x3ae42c288570f02 0x17d455c87db14ea 0xadc88d108e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(8,960664442732669702551944470537),(15,1144050660432199899),(17,224855228514332),(22,8117540287061783961752),(29,1135035214638833850),(31,1117020816129351866),(34,4665484103398464323853827831218232),(35,9445881515051614781646),(41,11363464596172608577555),(49,10182981076687983411221),(54,959373384130732181),(62,534854176828936405283429826696),(70,9335038906726570475678),(71,1396163716932083743),(85,117659959255191),(102,129758010237125),(112,1076488967493869762),(113,986400480124199067),(125,307045703733719741328246874140),(128,57491017589530227767376192838092308498),(130,1441185969377509405),(133,37480759155669965998825545),(135,68726389440559),(141,972894628306198676),(150,3122275845893623452752409115719153539292037145),(151,139650191917159),(153,92367500042293),(155,4649007398022665322519),(157,129660762420795607546544150),(159,616558824954601489610138919048),(173,42207654350282336111011114111763644456),(178,10994736877532027912235),(186,2877899259225504448536),(187,2804202359321729925138),(189,1139531116745236628),(202,1612349146650714147),(213,855785096552505513),(225,31133049957880832020783129),(231,65289669010055928265121957),(232,139103053717676),(233,101716705083529),(235,563009331009085466),(237,8560118005452542083121),(247,54407897445161810799321142),(249,8781713157803979694253),(254,1058452577610719378),(255,71939794188730202729169068),(259,1342104578082299938),(260,1342130966160039973),(262,8523849831),(263,1039945803960003394480294527029),(267,128452353101016640017219620),(268,1450155),(280,12080996517),(281,233653469503535),(282,229253677752355),(287,8117553747278433181752),(290,126941269622481847776002086),(291,107605171330660042675683368),(301,589325654989379256912983703718),(325,382843905034723349),(336,6936804533563641110676),(338,124834799207883084621340695),(341,11437233557519181594646),(349,9408663729243554046105),(353,77077618219119283787071674),(360,544996034964021289),(361,819747501359702073),(370,12617996332615760011289),(382,74961259975859206752632996),(392,6369414459848786694579663816376346),(407,968378385838825625),(408,11363577187812761837597),(410,1387139475112828948),(415,208915598319661),(416,1711436583582212125),(418,112162871140533),(425,138551150198964),(426,14228742341),(439,1765453939111059511),(440,58829375569970),(442,210015244214319),(443,115463853326510728799469615),(444,93696436745360302324047897),(453,139650796044470),(454,1121514519010992287),(457,69520097636384093220847669),(458,188573156950054),(468,13134568215973757943826),(470,628943968372454396289699086439),(487,5152308988907146531501555014082663),(488,986401581649322158),(489,824258248618221716),(510,126458200178887),(516,9445872506752915439803),(517,199027309002826),(520,69826169520169),(525,1139511323186798761),(527,8539463960240335408189988580212839),(543,986402130935365788),(552,1531271707766693965),(557,1712331),(573,567654461237064957555474871973295283519509),(574,195721459048525),(575,202317522362409),(577,138553163677905),(578,8560262141533687939208),(589,195726492393557),(594,229253879095315),(600,222855202075917003448815755282),(602,69288544848912355665586831110648954917),(603,1058466873409290399),(604,120410080755863),(609,126034464712434765168812076),(619,9445872506752915431611),(620,1029994525652250587690699112473),(624,11437260581316170539046),(655,218259165700130),(669,126035128862779812310581288),(670,1297054836503805975),(678,138553297944788),(680,139654017663206),(690,3505286745255513014302),(714,8818584116956870533279),(748,202318529019949),(749,11476992165),(753,16913375466),(754,563010433809252412),(767,628944270603886796243782287463),(777,112161730027669),(778,195720250826797),(780,139654017630367),(789,28991701042),(804,1153058407294771353),(810,2535573579910046747373194021666866),(818,27203708975719462916603922),(830,140203705950383),(836,213859441066002),(837,3984879570974130216985),(838,216058464321554),(839,216059135492124),(840,218257487577106),(841,25389877335262724433813522),(842,222655534088210),(843,220457182003228),(844,77078319145840743074250911),(845,188574633656412),(846,572015983461122086),(847,579410346246024067875802333252),(848,23019331640),(849,3547457),(850,27716632626),(852,71637009259452786955165844),(853,213310356422684),(854,2878034374362090684444),(855,217708402933788),(856,220457316237342),(857,222656205258780),(858,125731753507048062728749078),(859,213860246470686),(860,1917037),(861,217708537167902),(862,28454830130),(863,28253503538),(864,1067457028019355804),(865,28723265586),(867,3252501),(870,3449113),(871,3514649),(872,3547417),(873,130306960498860),(874,77380661348782630393012410),(876,3514711),(877,3547451),(881,3252517),(882,161082882932754),(883,3350821),(884,31132976116851445915263001),(886,3252519),(890,3449129),(891,3481897),(892,819742003801809045),(893,3186987),(894,3219755),(897,3383643),(898,3416379),(900,3416373),(901,3449141),(902,68723168157737),(904,7969961813828573528213),(905,463903750927867945),(907,3449143),(910,3547447),(911,3383611),(912,3416411),(913,27985068082),(914,881445951957044213214049804316),(915,990910129816936596),(918,486435494503718932),(919,3219787),(921,3252549),(923,873797844385079445),(925,3252551),(926,30830486416546752907984914),(927,3481929),(928,3187019),(929,3318097),(934,169328750534697),(936,1121523314298650777),(938,544986138151632969),(939,3449173),(941,3514709),(942,2793793),(943,314464578630037007611051024409),(945,3449175),(947,1121523315104096440),(949,828761848514101396),(950,959367887847751827),(951,32039412254177979615510556),(952,4575211414528438140956),(953,8080642295315207233683),(955,68723436593193),(956,111233572102995062702014512),(957,37782916629923850497703956),(959,66527701696548),(960,3449189),(961,1153058409375244441),(964,3023207),(966,197370860912702),(967,3481959),(969,13245014476742516326422),(970,139103053766828),(971,3416427),(973,3481963),(974,968378385838825619),(978,3481969),(979,118761551593629),(980,1414164371814653978),(981,15772172434),(982,1925266),(983,100066833662009),(984,103366442524835),(985,15705358447),(986,65289853509024612403929224),(989,75264118759691102709153978),(990,1720444882952609847),(994,1720477324451766366),(995,113812272791734),(997,229256563884092),(998,1630362445917511754),(1002,3137905),(1003,1144042956669296749),(1045,8486488680986473726138),(1065,623991299897468049246160658454),(1073,981901272838471763),(1077,7822257256847622438975),(1103,74962034928279080364589110),(1105,100067638714425),(1106,846776796510625849),(1107,100066833408057),(1108,972894630655205529),(1109,972895730301067417),(1110,544985588529823794),(1111,3121509),(1112,187475122028636),(1113,215509513912350),(1114,2877989338365145890834),(1115,31132717844420014532444178),(1116,14228717637),(1117,136904701567177),(1118,208915598770229),(1119,25502392373),(1120,1720444884026351671),(1121,129207382008015),(1122,139104127639708),(1123,185272944148510),(1124,2761035),(1125,1616912671138758763),(1126,23892107372),(1127,3383607),(1128,76170812975765141924577333),(1129,2804202360970796040210),(1130,210472778704296257388619669522),(1131,196819762864166),(1132,1139541013624758459),(1133,76472638732914563931914398),(1134,3137877),(1135,1764723158218520291320311362822164),(1136,232760535889618948029510230041),(1137,93695551328666912121307177),(1138,93694961032856553415655449),(1139,3481957),(1140,486438793239928882),(1141,25300926532),(1142,120960977428627),(1143,995399983804162202),(1144,140203705983135),(1145,1531305793096949842),(1146,2941239),(1147,98966247743509),(1148,31133049939862585220587543),(1149,544967994263379988),(1150,3088741),(1151,23892369444),(1152,140201558532283),(1153,140754468577483),(1154,13245014472893621649444),(1155,15435948139),(1156,130305752391836),(1157,1067456478129332397),(1158,3383659),(1159,3121515),(1160,1630371791967707210),(1161,103366240927781),(1162,199018987479082),(1163,131404995747998),(1164,2711877),(1165,136903627808918),(1166,1121517267924459668),(1167,195718774595620),(1168,3383655),(1169,138554371711148),(1170,210015244501051),(1171,1121523315238314134),(1172,1121496924677259414),(1173,4464382312605236477972),(1174,1040449725718405270),(1175,1540287703517159503),(1176,4685954936513512489010),(1177,3137879),(1178,13209409044479287640143),(1179,8120729636),(1180,66525017341988),(1181,1612349146651025481),(1182,3088753),(1183,66527836299334),(1184,3383679),(1185,25703686200),(1186,69827109437495),(1187,572023680042254392),(1188,7822239234750920949799),(1189,1121523865061073065),(1190,3416405),(1191,486439342995816521),(1192,1139539363350675613),(1193,1040432131384615062),(1194,4464526444837890097172),(1195,544968543952085028),(1196,4058747614811979849778),(1197,2548021),(1198,1153058409375523017),(1199,1153058408234655928),(1200,1121523864994226360),(1201,3137845),(1202,3416445),(1203,3121529),(1204,990910679573176515),(1205,129207314800794),(1206,20737310770),(1207,208915598639163),(1208,1121500773102297238),(1209,12544749857003065770052),(1210,544996034964029478),(1211,210563859578928),(1212,1139515171880214682),(1213,1860056470931521615),(1214,23891779620),(1215,210015244378174),(1216,1121515067961417897),(1217,25569468472),(1218,3449209),(1219,990910679573176521),(1220,1720444882482872351),(1221,2548009),(1222,3416421),(1223,572023680512278584),(1224,2629941),(1225,1153058408301519029),(1226,968380583385440407),(1227,113262516822174),(1228,3137657),(1229,140754603008207),(1230,1148521271623344282),(1231,196821105041446),(1232,196821105041478),(1233,14056689230934203318292),(1234,6936804533557734817865),(1235,1144019321196175518),(1236,3137893),(1237,1720444883556876367),(1238,986392784549527699),(1239,1121523865061089461),(1240,25502392412),(1241,1035941177416278213),(1242,1058463023038374052),(1243,986399382089195682),(1244,14056981968208919961626),(1245,25502392380),(1246,25502392379),(1247,1612349146651091017),(1248,2941285),(1249,3383639),(1250,4685936917166730920009),(1251,210015244501047),(1252,6863008549519456444474),(1253,28186746933),(1254,572025879535648827),(1255,4686036005156035461182),(1256,9445854488502490955929),(1257,1720477324451766382),(1258,544986138151632964),(1259,3407993),(1260,3121273),(1261,544982289659494420),(1262,8121057316),(1263,576949579622257329752002437289),(1264,9372067505057135509588),(1265,121510263562434),(1266,136903761928278),(1267,136903760986184),(1268,70126220762173494508462216),(1269,59377587757097),(1270,32342123319906909152313362),(1271,856686849419560108617013616683),(1272,68727597793372),(1273,128658296529007),(1274,11363577188362316300313),(1275,1711470125062791260),(1276,4464526443738177142804),(1277,208915598762076),(1278,12618036868861838114889),(1279,3984888579822652399641),(1280,103366643761215),(1281,8121057348),(1282,195720318197833),(1283,25569148978),(1284,12544200349122673680409),(1285,986405429537317021),(1286,1387175209643450404),(1287,1441184320042999840),(1288,1720444883825385527),(1289,11437260579666835972118),(1290,84627943571731897357852680),(1291,12617964804669589348377),(1292,846822926517796851447354769430),(1293,96725429042773705840017453),(1294,1441185969377484837),(1295,9187537021075908370600),(1296,23891632196),(1297,38387453335714659312222246),(1298,4685968421471253839910),(1299,101167217803325),(1300,3468379744108913549337),(1301,208915598762044),(1302,195720318197837),(1303,195720251088973),(1304,1612345296145539113),(1305,11437247068318063804438),(1306,93694961019345754533543961),(1307,195720318132297),(1308,1612358492768493606),(1309,1121499673590669476),(1310,101167351193639),(1311,1396148323836420118),(1312,68726657941564),(1313,28253716516),(1314,8389361700),(1315,1612358492768493638),(1316,59379131236388),(1317,544983389372350514),(1318,1531274456680013844),(1319,1153058409375244457),(1320,1121496923871953046),(1321,17181958255),(1322,210015244607582),(1323,1531274456680013892),(1324,140754467790941),(1325,210015244574814),(1326,202317522370601),(1327,4464535452037144838166),(1328,12617996332616565317657),(1329,207265123180617),(1330,4464575988282216300617),(1331,4464364296557258154004),(1332,1333096278779019272),(1333,3800452668132514504777),(1334,1153061706165313710),(1335,15705358483),(1336,1612349146650828835),(1337,1058466321573306515),(1338,3449191),(1339,3137895),(1340,4058747612061388652585),(1341,1612349146650828841),(1342,1121523864994128056),(1343,1139539913039372460),(1344,1153058408234393753),(1345,1076489516310028442),(1346,195720317935657),(1347,118761550553109),(1348,959370086870974611),(1349,140754602672239),(1350,1387141674270367780),(1351,196819762864198),(1352,139652608213087),(1353,9187446923243293974664),(1354,563016481123303480),(1355,4686036005155968368732),(1356,210564866080828),(1357,65289853400927223680278664),(1358,68726859202608),(1359,14056689230934203318308),(1360,3121511),(1361,68727597662264),(1362,1711436584052023349),(1363,12617996334815924117529),(1364,115158154280041279920726066),(1365,563010433741979690),(1366,23892369516),(1367,8634062628077853696147),(1368,71032878395545699382526135),(1369,12618036865013211799574),(1370,101167216762901),(1371,23891632164),(1372,210015244632123),(1373,77076917067184301919101074),(1374,572013783833690174),(1375,126457663258823),(1376,959370087072440473),(1377,1531274456545697812),(1378,195721459048521),(1379,140754603040999),(1380,202318529019984),(1381,75264118764196901493997750),(1382,959370087072440467),(1383,14056698238133592277014),(1384,127008023158985),(1385,4612100383681657872406),(1386,8117553797861740069022),(1387,188574767890526),(1388,4612167954170756350020),(1389,563000536661114953),(1390,202317387923497),(1391,140204713124078),(1392,23891124260),(1393,11363464597822077575204),(1394,140204646007022),(1395,495455339551440964),(1396,128656686538949),(1397,1144030867007455301),(1398,13691846853),(1401,102266796671027),(1402,140201558532279),(1403,3394583760615760109609),(1405,1396148323836420134),(1406,1396172513293557801),(1407,1053944575775555645),(1408,7822248249101095469202),(1409,112712626946228),(1410,12617996332616565530703),(1411,1076488965346123938),(1412,1076469725167837367),(1413,990910129817362633),(1414,9445872488058130366619),(1415,140754468700379),(1416,140754468692181),(1417,15906717853),(1418,11585127268431583174682),(1419,1040435979876753577),(1420,563010433809088560),(1421,990909029500354713),(1422,1058450378654703779),(1423,1720444883825385566),(1424,140203505017022),(1425,7527127368819182772372),(1426,470473738482967483870641709094),(1427,210564866211900),(1428,14130629346660748550169),(1429,9187383865151929393302),(1430,855787295844130979),(1431,495455339551318057),(1432,1612347497383649353),(1433,128657088421972),(1434,1540300897656692806),(1435,4103821730129905604458846248411650509534117916),(1436,1067481766225600674),(1437,1058450378654703789),(1438,11437373172956055117849),(1439,9408897943914786971846),(1440,1121500773102297254),(1441,572017633063845929),(1442,1135019818724262044),(1443,1135028616360861876),(1444,17046675559),(1445,572023679438250040),(1446,8633891473697612832933),(1447,8539483772722273414750446920589334),(1448,98967321780281),(1449,1540282755714834454),(1450,1711470125062791276),(1451,1531273906789957709),(1452,45083936596009),(1453,25703366706),(1454,1153058409375260825),(1455,229253677801525),(1456,66525956890677),(1457,1153058407294886041),(1458,1153058409308414153),(1459,1144016572148334655),(1460,27505866598602031528951835),(1461,1153058408100192409),(1463,98966449619093),(1464,96720780940651990471852085),(1465,176480139984955),(1466,995415378645057725),(1467,209465488687166),(1468,202317522141225),(1469,1441218405373280297),(1470,990910129817288857),(1471,229254281846834),(1472,118761685704857),(1473,118211795673241),(1474,1657384043681734697),(1475,1153058409375523029),(1476,206720266993785),(1477,1121517267924459716),(1478,213860716535842),(1480,15384967394231975297060),(1481,15436079215),(1482,7158165462447820128407),(1483,1153060608599883932),(1484,89463204128345290686382105),(1485,11363577186163293044765),(1486,231453036814386),(1487,1540282755446382614),(1488,75264192528649149941842056),(1489,1053959969072603222),(1490,199018786119754),(1491,108209781791902498289950756),(1492,1040449723100807318),(1493,1144031967324389459),(1495,15704514671),(1496,128651384184935),(1497,1144042960293060660),(1498,1035926878865449012),(1499,1540292101295194191),(1500,481941790480973874),(1501,819747499547615291),(1502,136903627563161),(1503,196271215050812),(1504,8389099556),(1505,66801121355896757796634760),(1506,231452701007907),(1507,1540282755446284355),(1508,1058466323251028140),(1510,139650057699387),(1511,767561210961707746907247755289),(1512,990912326625591445),(1513,75263749824809628517957784),(1514,128106796474565),(1515,8560262139884420497544),(1516,1441221703706779689),(1517,1157564208361726154),(1518,11585406492707991732250),(1519,855785096552374419),(1520,196823789592679),(1521,229254282010674),(1522,1540282755446251587),(1523,8080633278769634050200),(1524,8117553797861740019864),(1525,13624737989),(1526,990910679573160136),(1528,279255616248520745),(1529,7017946483097062294205434597572642),(1530,2988723862498156314652),(1531,210015244607550),(1532,195720251088969),(1533,207265324695632),(1534,481930243662561321),(1535,69826169782340),(1536,1720503715952058462),(1537,195720250826793),(1538,1896075923175432265),(1539,22884794418),(1541,14056842373115293614154),(1542,209464347951184),(1543,7822248249101095469207),(1544,810733705035440277),(1545,12765570287955625025562),(1546,1603402428120211564),(1547,1720444883556851791),(1548,9187518980837935972488),(1549,1540278906216013846),(1550,117579473290159948114051094),(1551,28714607950778122765615122),(1552,15503736978),(1553,1892498),(1554,100065961246871),(1555,140203236384958),(1556,59379131383858),(1557,1459212463790161989),(1558,1148521271623344298),(1559,616558823995375301376735379605),(1560,14020088505351744897096),(1561,11806479187917081387033),(1562,196270208417833),(1563,69826169569321),(1564,231454445838377),(1565,8744810636617775857818),(1566,1342104577746755623),(1567,544996035299770424),(1569,104466155413658),(1570,5152306508794978699555850066518087),(1571,995398884292640925),(1572,9371630605862884007959),(1573,20871528498),(1574,25569361988),(1575,1035945575865442501),(1576,9445872493556225515707),(1577,139101912670389),(1578,31133049908326391303356434),(1579,1121513417821560985),(1580,195720317935661),(1581,3136257265096450080786),(1582,140754603040951),(1583,1121515067961442473),(1584,7969822187946138304648),(1585,11363757330148387864596),(1586,1333096278779019300),(1587,1153058408301404313),(1588,1153058408234295449),(1589,13208364209365334958149),(1590,65289927187889774153334920),(1592,11437553313642615029798),(1593,1387139475112869933),(1594,68727597793340),(1595,208915598770235),(1596,118210990121110),(1597,102770500975310554949681181),(1598,1531274456948449300),(1599,17114710079),(1600,1396185707164639270),(1601,12175256455500821782597),(1602,856711333598510710317392740415),(1603,7748737179928536761278054666035282),(1604,1139531116543770772),(1605,544983389372465174),(1606,37782326334113491792052244),(1607,115457101651563058035015710),(1608,1121523315305283753),(1609,11806479191216153337904),(1610,1148547110146531482),(1611,1144045709810909342),(1612,1612349146651156559),(1613,1058450378587496602),(1614,1148521271623278762),(1615,1531292598890307604),(1616,1711436583985127484),(1617,1139513522209980564),(1618,12617996332616766644249),(1619,1441184869865873447),(1620,11363464596172608692259),(1621,208922041360492),(1622,4612172441276031369264),(1623,563010433809031209),(1624,1076486766054400162),(1625,1035932928931324066),(1626,140203705983159),(1627,12819243180),(1628,210015244001311),(1629,140203504820414),(1630,1720444882751512638),(1631,1540300897656692758),(1632,195717969240100),(1633,208922914275453),(1634,1720444883556819023),(1635,1148536114761744543),(1636,230905831325749),(1637,1720444883825287255),(1638,117658147291287),(1639,25502392365),(1640,84628017358724685541613588),(1641,1387139475112747028),(1642,3136257270044453732370),(1643,1711436585126035509),(1644,1720444884026581023),(1645,9187325324954648723604),(1646,8154442768665032343698),(1647,102266259726501),(1648,129206911934613),(1649,12685025454),(1650,8120844338),(1651,66498779297111294199693458),(1652,1720444884026613847),(1653,130305551278274),(1654,70730646913609997017358394),(1655,995399983804268701),(1656,351322555665334300),(1657,75263638950665110362030216),(1658,69520097636390697001517108),(1660,851279295821291666),(1661,963875333819523218),(1662,1396149973036736550),(1663,8043739782374401204373),(1664,66527634686008),(1665,1040432681274646678),(1666,195721458982985),(1667,1153060608600146101),(1668,120960977199251),(1669,70125372288515545213763736),(1670,136901614280841),(1671,1121523315305259177),(1672,1878103311275499612),(1673,1067465274222354596),(1674,918837140670292132),(1675,8486331036854419472534),(1676,1950092727538876464),(1677,199018987479114),(1678,1139515171880214698),(1679,1153058409375260841),(1680,23576045938032805247467550),(1681,990910679572979865),(1682,534854781291855223646099546248),(1683,572007186294095922),(1684,26297162121900239830269977),(1685,15906439365),(1686,990912328102273171),(1687,164381417816082),(1688,8389361732),(1689,1697978020294991980),(1690,195721459228708),(1691,986391685037899923),(1692,1441211808303480877),(1693,120960977133715),(1694,8121049124),(1695,129207382008003),(1696,210015244607547),(1697,202317388046415),(1698,210015244574767),(1699,12618144951404268347417),(1700,209464213282857),(1701,544986138285875268),(1702,1121523865061089433),(1703,631424683748367159343663456412),(1704,15771910290),(1705,208915598581789),(1706,11363757330148522106900),(1707,109411845445267746416468059),(1708,1035941177617612999),(1709,70124486750212318741995656),(1711,572017632728244265),(1712,213312571277340),(1713,94569275646117),(1714,1878102211830980715),(1715,210015244501023),(1716,37781809897339770271678492),(1717,878300893853974677),(1718,27985281092),(1719,11073953900),(1720,23019012146),(1721,195720317820963),(1722,7822248249101296885912),(1723,855785096552456355),(1724,959370086870974617),(1725,103912238424172),(1726,9445872506202220093627),(1727,1139540462862295221),(1729,563000536795357257),(1730,4612172437977026674708),(1731,1121514519010648211),(1732,1121517267924459667),(1733,1711436585125765173),(1734,959366237774971033),(1735,93090424327065194845323289),(1736,37782916625420250870333460),(1737,569516497928940579173858312344),(1738,810737553594581141),(1739,968374537346662553),(1740,1148520721666203814),(1741,126457461932231),(1742,131405465313438),(1743,140754602746007),(1744,70125667485961969869537416),(1745,1076488969238724799),(1746,1153061708111470767),(1747,140754603040975),(1748,5050889501158213557734320394002586),(1749,1135011022027194517),(1750,138553163677893),(1751,2974055),(1752,119860995530845),(1753,102265051635863),(1754,309517653954686899411019513881),(1755,138553297895597),(1756,986399381552087186),(1757,860289795624386711),(1759,100066832883765),(1760,27985420348),(1761,8633923006041897058458),(1762,563009333223899186),(1763,1053963822665654466),(1764,8117540287062723698850),(1765,4058770141606545367113),(1766,14094150240809358442548),(1767,572015983460802601),(1768,13221470300),(1769,1878121449526247531),(1770,4058770141606411051078),(1771,13208841652501574672487),(1772,56221692011972671598067764),(1773,9187514495933093601479),(1774,109414797284651491606233195),(1775,4686036005155968081961),(1776,623987976089356386662974914707),(1777,1022564164927606797953795457052),(1778,74961407666921880757280905),(1779,180325074935878),(1780,1441220604396503085),(1781,88255385108873683681992741),(1782,27985420347),(1783,120960977461407),(1784,118761685901513),(1785,837768495126519860),(1786,8707709976289488486437),(1787,140203236245679),(1788,963877533245440151),(1789,119860459299015),(1790,9445872505651323117724),(1791,1153060608600137909),(1792,93696215596118193891401783),(1793,986405430141468826),(1794,210563859537958),(1795,4685968447312394436646),(1796,9187302806956243468435),(1797,1058464673983660213),(1798,986406529451737274),(1799,1076480721894891706),(1800,7933005284084074922130),(1801,75264155603631956639121576),(1802,581898015011948412244354998434),(1803,1135028614817333413),(1804,264950300829749879815912439830),(1805,126456052383783),(1806,130306423758996),(1807,1067456477927940244),(1808,9445872488607349317780),(1809,15503474834),(1810,1387141674135920659),(1811,103915929772194),(1812,7969952806079764340889),(1813,968391031027605652),(1814,121510733455532),(1815,9408884439712907468966),(1816,990909029500002451),(1817,12618036868861838139465),(1818,626463553862685261213461602450),(1819,1139532216055341243),(1820,963870384338944063),(1821,264946674347497482404600463388),(1822,626468994619286449688080244892),(1823,139101912670395),(1824,65893504672012992762839186),(1825,1153061707843092655),(1826,846777897163497635),(1827,140203236188335),(1828,1153060608667197621),(1829,873798944366583954),(1830,100065759666233),(1832,1121513418693992617),(1833,1139539911093215405),(1834,136903627808966),(1835,136901614297225),(1836,18740564065546316900859940),(1837,1148544910922014895),(1838,524942193923181557990164701330),(1839,855784546662473897),(1840,8560118008201522495624),(1841,1148531166959427742),(1842,140204646006974),(1843,8523364136590219919510),(1844,563010433809080361),(1845,1040435979809628329),(1846,22971509232241996432949276),(1847,118210789040275),(1848,127008022913175),(1849,1040449725718405303),(1850,113262516986039),(1851,8523364145387923792055),(1852,309517653954691403010646884377),(1853,1148518521434792083),(1854,968381133946601622),(1855,130307832791211),(1856,9408879922918737649830),(1857,990909029164458135),(1858,7969952814327376576658),(1859,1148531167496429742),(1860,118211795869897),(1861,114857251139424284143157368),(1862,120960776315075),(1863,986401580642582683),(1864,196270208409641),(1865,60480320610345),(1866,563010433741922345),(1867,1878051627853299780),(1868,1053963821322838137),(1869,70125519893996081396629640),(1870,968391031027835033),(1871,76472491149944878255120537),(1872,990910129817165977),(1873,118210788843667),(1874,15238762551872810606626),(1875,544757999817130445397331189810),(1876,102815747006615),(1877,1612349146651041871),(1878,1711496513744511068),(1879,1121499673456353444),(1880,1058450378587398298),(1881,196279737876572),(1882,3080440),(1883,17047716070),(1885,208915598762037),(1886,616558220159672806966648078482),(1887,1121499673456353443),(1888,108208159068491231755042940),(1889,196828017311782),(1890,1720501510016426046),(1891,1720503715952058430),(1892,1860115304400543806),(1893,1144042960696279208),(1894,108207347321653604620550230),(1895,1035927978377003071),(1896,9372080998817211940988),(1899,108207494967681382668992564),(1900,102265185853589),(1901,572016533485371440),(1902,138554169565252),(1905,139651869827258),(1906,1144042963648503911),(1907,1148546563276521631),(1908,210022156984382),(1909,70730646904592900950057044),(1910,9445881512302566916278),(1911,206720401080441),(1912,16913350765),(1913,1148531167496462510),(1914,231455587131428),(1915,1144052860529082552),(1916,824258248953856148),(1917,563010433741979696),(1919,138552223965370),(1920,1053944575909773375),(1922,1612415124798767214),(1924,855786745148760218),(1926,1612347497383387177),(1927,986394983572717723),(1928,584364524697841972512619298978),(1929,846776247090618516),(1930,9150639005131887558712),(1932,968380584794800279),(1933,959373385405841557),(1934,968387732694122642),(1935,972895730905047202),(1936,120960977535173),(1937,14020579440598725927004),(1938,41875469043315430606043839568937132179),(1939,1860034480564559925),(1940,1612417324895617192),(1941,1035930177400332346),(1942,1121514518004285595),(1943,1616862092395864126),(1944,8707921659766834151599),(1945,138546586157148),(1946,8597173650677491515550),(1947,1058466873409388702),(1948,1058466873409495202),(1949,990912327565402274),(1950,959377234770280594),(1951,918837140468826260),(1952,995400533492850834),(1953,8670965130570749173946),(1954,121508182917277),(1955,542281817286041157509485797540),(1956,873787398487720084),(1957,14020579437296499785780),(1958,8634031088584394391636),(1959,1148549312391004318),(1960,1135024768069632083),(1961,70730646945145640843731130),(1962,1144016572147818555),(1964,139650460450984),(1965,131407411896474),(1966,76170812975765142730244148),(1967,563008784206045225),(1968,8707723493685574607012),(1969,66527701794872),(1971,129207314636955),(1972,77682892686580051850346687),(1973,9445881502405955674270),(1974,1715930288813170761),(1975,1058452575395954836),(1976,1720501513976012907),(1977,120409946628290),(1979,1040435979809579158),(1981,229253677801527),(1982,1058464122952671383),(1983,1058463023441027221),(1984,7859231816388424515733),(1985,23891517517),(1986,1076489518256242847),(1987,106663500767381),(1988,229260388876347),(1989,837769594772381754),(1990,815246651786821780),(1991,131407344656581),(1992,846777897163530409),(1993,9408893440865653530814),(1994,12483289151),(1995,563009331613098037),(1996,74960116246193741512245396),(1998,1040452474900070587),(1999,16912425052),(2000,226511610380409),(2001,129205636620437),(2002,544982289659494429),(2004,196828286730278),(2005,846820507485345285507434299446),(2006,767592345487607844760214749240),(2007,13208332675371313324073),(2008,1139540462862295213),(2009,102266661970002),(2010,846820508001719015980996902967),(2011,1612415123858505815),(2012,846777347407683748),(2013,210019204194414),(2015,106663500800151),(2016,14832697541),(2017,1657393389731930160),(2018,900822188578897983),(2019,208922913775708),(2020,102266662002749),(2021,77077507475602246716637374),(2022,75263454537274165730443410),(2023,68726859202601),(2025,1148549312391266462),(2026,113811936993429),(2027,1121496924677275796),(2028,8634067138823836876949),(2029,108205576281092440699232308),(2030,1040435979876753583),(2034,1040432681140420756),(2035,990912327766728876),(2036,15704498285),(2037,129207382007995),(2038,93700237423229859704143944),(2039,76775423657685629755785342),(2040,1144040764022153429),(2041,70730240963632739168567443),(2043,986399931912011934),(2044,990912328437612690),(2045,74961518347386872703516853),(2046,1035946125419937942),(2047,1135027515372822675),(2048,990912327632511148),(2049,208919289897068),(2050,120410818838682),(2051,1720501513707577438),(2054,873798943896707223),(2055,959377234703327385),(2056,3137899),(2057,990909029164687507),(2058,92369178271801),(2059,7933005284633897877655),(2060,3431499767861029085228),(2062,11363446580123690835988),(2063,140754602803383),(2064,1612358492499599401),(2065,1139540462862434485),(2066,104465954168871),(2067,1612358492499927119),(2068,1153060607593382069),(2069,14094348400292474503270),(2070,12483272765),(2071,990909029634605204),(2072,842274297536159913),(2073,140203705753755),(2074,1414215499306721333),(2075,12483723315),(2076,963872586918969395),(2078,36573142359167619555549221),(2079,1139539910891774106),(2080,954852741670437013),(2081,855787295844196525),(2083,846779546028302490),(2084,752167665607172152),(2085,11544101029),(2086,1022564164927593287154443501596),(2087,990909029500231833),(2088,1135024762365206614),(2089,14020660505390139277336),(2090,101167217778845),(2091,810731503931039768),(2092,11437526295343385714710),(2093,66801232166982084002750633),(2094,1603318854296428565),(2095,22971509263769393049149468),(2096,933478123181347530608386973758),(2097,9445872488607349317653),(2098,140200283398255),(2099,1139539913106489500),(2100,8117553797861740110010),(2101,121510733389978),(2102,4464377809005609107476),(2104,9408893446362339197102),(2105,7969853728537095381128),(2107,1148556460089073823),(2108,1053962723153600659),(2109,131407344877727),(2111,846777347407716521),(2112,77682818958157147962515625),(2114,112162870960283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22121e7c3cf1109 0xa040ad43ad875a 0x277c442815b837a 0xfc1e783ad0b3e) (w 0x204c5d58af6875b 0x3d621e7c82910be 0x301c25d4813875a 0x215c085887293bf)) (q (w 0x17d4578c86515df 0x192c285888d15ef 0x204c2cf88850076 0x23745614af9807e) (w 0x207c3f8805d1572 0x17d4432884710ae 0x14b446ec88d110a 0x2ef44158639161e))) (q (q (w 0x167c1d6803b15f2 0x2372561c03f1026 0x2b2c415852d09f2 0xfc57c88130b3e) (w 0x3dc21d6cac3075a 0x27cc443841f0fb6 0x204e0508d16883f 0x1e5462982290cc1)) (q (w 0xbac6c948dd8a8a 0x148c46e89d11dda 0x2b7c33d8da30916 0xfc1d686811bfe) (w 0x3ee47764ac38076 0x151446e8c531586 0x37fc6d1848b0a46 0xfc340867b15be)))) (q (q (q (w 0x278a561c3ad0076 0x9647a74af9887e 0x2e3e33d8b6d870e 0x208a5d6ca5d0ff9) (w 0x3a4c43b4bcb8b8a 0x148a403c81d100e 0x2e3c6d1848b1ea6 0xfc56f86810cf6)) (q (w 0x39625c7c3ad0076 0x20245f7c26502fe 0x310667a8af31813 0xd6c2a38b97064a) (w 0x2b0c5c7867b1dda 0xeb43408645057e 0x149a637c03f0076 0x1a0456f865f0b66))) (q (q (w 0xe240a28c6f19ef 0x3bb433d8adf04b2 0xfc1d68681171e 0x1ebc6044c6f8076) (w 0xc946378cf50a02 0x51467b8547172e 0x2e3c5798eed0712 0x19ec12c835b0b4a)) (q (w 0xfc1d68adf0d02 0x277a561cac30076 0x2bc44424b8f8782 0x142c561859f0586) (w 0xeb456f85eb0c96 0x3f62161c03b007e 0x132c08880cd118a 0x150431c84cd0a4a))))) (q (q (q (q (w 0xfc01d82c31622 0x221c6e788348077 0x20d201fc88d1012 0x219440487f10dd2) (w 0x954018838e8587 0x2843ce83f91252 0x47c03d80071cde 0xbe432343ad8536)) (q (w 0xeb2561c4f90dd3 0xeb6175864709ea 0x2bc6025811100f5 0x42124dcc9b91549) (w 0x2bc414d829d1dfe 0x13d461284e6954b 0x31be28086469813 0x357601d84f91056))) (q (q (w 0x1f6a5a4cb491109 0x3ff42954b9d973a 0x13d401a8145028e 0x127c50388be9b03) (w 0x219481b8873103e 0x15dc1d384b09b7b 0x1afc16b805312fa 0x1f3c3f687810e16)) (q (w 0x174445f82711aba 0x142c421881b065a 0x39e2029cdbd09aa 0x1fc419685d105ae) (w 0x14c4239037103e 0xec53e882b09f2 0x20442940539b7a 0x2ef427c82f909ce)))) (q (q (q (w 0x17446da44b180a6 0x211c81b881f0fe2 0x36f42588865057e 0x1554292405380a6) (w 0xa745808eff00d6 0x5cc2808aa50532 0x1e04562897d10ae 0x211c2e88c770f9e)) (q (w 0x14c01d864710ca 0xbac5dd88468963 0x221402984b105ea 0xb2c51a40539116) (w 0xbac32144b184ee 0x28d625887f090a7 0x190a3e3c7c70cfd 0x19c14d4aa585f2))) (q (q (w 0xb0416587e4958b 0x17416288de9603 0x1a8c1548b7091bf 0x31dc3e787d30e2e) (w 0x369c3068d8096e3 0x2eee33b86d50cf6 0x357602986811dd9 0x20d440f88df0fe1)) (q (w 0x3606579887310ca 0xc946c082f91881 0x51467b8547172e 0x9641ad8d5d0712) (w 0x190c15f8adf0cf6 0xec34086411776 0x151c57c4c4180a6 0x108456f848b0a46)))))) (q (q (q (q (q (w 0x2eec6d18503090e 0x190c72b8b5d0c82 0x31041c389170076 0x14c340867b15be) (w 0x14c3408c4118ba 0x37fc1758eec95f3 0xec340864315f2 0x1744144af980a6)) (q (w 0x1d4c77484bd0ff6 0x127c39186a50fb2 0x211c4328f5510e6 0x10a42054bbb95e6) (w 0x26841ea8f2d0a56 0x1f6453a8797110a 0x211c4f98ab90fb6 0x14b457c8bbb111a))) (q (q (w 0x2eee775886e8817 0x1f6c3ab90630979 0x11424f8fef1572 0x1ebc5dd8f551dca) (w 0x3fb2022c885108e 0x1f6438b8d6d0782 0x3fbc4f98fbb0fb6 0x2eec022864109ea)) (q (w 0x293c62986610b86 0x14b457c803b0816 0x11602987950a8a 0x1143c18aa51d95) (w 0x14a022caf90076 0x3b2a022c045161e 0x114429864305de 0x21ca022caf90076)))) (q (q (q (w 0x1afc3c1c865093e 0x2bcc552cab90fb6 0x22344238bbb93e6 0x33de27c86469883) (w 0x102c76582f91882 0x21ca205caf90076 0x207c1388ab9173a 0x219444689f3173b)) (q (w 0x130c3f54c41908e 0x1f6438589f50fea 0x9c41938ab90fb6 0x211c4f98865103e) (w 0x191c62084f5111a 0x814296803b05de 0x2be4029840b0f2a 0x2e3a261caf91d96))) (q (q (w 0x2bdc43a4c4184e2 0x310457b88489abb 0x219442b8d5d093e 0x191c280881f111a) (w 0x142c2618bbd05e2 0x14c57c864b0076 0x1392205c40b0a5a 0x130e27a84e7202e)) (q (w 0x1f6c38b8a351069 0xe9445a4a359572 0x20c0d08d6d08f2 0xb2c0cf82a9010e) (w 0x26842e28d1b04ee 0x21dc41887ef0b0a 0x29d43cb8a3510ea 0x2ae43ed87d90e2e))))) (q (q (q (q (w 0x29bc03d419f9eaa 0x67a418c2eb0536 0x2234418884713e6 0x77a0cfc65d0a8e) (w 0x13d400c8fed0316 0x64c1ea84e50c7a 0x221c5fc899f1342 0x1f6c53a87170f02)) (q (w 0x27cc43288851572 0x67c1d68847111a 0x19743ca8af90076 0x67e205804500a6) (w 0x2234637815b083d 0x9dc35f43ad85ee 0xeb443a8837093e 0x27cc55c87db10ca))) (q (q (w 0x30468b4831911a 0x191c14c829b0312 0xbdc32e87952102 0x33dc41888468183) (w 0x102c0cf82f70182 0x14c0228af90076 0x30623085e6808b 0x22345798aa5108d)) (q (w 0x199c0898350833f 0x51415b440b8182 0x102c0128db301e6 0xbbc292852314de) (w 0x3b2c44689f3033e 0x67e57c8053008a 0x13b401884f51ab1 0x946d980f309ce)))) (q (q (q (w 0x14942918a6f0816 0x67e0228053033e 0x20fc13b8c4b0961 0x21f442887fb1756) (w 0x1fb4258882e9063 0x8cc4594aa590c2 0x20e43468d470b8a 0x9dc13e827f0fce)) (q (w 0x127c1f083df0d7e 0x310653a89a10ec6 0x22126a3cfb5106d 0x1c5c55288731882) (w 0x27cc55c87db0fba 0x20c64238af91062 0xed42b9816b0539 0xbac292852315e2))) (q (q (w 0x20c60cf80451062 0x15ca552cc091595 0x3f5c14e8187076a 0x148c5788aa505d6) (w 0x1140cf88310a4a 0x139c6ed84ec808b 0x2be45dd888c833f 0x546224831908e)) (q (w 0x56c5dc83b70a02 0x21f47f785c51852 0x9dc44a889b1756 0x20c20adc851107e) (w 0xec57c8045075a 0x127c13b8b5a875b 0x219c43a88371572 0x56c4f983ad1092))))))) (q (q (q (q (q (q (w 0x2be4022803b1062 0x14042ff888482b7 0xec0ad82f10c8e 0x3b2a0adc04515f2) (w 0x56c67b82f905ee 0x11657c803b008a 0x22320adc2f718dd 0x2e7443243ad95f2)) (q (w 0xeb444288470bea 0x21cc2fa8a348bff 0x10f4629829a9063 0x4204292852315e2) (w 0x1146ff82eb143e 0x20c4442484980a6 0x17fc1d68849108e 0x56e01d85ff02b6))) (q (q (w 0x142c3258af71109 0x56e02983ad02b6 0x197432c85bf0459 0x74c0e785250f2a) (w 0x395c06182fb184a 0x12e422d83551742 0x13d427386470c82 0x2ae44b189f4839f)) (q (w 0x207c81b87f1064e 0x13e41d685f510ca 0xec0ad81cf1056 0x211c4428053008a) (w 0x116c1aa8426839f 0x139c32384b91a1a 0x420455843ad89ea 0x4ba2ffcdff143e)))) (q (q (q (w 0x1e5432e88851f22 0x20ac31e85ff1596 0x56c0e78dff075a 0xec0298af9008a) (w 0x14e50389f6808b 0x22ca0adc1a10b09 0x329c2c241cf8bee 0x6742c243ad8bf2)) (q (w 0xe14730419d8bf2 0x1a222ffcd770352 0x1a3c35588b3033a 0x1b4e11586d2833b) (w 0x132a415c44d1905 0xc147aa48318a82 0x22567a18d3e9093 0x36424b1c26f1465))) (q (q (w 0x13247ec49f784e2 0x28d60148b229467 0x3e2552c0291c41 0x3c46f040f99c6a) (w 0x2bde1798e9e9563 0x204a57cc56f1edd 0x9bc46f4813800a 0x3e600280f891bf)) (q (w 0x377a591c0a31cc5 0x128423d4b9d8bde 0x2eee022888888f7 0x12f2604c5d518b1) (w 0x11dc3114c4180be 0x167c68f44778902 0x26464c8874c8c47 0x1a4a622c5ed10d1))))) (q (q (q (q (w 0xb04546828f02f2 0x1a4e16b87e6851f 0x215a3f3c8b11411 0x48a458c88d138a) (w 0x28bc218412381ce 0x1d5c25e4c599a36 0x77c12481ba98df 0x174c24a424983c6)) (q (w 0x3bcc33d4c838c4a 0x7f622181fc9ab3 0x7f422380090401 0x1554190811f1562) (w 0x14ac22f8b471b6e 0x7f601780ef0a4a 0x1f62558c26f1069 0x9bc6e24d5d9ba6))) (q (q (w 0xa3e385828e9adb 0xadc15e82ef0371 0xadc6d482bc9b03 0x160c2fb86ba9b23) (w 0x12a42558c550d22 0x1c5c137808f0d7e 0x9bc50344a994ea 0x64c83285849b53)) (q (w 0x12a441782ef1b32 0x30e44be880502f2 0x43c3e7878114ea 0x174419c8861117e) (w 0x248c18c85c09b6b 0x182c291852b1b6e 0x219a491ccbb0882 0x36d63168bbb1b6a)))) (q (q (q (w 0x1ba21e8c44307a1 0x36f628086e98b3e 0x9d466a85391499 0x21cc24f86bf0516) (w 0x1e042bb897d0eae 0xf4434c428b8ba2 0xa2c6644cd5805e 0x3352145cdb50ba2)) (q (w 0x3252664c0ef1d62 0x332264ac7ad01e2 0xa2c4454db58706 0x197a145c81f1d6e) (w 0x98430f4d7d9afa 0x2e6c0968b9e9b9f 0x1d841e183e11812 0x2ee43be87070d96))) (q (q (w 0x22c35287231852 0x20d43f882bf04de 0x167c31186490c86 0x4b6439849f037a) (w 0xf841ef844b0cc9 0x1e8454787cd0c42 0x9cc13a8921121a 0x300c5fe877d131a)) (q (w 0x2bbc096880904ca 0x1ecc443849f0216 0x19a4325888510e6 0x170c28588650d02) (w 0x2eec3408d7d09ae 0x4b640f828b0c5a 0x3962225cc351509 0x8c1b68275066e)))))) (q (q (q (q (q (w 0x1cc439a86b70d12 0x409c0ca83a3078a 0x29d42bd8ba71342 0x99416a87810dea) (w 0x17d422585d50ba6 0x17416b80b68047 0x191c04085010fe2 0x1a9c1778a510026)) (q (w 0xf7c0c98689106a 0x26844cf827504de 0x1b3453a86bf178a 0x4e2cf81bd093e) (w 0x333418e865d0a49 0xbbc32382b70a02 0xd6c1b488350c46 0x167c00987db1dd2))) (q (q (w 0x142c2fa8aef0216 0x4480e40138c96 0x9d41de86890d56 0x1afc5e2857b038a) (w 0xb543c086f50e16 0xdac463401182fe 0x33647748cc5092a 0x443d187db0c4a)) (q (w 0x99422585d30baa 0x17d408580131012 0x18b45dd850b111a 0x127c096828b0c96) (w 0x207c439888510ca 0x25241378c708023 0x4e40282d5105e 0x161205bc3830cf5)))) (q (q (q (w 0x42e1778d990326 0x802096c3df0b05 0x332401a428b9886 0x29721d1cc951976) (w 0x3a46e146218f12 0xd12332c3450056 0x36d401a46a7887a 0x24402746cb992a)) (q (w 0x2744b8409180ce 0x1a9c295473186fa 0x3544353c0f114e6 0x15c4008862d1776) (w 0x942ed8ebc8f13 0x231e6e183210052 0x40024a4c12f1109 0xd1c757818b0f2a))) (q (q (w 0x15cc3168bbb0022 0x10444044ba78f12 0x2adc44d4bc5910e 0x1d4c3ac88e71d92) (w 0x10444024ab7949a 0x2ada614c86f10d2 0x14b40b98fd700a2 0x30a40c682291afe)) (q (w 0x3f342ed8d1d06b6 0x29bc1a388c701d2 0x2e9c3168bbb0022 0x6365d389490f12) (w 0x3ada463c2970641 0xbac3d8418d831a 0x443168bbb068e 0xd1c75f8949031a))))) (q (q (q (q (w 0x634008862d1776 0x34dc7e6418d9d6e 0x2c4c3ca88dd043e 0xd1c34086610cc6) (w 0x2164592885c91bb 0x21646e5888490b3 0x333465a85eb1b7a 0x25c446e8ef10646)) (q (w 0xbd46cc819306fe 0x3d1a42cc62d1776 0x397c42c82010436 0x21663168bbb06fe) (w 0x29c455bc27b0d21 0x1e2c1de86bf0d5e 0x14e452087cf04c6 0x222c3278b190a76))) (q (q (w 0x221444385ed106a 0x14ee24f81bd0502 0x81a592d0010015 0x9ec13c83bd1a5e) (w 0x37146988aab1632 0x1ecc44388351116 0xc941a284490a76 0x237477883050a16)) (q (w 0x18b45dd8011031a 0x215a29dc49f0f12 0x2bc40a98b2b134a 0x370c01380ef0156) (w 0x3abc14d818b0cca 0x2eec0c688590a76 0x4417a87890c5a 0xdfc6bb40ab893e)))) (q (q (q (w 0x2ac75f853b0ccb 0x18b45dd82f510ca 0x32d2055c18d0022 0x366405581b904ae) (w 0x18b45dd818d05d6 0xbac6cc816f0022 0x18b45dd8011031a 0x17b459788108a77)) (q (w 0x2e9e597880890b3 0x22143d98c35906a 0x440c688dd1de2 0x2ac3c4862d1776) (w 0x216441e40118a76 0xfc44240ab9132 0x460088872807f 0xae20c6c35b1c0d))) (q (q (w 0xdf44b5853b932e 0x2c3ce80f10142 0x1e26177856f0ae2 0x197471f843d1a59) (w 0x135e26b8d7c90b3 0x1eb442cc85914e5 0x78246eceb709ae 0x366c291496b849a)) (q (w 0x30942954a7389ca 0x139427383b1198b 0x1e5c2d488869a5f 0xcc1c8831a9b6b) (w 0x29cc1fc80990cba 0x20e26e5c4e509ce 0xb045094ddb8b8a 0x372a6efc81f1427)))))))) (q (q (q (q (q (q (q (w 0x38fa6e5c57302e2 0x377a6f0c66708de 0x13926efc83506d2 0x319c6e58dff8766) (w 0xbe467b859f177a 0x1ffa6e5c8dd0022 0x381e40a88391d26 0x388616082c90ff9)) (q (w 0x252271ac47f1015 0x372e0088dcb177a 0x2214523cf2f148d 0x2c6bb835b110e) (w 0x393e27283d50766 0x22320d5c37b0355 0x4446e82ef1c9e 0x1974158831a9c9f))) (q (q (w 0x169453986410c8e 0x88c1364e5989ce 0xfac73a825b0636 0x2c0b781711cb2) (w 0x377212dc4e50766 0x3682136c5c30cb6 0x20326eec423075e 0x96a72cc8230896)) (q (w 0x23742a880111c9e 0x14940188dc684b7 0x34bc61280a50a56 0x38d44474e4f89ce) (w 0x38d653a87a50b06 0x446e5825b1c9d 0x151424e425b91ba 0x2c3a6e5c523091e)))) (q (q (q (w 0x398419086390a42 0x38fc00581a902e2 0xd46e58435076a 0x13d400c84ed0146) (w 0x148617781ab09f2 0x138c1d98e4b14a1 0x6ec67944e38a42 0x3c2451a82310432)) (q (w 0x2940178147063e 0x13d400c8f2d09da 0xda4523431f89f2 0x148641a8885110e) (w 0x38fc03d83d5063d 0x15142a387950a42 0x13d427c8a6f1596 0x126c432431f8022))) (q (q (w 0xf0461b449b910e 0x291e4048857110e 0xd1c7eb8af10639 0x291c6148f4d06b6) (w 0x27cc27c855109c6 0x29bc12d84f5111a 0x126a271c8dd0022 0x2c3e3ed8a478f02)) (q (w 0x2234271831f1291 0x96e46e8a6f04b6 0x22644138e931021 0x96e12d8eb6863f) (w 0x138e2958dc70a49 0x47c03f48dd984a 0x221c75d881e9293 0x96c0224cf39116))))) (q (q (q (q (w 0x371e1778c5e84b7 0x372e494899712e1 0x27d2725c59f1585 0x21943f8881f064e) (w 0x1f6c38589f5908e 0x398e17b8cf69c9f 0x109421184630931 0x139c6cd8cc49cf3)) (q (w 0xfac46e4e9f89ca 0x237627284e71a5e 0xdf44cb80f11e39 0x67c15b81a90a56) (w 0x265e1778a5109da 0x15bc2b886a70015 0x34be796852a8d4f 0x231a75cc3b50766))) (q (q (w 0x364c7eb85db15e2 0x130a463cbbd05d6 0x411c1904d938ae2 0x20d457e88089d7b) (w 0x14ec1974afd908e 0x317a29dc09b05e2 0x8344134ebf89ea 0x2652769c8211052)) (q (w 0x139474f84e707e2 0x245c2458d2e9dab 0x19ec05b837f1b46 0x3b7e3408adf09ae) (w 0x5cc2bc89c10215 0x36dc31c826903c6 0x3bc44428ff91e3e 0x35dc0d580a3006a)))) (q (q (q (w 0x19ec17789970f12 0x17ac76f837f1ffe 0x1145de8019196a 0x7f2085c01104b6) (w 0x18f427241fd8062 0x32d46ce8abf1b32 0x2aaa3c4c37f0cf6 0x396419c8c2d03ca)) (q (w 0x3bc440f8523168e 0x7f43c489230916 0x17ac08588c71116 0x96c0228edf196a) (w 0x332483d410b8022 0x7f601888f10706 0x155422f8abf1a5d 0xe0433f825319de))) (q (q (w 0x7f40858acb006a 0x4412d80451dbe 0x18f40b781e08f13 0x39f4246800b0cee) (w 0x3a7c00c80a509da 0x3862463c0331586 0x265e137885b0582 0x207c4cb87b31ba9)) (q (w 0x21b4569881a932f 0x208456988929383 0x3f2c1ad89c1132e 0x139c1ea83f10102) (w 0x1234276499789ca 0x13e431c80a50cee 0x14ac18a8fca9383 0x366c1f882f70f62)))))) (q (q (q (q (q (w 0x139474f8ed5132e 0x7f4565852d1382 0x42c41a8a6f1de2 0x11476f87891246) (w 0x22121f8c01104b6 0x29427683d50586 0x14b44cb881f09f2 0xfc446388351de2)) (q (w 0xcc134892314de 0x7f43c48acb1b6e 0x96c022810b1dbe 0x2bc414f42c38022) (w 0x14ac0b5867f062a 0x13b40cf800b091a 0xb0c73180a51d72 0x1e244918a6f07e2))) (q (q (w 0x11476f810b03fa 0x2e82085c01104b6 0x371c6cc80170c76 0x221a0cfc4f50a76) (w 0x1e2c05582c39ba6 0x374c3d043f18b06 0x202c449888f14ba 0x67c0528e4b07e2)) (q (w 0x17ac6ce8dad1de2 0xe0464a867f1ffe 0x1a0424181fd006a 0x139c1ea83eb1b3e) (w 0x11408584f509ca 0xf42008c01104b6 0x3232022c02f0062 0x363a085c26f0582)))) (q (q (q (w 0x414443a419f84de 0xf466d785a884b7 0x2c921f8c7071519 0x7c647681f903e2) (w 0x14ee15e8ccd0645 0x78a3c4cb270ce1 0x3aec44748c799c6 0x38d43e849239042)) (q (w 0x17ac4e749978f9e 0x209c22588109383 0x273e0cd8a228897 0x1a4a0d5c2ef0355) (w 0x27ec40646939602 0x288e3d187cf14ba 0x2232565c2ef162d 0x17bc4344ad3975e))) (q (q (w 0x2c9e4768c22964b 0x9bc40f4ba18022 0xc47fb8522991b 0x310c3ca4cc98066) (w 0x2c0788fff11da 0x34be008856b0ada 0x384a6c7cc230021 0x40443374d9f87da)) (q (w 0x17bc7034daf8b52 0x2abe8358aae9ba7 0x15a46c78ba101e2 0x7d41904ba18022) (w 0x15dc2e2869e9bab 0x1d6447388570782 0x201a34fcc29097a 0x30a434f849f1746))))) (q (q (q (q (w 0x30a402883cf0d3f 0x6bc02782991c26 0xd6c2cb82b3055e 0x221c2e28dae879f) (w 0x1fd420887e29747 0x30a45d18bb300ba 0xae4049888d0d3e 0x16642c6863b1c12)) (q (w 0xe4473783cf0b36 0x34dc59c821b1afa 0x34bc1ad87951c7e 0x14b42b480330062) (w 0x10a447689e308be 0x14ac244848b08b6 0x15b42b5800b01e2 0x34da1e7cba10022))) (q (q (w 0x36dc2aa82010242 0x14ac22f83cf0d3f 0x15a400580f111da 0x2e84019856b0ada) (w 0x33f440f43cf8022 0x9c5a249e3906a 0x3c455788ec9673 0x217e5fc885e955f)) (q (w 0x20d2145c28b0645 0xda441e4b45938e 0x2a6654c866c9743 0x2a5d1c02f0515) (w 0x1e545a349ad935a 0x191c0618016968f 0xfbc27a8ddd09d2 0x2b6e56d88568187)))) (q (q (q (w 0x1a7a67ec3811bed 0x183c220843515be 0x3c447680350a56 0x441e78cfd000a) (w 0x33ca34fc0111c46 0x41540a948af915e 0x442b6869e9a5f 0x293652688728d3f)) (q (w 0x2e8a6bec2f70ea1 0x15b46d7c0ef0706 0xf3c34f83831642 0x45421f469f8022) (w 0x1daa21fc52b0a46 0x3a5440b4ddd9cba 0x212e400884b109e 0xb3c04587931461))) (q (q (w 0x3323c9c3dd0336 0x167c3204a318bc6 0xce41464e1389f6 0x19dc12c867a851b) (w 0x38d669580cc9c33 0x138a72ccafd1109 0xe240a2852b076a 0x39f670c867b1cbb)) (q (w 0x70e3c986290385 0x29b470c8d591cf9 0x26e440f47939c32 0x190c177884b1116) (w 0xd6c776803b10a6 0x354296867b0bd6 0x19dc24585230a56 0x200a425c7931622))))))) (q (q (q (q (q (q (w 0x21da4dcc82d165e 0x1e2a465cecd1196 0x232c4dc89bf0586 0x224a055cef10156) (w 0x1ed2055c0ab148a 0x274400b80ab09f6 0x5cc0b5818f0ae6 0x2c442f1826b045a)) (q (w 0x5ae17a90308157 0xe5c546825d1be9 0x1f4c38586a3106a 0xce43498cd70f9e) (w 0x319a161c88b103e 0x5ac16188cb89fe 0xc6477885e30156 0x38b4425837f062a))) (q (q (w 0x3954291852b0a5a 0x245c2f584870916 0x19ec33b8b1106b6 0x2ae3c980310066) (w 0xb0e63b8cd7102d 0x15bc3c9d0130015 0x2fac69585c0902f 0x5142638af89097)) (q (w 0x3dcc1c48dbb20d2 0x190433b88950c1a 0x19024dcc0ab0b4a 0x19ec4dc84fb0076) (w 0x291630589009373 0x135e26b83a30cee 0x2ac62e80ab1372 0x26e401d8a4e9373)))) (q (q (q (w 0x1c2c631881e94db 0x222c1618af30f9e 0x318e649881e8587 0x318e6318d110e51) (w 0x1f3c385828d103d 0x8b40b989b115e6 0x14b41a98c6304ba 0x401444585b30b7a)) (q (w 0xafc0a2852b0a4a 0xd6c30686430712 0x29b433d86770076 0x2aa12ec0ab1622) (w 0xec32140ab89ae 0x26e4055825d05de 0x97627d89808157 0x12c419687cb0e29))) (q (q (w 0x21cc41a88470fe2 0x290c0bc84a8851b 0x1d8c26c82e489af 0xa32172c7cf12ca) (w 0x33432344d98ba2 0x1aa427f82f71152 0x13fc691807505ee 0x1f3c07f828e8b67)) (q (w 0xcb46c5877b03ae 0x1a4267428f8582 0x1aa63bb87fe8b7b 0x1afc14783a70aed) (w 0x2dc43e780410f02 0xd742e888bf03ae 0x36fc57989c90d52 0xd46ce896a8083))))) (q (q (q (q (w 0xe9e5378db8851f 0xec1478cbb0916 0x38b401646a98cfe 0x3e3c742402da00a) (w 0x1f2e83d8a6f1b72 0x2ac34084d91115 0xd7456789b089b3 0x20441a884704ee)) (q (w 0x13c432382bf1236 0x3094292852d1116 0x2ac34084d91236 0x12cc02044d98076) (w 0x16cc7ae88d1015a 0x191c17c80ab0d02 0x10626c803b09fe 0x21dc42d81c31019))) (q (q (w 0x30d20e1c7f51072 0x221477881c30bda 0x10435380ab0d02 0x202c6a489228387) (w 0x207c386880889b3 0x1e2a0e1c1c3106a 0x215c4438b311aca 0x1a9e0e182f510e6)) (q (w 0x33ca2f2c5ed0bc9 0x21cc42b88871eda 0x2ac34086a71017 0x38d426546a7910a) (w 0xbd47168e610c72 0x43c26b48d182d6 0x22fc2e883390f9e 0x22144398835103e)))) (q (q (q (w 0x32542b881bb11a2 0x2ac00c81c30d4e 0x2a1c3bd41bb8082 0x70e160826f1482) (w 0x202a26bc9a319ad 0x70c41b46a78b66 0x207c19c86a7111e 0x70e2d984ff1de2)) (q (w 0x46a353c03119a9 0x14aa08bc153022e 0xd408dc4411ece 0x15c4353880b992a) (w 0x1040dd81c30d4f 0x27ea0ddc0ab0d02 0x26344b28c150a5a 0x70c3d08a5c8387))) (q (q (w 0x23463ff88390bda 0x234440487b3165d 0x3bc412e888509f6 0xedc457857691a3) (w 0x13ec4688ef11d0a 0x17b441c48af94de 0x17b45d348399c0e 0x2034386882291a3)) (q (w 0x2082386c83911a2 0x16cc374870d09b2 0x1a9c27d8ef1115e 0x6ec02080ab0d02) (w 0x13661d58f728377 0x335c13782c11345 0x1c3641a881f0672 0x1c32085c3390215)))))) (q (q (q (q (q (w 0x136471580511de2 0x29cc2d9852d1caa 0x7f440584f11d3e 0x1040dd80ab0d02) (w 0x14b44cb865689b3 0xc9459c84470a46 0x7e433f831b0bd6 0xd4778800b0702)) (q (w 0xf9c2d986e90ee6 0x202c26c88dd1d12 0x13c472a81fd07aa 0x10405586810376) (w 0x10605586811116 0xbac4948abb0569 0x95c659867e8377 0x416c29141f98372))) (q (q (w 0x7e41d78a0b1a9e 0x6ec0b7800b076a 0x6ee02082eb14de 0x22f43e78c391011) (w 0x3ca26ccef103f3 0x150c5378f411dce 0x221a386c5230a56 0x22f43e8879b0f9a)) (q (w 0x3bc43868429110a 0x2ac34081bb103e 0x41ec05382b68e1b 0x1c3465a837f14de) (w 0x6ec40f84d905de 0x136605580410d02 0x36642f581931d85 0x1f3c53a803b196a)))) (q (q (q (w 0x334265852d19ae 0x16cc1788647103e 0x3bc42f184d909fe 0x136605580410d02) (w 0x191a386c37f0745 0x1c3427f82f10076 0x1dce05586810082 0x2bd43548bdf0015)) (q (w 0x12742b783fb167e 0x642ff8be70052 0x1a0438687730076 0x34fa2ffc0410156) (w 0x17fa354cf73098a 0x191c35485711c2a 0x104340870d0076 0x19f401a45ff8156))) (q (q (w 0x345c25c809d0b72 0x15bc1fd8b3f0016 0x287c5f38029093a 0x191c2b886a90bfe) (w 0x136438687730076 0x17fe05580410d02 0x19fc116838504d5 0x14ac2dc85b50b7e)) (q (w 0x1c341a984cf16de 0xb405586810082 0xb42b78f72805b 0xbbc0c7863d0ee6) (w 0x2ac02082eb0ae2 0x335c6a488008b73 0x16e42ff46a993ee 0x2ac340888b09b2))))) (q (q (q (q (w 0x36640b78cb089b3 0x3a122dcc03b196a 0x29bc26c84fb0376 0x13ec2dc86468377) (w 0x16e602084d91ca2 0x14ea2ffcccd0579 0xdfc2b9817102de 0x213c4f588268a77)) (q (w 0x14b469887739022 0xf1c29d8a33099a 0xbc417581bb076e 0x2ac3408ef10b72) (w 0x10426c8e5109f6 0x133c0348d508377 0x63c27d802c8a77 0x39440dd8a1f0ae2))) (q (q (w 0x1042dc82f109b2 0x20066278e78805b 0x20444278bf1104d 0x32ec296835b1a62) (w 0xb41db88011186 0x16e415f863b1cae 0x39440dd870d143e 0x2ac34084d909f6)) (q (w 0xecc7e5402d8082 0x13c402087bb06fe 0x195a0ddc02d1caa 0x14b41db8325189a) (w 0x2f4c7428c2d0896 0x94c77885eb0f96 0xd42b8867f1682 0x130c7288af51646)))) (q (q (q (w 0x28405181bb1d12 0xb45de84f11236 0xb605586810082 0xb41bf85890cfd) (w 0x2ae7fb8c208083 0x202440f82d50d51 0x14b402880410ee6 0x178c06684cb099e)) (q (w 0x324432386811de2 0xb427f8b6b0b66 0x396c666828a8083 0x3361bf856d056e) (w 0x6ee024858d0571 0x6ec7428d4f1841 0xb432387a7099e 0x112e4cd901e8377))) (q (q (w 0x3982261c02d0c72 0x300c40444d9835e 0x16e64438bad0b13 0x3c42055c0ab1b71) (w 0xd4c5f386578406 0x1db46a7800a8d53 0x136413586a91416 0x130c32186810bc6)) (q (w 0x130e016856d1c8e 0x1aa601a83851c85 0x33400c84c30375 0x28c20ddc02d0082) (w 0x148a261c64702f6 0x2fac51984c3098a 0xb402080cd0376 0x20c47ff8e848083))))))))) (q (q (q (q (q (q (q (q (w 0x266c05b86a8819b 0xb41bf80cd0c7a 0x3c9205bc2eb05e2 0xcc101826b0bc6) (w 0x3dda066c00709c6 0x2dbc06641bb870a 0x132c2678e850a7e 0xb42b6818f1062)) (q (w 0x18f4225802c819b 0xbbc17880b7019a 0x15ac7b940b785d6 0x10401680b7019b) (w 0x3492020c02d0ad2 0x335c7a540b7822e 0x1e042dc87a112ca 0x19fc2f5831f1446))) (q (q (w 0x6c29680b720e6 0x324441884cb1de2 0x10401684ff0b66 0x9bc19c84d6816f) (w 0x20d43d78117903e 0x20c477880411116 0x133c02884cb0a5a 0xc7e3b68c228407)) (q (w 0x2dc0168c910406 0x23b4263804e8407 0x1c07886990152 0x266c6ac444b9c46) (w 0xb426bccfd0987 0x1aa4340844a8d53 0x80c016856d0082 0xa344454203816e)))) (q (q (q (w 0x15ac1fb428d9de2 0x1aa630787c68897 0x10405b85410519 0x1a04146470d8406) (w 0x1c34834867b0edb 0x2de05b82030082 0x388a101c56b09c5 0x15b45f584c51a5a)) (q (w 0x1a04518470d805a 0x1c343b9c6450c8e 0x2c44518470d816e 0x13fc386876d0c86) (w 0x2de05b80410ee6 0x3cfc1a1821b0641 0x2dc31e84c28e1b 0x388a261c02d19fa))) (q (q (w 0x15b417d876d80de 0x45e08b88348ee7 0xb43b982f51116 0x3bc405b82bf0082) (w 0x133c028852d1062 0x1eee26187738996 0x133c3dd80691c45 0x130e016856d0986)) (q (w 0x13fc31e8b110519 0x10626180b70082 0x1a461140b78ee6 0x10426780b7051b) (w 0x3340164041805a 0x15a401640418082 0xb42b48040816f 0x2dc557800a8083))))) (q (q (q (q (w 0x39541f983f50ada 0x9c6d940cd805a 0x130e25c844709c6 0xfd41f980cd0ad2) (w 0xb4020891b1caa 0x12641f4841c8083 0x3cf4265853f0016 0x132402740cd955e)) (q (w 0x72c07880a90846 0x6dc79d800b0dd2 0xfb47178cb50ad6 0x33f406680310c1e) (w 0x16643b3856d016e 0x2de02084fb005a 0x109c6868e570585 0x14b429f80510932))) (q (q (w 0xafc27d84cb099e 0x14b4698888a819b 0x3341db8a33099a 0x1a0477880b70ece) (w 0xb427d85990c82 0xabc33f40cd8082 0x33430786a91c5e 0xb402087670b32)) (q (w 0x2b440168569016e 0x138a016c02d0082 0x1504572860f1d1e 0xb467e856b1f3a) (w 0x2de037870c8083 0x3362e28bfb0c5d 0x20d20e5cf331111 0x112c2cb42c395f6)))) (q (q (q (w 0x6b630881ad07d3 0x1ee21f9c1450069 0x108e7788eb51b6a 0x2bfa225cd1b1131) (w 0x1e5c22589bb1222 0x184457246e992ca 0x21ec258883c8ee7 0x26343d285b88f77)) (q (w 0x20922dcc7b90f7e 0x2e2444b880f1d26 0xb434345b98b72 0x1aa40d647c78cee) (w 0x12242cb41ad8712 0x6b41c281af006a 0x259c79141ad8cfe 0x3bc429681ca8f97))) (q (q (w 0x183c5578c228397 0x2b546848c229017 0x106020852317d6 0x1042a0802d0395) (w 0x1aa473780aa8083 0x102055c03307ea 0x314433140418ad2 0xc9c16c8ea68397)) (q (w 0x1efc3c78ed704e2 0x3fec444862f19da 0x1b0658986c09023 0x21dc42d8faf1019) (w 0x16e42e28899911e 0x36741478d991072 0x1e3c442867f0bd6 0xcc2d0862f0f7e)))))) (q (q (q (q (q (w 0x3240638381005e 0x7c468e807909e6 0x2b54088804b0702 0x1040168c891062) (w 0x148c574802f0a4a 0x11c33b428f8066 0x104016828f0d0e 0x17ac21140478066)) (q (w 0xc5c4848666851f 0x38fc21a80348847 0x241c44c48398636 0x1efc730878f0b72) (w 0x227c0b780c9018e 0x16842b98b6f0c5e 0x170c7fd8c891062 0xc541bf86671a56))) (q (q (w 0x3bc7fb84231072 0x1494291804101d2 0x2042064c02d008e 0x148c02080c917d6) (w 0xa3c57240c9805a 0x32401685230852 0x32d45f5808c8193 0xd4612848b15ca)) (q (w 0x29cc27684f30286 0x366c292802d0192 0x11e02380410a46 0x25943c7864d1d81) (w 0x3bc431787b90f7e 0x11c2a0852d0082 0x21dc4df885a8193 0x11c2a0888a851f)))) (q (q (q (w 0x33122d0c0471d32 0x3dac24584ed09e6 0x19ec1bf8da3122e 0xb43438ae503fa) (w 0x11c2a080c90082 0x11e34386d48083 0x3222020c0410b41 0xdfc68e8f8f16de)) (q (w 0x14940748423196a 0x2222064c5410a46 0x22da020c041005a 0x161c47281fd86ce) (w 0x26fc31484ab0bee 0xf740458a171836 0x168683d90328847 0x2cc2147c28f111d))) (q (q (w 0xf462f685c707a2 0x3dca2dcc0690f55 0x1b562a0808d1a7e 0x20462a085e11f61) (w 0x20e60208bc90f8e 0x204441c860b0d95 0x12da365c0411792 0x1042a086d50ae2)) (q (w 0x211a020c6cb1116 0x259402086d5937a 0x106365862f0f72 0x17040378cdf1f19) (w 0xcc220843f0016 0x104444443f8ae2 0xf2c6734041805a 0x168c68546cb804e))))) (q (q (q (q (w 0x20e658186669023 0xa7a447c5af10ed 0x314c70f48999ade 0x3bc4799489fa046) (w 0x20aa457c5410a5a 0x246441548d188f2 0x227c2f3482b9856 0x170c47548dda046)) (q (w 0x38fc45186670c62 0x3e3c65a83b70d96 0x23b429280e919ce 0xedc76e85230082) (w 0x3a4476804119ce 0x243c4dd46cb8a4a 0x22bc36548eb8b52 0xe0c0778c428d97))) (q (q (w 0x1e6c4158910915f 0x20ae4fd8d310fa2 0x1b2e01686cb1111 0xd23c9c5410f25) (w 0x2b9434c89078c1e 0x33f42b6856b0f26 0x7b42d64699805a 0x1b8437d85ed0466)) (q (w 0x1e4c4ee81590306 0x1e5c7fb8885110e 0x1ee43df8381037a 0x18dc102831b05fa) (w 0x30410f82290852 0x148c0778e4d0b86 0x14941a38d7f0192 0x403c14083050a82)))) (q (q (q (w 0xb436586990082 0x10d44808e648f27 0x148c268802d0c26 0x7c464e49098a4a) (w 0x243e0708ae483e3 0xa41a181f11fee 0x148c29280ef1212 0x24263c9802d0d96)) (q (w 0x221a48bc3812085 0x3cfc263888b0386 0x1ee424388110316 0x2c1d9862f15ca) (w 0x1a64020900f006a 0x14fc01687931de2 0x38b41a18917115e 0x121234cc6cb1212))) (q (q (w 0x9ac0e984c703aa 0xd41168d151e7e 0xd0c48b81f50312 0x1a6407880b683a7) (w 0x38b429f88af03a6 0x403c3c985e31212 0x3d8a078c6cb0082 0x170c11480c9114a)) (q (w 0x15046bf904f1fce 0x3c41e58345076e 0x148a064c6cb0082 0xf2c1e3802d121e) (w 0x35bc79f41d38082 0x32477881d30992 0x1b2c02080f10796 0x2fa2064c02d1112))))))) (q (q (q (q (q (q (w 0x74e02080f19636 0x25943cb864d0895 0x222a0eac9d71de2 0x14b4064862f0f96) (w 0x138a225c1d30a82 0x21321d8c4890762 0x2cf43fb448583ae 0x10742d784fd0612)) (q (w 0x14ac1d8842908b6 0x3bc441d848501aa 0x1e6c38b884d113a 0x300c407859d0fa2) (w 0x32474587cf0f02 0x209444b81d30a82 0x112c0208ad110f2 0x41dc01a4309805a))) (q (q (w 0xc24572860f090b 0xb40e985410ee6 0x1794239882a8613 0xc2444885ed0f9a) (w 0x3a2c19987d10f36 0x225c412889d109a 0x14b42a08ef10896 0xb4259850b03a6)) (q (w 0xc26064804107fe 0x2f2c333827117b9 0x263438285770b86 0x2d443198f150f72) (w 0x3e4c354835b035e 0x3541db802d0b2e 0x5ec20984070a4a 0x3e3c02080c91466)))) (q (q (q (w 0xc242a0852315d2 0xc401280f314de 0x14942918ae90816 0x3ce18480c90a82) (w 0x3cc199c3b71db9 0x3ce01688890612 0x16842a090131845 0x3242a08525011a)) (q (w 0x10a4295408d81e6 0x19ec3dc81450dd2 0x10480786871dde 0x1f1c30780350bd6) (w 0x2343b980c901e6 0x168456a4309805a 0x752203c0c90a4a 0x41ec5378db90852))) (q (q (w 0x23406487c70bd6 0x75618484070a5a 0x138c26183f30579 0x1dcc307856b0b22) (w 0x382184c02d15ca 0x41ec29f8db9076a 0x2b94184840714de 0x324016808d03aa)) (q (w 0x28cc2a088dc811b 0xc260768c2283ab 0x3cc1e581d50665 0x2224020808d0192) (w 0x3262b4808d805a 0x34fc0e990130f55 0x183457240f3811a 0x15040eac02d03a7))))) (q (q (q (q (w 0x15045724333811a 0x2321f9c02d01e6 0x3b47ad44078f5a 0x101c199860b006a) (w 0x3ce1f9808d01e6 0x213a199c6d31c3d 0x233c32890530f76 0x3ad43dc87b712ca)) (q (w 0x62c5448ef9064a 0x3e5c44e43f380de 0x1f8a205c825109a 0x3eb40bf87ff0962) (w 0x1edc38488cf15c6 0x4012209c62f0f72 0x174420540e381c6 0x104c1c9440b913a))) (q (q (w 0xc94713824919ea 0x228c50185c30cce 0x105433e82ff1112 0x15a40bd860d09de) (w 0x38c479a804b1e6e 0x150429284b711da 0x3cc1db808d005a 0xe4e20380050082)) (q (w 0xb41c981d30119 0x104e1c987c683a7 0x3b4292852d1f3d 0x102c209860b006a) (w 0xe4c04684070d4e 0x74c01680f3076e 0x55409188c483a7 0x15048118c531c62)))) (q (q (q (w 0x2a22091c06f0082 0x48a0aac22b0452 0x48e0028541096e 0x7520aac1550bd1) (w 0x74c203808d0246 0x75602080f30796 0x3cdc305843f1c59 0xfcc00b4393806a)) (q (w 0x14b4262809f1002 0x38c2928091009e 0x7541c9803101da 0x48c353803b02aa) (w 0x74c064840700de 0x10401680f30796 0xb5c4fb402d811a 0xe140d882bc8083))) (q (q (w 0x2361c08f08809f 0x14aa048c2011859 0x6bc71740c98762 0x3b62b8881681c7) (w 0x2192079c1470cfd 0x2fe442a4123949a 0x1ee44c6849a82ab 0x74e44481b18c5e)) (q (w 0x219442b8e3310e5 0xb40e941d5910a 0x16b4468857683a7 0x198c360865e8727) (w 0x221c2c4881e8763 0x101e1de817687e7 0x316406688c90929 0x28bc44287b3126a)))))) (q (q (q (q (q (w 0x1e5c24f8a21077a 0x1edc4e187bf0f1e 0x21cc31787b9131a 0x2192066c88710ca) (w 0x6ec41a440b805a 0x6ee423872304ee 0xfca161c2c3108d 0x27646614413931a)) (q (w 0x22147008834887f 0x11ce2b488868897 0x233c15480810375 0xb3431987b90f6e) (w 0x222441a884704ee 0x37dc1c2835b19fa 0x1a3a0ddc40b093e 0x245c3ca44b78652))) (q (q (w 0x116c74d41f183e2 0x6c41ff80cc8b13 0x336016850b09aa 0x7c22d6cc950376) (w 0x16b444445e5868e 0xaf421484b88b5b 0x112c2e287cd070a 0x64c0168bbb108e)) (q (w 0x233c3cb8a8f11ae 0x1e3c3db88850f72 0x16b45dd862f0f7e 0x12e6443802d0376) (w 0x136c6458935026d 0x1e3c44288470896 0x1edc4e188cf0f7e 0x19f409bc49f0c5e)))) (q (q (q (w 0x19a428584b90c1a 0xb42d68bbb045e 0x39920ddc40b0376 0x3e24423422f8702) (w 0x2212225c62f0f72 0xf6c0fe44b999fa 0x384404088570552 0x3ea42c183d509da)) (q (w 0x12943c788cf0946 0x1ee43df87b70e46 0x207c318826f155e 0xcc43988350f66) (w 0x228c67e8c95005e 0x12e420585e50376 0xafc11f888683fb 0x36740f88d990cba))) (q (q (w 0x7f465a867b0bd6 0xe0464a802f0066 0x6ec43941f1845e 0x13b41f781b083fb) (w 0xcc016856b0986 0x20d2117c1fd03e2 0x346a11fc84706ba 0x2a3c1ea88db0852)) (q (w 0x1e5c01788850bda 0x8bc3df878f0f72 0x221c31781f103fa 0x2f6a25cc569045f) (w 0x379420e45ad8b6a 0xd561aa845b0b12 0xbfc0c587952045 0x13dc20681e103ba))))) (q (q (q (q (w 0x10360f8884685ff 0x13b427382ff07f1 0x9dc16682a90102 0x221401d883515fa) (w 0x10f431787b7119e 0x225433b85ad1e62 0x19fc1ad82550496 0x183433e84b903fa)) (q (w 0x103401981f1045e 0x21cc3b9804683fb 0x11e0f881bb03fa 0x20d444385cb03ad) (w 0x7f457241bb9116 0x11e44480470c1a 0x138c06a81bb108d 0x1a7c2b58adf070a))) (q (q (w 0x11c00886111bee 0x442b48033005a 0x1ee2023c02d008e 0x19fa0ddc62f0826) (w 0xd544db41f19016 0xd42b583ed0ada 0x7f6023802d0b3a 0x7c41c181d30376)) (q (w 0xc040338c228377 0x34f40b98ca30532 0x74c0fe8887068e 0x22240dd81f10706) (w 0x22bc3ca85248377 0x32d4307803501de 0x211a0ddc0470376 0x18cc3db88731e4e)))) (q (q (q (w 0xb4432881f1146 0x20d424f8f7a83a7 0x18cc3dc8873108e 0x542ce88c683e3) (w 0x2634502882d0532 0x34f431781730f72 0x393445382cd1bb6 0x74c02381f1057e)) (q (w 0xb40dd8865110e 0x338c0ec41d39112 0x3ee41738c0f017a 0x7c64a981af1df2) (w 0x5da0fec1af1d01 0x202452583bd04fe 0x7f469e8d01145e 0x21cc443849b18f6))) (q (q (w 0x1a8c3dc894d131a 0x2a117c6330f86 0x7c466481871a76 0x266c01689532102) (w 0x292c50e8de28497 0x1edc69e8d01145e 0x1f0c3518c7b131a 0xbfe31987b9129a)) (q (w 0xd6c423822f10c9 0x74c0dd860f0cfe 0xc1c352422f805a 0x1e5c439849f122a) (w 0x1edc33f85eb0f72 0x6bc15d43018c66 0xe1c18088868577 0x221c17f88728603)))))))) (q (q (q (q (q (q (w 0xd442388650602 0x74c0dd8047045e 0x5cc0f841bb805a 0x7c640d88051a7a) (w 0x8be5a882bb0fc9 0x39ac15b80970fc5 0x19fc3078035045e 0x298c40c422f857e)) (q (w 0x2d4401a81fd0c5e 0x92e12580348577 0x200c21a849708dd 0x314c32e865b076e) (w 0x263414c8a2117f2 0x266c69e87b902e6 0xaec12580350c5e 0x7c615f802d03e2))) (q (q (w 0x7c4411824b1019 0xb64170822f070e 0x74c02381bb05c6 0x187a066c0cd1112) (w 0x21ca0ddc2630b92 0x101a066c889019a 0x15dc45e84b5094a 0x27ec5158d35145e)) (q (w 0x222c41a8d530b96 0x1ee42858965131a 0x334443840b0c5e 0x82c2e789dc83a7) (w 0x8be1bf8e6483e3 0x148a0e9c1d3019a 0x19fc1c381fd035a 0x10fc066888a835b)))) (q (q (q (w 0x283440f40cd83a6 0x33444441d3908e 0x19640fb85c0819b 0xd20fec52314fe) (w 0x11040fe424b808e 0x33433b824b03fb 0x216400542bb91e2 0xd402280ef1d62)) (q (w 0x11677980470cf6 0x33415d860b008e 0x182c0fe86768577 0xaec1d180cc83fb) (w 0xaec1c1824a8577 0xa9a15dc0cd0236 0x4dc13b82cd0342 0x33209bc847047e))) (q (q (w 0x4dc44241a18ad2 0x4de31787b7119e 0x20d428586690576 0x20d217fc40b0342) (w 0x3a1c5904137826e 0x11c743867e8603 0x11c180888486ab 0x3450a868c8747)) (q (w 0x1fc42b38da10eea 0x25c15f8b9f0a0a 0x56415e82b50102 0xf5473d856f0016) (w 0x4942c189350326 0x142c01a8aef0b0a 0x270c01d864b0cd2 0x127c3e086cf0f6e))))) (q (q (q (q (w 0x17ac20583a3025a 0x1efc3c782bb06aa 0x11c17f83010c5e 0x11c743802d019a) (w 0xa7a006c87305fe 0x170432e8ed919be 0xc42d688c30a56 0x56630584410cee)) (q (w 0x174c2ba87711a95 0x60416c833101f6 0x192c28581d3103e 0x1ee4384804702b2) (w 0x219443988470c5e 0x33415d800d005a 0x21cc09b8864801b 0x4de2fc815a81f7))) (q (q (w 0x19a428581a101f5 0x121207dc02d0576 0x3ee02380fb001a 0x3407d860b15c9) (w 0x138a006c889019a 0xd40778daf0012 0x8fc1544009808e 0x15ac30b40cd906a)) (q (w 0x13b207dc0470cfe 0x2407d84c30b1e 0x11c006867f0c2e 0x51406484ec8013) (w 0x11c01a8009028e 0x24fc4424009801a 0x2207dc5eb07aa 0x26463c415b8ad2)))) (q (q (q (w 0x56c07d867e8343 0x38342218f8481f7 0x11c022803501f6 0x3ee004800d0cfe) (w 0x22da0e9c15b1109 0x74c2c388350bee 0xdc77787bf0f1e 0x1444fc84a30016)) (q (w 0x51409283d515f2 0xfe40d08e4d0a5a 0x11444a814709da 0x246f785710816) (w 0xd407d838702b6 0x74a092c047001a 0x1e3c1ea81250b06 0x6841c38eef0f7e))) (q (q (w 0x22540ad84ed07f2 0x3ec0a38009008a 0x1160068047006a 0x10f42aa811f15f1) (w 0xb40a285250a56 0x240228e65028e 0x308a004c047006a 0xfd42768045812a)) (q (w 0x41645e585ae812b 0xc8444381e5106a 0x10a43cb88cf0e1a 0x1edc3ca85450cba) (w 0x3bbc476852b0f72 0x2540528c250df2 0x309c1ad80310d52 0xfd427680811336)))))) (q (q (q (q (w 0x308a04ac00d0012 0xfd404a80fb9cde 0x203204ac009001a 0xb424d41258b8a) (w 0x56e31787b9131a 0x340ad84f71be1 0x142474f415b8012 0x29bc70841d3805a)) (q (w 0x340ad81d307d6 0x56e04a80090062 0x1ce439785c50725 0x221c442893f07c6) (w 0x15cc4c687970742 0xffc0f281f50f72 0x26c2848c2d0c5e 0x13b427287950cba))) (q (q (w 0x17ac245848d0a46 0x142c1bf8cb50cf6 0x34016847109aa 0x56e0ad80950012) (w 0x1e5c4438ba51109 0xe9c214862f0f72 0x24018809502b6 0x564830862e812b)) (q (w 0x1e5432e865906b6 0x369c4618cbb03fa 0x2560048047012a 0x8047f98b471a6d) (w 0xb400588ed1b6e 0x2542b5856d008e 0x242468ae482b3 0x254572415b812a)))) (q (w 0x29bc70881b083a7 0x5640048031005a 0x2408d800d02b6 0x2aa04ac095045e) (w 0x383c0e940ab8062 0x2604a800d0012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,224854557343762),(4,140204377333881),(8,136904634491092),(9,767586904140746863177292742709),(15,1144050660432199899),(17,8539208911040381701959098554458148),(22,17114554581),(29,128108541468858),(31,1144042963649085608),(32,4612172439626293911572),(34,127008022667415),(35,17114554543),(39,1148518522038804630),(41,6862999512078531313714),(49,10182981076687983411221),(54,959373384130732181),(62,534854176828936405283429826696),(70,9408681746941068206234),(71,1396163716932083743),(72,631420149132809441467375648930),(85,9408879929516747251898),(91,64382827008333724781854867),(96,130307833028780),(97,75264192600710593008705704),(100,128657558921370),(102,11437819095289929547798),(112,1076488967493869762),(113,77077581330128137985908905),(118,1058466873006915765),(120,8117553797862075695284),(121,140203705753751),(124,9335034398176925941915),(125,127008023036087),(128,57491017589530227767376192838092308498),(130,1441185969377509405),(133,563000534647611412),(135,68726389440559),(139,55012766183341496111398932),(145,1531341535277973524),(146,128654135631912),(150,1612349146651091011),(151,139650191917159),(153,92367500042293),(155,196819494035503),(157,129660762420795607546544150),(159,616558824954601489610138919048),(170,13135045660759802167381),(178,10994736877532027912235),(181,1121499123700572329),(186,2877899259225504448536),(187,2804202359321729925138),(189,1139531116745236628),(198,7047228253789777281062),(202,1612349146650714147),(206,7261357677332248484955984614359058),(207,11363577188362450542617),(208,118210990170265),(213,1121499123834806441),(214,347127563498322856824199088476234196639913),(221,202317522362413),(225,15385557452099655925867),(229,9445872497405590020283),(231,1765472083737165854),(232,139103053717676),(234,12618608891993601409118),(235,563009331009085466),(237,8560118005452542083121),(247,54407897445161810799321142),(248,66527634530349),(249,8781713157803979694253),(252,92367366225973),(255,71939794188730202729169068),(257,1053969321096233114),(259,1342104578082299938),(260,1342130966160039973),(262,8523849831),(263,1039945803960003394480294527029),(267,128452353101016640017219620),(268,1450155),(280,12080996517),(281,233653469503535),(282,229253677752355),(287,12483739711),(290,126941269622481847776002086),(291,107605171330660042675683368),(292,574473698252265855907775398024),(293,140202431070366),(301,1135033564296896598),(302,1121513418693976233),(310,896346271261645517826315632747),(325,8633932013241286017178),(326,127007888449685),(327,108207494967681382668419178),(336,6936804533563641110676),(338,124834799207883084621340695),(341,11437233557519181594646),(353,1396218151280508966),(360,544996034964021289),(361,819747501359702073),(370,115153652698023243884576793),(382,74961259975859206752632996),(388,127008291152027),(392,6369414459848786694579663816376346),(399,1040448624260456616),(407,968378385838825625),(409,1067474619869798548),(410,1387139475112828948),(415,208915598319661),(416,1711436583582212125),(418,112162871140533),(425,138551150198964),(439,1765453939111059511),(440,58829375569970),(442,210015244214319),(443,115463853326510728799469615),(444,93696436745360302324047897),(453,139650796044470),(454,1121514519010992287),(458,188573156950054),(468,13134568215973757943826),(470,13209309965285673336879),(472,9445872505102641086644),(487,1144051209248342203),(488,4612167960218204454985),(489,824258248618221716),(500,71939646596769812619788454),(504,1855516035516899364),(505,195728774693032),(510,126458200178887),(516,9445872506752915439803),(520,69826169520169),(525,1139511323186798761),(527,4746653364357473038911852589867111),(529,7261949482789720653147395682918425),(549,102266796187730),(552,1531271707766693965),(557,1712331),(569,1892458),(571,1657384042876231728),(573,69293757475227655951596053707677515797),(574,195721459048525),(575,202317522362409),(577,138553163677905),(589,195728774955208),(594,229253879095315),(596,127243242935562312513601570),(600,1396163717200535577),(603,1769956439092584476),(619,140754603008187),(620,70126220762173494374244488),(624,11437260581316170539046),(625,1053962723153952922),(655,218259165700130),(656,1053968768856744006),(669,8670942609274144309401),(670,1297054836503805975),(678,138553297944788),(680,139654017663206),(690,3505286745255513014302),(708,8560244124936155218056),(714,8818584116956870533279),(720,1148546563276267675),(729,1121516718034165913),(732,1058463023440797845),(734,972894630654976147),(748,202318529019949),(749,11476992165),(753,16913375466),(767,7896062248093343768728),(777,112161730027669),(778,195720250826797),(780,139654017630367),(784,197369720045609),(785,1153058407294886057),(789,28991701042),(804,1153058407294771353),(810,2535573579910046747373194021666866),(811,39216972425023949205077171292744253602),(818,9408681751889541669027),(830,140203705950383),(836,213859441066002),(837,3984879570974130216985),(838,216058464321554),(839,216059135492124),(840,218257487577106),(841,819754098428944437),(842,222655534088210),(843,220457182003228),(845,188574633656412),(846,572015983461122086),(847,136903896236219),(848,23019331640),(849,3547457),(850,27716632626),(853,213310356422684),(854,2878034374362090684444),(855,217708402933788),(856,220457316237342),(857,222656205258780),(858,125731753507048062728749078),(859,213860246470686),(860,1917037),(861,217708537167902),(862,28454830130),(863,28253503538),(865,28723265586),(867,3252501),(870,3449113),(871,3514649),(872,3547417),(873,15906611389),(874,25502892157),(876,3514711),(877,3547451),(881,3252517),(882,161082882932754),(883,3350821),(886,3252519),(890,3449129),(891,3481897),(892,819742003801809045),(893,3186987),(894,3219755),(897,3383643),(898,3416379),(900,3416373),(901,3449141),(902,7527113854721228750996),(904,7969961813828573528213),(905,463903750927867945),(907,3449143),(910,3547447),(911,3383611),(912,3416411),(913,27985068082),(914,881445951957044213214049804316),(915,990910129816936596),(918,486435494503718932),(919,3219787),(920,9187320822455136936083),(921,3252549),(923,873797844385079445),(925,3252551),(926,30830486416546752907984914),(927,3481929),(928,3187019),(929,3318097),(934,169328750534697),(936,1121523314298650777),(938,544986138151632969),(939,3449173),(941,3514709),(942,2793793),(943,314464578630037007611051024409),(945,3449175),(947,1121523315104096440),(949,828761848514101396),(950,1040448624058974357),(951,32039412254177979615510556),(955,68723436593193),(956,111233572102995062702014512),(957,37782916629923850497703956),(959,66527701696548),(960,3449189),(961,14363033683),(964,4686036004055584063548),(966,197370860912702),(967,3481959),(970,139103053766828),(971,3416427),(973,3481963),(974,968378385838825619),(978,3481969),(979,118761551593629),(980,1414164371814653978),(983,100066833662009),(984,103366442524835),(985,15705358447),(986,65289853509024612403929224),(990,1720444882952609847),(994,1720477324451766366),(998,1630362445917511754),(1002,3137905),(1003,1144042956669296749),(1011,37782916774056083151298585),(1024,574473699433001612156710985864),(1027,8634040095783649132630),(1032,614087780394927324580592025752),(1033,8486470648993630453907),(1048,1139531116745236676),(1052,9335115471769130451124),(1060,139650191056955),(1061,1071985917353828522),(1065,1153058409375260853),(1071,13135225804746172227669),(1073,981901272838471763),(1077,7822257256847622438975),(1095,109416420715180136038219818),(1100,846776245681070188),(1103,9335043405377388781716),(1107,100066833408057),(1108,972894630655205529),(1109,972895730301067417),(1110,544985588529823794),(1112,9371846766001084096594),(1113,215509513912350),(1114,2877989338365145890834),(1116,14228717637),(1117,136904701567177),(1118,208915598770229),(1119,25502392373),(1120,1720444884026351671),(1122,139104127639708),(1125,1153058408100077721),(1126,23892107372),(1127,3383607),(1129,2804202360970796040210),(1130,210472778704296257388619669522),(1131,196819762864166),(1132,1139541013624758459),(1135,26297272802366881110859801),(1136,232760535889618948029510230041),(1137,93695551328666912121307177),(1138,93694961032856553415655449),(1139,3481957),(1140,486438793239928882),(1141,4612181473767207813180),(1142,120960977428627),(1143,995399983804162202),(1145,1531305793096949842),(1146,2941239),(1147,98966247743509),(1148,31133049939862585220587543),(1149,544967994263379988),(1150,3088741),(1151,23892369444),(1152,140201558532283),(1153,140754468577483),(1154,13245014472893621649444),(1155,1148549312122568862),(1157,1067456478129332397),(1158,3383659),(1160,1630371791967707210),(1161,103366240927781),(1162,199018987479082),(1163,1148521271623278765),(1165,136903627808918),(1166,1121517267924459668),(1167,195718774595620),(1168,3383655),(1170,210015244501051),(1171,1121523315238314134),(1172,1121496924677259414),(1173,4464382312605236477972),(1174,1040449725718405270),(1175,1540287703517159503),(1176,4685954936513512489010),(1177,3137879),(1178,13209409044479287640143),(1179,8120729636),(1180,66525017341988),(1181,1612349146651025481),(1182,3088753),(1184,3383679),(1185,25703686200),(1186,69827109437495),(1187,572023680042254392),(1188,995412077962264725),(1189,1121523865061073065),(1190,3416405),(1191,486439342995816521),(1192,1139539363350675613),(1193,1040432131384615062),(1194,4464526444837890097172),(1195,544968543952085028),(1196,4058747614811979849778),(1197,2548021),(1198,1153058409375523017),(1199,1153058408234655928),(1200,1121523864994226360),(1201,1396148323769294870),(1202,3416445),(1203,3121529),(1204,990910679573176515),(1206,20737310770),(1207,208915598639163),(1208,1121500773102297238),(1209,12544749857003065770052),(1210,544996034964029478),(1211,210563859578928),(1212,1139515171880214682),(1213,1860056470931521615),(1214,23891779620),(1215,210015244378174),(1216,1121515067961417897),(1217,25569468472),(1218,3449209),(1219,990910679573176521),(1220,1720444882482872351),(1221,2548009),(1222,3416421),(1223,572023680512278584),(1224,176475576115241),(1225,1153058408301519029),(1226,968380583385440407),(1228,3137657),(1229,140754603008207),(1230,1148521271623344282),(1231,196821105041446),(1232,196821105041478),(1234,6936804533557734817865),(1235,1144019321196175518),(1236,3137893),(1237,1720444883556876367),(1238,8080547707078648873122),(1239,1121523865061089461),(1240,25502392412),(1241,1035941177416278213),(1242,1058463023038374052),(1245,25502392380),(1246,25502392379),(1247,1612349146651091017),(1248,8818115693112566972478),(1249,3383639),(1250,4685936917166730920009),(1251,210015244501047),(1253,28186746933),(1254,572025879535648827),(1255,314470019238834525277763551273),(1256,9445854488502490955929),(1257,1720477324451766382),(1258,544986138151632964),(1260,3121273),(1261,544982289659494420),(1262,8121057316),(1263,414377900465750066),(1264,9372067505057135509588),(1265,1396215952123084838),(1266,136903761928278),(1267,136903760986184),(1268,70126220762173494508462216),(1270,32342123319906909152313362),(1271,856686849419560108617013616683),(1272,68727597793372),(1273,128658296529007),(1274,11364149214792748564530),(1275,4612172439626495467540),(1277,208915598762076),(1278,12618036868861838114889),(1279,3984888579822652399641),(1280,103366643761215),(1281,8121057348),(1282,195720318197833),(1283,25569148978),(1284,12544200349122673680409),(1286,1387175209643450404),(1287,1441184320042999840),(1288,1720444883825385527),(1289,1396149973036736534),(1292,846822926517796851447354769430),(1293,96725429042773705840017453),(1294,1441185969377484837),(1295,9187537021075908370600),(1296,23891632196),(1297,126945844892436023672143964),(1298,4685968421471253839910),(1299,101167217803325),(1300,3468379744108913549337),(1301,208915598762044),(1302,195720318197837),(1305,8634062631925674623125),(1306,855786745685713044),(1307,195720318132297),(1308,1612358492768493606),(1309,1121499673590669476),(1310,101167351193639),(1311,1396148323836420118),(1312,68726657941564),(1313,28253716516),(1314,1148549312391143611),(1315,231462902857928),(1316,59379131236388),(1319,1153058409375244457),(1320,1121496923871953046),(1321,17181958255),(1322,210015244607582),(1323,1531274456680013892),(1324,140754467790941),(1325,210015244574814),(1326,202317522370601),(1327,4464535452037144838166),(1328,12617996332616565317657),(1330,4464575988282216300617),(1331,4464364296557258154004),(1332,1333096278779019272),(1333,3800452668132514504777),(1336,1612349146650828835),(1338,3449191),(1339,3137895),(1340,4058747612061388652585),(1341,1612349146650828841),(1342,1121523864994128056),(1344,1153058408234393753),(1345,1076489516310028442),(1346,195720317935657),(1348,959370086870974611),(1349,140754602672239),(1350,1387141674270367780),(1351,196819762864198),(1352,139652608213087),(1353,9187446923243293974664),(1354,563016481123303480),(1355,4686036005155968368732),(1356,4686036005155095937084),(1357,65289853400927223680278664),(1358,68726859202608),(1359,14056689230934203318308),(1360,3121511),(1361,68727597662264),(1362,1153060604975882388),(1363,12617996334815924117529),(1364,115158154280041279920726066),(1365,563010433741979690),(1366,23892369516),(1368,12214247475),(1369,12618036865013211799574),(1370,101167216762901),(1371,1787965339641208866),(1372,210015244632123),(1374,572013783833690174),(1375,126457663258823),(1376,959370087072440473),(1377,1121523864993865881),(1378,846777897163366547),(1379,140754603040999),(1380,202318529019984),(1381,1121523313560445097),(1382,959370087072440467),(1384,127008023158985),(1385,17047568495),(1387,188574767890526),(1388,4612167954170756350020),(1389,900788651125547090),(1390,202317387923497),(1391,140204713124078),(1392,23891124260),(1395,495455339551440964),(1396,128656686538949),(1397,1144030867007455301),(1398,13691846853),(1400,116558635663509),(1401,102266796671027),(1402,140201558532279),(1403,9335020892327054221465),(1404,129202952257684),(1408,98966247514167),(1409,112712626946228),(1410,12617996332616565530703),(1411,1076488965346123938),(1412,1076469725167837367),(1413,990910129817362633),(1414,9445872488058130366619),(1415,210572181930184),(1416,140754468692181),(1417,15906717853),(1418,11585127268431583174682),(1419,1040435979876753577),(1420,563010433809088560),(1422,1058450378654703779),(1423,1720444883825385566),(1424,140203505017022),(1426,1053958869560975444),(1427,127008358752443),(1428,14130629346660748550169),(1429,9187383865151929393302),(1430,855787295844130979),(1431,495455339551318057),(1432,1612347497383649353),(1433,128657088421972),(1434,1540300897656692806),(1435,4103821730129905604458846248411650509534117916),(1436,138552223965364),(1437,1058450378654703789),(1438,11437373172956055117849),(1440,1121500773102297254),(1441,572017633063845929),(1442,210018935758942),(1444,17047535741),(1445,572023679438250040),(1446,8633891473697612832933),(1447,8539483772722273414750446920589334),(1449,1540282755714834454),(1450,1711470125062791276),(1451,1531273906789957709),(1452,45083936596009),(1453,25703366706),(1454,1153058409375260825),(1455,229253677801525),(1456,66525956890677),(1457,1153058407294886041),(1458,1153058409308414153),(1459,1144016572148334655),(1460,27505866598602031528951835),(1461,1153058408100192409),(1462,1148549312391143607),(1463,98966449619093),(1465,176480139984955),(1466,995415378645057725),(1467,209465488687166),(1468,202317522141225),(1469,1441218405373280297),(1470,990910129817288857),(1471,229254281846834),(1472,118761685704857),(1473,118211795673241),(1474,1657384043681734697),(1475,1153058409375523029),(1477,1121517267924459716),(1478,213860716535842),(1479,414377900465791026),(1480,15384967394231975297060),(1481,15436079215),(1482,7158165462447820128407),(1483,1153060608599883932),(1484,89463204128345290686382105),(1485,11363577186163293044765),(1486,572025879333920809),(1487,1540282755446382614),(1488,1135007170179334207),(1489,8633932013240480686234),(1492,1040449723100807318),(1493,1144031967324389459),(1495,15704514671),(1496,128651384184935),(1497,1144042960293060660),(1498,1035926878865449012),(1499,1540292101295194191),(1500,481941790480973874),(1501,1035948325047058552),(1503,196271215050812),(1504,8389099556),(1505,66801121355896757796634760),(1506,128654135779390),(1507,1540282755446284355),(1508,1058466323251028140),(1509,128654940938292),(1510,139650057699387),(1511,767561210961707746907247755289),(1512,990912326625591445),(1513,75263749824809628517957784),(1514,128106796474565),(1515,8560262139884420497544),(1516,1441221703706779689),(1520,196823789592679),(1521,229254282010674),(1522,1540282755446251587),(1524,8117553797861740019864),(1525,13624737989),(1526,990910679573160136),(1527,2287666511907509387305),(1529,7017946483097062294205434597572642),(1530,2988723862498156314652),(1531,210015244607550),(1532,195720251088969),(1534,481930243662561321),(1535,69826169782340),(1536,1720503715952058462),(1538,1896075923175432265),(1539,22884794418),(1540,23891189805),(1541,14056842373115293614154),(1542,209464347951184),(1544,810733705035440277),(1545,12765570287955625025562),(1547,1720444883556851791),(1548,9187518980837935972488),(1549,1540278906216013846),(1550,117579473290159948114051094),(1551,28714607950778122765615122),(1553,1892498),(1554,100065961246871),(1555,140203236384958),(1556,9371999948316764438590),(1557,1459212463790161989),(1558,1148521271623344298),(1559,616558823995375301376735379605),(1560,14020088505351744897096),(1561,11806479187917081387033),(1563,69826169569321),(1565,8744810636617775857818),(1566,1342104577746755623),(1567,544996035299770424),(1568,12544200348022960726045),(1569,104466155413658),(1570,1053958868487168084),(1571,995398884292640925),(1572,9371630605862884007959),(1573,20871528498),(1574,25569361988),(1577,139101912670389),(1578,31133049908326391303356434),(1579,1121513417821560985),(1581,3136257265096450080786),(1582,140754603040951),(1583,1121515067961442473),(1584,7969822187946138304648),(1586,1333096278779019300),(1588,1153058408234295449),(1589,13208364209365334958149),(1590,65289927187889774153334920),(1591,1896066026362781716),(1592,11437553313642615029798),(1593,1387139475112869933),(1594,68727597793340),(1595,208915598770235),(1598,1531274456948449300),(1599,17114710079),(1600,1396185707164639270),(1601,111233572112019304521203760),(1602,856711333598510710317392740415),(1603,7748737179928536761278054666035282),(1604,1139531116543770772),(1605,544983389372465174),(1606,12080046131),(1607,115457101651563058035015710),(1608,1121523315305283753),(1611,1144045709810909342),(1612,1612349146651156559),(1613,1058450378587496602),(1615,1531292598890307604),(1616,1711436583985127484),(1617,1139513522209980564),(1618,12617996332616766644249),(1619,1441184869865873447),(1620,11363464596172608692259),(1621,208922041360492),(1622,4612172441276031369264),(1623,563010433809031209),(1624,1076486766054400162),(1625,1035932928931324066),(1626,140203705983159),(1627,12819243180),(1628,210015244001311),(1630,1720444882751512638),(1631,1540300897656692758),(1632,195717969240100),(1633,208922914275453),(1635,1148536114761744543),(1637,1720444883825287255),(1638,117658147291287),(1639,25502392365),(1640,84628017358724685541613588),(1641,1387139475112747028),(1644,1720444884026581023),(1645,9187325324954648723604),(1646,8154442768665032343698),(1648,129206911934613),(1649,12685025454),(1650,8120844338),(1652,1720444884026613847),(1653,130305551278274),(1655,995399983804268701),(1656,351322555665334300),(1659,1121523864993988761),(1660,851279295821291666),(1661,963875333819523218),(1662,140203236221103),(1663,8043739782374401204373),(1664,66527634686008),(1665,1040432681274646678),(1666,195721458982985),(1667,1153060608600146101),(1670,136901614280841),(1671,1121523315305259177),(1673,1067465274222354596),(1674,918837140670292132),(1675,8486331036854419472534),(1676,1950092727538876464),(1677,199018987479114),(1678,1139515171880214698),(1679,1153058409375260841),(1680,23576045938032805247467550),(1681,990910679572979865),(1683,572007186294095922),(1684,26297162121900239830269977),(1685,15906439365),(1687,101167217778846),(1688,8389361732),(1689,1697978020294991980),(1690,195721459228708),(1692,1441211808303480877),(1693,120960977133715),(1694,8121049124),(1696,210015244607547),(1697,202317388046415),(1698,210015244574767),(1699,846820508001854151458145681490),(1702,1121523865061089433),(1704,15771910290),(1706,11363757330148522106900),(1707,109411845445267746416468059),(1709,70124486750212318741995656),(1710,1724999062195650667),(1711,572017632728244265),(1712,213312571277340),(1713,94569275646117),(1715,210015244501023),(1716,37781809897339770271678492),(1717,878300893853974677),(1718,4612172457770182172725),(1720,23019012146),(1721,195720317820963),(1722,7822248249101296885912),(1723,855785096552456355),(1724,959370086870974617),(1725,103912238424172),(1726,1121523314298626201),(1727,1139540462862295221),(1728,75264118629069118711808150),(1729,563000536795357257),(1730,4612172437977026674708),(1731,1121514519010648211),(1732,1121517267924459667),(1734,959366237774971033),(1735,136903896236178),(1736,616563659809352239834249511062),(1737,1121525514261569719),(1738,810737553594581141),(1739,968374537346662553),(1740,1148520721666203814),(1741,126457461932231),(1743,75264155603635255375331496),(1745,1076488969238724799),(1746,1153061708111470767),(1748,209462468468789),(1749,1135011022027194517),(1750,138553163677893),(1752,119860995530845),(1758,136902687924377),(1760,27985420348),(1761,8633923006041897058458),(1762,563009333223899186),(1763,1121515067961434281),(1764,8117540287062723698850),(1765,9187406390848056967318),(1766,14094150240809358442548),(1767,202317522370607),(1768,13221470300),(1769,70728875873038937424224310),(1770,846779545894019226),(1771,13208841652501574672487),(1772,56221692011972671598067764),(1774,64079857656638373778096274),(1775,1396215952123617302),(1776,76473265944734366996922555),(1779,180325074935878),(1780,1441220604396503085),(1781,88255385108873683681992741),(1782,27985420347),(1783,120960977461407),(1785,837768495126519860),(1787,140203236245679),(1788,963877533245440151),(1789,119860459299015),(1790,9445872505651323117724),(1791,14497276099),(1793,986405430141468826),(1794,210563859537958),(1796,9187302806956243468435),(1797,1058464673983660213),(1801,1153058408100339881),(1803,1135028614817333413),(1804,17181958319),(1805,126456052383783),(1806,130306423758996),(1808,98967321255991),(1810,1387141674135920659),(1811,103915929772194),(1812,7969952806079764340889),(1814,121510733455532),(1815,9408884439712907468966),(1818,128107803115717),(1819,1139532216055341243),(1820,963870384338944063),(1821,264946674347497482404600463388),(1822,626468994619286449688080244892),(1823,139101912670395),(1824,65893504672012992762839186),(1826,846777897163497635),(1827,140203236188335),(1828,1153060608667197621),(1829,1121514518205505689),(1830,100065759666233),(1831,14131160825849181306930),(1832,1121513418693992617),(1833,1139539911093215405),(1834,136903627808966),(1836,1396242340805787816),(1838,70730241049206630586433710),(1839,855784546662473897),(1840,8560118008201522495624),(1841,1121523864993964185),(1843,8523364136590219919510),(1844,563010433809080361),(1845,1040435979809628329),(1846,22971509232241996432949276),(1848,127008022913175),(1849,1040449725718405303),(1850,113262516986039),(1851,8523364145387923792055),(1855,130307832791211),(1857,990909029164458135),(1858,7969952814327376576658),(1860,118211795869897),(1862,120960776315075),(1864,196270208409641),(1865,60480320610345),(1867,1878051627853299780),(1870,968391031027835033),(1872,990910129817165977),(1873,118210788843667),(1874,15238762551872810606626),(1876,102815747006615),(1877,1612349146651041871),(1878,1711496513744511068),(1879,1121499673456353444),(1881,196279737876572),(1883,17047716070),(1885,208915598762037),(1886,103366643802266),(1887,1121514518205628585),(1890,1720501510016426046),(1891,1720503715952058430),(1892,1860115304400543806),(1893,1144042960696279208),(1895,1035927978377003071),(1896,9372080998817211940988),(1897,1144052859253719092),(1900,102265185853589),(1901,572016533485371440),(1905,139651869827258),(1907,1148546563276521631),(1908,210022156984382),(1911,206720401080441),(1912,16913350765),(1914,231455587131428),(1915,1144052860529082552),(1916,824258248953856148),(1917,563010433741979696),(1919,138552223965370),(1920,1053944575909773375),(1922,1612415124798767214),(1926,1612347497383387177),(1927,986394983572717723),(1929,846776247090618516),(1930,9150639005131887558712),(1932,968380584794800279),(1933,959373385405841557),(1936,120960977535173),(1940,1612417324895617192),(1941,1035930177400332346),(1948,1058466873409495202),(1951,918837140468826260),(1954,121508182917277),(1956,873787398487720084),(1958,8634031088584394391636),(1960,1135024768069632083),(1964,139650460450984),(1967,563008784206045225),(1968,8707723493685574607012),(1969,66527701794872),(1972,77682892686580051850346687),(1982,1058464122952671383),(1983,1058463023441027221),(1984,7859231816388424515733),(1985,23891517517),(1987,106663500767381),(1988,229260388876347),(1989,837769594772381754),(1992,846777897163530409),(1994,12483289151),(1996,74960116246193741512245396),(2000,226511610380409),(2001,129205636620437),(2002,544982289659494429),(2004,196828286730278),(2005,846820507485345285507434299446),(2009,102266661970002),(2011,1612415123858505815),(2012,846777347407683748),(2013,210019204194414),(2015,106663500800151),(2016,14832697541),(2017,1657393389731930160),(2018,900822188578897983),(2019,208922913775708),(2020,102266662002749),(2022,75263454537274165730443410),(2023,68726859202601),(2025,1148549312391266462),(2026,113811936993429),(2027,1121496924677275796),(2029,108205576281092440699232308),(2030,1040435979876753583),(2034,1040432681140420756),(2036,15704498285),(2037,129207382007995),(2039,76775423657685629755785342),(2040,1144040764022153429),(2045,74961518347386872703516853),(2049,208919289897068),(2050,120410818838682),(2051,1720501513707577438),(2054,873798943896707223),(2057,990909029164687507),(2058,92369178271801),(2060,3431499767861029085228),(2064,1612358492499599401),(2065,1139540462862434485),(2066,104465954168871),(2067,1612358492499927119),(2068,1153060607593382069),(2069,14094348400292474503270),(2070,12483272765),(2071,990909029634605204),(2074,1414215499306721333),(2075,12483723315),(2076,963872586918969395),(2078,36573142359167619555549221),(2079,1139539910891774106),(2080,954852741670437013),(2081,855787295844196525),(2084,752167665607172152),(2085,11544101029),(2086,1022564164927593287154443501596),(2087,990909029500231833),(2091,810731503931039768),(2092,11437526295343385714710),(2094,1603318854296428565),(2095,22971509263769393049149468),(2098,140200283398255),(2099,1139539913106489500),(2102,4464377809005609107476),(2104,9408893446362339197102),(2105,7969853728537095381128),(2108,1053962723153600659),(2109,131407344877727),(2111,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331a006c0ef09c5 0x2444440958b2a 0x46e38287a88013 0x1a040acc99b0495) (w 0x56e01680090022 0x266c34f80471cb9 0xb40088adf0c12 0x1a0433d815b070e)) (q (w 0x241c33f415b8012 0x240168011008e 0x74e13586568363 0x1a7c008859b0359) (w 0xd4c0e941ad805a 0x39c01581ad1fae 0x3b6401a800b086a 0xb434f85250a46))) (q (q (w 0x127c56d40e78bc6 0x21940ad88731116 0x15b407341ad805a 0x442b581ad0a5a) (w 0x6c41c4867502b6 0xb4004869f008e 0x36b42418d9e81cf 0x39c2cc803501c6)) (q (w 0x1a7c00880470712 0x6c40ad8009005a 0xb40ac801081cf 0x2ac01a41598012) (w 0x44023815901ce 0x11e01680090d3e 0xc400883090405 0x11e0168009008e)))) (q (q (q (w 0x2022055cf451f99 0x1e041f940e794ba 0x56e2cd8a4e82b3 0xb40088569008d) (w 0x37043dc40098012 0x30c456e402d8c62 0x6b61bf867a808f 0x6c63d2849115b9)) (q (w 0x49e09380fd02e9 0x1fda0bac60d0cf9 0x2444641d38596 0x80e373874e83fb) (w 0xfe2117c5ef1a35 0xaa125c60b0c12 0xa6c68a80770452 0x66c4828a7a8553))) (q (q (w 0x38a406942bb8592 0x34e03b82f709fe 0x21c212dc25b10f9 0x7a17fc4a1093e) (w 0x11b42a7401f8012 0x21bc4358c288603 0xcc655a84be8613 0x340c2cd80c51cc1)) (q (w 0x134a1a9cc91035e 0x1d432e8c530796 0x166c321435598ae 0xe4e3698e488713) (w 0x9d434483370d55 0x1c2439182350526 0xe86207801a8527 0x22321d1cdb11115))))) (q (q (q (q (w 0x39b21d3c88514b6 0x187c6b9820b037e 0xf6c45a41bf8af2 0x31244f043db87b2) (w 0x290a1f1c4b309fe 0x108a1fcc17f0ba2 0x101e53a87630e2e 0x16f2205c5d31ac1)) (q (w 0x361c742440d89fe 0x15241e6440f899e 0x1be405284cd000e 0xc44d98e54814b) (w 0x29627880a50827 0xbbc20ec40f1236 0x1914465859b05ea 0x108e2788e13170e))) (q (q (w 0x28403c802715d9 0x13342a48aec886b 0x166c48d80a5086a 0xe3a21ac4f10b3e) (w 0x11ac0198d771afe 0xeac4d9800b0a92 0x28405184e517aa 0x167c31d859b1236)) (q (w 0x28627884230d02 0x10fe0e8865d1f21 0x246c05280a10869 0x103a050c59b0b3e) (w 0x13c40508b8b087e 0x2a050c4230c76 0x284c41b40a58766 0x29d42c18ecf1042)))) (q (q (q (w 0x10d67dd87db0e2e 0x10fe33783691069 0x2232052c5710149 0x2f5420680a50a42) (w 0x296014868107aa 0x1392206c52d1715 0x40aa052c4f1014a 0x1f6c72a83d50b06)) (q (w 0x27cc38c87170f1e 0x2c2b8888d1bbe 0x1a4040802b0792 0x2e2c48e891b00e6) (w 0x2e0c34080a503a2 0x108c2cd80a115ee 0x296278841c8143 0x15cc0f985eb0869))) (q (q (w 0xd432c8c43111a 0x1a040028d89013e 0x39541ea8e890102 0x22344f98434883b) (w 0x133432e85711baa 0x1a04278800b00f2 0xe2a21acc250102 0xd420e865d1d7a)) (q (w 0xac21a8d89013e 0x3a2461283c70d02 0xf2c72a8dfb07aa 0x15c4589409f814a) (w 0x33e47c3854b0cce 0x27c2a5891d1b12 0xbbc05283c70846 0x2b0c278894b0c8e)))))) (q (q (q (q (q (w 0x15045e9409f8142 0x2844a58ac3013e 0x3af41c8409f89e2 0x103c04f891a814b) (w 0x13c4050894b1586 0xe2e20986f8813f 0xf340138d8900f1 0x2e2c48e84e50756)) (q (w 0x13c404f8ad11296 0x246a050c0a11586 0x2bb426784139f0e 0x2842a4856b0ada) (w 0x27e278809f15a2 0x2861e683ab09c9 0x46608c813d02a5 0x4f66218dab0639))) (q (q (w 0xeae40c89f71081 0x218a20ec32d0ca5 0xda4419442385fe 0x11061e0885c886b) (w 0x3e2a221c7d71141 0x2182241cb671092 0x120a17fc42305fe 0x325a211c35b0636)) (q (w 0x1216190831b028a 0x122e5d5800905fd 0x21cc41a8a29108d 0x1f6c65e448d8fe2) (w 0x12ea251ca610ec6 0x12e643284b59172 0x3772261cb2710fd 0x211a282c76b0092)))) (q (q (q (w 0x148641a87f10962 0xcac25b455590e6 0x159e0f4830a896f 0x154a2c7c7170a41) (w 0x11a42a94595804a 0xf601e87228b5b 0xf403082870e45 0x42422b86970d92)) (q (w 0x328432684bb042a 0xf64b2894d0942 0x42621686010b51 0xc8475e85b71cfd) (w 0x8561a28f3f0c26 0x34ba143ce7112a5 0xbdc549832f0282 0x34c03a8c6c8283))) (q (q (w 0x19b22dac4f105ee 0x161a23dc3bd08f6 0x11a448e45bd91f2 0x129c5fe45c9899e) (w 0x15644e245cf84de 0x156456b45e3894e 0x46c35a45e5997e 0x5341b0855b0112)) (q (w 0x16f4559411b81b6 0xd8649784a707ba 0x2aca112c22504d1 0xd3433045bd8d42) (w 0x7341d084ea8bd3 0x13e40a08d970136 0x390468e41cd9cc6 0x180663787da89d7))))) (q (q (q (q (w 0x3474190837d01e9 0x15bc1004609868e 0x2c2ed81ab0c23 0x19c304821b02d2) (w 0x1c414c8ac10d3e 0x18261a382f70536 0x13aa30bc6811119 0xe4418e44eb868e)) (q (w 0x1842329c0f51d7a 0x1a043048653005e 0x13ac0b4800b0436 0xa64560869f00e2) (w 0xd1c17b829b00ce 0x198423686628c13 0x13ac10d802b0c12 0xa6c34f807100ce))) (q (q (w 0xd1c17b8ac10532 0x47c0b48cda80cf 0x87c0e8802b0156 0x1984331846d19ba) (w 0x47c66d4609868e 0x12c552411f804a 0x47c5cb802b1876 0x1984331846d000a)) (q (w 0x15041e74611868e 0x184430480090ca7 0x336a304c3470cc6 0x5a410d811f00f6) (w 0x15ac01f40ab8156 0x7d414c800b05d6 0x7440b581f70436 0xd1c3298cdd0156)))) (q (q (q (w 0xfe304868100ce 0xcc611891b1001 0x3094418839115da 0xbac31d863d01de) (w 0x347419084eb002e 0x9410f816b0552 0x1a0403383470052 0x2ae01f8d7f0c12)) (q (w 0x132c266846b0c25 0x148a08fc3210c7a 0xa6c1548cff08c2 0x34741908145023e) (w 0x2ac01f8d7f068e 0x93c0f0411f8c12 0x5a42ed85df0402 0x13ec14c82a90032))) (q (q (w 0x19c1a3863d0c72 0x13320b4c6090432 0x132a0b5c8c500ee 0x35fc0b585e708d6) (w 0xfc6bf811f02d2 0x8a482540ab8156 0x1f6c3b181d4823f 0x9c012821482d3)) (q (w 0xd1c17a811f1f9a 0x47e055803f1afe 0x1fc441a8b29074d 0xc820b5ca9105fe) (w 0x1ec5788b130b6e 0x35fc055811f0536 0xfe0338347007e 0x1ee13282df0381))))))) (q (q (q (q (q (q (w 0x254c14c880902e6 0x2984040883505d6 0x1f6c37a876309ba 0x21fc3f88885197a) (w 0x17045e240ab85fe 0x3ac1c88033088a 0x8a410d870d090a 0x336c17a82eb0052)) (q (w 0x140378a890536 0x128c41a411f800e 0x70617f887f0fe2 0xa6c61781930155) (w 0x2a4408f81c105d6 0x12c51a8cda8157 0xfc002834712f2 0x1a0432988ec823f))) (q (q (w 0x22320e0c03f0c12 0xd1c08f835b0156 0x1a040e0803f00ce 0xbac14d40ab8c12) (w 0x2ae055887283ab 0x176c190804d09cd 0xd1c54484f1013e 0x153c44f404d807e)) (q (w 0xd1c66d8029004a 0x7860e0803f000a 0xa410f854f1afd 0x8562b4888483eb) (w 0x1ac19081f51b86 0xd1c02681e115e2 0xfc0e0800500ce 0x940fa40ab8156)))) (q (q (q (w 0xaa61a383211b86 0x123c1ea839509b5 0x1cc44948dcb0326 0x2a4417f887302d6) (w 0x12844d2416b8afe 0x252c43f886513ce 0x24a450f82990392 0x16ec0b584d505d6)) (q (w 0xac22f84650afe 0x23146bf832103ea 0x1457882a900d6 0x70405581e10092) (w 0x19c3048681007e 0x13d455f41c9868e 0xe440188ea309ce 0x11942dd816b0392))) (q (q (w 0xac4628d7f08be 0xc8475e82a903ea 0x784578806b0092 0x143408067068e) (w 0x2ac2bf81c1007e 0xe42024c11f0c12 0x3ac40080678066 0xa426780b7079a)) (q (w 0xbac686863b0c7a 0x1bc026829b19b6 0x2ac2bf811f0092 0x1a0401f8005000e) (w 0x256201fc3470c12 0x90c3384049894e 0x38c01a404d8cda 0x154a035c385070e))))) (q (q (q (q (w 0x32fa037c4690242 0x402055ccbd1266 0xba419740b7885e 0x4060ff867e81c7) (w 0x1fd208fc9831955 0x25720b5c7fb0bde 0x28f42c241c98b3e 0x17d44a089210cde)) (q (w 0xe2425c88850ea6 0x2a440e4852d05de 0x9bc35241e18d3e 0x9bc60384b483eb) (w 0x128440f81e1106a 0x72401f852d10fe 0x223434f854d1522 0x20d413786c283c3))) (q (q (w 0xaa625a875b103e 0xaa41cac4a110fd 0x192442b42a98392 0x1e3c59e8b310fe2) (w 0x9bc31586bd0e3a 0x20d4442888710e6 0x182c15482ff103e 0xd6c1c180350c1e)) (q (w 0x19dc0d6867b04b2 0x153401f852d03c2 0x35420f0c8650d3e 0x12d212ccd770f3a) (w 0xe5433887db0eae 0x72426b888d06d2 0x1a7c43281e10a5a 0x21cc3af87f08553)))) (q (q (q (w 0x1a7c446887f103e 0x21cc47087f0872b 0x135c1ca4485903e 0x14b41c482f90552) (w 0x219434f854d007e 0x14b417f84848553 0x78434f854d007e 0x9bc5c7439590ca)) (q (w 0x21fc40f88570942 0xfc29683950392 0xe56432869f0a9a 0x22144398a6b10ad) (w 0xaa41ca864918d2 0xaa643281e10a5a 0x215c1c48a6b1109 0x20d4439862305de))) (q (q (w 0xaa443281e10a5a 0x9641bf83a6872b 0x1d644a088e70936 0xbbc25a83890ea6) (w 0x14b443f88350942 0x21940e482a903c2 0x349a0f0c69f072a 0x21cc446826f06d2)) (q (w 0x784340887f106a 0x33a212cc69f0a9a 0x22c443942a98bea 0xd4a1caca91110a) (w 0x6ac6de839505f2 0x15340f0868104b2 0xe4212cc69f05fe 0xd4e190831b028a)))))) (q (q (q (q (q (w 0x153401f8259103d 0x15a456942598d3e 0x1d4c4a083a719d2 0x21fc43987f11412) (w 0x223440f88651522 0x1a0401f852d04b2 0x96634f854d03c2 0x1d4c4a08703190d)) (q (w 0x223432e852d097a 0x12842a681e10d02 0x1fc402e869f10fe 0x2d6c4e3439590ca) (w 0xa24260448584de 0x1e043ab86bf123e 0x22e41d387db0513 0x392c27c88571922))) (q (q (w 0x964296839505f2 0x12842a681e10d02 0xe56432869f10fe 0x19bc1b48b811069) (w 0x22142fa82890fb6 0x13e442b8c911172 0xa2644682f91c96 0xeb433783d9183d)) (q (w 0x15a444285f51342 0xffc48f849b050a 0x22e44ef827304ea 0x1d4c3ac892111ce) (w 0xb5c44683ff097a 0xe5414487f100ba 0x1a0412c887f0942 0x14b434f854d03c2)))) (q (q (q (w 0x17d410a439590ca 0xda43378ad3074f 0x215c4f38dc7106a 0x12f2251c88d09aa) (w 0x17425183950eba 0x21fc25082890fe2 0x15340f0868104b2 0x1804432852d0d3e)) (q (w 0x128414487f100ba 0x1a04296886510fe 0x96434f854d03c2 0x1a7c2a6803f103e) (w 0x96648585e883c3 0xa2641a8277171d 0x9bc14183ad0345 0x211a141c1631cda))) (q (q (w 0x9d413f881f007e 0x30242ea81be872b 0x39b41428282837f 0x1abc62d86ed0af6) (w 0x58c2978533037e 0x24544f78206837f 0x1d1421985c51db6 0x10c23c86910dfe)) (q (w 0x1c843cb8c130a32 0x1afc33681630fb2 0x12844cf85f51342 0x10e1de83c314ea) (w 0x58e03981210999 0x1382103c37b1935 0x1a3a141c2771896 0x19a23cc68d0776))))) (q (q (q (q (w 0x3aac30e40678062 0x1a0c32144a38bee 0x193225ac59d05de 0x18a414944c19816) (w 0xcd41488457077a 0x26343848a850af6 0x192148c2d502fe 0xe605c80bb0072)) (q (w 0x19ea05cc59b1585 0xba414d40bb8d02 0x2dd4330429380e2 0x1c45e143358cbe) (w 0x198c180866080e3 0x13862ac89248603 0x13ae5a08cfb1251 0x21922a6c2f50535))) (q (q (w 0x167643f885711d2 0x134204ec09d0015 0x129c5ac45df95da 0x18062538c4a8bd3) (w 0x182643984a710fd 0x183e44084a110cd 0xcd2141c35d0505 0x38ea308c6611606)) (q (w 0x1a0426b442d885a 0x72630b81c88c27 0x2c044fa895b0585 0x185e41a881f04de) (w 0x2052324c60b1fa5 0x1ff2329cb010d26 0x1ff232bc2d705be 0x1f3a33ecdf31f9e)))) (q (q (q (w 0x357a1fcc8bf07f2 0x15fc3fe8829176a 0x1a862fa8a248d33 0x2c9a353c2f90711) (w 0x167c40446a98a82 0x2dbc05f86471c6a 0x7042a084cb0a4a 0x207c2f78e9302f6)) (q (w 0x38d235ac1c103fa 0xbc432380d1082e 0x15dc4d48ec68d83 0x1b0e2e28dd306d2) (w 0x1b043618b2b1e41 0x2dbc0a986a90d6a 0xedc29280e901de 0x15040e084cb02f6))) (q (q (w 0x150479040e983fa 0x1ad607486a989f6 0x1e603c8cf912a1 0x322403c854111d9) (w 0x150407484ff0d6a 0x5ea03cc8870382 0x3a603c8a330d52 0x474113829706a1)) (q (w 0x7062a08bd082f7 0x13ac7f7841f1109 0x2c0b7856d03be 0x70480990230872) (w 0x2e2c004865b02f6 0x148c588863d0c72 0x642a080791912 0x3a441884ff09f6)))))))) (q (q (q (q (q (q (q (w 0x8a431e8d1280f3 0x199c29184610bce 0x20c4588854100f2 0x20c427f8bd101d2) (w 0x1e62a080e91912 0x1e400483cf1d95 0x5ee03c8d8e81d3 0x7060138b132045)) (q (w 0x185a0efc4611071 0x3b2c2cd85970326 0x1e40088009079e 0x3b2c2cd8597035e) (w 0x77c07084470912 0xf3c0bd80070022 0x3242070c00900f2 0x38429141df85de))) (q (q (w 0x89e6f789a681c3 0x34ec00489711252 0x200a114c009079e 0x2f1214bc85b0822) (w 0xd461e7888d0906 0x8a420fc00900f2 0x111e03c817b01c2 0x20d2230cbf7110d)) (q (w 0x1f643828847162a 0xc942a644eb88c2 0x149406a804b09d6 0x8a42418447111a) (w 0x241e7817b01c2 0x36f476540e180f2 0x4400483cf1afa 0x2bac1b8417b80f2)))) (q (q (q (w 0x2144245883f04ee 0x9dc42342299136 0x2d6c2304371906a 0x8a41b884478906) (w 0x3840bd8009079e 0x127c0aa44eb80f2 0x219424f887702ab 0x13ac23087db0f02)) (q (w 0x241e784830452 0x13ae070817b00f2 0x120c42f8bf9052d 0x25045fb888c852f) (w 0x21922a6c4830efa 0x5ec443854d052e 0x38427580110172 0xa5e0048079079e))) (q (q (w 0x13e4455858b19ed 0x1536178801109d7 0x24c15b82270571 0xf3c17880091846) (w 0x38403c80110012 0xbdc7ac4093852e 0x2403c83cf05f2 0x21940aa844681c3)) (q (w 0x120c5fb87db0f02 0x8a4004888715e6 0x241e78f590172 0x5560bd80790022) (w 0xf043c1903713bd 0x5542a6886510ae 0x14b403c8009079e 0x111a0aac09302f6))))) (q (q (q (q (w 0x5ee0048873093e 0x5541a68ac51845 0x24c3ca80790022 0x393c23040e181c2) (w 0x2403c83cf06c6 0x1e41e7884701c2 0x3b8c83c41558012 0xbbc6118b171a06)) (q (w 0x3a40fe815515e6 0x1e40088009079e 0x1c77184e281d3 0x15b46ee879d15e2) (w 0x241e782eb1fae 0x1e407480e10022 0x554004835082ab 0xdc40bd415580f2))) (q (q (w 0x5ee0048309111a 0x140c2c985890a55 0x3f5c4d78e0915e2 0x440aa8c23083e) (w 0x38400b807901d2 0x37742c68e0882ab 0x9620fec2eb0ada 0x89e1a6863f0c72)) (q (w 0x139c2728c250191 0x5540fe817b044e 0x3840088009079e 0x1e4049879501d2) (w 0x1e40c58eae80f3 0x24c3ca80e9069a 0x250456989d280f3 0x3bc4445864f0f92)))) (q (q (q (w 0x1a0c5274093911a 0x44070c59b0193 0x222a074c0790012 0x2a7a049c093205a) (w 0x55645e83390d26 0x2d946618a470f9d 0x241e786831116 0x1a2a0bdc0790022)) (q (w 0x1fe47a888270882 0x21120fecef110da 0x10602e89ff0082 0x89e5d98dd91051) (w 0x102114c2d70755 0x10602e82290782 0x1fec0b589cd0fd1 0x210c59289cc80bb))) (q (q (w 0x10402e416b90de 0xf3c0fe822702d6 0x1e477880e90012 0x12d4049404182f6) (w 0x241e780790082 0x8840c840418022 0x6402ecc1913d2 0x166c1778ebf0ada)) (q (w 0x2434183888127 0x10417c801100f2 0x13fc17c8c908083 0x5ae004868281d3) (w 0x5ee2cd864100f2 0x7f641484431179 0x9bc1558c7107c5 0xda42e5820e8453)))))) (q (q (q (q (q (w 0x259419c81fd0c9e 0x2411487150e2e 0x222c329883500f2 0x64c0d7881f00f2) (w 0x7f60bd804101d2 0x1762cd82ef00b9 0x2594268852d1d59 0x11846c287d900a2)) (q (w 0x108c5798227111a 0x99c1118aed06a6 0x2444586530052 0xfa2107c2191de2) (w 0x83c1348033049a 0x165c29689c0841f 0x108c1fb8be9111a 0xcc445856b15da))) (q (q (w 0x55411342238012 0xa4111835315e6 0x5cc1188e270322 0x64778820f03ba) (w 0x174004888b0ada 0x166c03c81fd0ada 0x5ec27d801909e2 0x308a020c04101d2)) (q (w 0x2efc2be4155959a 0x166c064804082f7 0x3bda020c0790012 0x1e475b40c989e2) (w 0x22320c8c0410012 0x7f644281dd9762 0x3182107c4fb1ded 0x6442d2422380ea)))) (q (q (q (w 0x8a617884ea844f 0x2922118c6810c81 0xfc2126c26f02fe 0x966137817f0d4a) (w 0x33c839807302a5 0x2e5a068c2b701a2 0x197a14bc6630a96 0xa5c1a488d903a2)) (q (w 0x3441d08cf68557 0x34604d82f11156 0xf4a16bc4ff0c8d 0x16d409f430980ea) (w 0x50403e413f8036 0x26c178801b1026 0xae40b78d1680fb 0x50624f897a8137))) (q (q (w 0x97e1ba825f12ed 0x1faa1a8c5591c71 0x3eac26e89fd0116 0x32bc40443719a8e) (w 0xeae5d088a08743 0xf3e33689251e55 0x29a1e9c5c71cd1 0x1407a40a7800a)) (q (w 0x1e00380f4800b 0x2a01bc0370015 0x1a4005404b8096 0x3ae075800a80d3) (w 0x2e8a005c0e50015 0x9dc5e740e581d6 0x7e113801e81eb 0xdc2113d03713e9))))) (q (q (q (q (w 0xb2c203437189aa 0x1f6114807c87c7 0x159a1f4c6810cf1 0x1a4434686bb06de) (w 0x15b47c3436f84ee 0x1bbc0d243f18ad6 0xfde3148b90834b 0xf64a6803d193d)) (q (w 0x101e2fe836b0cdd 0x1ada20fc36d1311 0xaf2211c481046e 0xfdc11a4441835e) (w 0xda44e743f782f2 0x3bda221c2d504de 0xe4c683444785de 0x17d42214393852e))) (q (q (w 0x1f627c807c8887 0x29a240c4ff1ad5 0xad44948483828e 0x138e2b6876c896b) (w 0x12d617581b30969 0xad449481471bf1 0x25c0a944eb85d6 0x6c06780d31536)) (q (w 0x1d9c07484ff00ea 0x5341ce409785d6 0x35f409f40cf86ce 0x24e143809282a7) (w 0x193a2a6c2f10ea1 0x2594391897d050a 0x157c6b34285931a 0x18bc4b383408acf)))) (q (q (q (w 0x16d60af81828683 0x18164d586051931 0x1a30bc4690799 0x12323cfbf0286) (w 0x31820a1c6470286 0x34e03a84ff01a6 0x13a2323c3b7126d 0x9e43914045808a)) (q (w 0xf6298803c89d3 0x1a2e137896d033d 0x88a349c2e91581 0x68401a422385e6) (w 0x22426e41a19d12 0x1032354c4a70ab6 0x25942bb864d076e 0x1f54674440d931a))) (q (q (w 0x592360ca5d0d6b 0xc341878151003a 0x49c5ce86dd0dfa 0xe6c35b88b30cae) (w 0x99420f85fb072e 0xdd47e4867d06c6 0x1f4c4a0871f0d46 0x4cc40e87fd0f92)) (q (w 0x3b442e88c77108e 0xa0a093c8470cd2 0x186c2bb41338336 0xf041ee89bf080a) (w 0x1016298896e8507 0x73a20fc4a71a51 0x1a6440a41cf8bf2 0x2aa445e461b9042))))))) (q (q (q (q (q (q (w 0x50a32bc26f06d2 0x19a430d467d8222 0x1a6647a88e28c37 0x263a361c69f108d) (w 0x267a365c5fb0aba 0x2a3a154c2a914ee 0x4f2373c9fb1542 0x2b4c46046e996de)) (q (w 0x3f5a376c835111a 0x2456946ef89c6 0x1cc62cc87b28deb 0x5cc51d8eff0aa5) (w 0x1ce62078b8b0f4e 0xe2069c2f701a5 0x1a3c36488b3029a 0x30cc3a7c17d0d2e))) (q (q (w 0x1e0436686a31a6a 0xefc1e087cf0fa6 0xb7c1328d3113f6 0x1d3c69a43bf801e) (w 0xb7c3e787810d9a 0x1b3401c474f801e 0xd6c2c68b408d9b 0xb7c067839d106a)) (q (w 0x16360a6859b1012 0x5342c686cd0e55 0x1a5c34786c91166 0x14d43a78a2b0676) (w 0x3c1df85310a6e 0x99443f828105be 0x34c21dfc59b1012 0x1fc406983a31172)))) (q (q (q (w 0x17cc4458857077e 0x1cc42cd801b0be2 0xfe440f43bf8f66 0x222c364c8090b1b) (w 0x221c3d9859b077e 0x17ac5698adf0dea 0xb141378d28877f 0x173c40f46cd894e)) (q (w 0x21fc4048887106a 0x1bd625088648b9f 0x26344a683310af5 0x1b5c06f851c8663) (w 0x221a06fc6b1085a 0x2b7c569442d9d76 0x133a36bc5eb0d63 0x164c27246178c2e))) (q (q (w 0x3f04267459389e2 0x104c398c4f1123a 0x15b42c9859707de 0x1ecc1df85eb0ad6) (w 0x1ecc45d849a8827 0xe8c7788eb30826 0x2b4c36b80090826 0xad41108cb68827)) (q (w 0x30640d782ef13d2 0x164e17882d68443 0xfe436bc6ef103d 0x64110888b1012) (w 0x1ecc5698adf0b26 0x29423a7c5eb077e 0x6bc1108503018a 0x22e456c475183be))))) (q (q (q (q (w 0x222c443875390ca 0x122c56980090746 0x2b7c209874f175e 0x1fc23a7cad30bd6) (w 0x20d443f881f0d9a 0x2430446cd90e6 0x2d3a304c41315a6 0xb2c045875998fe)) (q (w 0x1d763e788350fe2 0xcec3afc5350d55 0x1adc51589fb067a 0x5dc59b476d8d52) (w 0x3e0c1b38ccf067a 0xab451589fb1a6a 0x15ac0c9816f006e 0x171c1ea83d70b2e))) (q (q (w 0x9ec0328cd087ab 0x1b1c35b8c1d029a 0x22c16586af0d56 0x379c515833d0676) (w 0x1cfc368871d07aa 0x1d943b4898d0f4a 0xb2c045876d0ec2 0x20d43f885f30be2)) (q (w 0x215c3ae842d110e 0x2b4c2f583bf0f66 0x2b4c004887f0e9e 0xe8c7e340658966) (w 0x2b7c44580650eba 0x1d3c2f583bf0f66 0x10b2032cad30012 0xe8c3a943d59b52)))) (q (q (q (w 0xf5440f82f705ae 0x18240328887106a 0x243a783bf15be 0x2b7c44585eb15a6) (w 0x104c43985eb15a6 0x17ac358888a80cb 0x165e2f5867e87af 0x16243e881b1091d)) (q (w 0x3bc415787671986 0xe1c01a83ed1c5e 0x5c2cb837f070a 0x1ecc1df85eb0a9a) (w 0x22341eb864b00ca 0x163c3e741b1975e 0x6dc50c42af9d5a 0x22c3e7856d0ec6))) (q (q (w 0x221c41a87f113f6 0x122c6d882af19fa 0x1ecc5d783bf0bd6 0x2b4c00483d70826) (w 0x9ec06f41b78362 0x31fc2538de911ca 0x1c0c35180cf1866 0x1f3c3e487d30e2e)) (q (w 0x1fc42f985f113f6 0x17ac443883510fe 0xf5c15783050012 0x35a432740df84ca) (w 0xabe39587cf019e 0x171c06781c30e51 0x22cc0be8478819f 0x15dc2bc827b04f2)))))) (q (q (q (q (q (w 0xabc3c086bf019e 0x129c06f85350a6e 0x21fc3f885f30be2 0x241328887106a) (w 0x13ec0d887af15a6 0x192c03281b71de2 0x35f42c640cf87ae 0xf5c03287b3019e)) (q (w 0x129c1ea40cf9012 0x1d643e740df90fe 0x207c12e8db113f6 0x20d4165808b01be) (w 0x17ac6de87f1110e 0x1ac56540df8012 0xefc56980df00d7 0x33c1eb80650f66))) (q (q (w 0x3bd2032c41310e6 0x22d2067c7cf02e6 0xc6a042c089010a 0x1ad431240899cea) (w 0x6c60a2800481bf 0x13320dbc21d0b81 0x231471e41c380d2 0x1ce26684cb00e6)) (q (w 0xc842b8804b099d 0x7441a481f70ade 0xabe3418852843b 0x10ca1a8c3510869) (w 0x1cbc698844d077a 0x1342fd81311166 0x1f244a0866d0ce2 0x4c628d85d10c9a)))) (q (q (q (w 0x4084303836b0f19 0x220c25886c287ab 0x22c3ed85e50e2e 0xeac41e887b0cde) (w 0x37b43ec43ab8ff2 0xeac34f884713a6 0xd4433743ab911a 0x15a45d743518cda)) (q (w 0x35f45b282af0756 0x1a0c44680110b32 0x2ebc54b8886855f 0xe8c446888b0ad2) (w 0xabe75b82af1522 0x1a0c1578b651d6d 0xe8e03484ce855f 0x7b21d5c4090cbd))) (q (q (w 0xe9468d85af0be6 0x1acc35787010d22 0x17cc0f48244874b 0x26141308ca706be) (w 0xf32122c7c30d46 0x1a921afc4cf0ade 0x24f431343cd84fa 0x35ac26743d78c5e)) (q (w 0x13ec62f43ed878e 0x365c659832e8813 0x104e4b288be865f 0x16cc26781630b59) (w 0xbe403a8ac11a46 0x10d61db8a4082c7 0x193c0b983251d5d 0x11363be87c90af2))))) (q (q (q (q (w 0x34a23cc3c70995 0x17b461f448b8036 0x16261b480aa8a9b 0xbc018808906a5) (w 0x202470d8a6886a7 0x2c742b780ea8b1f 0x2ada2cbc383063a 0x13dc02245ad84f2)) (q (w 0x2954098404587de 0x19343e489410e06 0x14c425085d10982 0x2d041c380a68263) (w 0x120c15a43879252 0xb3c15644838572 0x381433642ad8116 0x22c2f2419b8336))) (q (q (w 0xb3e43a88810fe6 0x32920cdc5f50335 0xbfc35f44c18ec6 0x223454890070fb6) (w 0x1e3c15284de89ef 0x16ce3db89c30f7e 0x17ee5388c550b05 0xae415b81930319)) (q (w 0x36018800c831b 0x222c41a810b103d 0x14b42b88f4900a2 0xd4c1a1837d028e) (w 0x24621800d03ee 0x3bc2928541200a 0x42e1be828a801b 0x3bc00683b50a55)))) (q (q (q (w 0x3be0858034801b 0xaf417385910371 0x212085c2b70cfe 0x20a20f4c1e903d6) (w 0x386401a452b9b9a 0x20d40458dde8c0f 0x410a304c7f110e6 0x2da418646b19ec2)) (q (w 0x17472880188d67 0x1c643d280e680bb 0x17fc4ce40e78962 0xbcc15044b186fe) (w 0x165601485948543 0x19da2ffc5f50d81 0x2ee05d86811b46 0x2742147c5c5051d))) (q (q (w 0xd5612e84fb06aa 0xe3a34cc6991e19 0x6dc0ff438f8c32 0x7fe7b48af4836f) (w 0xe3a30ccf191a2d 0xe2c48d438f96da 0x149e2938a908717 0x369433b838f0cf5)) (q (w 0x1e9c2a946b5835a 0x172360c4f11716 0xe2c48e405d8ada 0xebc7d1438b9716) (w 0x1b0e5c5891d1236 0x1b462e882651959 0xc0212fc5fd04bd 0x2d722fec6611626))))))))) (q (q (q (q (q (q (q (q (w 0x169238ecb630b4a 0x264c42984fb0dde 0x1d3e003804a8e5f 0x5417980710445) (w 0x18c447e857c80e3 0xd8c693422382e6 0xbb480682b88afb 0xb6e16d8a6685db)) (q (w 0x150471f80f91ba9 0xe8c07cc54903a2 0x9747db47538a96 0x1f3c7348a751012) (w 0xcb451585c70bda 0x97442b45ed8afe 0x1c4c13b880912b2 0x1ad433b88350bd6))) (q (q (w 0x129c19685ed110e 0x15fc439800910fe 0x160c11c8c548bdb 0xefc4438fa91556) (w 0x9fc13e88350d6a 0x1f3c53a86bf04ee 0xcb42f68865080a 0x2443f855b094e)) (q (w 0x2a7211cc57f10e6 0x166c404826514a6 0x10b435a823e84fb 0x143c3e486db061a) (w 0x40dc02986a50c56 0x9f44428239103e 0x21cc004887f094e 0x360a029c847065a)))) (q (q (q (w 0x1cbc43281510a72 0x1a8c41a86dd0736 0x1f4c16482df0d6e 0x17444de86d104be) (w 0x202442b8bcd04ca 0x15842b1859b0b32 0x2a44446803b06c6 0x21cc423832d00a6)) (q (w 0xc7c31f84ce8077 0x166c34f8e3509c6 0x135c54840538b32 0x20241fc881f00a6) (w 0x188479440538b36 0x143437342399012 0x167c42b83dd07a2 0x182c44385c70472))) (q (q (w 0x6b41c185eb0c0e 0x2443f867b0cee 0x3adc4398053110a 0xee01d864b00a6) (w 0x2022029cc0d0839 0x29d440f8f0d149e 0x27ec6e287cf04de 0x1f3c4fd425f9b62)) (q (w 0x1fc41e883e30a1a 0x190427d84ff10ae 0x21cc44284a704be 0x20d4303860b110e) (w 0x19ec33b81ad0706 0x97e548887f09ae 0x214c17783a1103d 0xda46ae866e84fb))))) (q (q (q (q (w 0x17bc321827d106a 0x9f612f8009111a 0x9f4443820d0429 0xec12f8009111a) (w 0xe9c4e6420d8ba2 0x97e10685d1108e 0x20245278a0716a9 0x129c41a871304ee)) (q (w 0x21fc306838f110a 0x2433d8677158e 0xec439825f111a 0x834423832d0ba2) (w 0x145c475425f910e 0x69213ec32d03ae 0x9f441a41a58d2a 0x19ec4cd8af5063f))) (q (q (w 0x19410688470ba2 0x2443f825f0b4e 0x211c2e889cc871f 0x97c2d38065041a) (w 0x3d7c40f43a1911a 0x214c389883487a3 0x211c196803b07a2 0xe3c442825f041a)) (q (w 0x174418f438f8742 0x169c032820d108e 0x97c1d0800910fe 0xec1c788091a3e) (w 0x1f6c38b86088077 0x442b48040841b 0xec325816a84bf 0x6427f87508077)))) (q (q (q (w 0x391c0ef806b09b2 0x23520b5c59b05de 0x143432a405780ae 0x221c01d806510fe) (w 0x1f443cd826f1a36 0x207c2e38339085a 0x20d42b4888700ca 0x77e01d8a9102d6)) (q (w 0x192c7788a2711d5 0xbd42b4888700ca 0xe0c003431f83be 0x370c18d81110096) (w 0x33f41928b4d19b6 0x3bc413e884711d6 0x192c18f81870316 0x15a4443806510fe))) (q (q (w 0xec548816b106a 0x33c4fd411183be 0x221c43f81110a1a 0x2192067c03b0ad2) (w 0x78c063801904ba 0xa6414e8ce311e6 0x211c3ab8cfd019e 0x172c4fd827d0f9e)) (q (w 0x20d42b4888700ca 0x252c17a8a9102d6 0x144c286859b03be 0x31e01d887f0222) (w 0x33e2c285d91bd5 0x8142ec906506ad 0x1b8c4be85b50c96 0x1f4435d87810f4a)))))) (q (q (q (q (q (w 0x1a94327810f0f9e 0x3be42268325023a 0x174414081bd1476 0xeec10587788223) (w 0x15dc4be82470772 0x1e9437185ad0e8e 0x1aec35b87810d7e 0x193c08787cf0fa2)) (q (w 0x20d4513816b8ba2 0x129c2ad85570222 0xec43f8a9110e6 0xbd40638885037a) (w 0x193435b875e8223 0xcf449087d1026e 0x5ac3be88e70676 0x156c2ab85d112fa))) (q (q (w 0xec43f8873094e 0x5cc0638885037a 0x19f44b8416b8222 0x754423837f133a) (w 0x2f040efc325065a 0x4440b9816b106a 0x161a088c03b1522 0x1afc690827518aa)) (q (w 0x29d4253855b0952 0x25f46a1817910e6 0x1f4408787810f4a 0x174445f83390f9e) (w 0xec43f8111103e 0x31e0638885037a 0x1932088c1130285 0x1e844b287971aae)))) (q (q (q (w 0x19444385c714ba 0xec063880910fe 0x81615687f082d7 0x1adc62b819706ca) (w 0xcec0ef86ab106a 0x207c1328a9d064a 0x31c4048a9107f2 0x156c29b85351b62)) (q (w 0xec43f88730aae 0x315c12082048417 0x77c35588350d6e 0x202454883250676) (w 0x21fc2ab855b018e 0x105c26942058076 0x34c27f85a50483 0x1fc404b807505ae))) (q (q (w 0xafc16482df106a 0x19fc1ad82050da2 0x14d429b820b0bd6 0x1c5c2968db110e6) (w 0x21fc54883f9103e 0x25e06388090076 0xb7c00d80d30fe1 0x81439286d107fe)) (q (w 0xfe440f87810e2e 0xd6c56e826508ee 0x1e9452e85eb0cfe 0x174404b864d0fa2) (w 0xec54880c71012 0xcec0be8216840b 0x1d2435b868f047a 0x21946c184950e8e))))) (q (q (q (q (w 0x99423b8a5d040a 0x19343e887a515ba 0x17440638809012e 0x5f601d887f0ab6) (w 0x1e9456e844f1a61 0x174404b864d0fa2 0x22ca102c0c71012 0x8f40b2820b8dfa)) (q (w 0x32d4423830f061a 0xe6c16480fd106a 0x5f400e833d020a 0x1c7c2d3855b040a) (w 0x11dc3e986a30f92 0x17ac33f835b04ca 0x19343e887a514ba 0x20242e8887f012e))) (q (q (w 0xec548816b018e 0x2e6442b401d90e6 0x743e789b0812f 0xab44c5809681fb) (w 0x1adc0cb87f106b6 0x20d409f87af0cfe 0xffc19d81df0d56 0x11c40f864f0bd6)) (q (w 0x155c1fc85d114ba 0x21cc29a85370ab6 0x1e8c3e780fd1b62 0x31c4048265003a) (w 0x7601d8a9110fe 0xee398856f0b71 0x103a04bcaed0d81 0x25c27884691c16)))) (q (q (q (w 0x25e77880090d86 0x3952063c1670371 0x14046a640fd87de 0x59e22285c082cb) (w 0x1920b5c4eb1729 0x11ec25e417d8ad2 0x1d8c4a687db14ae 0xabc09341978ec2)) (q (w 0x320a093c69f04be 0x1adc52e82650e8e 0x1814810866d0abe 0x8163c587a10fb2) (w 0x234a10bc68316c9 0x10bc21581eb03ce 0x97e6788396847b 0x21ca13ecd6b19d5))) (q (q (w 0xa7644288570bc6 0xab629884a115b5 0x22e445f85d11899 0x11ca157c4b3103e) (w 0x22340708809186e 0xb2625988b90c96 0x24156c2ad10fd 0x4415642c98592)) (q (w 0xab615784b30592 0x323a157c8b9097d 0x3d41b9837906ea 0x49c15640f5858a) (w 0x192c004888d0966 0xab43258009042e 0xbd447b8116824f 0x2974404806b008a))))))) (q (q (q (q (q (q (w 0x19415f87d10f4a 0x85c2b48a7d0c9a 0x1162e882ad0c96 0x45e6878d6d103d) (w 0x35f43f884c11445 0x15a403281170b9e 0x12842e882ad106a 0x11400e887310fe)) (q (w 0x45e25981271b62 0x45c4d7806b0d91 0x4c44464117855a 0x36c4022801d022e) (w 0x116093887f0966 0x1fc400e869b1949 0x1dac03580e0822f 0x1f3c3ab812300a2))) (q (q (w 0x192c17584b50c9a 0x27942808117106a 0x36c4156804509ea 0x45e2e884b3024e) (w 0x1fc408b87e7103d 0x36c402289e50a02 0x174415684b3024e 0x146c06b86ba808b)) (q (w 0x1c0c34883a90946 0xef43c587a10f02 0x1f24087827304ea 0x371469882850f9e) (w 0x174400e88bf0672 0x371c40440d78942 0x13d440f8781150a 0xab440f80d71396)))) (q (q (q (w 0x57c04240d78ba2 0x1d8c4be892f173e 0xef435f810f0f02 0x34c400e81df0f9e) (w 0x29f44f287f10c9a 0x35c17589af02ca 0x12cc6d885d1055a 0x91a087c87f0942)) (q (w 0x125456e862704c6 0x1a243a584a30dc2 0x16b43c08a750f4a 0xef41e1827904f6) (w 0x34c46e287cf0fa2 0x174415683ff0c9a 0x12840878835022f 0x221475b887f1b62))) (q (q (w 0x12cc32580450022 0x35c1268834808b 0x167c40485d1103e 0x21fc25088851b62) (w 0xab402285990022 0x36c408b40d78966 0x4443f84a1110a 0x12cc15680450b32)) (q (w 0x2a7450f87b2821f 0x43c41a81df04ca 0x20240088eb701ae 0x192c022859f0b32) (w 0x8e2022c2ad0966 0x35e44380650b8e 0x3ea049c2290125 0xd207dcaf507ea))))) (q (q (q (q (w 0x1cdc7f24095812a 0x120a087c56d0ad6 0x304448d41179aea 0x1f12091c91d1706) (w 0x2f3420984470fb2 0x22343258281060a 0x154c08a88ee824f 0x1a0c320413188d2)) (q (w 0x1bc75e41df8b3e 0x1be461284cd099e 0x133a037c03509ce 0x4c637484cd0262) (w 0x85e69c8a1d13b9 0x4ae1cb812b073d 0x26341488c0900ad 0x15da02bc3c3077a))) (q (q (w 0x150479c42298772 0x13341e58f80848f 0x38b4078424d8996 0x3e9403040f19522) (w 0x2c1461f4061897e 0x1efc3d28bb71a86 0xc6a156c7b71386 0x44415e42c58222)) (q (w 0x94c12b82070636 0xc8c1a5814284af 0x80c24a42c98636 0x33e56480cf089e) (w 0x80e6b98279054d 0x413a153c3671165 0x3722038c4fd00e2 0x1a5c36f42d792d2)))) (q (q (q (w 0xc7e2d98634861f 0x1c8a1abc26f06ed 0x44419143738956 0x1a2044c0890223) (w 0x11e4126407380e6 0xdd682e89da849b 0x4d609a8139173d 0x2d2187c30f0a79)) (q (w 0x1205ac14d010e 0x152c07c43778226 0xde627e824c81f3 0x7421c7c2750d21) (w 0xe6e333831b03ee 0x3a921d0c0751e25 0xcc619883cd077a 0x1abc62d86c700c1))) (q (q (w 0x26740a182b680c3 0xea6174837f0526 0x39478c8e670579 0x3962b4856d0ad6) (w 0x28e21ddcfbf0881 0xc0e0de8303204a 0xdce62a827506e5 0xae615c8d751a2d)) (q (w 0x31ca1e1c5f31b9d 0x1cc26643d185b2 0xf8e0e8824c80e7 0xfbe6ca8d6b0ae5) (w 0x1f6a1fac26f1a4d 0xfbc268415982b2 0x201a1f7c15900ba 0x22345488c0100ba)))))) (q (q (q (q (q (w 0xf24675440580ca 0x101220bcb8b15da 0x33a4600880701d2 0x142c5488065111a) (w 0x134c0d8874e880b 0x7941be83b70642 0x13fc2d5826d17fe 0x196c5898065111a)) (q (w 0xfba0d8c4171522 0x221c0d88bff076e 0x2a4420287d90f2e 0x142c01f8b13082e) (w 0xedc23741b1911a 0x12442d48bff0852 0x27c443861d1522 0x1f740ac87970f4a))) (q (q (w 0x194446803f0fb2 0x10120acc6671c7e 0x199c1a581590246 0x48e285803f0362) (w 0x1f6c0acca751e09 0x9b634081ac8363 0x197c0e58b1307dd 0x22346008b6b007e)) (q (w 0xfbe03c826d1522 0x87c1908353000d 0x3e41a486610ae6 0x1e41f781d10a96) (w 0x245443b43ef84da 0x146c1a984a703ca 0x79643f80d5000e 0x127427d8dc707e5)))) (q (q (q (w 0x79475e80ef091e 0x3e42b983b3076a 0x14b432e854b0a92 0x1e042a88065007e) (w 0x1f643cb87210fb6 0x2a4444683ef1802 0x1342077c07904da 0x7961d784cb0902)) (q (w 0x21fc4398b0f19d1 0x20221a9c0650966 0x1941dac8871d26 0xd4c04983ef903e) (w 0xd4e022888b007e 0x30e2cc80930185 0x21ca1dac3b5103d 0x340c04084058bca))) (q (q (w 0xd4c06183ef05de 0x19401f887f0966 0x6fa061c0451116 0x1e0453a87a50d46) (w 0x1f743f08043072a 0x1a745ff89310fb6 0xf6a021c4a1163e 0xe541398941080e)) (q (w 0x215c2ce877d15ce 0x157c75f849b1172 0x21942e280431522 0x223440f8885110e) (w 0xfc17781bd10fe 0x114432404380ca 0x30c43043539116 0xd6c040888d0156))))) (q (q (q (q (w 0x6bc5658d031b32 0x1a7c43f85690126 0x3c64273439585de 0x15c420bc56f07b7) (w 0xd6c0b48ee88857 0xa72216c2ef056e 0x223443f8dc70856 0xe54136869f0086)) (q (w 0x9a46ad429d86a6 0x31473082b31ca6 0x6ac1778503085a 0xa7431c888d007e) (w 0x1a7c54880430756 0xd4c0f0839504da 0x10dc20a8de0818b 0x38fc6718d5b092e))) (q (q (w 0x2212159c6670692 0x3ba43ed8a75133e 0x294415b819306b6 0xe54136888d05de) (w 0x2ac439442d86a6 0x272223c88d0883 0xacc6f080350876 0x38fc46c84150832)) (q (w 0x394c18e82691ab6 0x21fc223835b1aee 0x18e401f81ab05de 0x9b402183ab053a) (w 0x2040f083950d3e 0x3146de842d199a 0x338c6ad40c586a6 0x8946ad42698692)))) (q (q (q (w 0x9a48338667004a 0x31475f8ac30032 0x10c1d5829d0c72 0xfc0f0839504da) (w 0x1a7c17781ab06a6 0x15c42b786188087 0x30c0328f4c818b 0xfc021869f0ad2)) (q (w 0x39fa061c681111a 0x2c4c0a183211d7a 0x196c061809b018a 0x30e021869f0c86) (w 0x10c112c03f0769 0x18f4215429d80ca 0x311a159c29d0756 0x1b4c2fe83010b6e))) (q (q (w 0x1a7c06182b30cb2 0xaf465885c08187 0x1fc7a48315062e 0x198419a834b1206) (w 0x15bc062863d1e32 0x1a7c2b4842b0ae2 0x1f601f804300fa 0x15a403e85a50185)) (q (w 0xc8203ec043053a 0x30e2b785b70016 0x10c1f78d9300f9 0x5fc011407d807e) (w 0x8e402881b10c2 0xb2415a81fb0371 0x6e2062c0430d3e 0x240c15e85c104ae)))))))) (q (q (q (q (q (q (w 0x2e5c2a78315062e 0xeac7a48115118a 0x21cc0cb84dc82ff 0x19e44468a9110ca) (w 0xbfc43f82c90b76 0x5fc040852d00fa 0x15bc01f871d1292 0xeac34f80430ae2)) (q (w 0x191405589e4832f 0xd6c1bf82b1111a 0x65c040869f10fe 0x1c741d5894902fe) (w 0x10c2d2803f0d3e 0x11020bfc56f0ae2 0x26c062808106b6 0x5fc340863b111a))) (q (q (w 0x1f4021887f0ae2 0xb22062c5690d3e 0xaf434f817f8b76 0xedc3ab8972832f) (w 0x121c33984210fb6 0x2c2401a888d1522 0x65c1ad837d06fe 0x15c42b4803f0372)) (q (w 0x5c03e85eb0d3e 0x65e02180c502ca 0x65c12bc37b04ad 0x5a433941978d3e) (w 0xd6c1bf888d1522 0x5fc15e41698d3e 0x95c0dc819702d2 0x15c42b480430bd6)))) (q (q (q (w 0x22120bfc69f00fa 0x20415e81930552 0x2e4c43f88730bca 0x65e34f83e9111a) (w 0xdfc0b48b931119 0x15c4b94169832e 0x8c4048195103e 0x1d5c53a88851726)) (q (w 0x2a4433887db0fb2 0x1a7c1ad837f111a 0x8e021803f07fe 0x2e4c47b82910409) (w 0x207c4328809110a 0x8c1f4888d07fe 0x15a40bf816902ca 0xfc021887f018a))) (q (q (w 0xfc1f7869f00fa 0x21fa011c3530086 0x56c3774043880a 0x15e32580230d06) (w 0x17403ec56907dd 0x15c011868316d6 0x7e440f40578c96 0x1d8c65f8872818b)) (q (w 0x15c5a441658f9e 0x5a62b78f7c80af 0xfba0bfc5711801 0x15c445803f0ae2) (w 0x1941478122832f 0x29d42b8888b0046 0x120c0bf8b6b0fb6 0x27c72882ef1522))))) (q (q (q (q (w 0x3e443f888d032e 0x5bc01180571116 0x1ac413541238ada 0xd242f081f7045a) (w 0xfb406880ee82ff 0x940bf857303ca 0x394427d818f07c6 0x132a068c023007e)) (q (w 0x15cc1d7840f01de 0x5620cbc023007e 0x3ba442587db0bd6 0x419c6c0835b0626) (w 0x1b47c3820702b3 0x74426684cb16de 0x65c2b7817f0856 0x22340c785a50b26))) (q (q (w 0x48c0688023007e 0x5620bfc0571116 0x1334265806d1f0e 0x15bc0d5809f01a2) (w 0x2bb410e41598046 0x34444681590a92 0x5fc02b888b0246 0x3bc74641598046)) (q (w 0x5fc04f81590ae6 0x15c44580230246 0x7941a5895082b3 0x8c01f857301de) (w 0xfc0d5826881df 0x10dc231848e82ff 0x81c01a84d10bd6 0x333404e8f870086)))) (q (q (q (w 0x38fc0bf8d170102 0x18f427f8019111a 0x15bc1fd82ab0c72 0x222c09180d101de) (w 0x8c0ac84f100ae 0x1b469584d08087 0x34402190670cce 0x56427880ef0ade)) (q (w 0x8c02b888b0246 0x146c25388728087 0x35477487d90e42 0x7dc729832106b6) (w 0x10c296865d03a2 0x13c454880ef0556 0x21fc446802302b2 0x10e09180571116))) (q (q (w 0x70a02ec0e900b9 0x17403e40d189fe 0x222c0118043007e 0x2d041da404380ae) (w 0x10c032837f0366 0x5b40888b2c80af 0x1f683d8cb480bb 0x1ba403e891d014d)) (q (w 0x1746cc8b4105e2 0x10c136837f0046 0x44c2d0800480fb 0xaf40278b2d1b22) (w 0x10c1bf805700fa 0x4c431e81ac80fb 0xdfc4b882b705e2 0x29e021802304da)))))) (q (q (q (q (w 0xc8c6218b070cfd 0x33341d78e8281df 0x2e2a077c0ef1f7e 0x29c0778f19075e) (w 0x10c1bf802300fa 0x6e459c84b080fb 0x134427d817515da 0x287c3748131123a)) (q (w 0x9b41bf80d10ad2 0x8c021807d0ade 0x25c203ec07d0ae2 0x10c1bf8b4100ba) (w 0x29e090835880bb 0x26742d081150009 0x15c402b805d014e 0x10c01180f90b2a))) (q (q (w 0x15a4100405780fa 0x50c15e824f0372 0xdfc616899d022a 0x6e42b4828a80bb) (w 0x25c40a18323049e 0x17409080a71682 0x1f4021837f0b2a 0x15e021826d00ae)) (q (w 0x21ca02ec26d0085 0x19443e7876316a6 0x1f6192887f0a5a 0x78c0b985d102f5) (w 0x134426683b70c72 0x864192867900fa 0xc8c4ce80190c92 0x403404e8f87003a)))) (q (q (q (w 0x39442b781691f7e 0xadc04080230cca 0x10c1bf805705de 0x24202ec05d1116) (w 0xa2c0a180250226 0x6ac33282b700ba 0x10c1bf805705de 0x2f4202bc1910087)) (q (w 0x14b451d84d11d06 0x15dc7e38173076e 0x1df43e483250af2 0x8c4468ec90f12) (w 0x222c004801d1fd2 0x164a02ec04300f2 0x5bc2b98df9003e 0x26c02e835b056a))) (q (w 0x15c0218023001a 0x1f67ee828a80bb 0x14942968b771f8d 0x15ac787807d06b6) (w 0x24446805d0ada 0x10c03c888b003a 0x1f672a802280bb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,224854557343762),(2,981874339568910491),(3,981891931754954907),(4,2089179),(5,873801142919995547),(6,120410818961567),(8,136904634491092),(9,767586904140746863177292742709),(14,136903559979103),(15,1053970421346164936),(17,136903426269367),(22,68727597400120),(27,13020446739),(28,5679758057313661730065217503830024),(29,9187537012831584583833),(30,1878069770197835800),(31,139104932552885),(32,1121524965579645097),(33,136903828922551),(34,16711131221),(35,114861530230037354111369257),(36,4058747617011338649650),(37,106663500800149),(38,210015244501039),(39,1148518522038804630),(41,4612181473766201229371),(43,1121524962626560169),(46,75264266311117446166544567),(48,462804125310120418611111156828288617480210),(49,10182981076687983411221),(50,16712024175),(51,139651869827254),(52,959373384130699413),(53,77078208523943437877567657),(54,959373384130732181),(55,41875103967373530653951727714232942744),(56,959377233696596121),(57,626468692387845065625224626329),(60,139104932937947),(61,1333088032240467993),(62,1121514518004326583),(66,26297014565956549695709207),(68,65894058083342404176658583),(70,9408681746941068206234),(71,1396163716932083743),(73,1121523315238166697),(74,77077839584549568301686958),(75,631425591549626601575212580973),(79,1139547609352544425),(80,972895730703859909),(82,76773837048544656140517530),(83,1135028614817284268),(85,572007186294095894),(90,10330428913095131996180),(91,470968576149794289299374800117282030075922),(92,1121523315238051993),(93,9408979025202499076302),(96,130307833028780),(97,8744815140217403228317),(98,98967321813100),(99,1035923583082487973),(100,9372081033454177394872),(102,11437819095289929547798),(103,500955129596006371601219325608704522747941),(104,9187469457736387018905),(105,1121513417351569544),(107,9187532517476213784701),(111,4685968440714855055408),(112,9372081033455250874537),(113,968378385771700377),(114,1040449724174786743),(115,50778943193947233910710297),(116,1121523315103834265),(117,873801142920011931),(118,1058466873006915765),(120,628938225347540868999192871007),(121,140203705753751),(122,7748648029806010490158649606291481),(124,1139532216055324835),(125,1148544913002455223),(126,1121523315238412489),(128,77077802713590413867303084),(130,1441185969377509405),(132,13355929156956256428111),(133,77076031587438868806516886),(135,1040432681140420761),(139,64685353597632862594818200),(140,12684894363),(141,3357699267021869670425),(143,995364245246672952),(146,128654135631912),(147,76775976996923905248026677),(149,1441184869865881631),(150,1612349146651091011),(151,139650191917159),(152,623987674226953466868491780248),(153,3800398606792963579945),(154,1540278907021287455),(155,196819494035503),(157,129660762420795607546544150),(158,9298014799895232462997),(159,75263491484806059574755481),(160,1860056470931546191),(161,119857237680279),(169,75264155626139508274430105),(170,1040448624528916661),(173,1153058409308135593),(177,76171514087164975011668121),(178,1715989114295902230),(179,589330793994149886598936281258),(181,41376562260077937493347080601215369367),(187,2804202359321729925138),(190,16711999599),(198,55617339886213690209132638),(200,136904902926505),(202,1612349146650714147),(205,572013783833567273),(206,7261357677332248484955984614359058),(207,11363577188362450542617),(208,968391031363322009),(210,30830043577578349324943378),(216,1725005115483029614),(219,71939794188730202729193658),(221,202317522362413),(223,33618529976616565946794954813466438040424034918418),(224,1139539363350618269),(228,9335174015815238623358),(229,9445872497405590020283),(230,1121514516997644441),(231,215511728971806),(232,139103053717676),(233,1116976278525124663),(234,1121499673590669460),(235,563009331009085466),(237,8560118005452542083121),(238,139653681111143),(239,9372081033454244405417),(240,1121517817478733993),(244,264945465421637342525537853463),(247,54407897445161810799321142),(248,66527634530349),(249,8781713157803979694253),(250,227054654513205),(254,139653682085999),(255,77682892686577302802784439),(257,107605835413450544845873187),(260,1342130966160039973),(261,164382223220766),(262,14131169830849412792447),(263,9372081033454043078840),(266,1925222),(267,1441218405373247533),(272,9187523510826781974664),(273,743160466217926712),(274,9335174026259659554926),(275,1387225245946380440),(276,195720318099523),(279,199020128329802),(280,1148557009912398040),(281,233653469503535),(282,229253677752355),(284,8634112154477198688364),(286,32342123319915156093501458),(287,12483739711),(288,70428046532839212619825289),(290,13909326949726439276591),(291,9335110967620284145826),(292,574473698252265855907775398024),(293,9408915967108852539586),(294,8117540287063193387170),(300,369328158484635689),(301,1144052859253997654),(302,1121513418693976233),(303,792305202000310216574202265628),(318,71636234397104355530702997),(321,108211996414527100802474057),(322,1878069771338661941),(323,1040449723704975529),(324,6715029220730742579259),(325,8633932013241286017178),(326,127007888449685),(328,1878047777414782996),(329,846777347407585433),(331,1153060608600088764),(336,6936791018366443921556),(338,124834799207883084621340695),(339,1765453939111026734),(341,1153060608600088763),(342,113945723097181231442944056),(343,12544740843200365346836),(348,569516497928940579173858214038),(349,4058747597217511841828),(353,1396218151280508966),(354,8043636202882311872663),(359,569518312424335004261038211127),(360,544996034964021289),(361,819747501359702073),(363,8117540287063461896354),(365,544964695325745172),(370,115153652698023243884576793),(374,7158160952250988773529),(382,74961259975859206752632996),(383,119861130461267),(385,59487983319429220852914862117243117609),(388,959367338091905177),(391,2804103275731277250583),(392,6369414459848786694579663816376346),(399,36573806464479968958545975),(407,569517404623305290145739325593),(408,1032566828707278010917132582971),(409,1067474619869798548),(410,9445872506202018709708),(415,208915598319661),(416,563016479579480093),(418,112162871140533),(424,14094294374692823228526),(426,76473745605119028430807193),(427,115463853326510728799494191),(431,8670942609274681491604),(432,886468435086348482206123966519),(439,52174369245524134358627785199549923346),(440,846820507485345317393741307986),(441,1032473125813915479506268995614),(442,107598862440618887127408691),(443,981888633555632283),(444,8117526769665295270041),(451,631424683563845672661119426712),(452,1153058409308160169),(453,616563660916283001540808458392),(454,1121514519010992287),(455,1787965339506991138),(457,1153060608600088757),(461,76473266012291109381177531),(464,959370086871015577),(465,7969952814328316182681),(466,60149757574446778172859027705399836690),(467,15771623535),(468,77077064627628293817278617),(469,1153060608600146107),(470,13209309965285673336879),(472,9445872505102641086644),(474,128654941421678),(477,69822624275229980002369691),(479,136904903041135),(481,202317388144687),(486,227054654545955),(487,1720501513976012894),(488,1387175209240772653),(489,563010433741971497),(490,69825900961833),(491,66527701893168),(493,972895730032631970),(497,9335025395928023793826),(500,1148557009912447166),(502,65289853477496115269173400),(503,136904902607016),(504,15503384725),(505,195728774693032),(506,4685882870121233834037),(507,1878047777616207907),(508,8389042217),(510,126458200178887),(515,25636626479),(516,1121513418694000809),(517,26039132188),(518,15385706071992776499308),(519,75263602232841539679584408),(520,69826169520169),(521,27985420341),(523,1058464674117771426),(525,1139511323186798761),(526,1711436585126035515),(527,27506272408955606100492313),(529,1751961284318208030),(538,108310284820540),(543,210018935758958),(545,572013781216305193),(549,102266796187730),(550,15201238612561030520940),(552,1531271707766693965),(557,1712331),(560,210022425419838),(569,1892458),(574,195721459048525),(575,202317522362409),(577,7896035226495579611288),(578,572008835225935925),(581,9187437925391297478809),(582,7896044233144138448978),(589,195728774955208),(593,1657521482702315599),(594,229253879095315),(600,77076917053675704140742808),(603,216059135631419),(604,1531340434961039442),(609,127008358490202),(619,140754603008187),(624,1720444882751512635),(625,127007888679061),(628,229253677768739),(635,76775276029705239727095858),(642,64079857656638373778096279),(655,218259165700130),(656,1396218151281295447),(659,9371936899023775154271),(661,14094456488886111289396),(669,8670942609274144309401),(678,4464598513428252459064),(682,1396233544712765592),(690,3505286745255513014302),(691,210015244476447),(702,572007186294071346),(708,572007186294038550),(710,12080619561),(711,10921508419617182646280),(713,1121523864859762841),(714,138553297944749),(715,1148547110213738655),(718,981901280421969970),(734,36573806464479969159872534),(740,9187451444438664585364),(749,11476992165),(751,990909029701714068),(753,572013783632502857),(756,409875398806380585),(765,886398317388792801721483247634),(766,9445872505102507081916),(767,4685959440112938573865),(768,170980165738546),(770,1720571878760570959),(772,11437945196087818256511),(775,1035947775290556499),(776,77380587570806937269780660),(777,1148557009912389819),(778,195720250826797),(779,8154433775210545561748),(780,69521167601592367714730146),(781,8486322028005897003060),(785,1153058407294886057),(803,13221437476),(804,140203773485214),(809,100067638968377),(811,534855081420124569127595991093),(836,213859441066002),(837,3136315820689108410393),(838,216058464321554),(839,216059135492124),(840,218257487577106),(841,959370087005331609),(844,32342565983224481504968745),(847,136903896236219),(848,4685936896273862246438),(849,3547457),(850,27716632626),(851,1153058409308037273),(852,1540281106178498585),(853,213310356422684),(854,2878034374362090684444),(855,217708402933788),(857,52174044722018715848550963038495539234),(859,213860246470686),(860,1917037),(861,217708537167902),(862,28454830130),(863,28253503538),(865,1121525514597228757),(867,3252501),(869,572023679237087288),(870,8043744286525260759102),(871,3514649),(872,562984042308763689),(873,15906611389),(874,25502892157),(875,9187518997331549945908),(876,3514711),(882,161082882932754),(886,1720514711337222203),(890,14227824723),(891,3481897),(893,3186987),(898,3416379),(900,3416373),(901,3449141),(902,7527113854721228750996),(904,7969961813828573528213),(905,463903750927867945),(907,3449143),(910,9445854488502625173657),(911,3383611),(912,3416411),(913,27985068082),(915,990910129816936596),(918,486435494503718932),(919,9445854479156776444072),(920,1121514519011066004),(921,3252549),(923,873797844385079445),(924,343046002499774925358283172054743022501925),(925,3252551),(926,30830486416546752907984914),(927,3481929),(928,3187019),(929,3318097),(934,169328750534697),(937,626464460999888941689175761049),(938,544986138151632969),(939,3449173),(941,3514709),(945,3449175),(947,1121523315104096440),(951,32039412254177979615510556),(955,68723436593193),(957,37782916629923850497703956),(959,66527701696548),(960,3449189),(967,3481959),(971,3416427),(978,3481969),(980,1414164371814653978),(984,103366442524835),(985,15705358447),(986,65289853509024612403929224),(990,1720444882952609847),(998,1630362445917511754),(1027,8634040095783649132630),(1032,614087780394927324580592025752),(1061,1071985917353828522),(1095,109416420715180136038219818),(1100,846776245681070188),(1107,100066833408057),(1108,972894630655205529),(1110,544985588529823794),(1113,215509513912350),(1116,14228717637),(1117,136904701567177),(1122,139104127639708),(1125,1153058408100077721),(1126,23892107372),(1127,3383607),(1131,196819762864166),(1132,1139541013624758459),(1135,26297272802366881110859801),(1140,486438793239928882),(1145,1531305793096949842),(1147,98966247743509),(1149,544967994263379988),(1151,23892369444),(1152,140201558532283),(1158,3383659),(1160,1630371791967707210),(1161,103366240927781),(1162,199018987479082),(1163,1148521271623278765),(1165,136903627808918),(1166,1121517267924459668),(1168,3383655),(1170,210015244501051),(1171,1121523315238314134),(1172,1121496924677259414),(1173,4464382312605236477972),(1174,1040449725718405270),(1175,1540287703517159503),(1178,13209409044479287640143),(1179,8120729636),(1180,66525017341988),(1181,1612349146651025481),(1184,3383679),(1185,25703686200),(1186,69827109437495),(1187,572023680042254392),(1190,3416405),(1191,486439342995816521),(1193,1040432131384615062),(1194,4464526444837890097172),(1195,544968543952085028),(1199,1153058408234655928),(1200,1121523864994226360),(1201,1396148323769294870),(1202,3416445),(1210,544996034964029478),(1212,1139515171880214682),(1213,1860056470931521615),(1214,23891779620),(1215,210015244378174),(1216,1121515067961417897),(1218,3449209),(1219,990910679573176521),(1222,3416421),(1224,176475576115241),(1226,968380583385440407),(1228,3137657),(1231,196821105041446),(1232,196821105041478),(1238,8080547707078648873122),(1242,1058463023038374052),(1245,25502392380),(1246,25502392379),(1249,3383639),(1251,210015244501047),(1256,9445854488502490955929),(1258,544986138151632964),(1260,3121273),(1262,8121057316),(1265,1396215952123084838),(1270,32342123319906909152313362),(1272,68727597793372),(1273,128658296529007),(1275,4612172439626495467540),(1278,12618036868861838114889),(1280,103366643761215),(1281,8121057348),(1282,195720318197833),(1283,25569148978),(1286,1387175209643450404),(1287,1441184320042999840),(1288,1720444883825385527),(1293,96725429042773705840017453),(1295,9187537021075908370600),(1296,23891632196),(1302,195720318197837),(1307,195720318132297),(1308,1612358492768493606),(1311,1396148323836420118),(1314,1148549312391143611),(1319,1153058409375244457),(1321,17181958255),(1322,210015244607582),(1323,1531274456680013892),(1324,140754467790941),(1326,202317522370601),(1327,4464535452037144838166),(1330,4464575988282216300617),(1332,1333096278779019272),(1336,1612349146650828835),(1338,3449191),(1340,4058747612061388652585),(1344,1153058408234393753),(1345,1076489516310028442),(1349,140754602672239),(1350,1387141674270367780),(1351,196819762864198),(1352,139652608213087),(1354,563016481123303480),(1356,4686036005155095937084),(1361,68727597662264),(1363,12617996334815924117529),(1366,23892369516),(1368,12214247475),(1372,210015244632123),(1374,572013783833690174),(1375,126457663258823),(1384,127008023158985),(1385,17047568495),(1390,202317387923497),(1391,140204713124078),(1392,23891124260),(1396,128656686538949),(1398,13691846853),(1400,116558635663509),(1401,102266796671027),(1402,140201558532279),(1403,9335020892327054221465),(1404,129202952257684),(1409,112712626946228),(1413,990910129817362633),(1414,9445872488058130366619),(1417,15906717853),(1418,11585127268431583174682),(1420,563010433809088560),(1424,140203505017022),(1426,1053958869560975444),(1431,495455339551318057),(1433,128657088421972),(1434,1540300897656692806),(1436,138552223965364),(1437,1058450378654703789),(1438,11437373172956055117849),(1441,572017633063845929),(1442,210018935758942),(1445,572023679438250040),(1449,1540282755714834454),(1451,1531273906789957709),(1452,45083936596009),(1455,229253677801525),(1456,66525956890677),(1457,1153058407294886041),(1460,27505866598602031528951835),(1461,1153058408100192409),(1463,98966449619093),(1465,176480139984955),(1468,202317522141225),(1469,1441218405373280297),(1470,990910129817288857),(1471,229254281846834),(1472,118761685704857),(1473,118211795673241),(1474,1657384043681734697),(1477,1121517267924459716),(1478,213860716535842),(1481,15436079215),(1485,11363577186163293044765),(1492,1040449723100807318),(1500,481941790480973874),(1501,1035948325047058552),(1507,1540282755446284355),(1508,1058466323251028140),(1509,128654940938292),(1510,139650057699387),(1515,8560262139884420497544),(1516,1441221703706779689),(1520,196823789592679),(1521,229254282010674),(1522,1540282755446251587),(1525,13624737989),(1526,990910679573160136),(1527,2287666511907509387305),(1529,7017946483097062294205434597572642),(1530,2988723862498156314652),(1531,210015244607550),(1538,1896075923175432265),(1540,23891189805),(1544,810733705035440277),(1545,12765570287955625025562),(1547,1720444883556851791),(1549,1540278906216013846),(1554,100065961246871),(1555,140203236384958),(1557,1459212463790161989),(1565,8744810636617775857818),(1566,1342104577746755623),(1568,12544200348022960726045),(1569,104466155413658),(1570,1053958868487168084),(1577,139101912670389),(1578,31133049908326391303356434),(1581,3136257265096450080786),(1582,140754603040951),(1586,1333096278779019300),(1588,1153058408234295449),(1589,13208364209365334958149),(1594,68727597793340),(1598,1531274456948449300),(1600,1396185707164639270),(1602,856711333598510710317392740415),(1605,544983389372465174),(1606,12080046131),(1608,1121523315305283753),(1611,1144045709810909342),(1617,1139513522209980564),(1620,11363464596172608692259),(1626,140203705983159),(1628,210015244001311),(1630,1720444882751512638),(1631,1540300897656692758),(1632,195717969240100),(1635,1148536114761744543),(1637,1720444883825287255),(1641,1387139475112747028),(1644,1720444884026581023),(1645,9187325324954648723604),(1648,129206911934613),(1650,8120844338),(1652,1720444884026613847),(1653,130305551278274),(1655,995399983804268701),(1656,351322555665334300),(1662,140203236221103),(1664,66527634686008),(1665,1040432681274646678),(1666,195721458982985),(1667,1153060608600146101),(1671,1121523315305259177),(1676,1950092727538876464),(1678,1139515171880214698),(1680,23576045938032805247467550),(1688,8389361732),(1689,1697978020294991980),(1690,195721459228708),(1694,8121049124),(1696,210015244607547),(1697,202317388046415),(1698,210015244574767),(1706,11363757330148522106900),(1713,94569275646117),(1720,23019012146),(1721,195720317820963),(1724,959370086870974617),(1725,103912238424172),(1726,1121523314298626201),(1727,1139540462862295221),(1734,959366237774971033),(1739,968374537346662553),(1740,1148520721666203814),(1741,126457461932231),(1758,136902687924377),(1761,8633923006041897058458),(1764,8117540287062723698850),(1768,13221470300),(1771,13208841652501574672487),(1775,1396215952123617302),(1782,27985420347),(1787,140203236245679),(1788,963877533245440151),(1789,119860459299015),(1790,9445872505651323117724),(1791,14497276099),(1793,986405430141468826),(1801,1153058408100339881),(1803,1135028614817333413),(1805,126456052383783),(1806,130306423758996),(1808,98967321255991),(1810,1387141674135920659),(1811,103915929772194),(1814,121510733455532),(1819,1139532216055341243),(1823,139101912670395),(1826,846777897163497635),(1828,1153060608667197621),(1830,100065759666233),(1832,1121513418693992617),(1833,1139539911093215405),(1836,1396242340805787816),(1839,855784546662473897),(1840,8560118008201522495624),(1844,563010433809080361),(1845,1040435979809628329),(1846,22971509232241996432949276),(1849,1040449725718405303),(1851,8523364145387923792055),(1860,118211795869897),(1864,196270208409641),(1867,1878051627853299780),(1870,968391031027835033),(1872,990910129817165977),(1874,15238762551872810606626),(1876,102815747006615),(1883,17047716070),(1886,103366643802266),(1887,1121514518205628585),(1890,1720501510016426046),(1897,1144052859253719092),(1907,1148546563276521631),(1908,210022156984382),(1911,206720401080441),(1912,16913350765),(1915,1144052860529082552),(1916,824258248953856148),(1917,563010433741979696),(1920,1053944575909773375),(1922,1612415124798767214),(1927,986394983572717723),(1929,846776247090618516),(1930,9150639005131887558712),(1932,968380584794800279),(1933,959373385405841557),(1956,873787398487720084),(1964,139650460450984),(1969,66527701794872),(1983,1058463023441027221),(1985,23891517517),(1987,106663500767381),(1988,229260388876347),(1994,12483289151),(1996,74960116246193741512245396),(2000,226511610380409),(2004,196828286730278),(2009,102266661970002),(2012,846777347407683748),(2013,210019204194414),(2017,1657393389731930160),(2018,900822188578897983),(2019,208922913775708),(2026,113811936993429),(2029,108205576281092440699232308),(2036,15704498285),(2037,129207382007995),(2040,1144040764022153429),(2045,74961518347386872703516853),(2049,208919289897068),(2051,1720501513707577438),(2054,873798943896707223),(2058,92369178271801),(2060,3431499767861029085228),(2067,1612358492499927119),(2068,1153060607593382069),(2071,990909029634605204),(2074,1414215499306721333),(2075,12483723315),(2076,963872586918969395),(2078,36573142359167619555549221),(2079,1139539910891774106),(2080,954852741670437013),(2084,752167665607172152),(2086,1022564164927593287154443501596),(2087,990909029500231833),(2091,810731503931039768),(2092,11437526295343385714710),(2095,22971509263769393049149468),(2099,1139539913106489500),(2102,4464377809005609107476),(2104,9408893446362339197102),(2109,131407344877727),(2111,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258403e858b003d 0x83c021802300ba 0x10c03c80230012 0x3fa402b80c4803f) (w 0x1e4445801f05d6 0x15a47f8401f8086 0x10c004801f1fd6 0xbec107401f8046)) (q (w 0x13944ca8d9b03be 0x19c400e84f11236 0x19440f987c91282 0x3af42b483250da6) (w 0x7c2968e2d0ade 0x22342b882471116 0xe4464b85250012 0x34004835b003e))) (q (q (w 0xd1421e8e028047 0xe4401182510642 0x3600f8009001a 0xd1422f845d09a1) (w 0x325a011c5bf0642 0x38741a240438c92 0x336a02bc3210b82 0x10c02b81f70626)) (q (w 0x3dfc7a481470046 0x8e2b7801f0ae2 0x1b3202bc4f10b91 0xe340a38af900d2) (w 0x341ad801f0086 0x29c052405d8046 0x3447a48595028e 0x1ba03ec01f00d2)))) (q (q (q (w 0x1f436684f1071a 0x19c011800d06b6 0x23642e0406f803e 0x170203ec2511d7a) (w 0x1b446290670626 0x1f401a814715f2 0x19c037903f03a2 0xaaa02ec05d003e)) (q (w 0x344366407d8d02 0x26e74487308123 0x2a427f8dd10745 0x26e4458f490136) (w 0x3e1c034891b0d99 0x1b0c36640698136 0x1f4034852d01a2 0x1741c18381006a))) (q (q (w 0x8c006835b003e 0x2ce46fd84e480bb 0x16fc1908023001a 0x2e2a04dc4f100ba) (w 0xaac71f865d08ba 0x1742df83210136 0xaac32e80908137 0x14b4048409d803e)) (q (w 0x2ce41c1844500d2 0xc8404d809d00de 0xd6c00f805d0b7e 0x15c42b78023001a) (w 0x3b4c1fa825a801b 0x240475b4023911a 0x13ec425405d8ad2 0x1702034c4cd09a2))))) (q (q (q (q (w 0x1742a984371c3a 0x10c034800b1e1e 0x15bc025801f028a 0x17600683190ae2) (w 0x23142a4806702cd 0x10c034805d00fa 0x15c4787804b0016 0x3418c81450ade)) (q (w 0x154c034400d803e 0x33bc006802b1ca6 0x1702021c00d00d2 0x10c02ec46d08be) (w 0x12c191404380d2 0x15c402180678ade 0x15bc4d64043801a 0x342b8804300d3))) (q (q (w 0x1be0fb8bc88087 0x118c03ec3fb091d 0x16fc26684d109f6 0x15c0fd80eb006a) (w 0x10c0fb800b0056 0x15c42b4856f0096 0x133c27d807c8123 0x15c048846908ca)) (q (w 0x12c075802b006a 0x15bc0fd81f70016 0x10c2b885690b7e 0x2467bf813c80fb) (w 0x7dc0e8807d0ade 0x137204dc043001a 0x194204ec4a71ae2 0x20433f888d02ca)))) (q (q (q (w 0x222c04d8f4900ae 0x14b409081d10056 0x10c037887f03ee 0xc7419285710ade) (w 0x21ca04dc00d00fa 0x223400f88350b12 0x1bc43f80810cfe 0x1be278800d0086)) (q (w 0x1f403780911e91 0x1be00685710ade 0x2234293820d200d 0x13c4037803f07d2) (w 0x10c00f85690b7e 0x15bc04d80d100fa 0xd2037c00d0ae2 0x7ec0ab848f0292))) (q (q (w 0x2bb4231807d0b7e 0x13347c3806d0996 0x1bc126838b07f6 0x15bc068804303ee) (w 0x15c42b4801f0136 0x1a42a94035801a 0xd240fb80290ae2 0x2472021c00d1676)) (q (w 0x340fb804300ce 0x15bc02540438ae2 0x10c01580571506 0x10e2b88035001a) (w 0x10c2b7800b1505 0x10e01a800d0ae2 0x15e01a800d1505 0x8e44683690045)))))) (q (q (q (q (q (w 0xb3c124819b1011 0x8c155863d0c72 0x15a42f588351c4e 0x342dd831b003e) (w 0x1924548887f111a 0x10c787803501d6 0x12c26684fb0032 0x15c42b780d100ae)) (q (w 0x8c01f8eb68047 0x15bc07586490ad2 0x8e01a857100ae 0x222a025ce3f0aa5) (w 0x2a4402585491532 0x8c2968325111a 0x3ac2dd86490636 0x15c2b7800b1e1e))) (q (q (w 0xd42f5800d0ae2 0x30c462400b8086 0x2022006c57111b2 0x8e17f883504b2) (w 0x19ea01ac57f09ed 0x2b7c3408043948a 0x2c34f8a910097 0x1984192802280af)) (q (w 0x20d413780350d02 0x1e2c2ba8e968047 0x9947ed8b2f0576 0xc4c02e40358ffa) (w 0xcd401a85eb1516 0x223434083ab0cc2 0x15fc011881b0c36 0x3401f801f106a)))) (q (q (q (w 0x8e005869f05fe 0x85201ac03f103d 0x121440f40238046 0x1a7c17f801f106a) (w 0x7841d58681111a 0x15c005803f0046 0xe5c2cd81da8047 0x13dc17c819302e6)) (q (w 0x278c1378a8d0582 0x1c2c1b4881f0c12 0x1f8435187db0e2e 0x1764468835138e) (w 0x38841cb82651011 0x271c3f086a300ba 0xc94340888d06d2 0x8c29686670756))) (q (q (w 0x1a7c00f883500ae 0x8e006803f0016 0xb0450d830f0731 0x377c0cf853304de) (w 0x1c5c3518865103e 0xda43ed87e10e16 0x1761d3866e80af 0x1124446836900ae)) (q (w 0xeac1928e3f0d02 0x7c41a852d0cce 0xfc005869f10fe 0x2e6c12f4057801a) (w 0x1f6c3f0870b0d46 0x38fc22483a70cde 0x157c2ae8865064a 0xfc40f82c104de))))) (q (q (q (q (w 0x2c34f887f06d2 0x852033c01f106a 0x199c0f088090886 0x7c41a881f00ce) (w 0x19e006803f0016 0x19e033804b1119 0x401a021c0430ced 0x2046ef40698ad2)) (q (w 0x1c5c00f807f1e92 0x1be27c84e680db 0x1b406a8c1310c9 0x1c843ed869f10fe) (w 0x2654037406d8fb2 0x1bc036900680df 0xfc1a5856f0ad2 0x223400f80570ae2))) (q (q (w 0x19c00580230096 0x1284009860e8047 0x15a430d826f0d7e 0x1a43ed871710fe) (w 0x19c011866703c2 0x7c41a800d007e 0x2c34f804b111a 0x1140058864801b)) (q (w 0x1822005c00d1116 0x377c6de8081124e 0x1f6c3c087170936 0x19401f83690cde) (w 0x222c00f88350016 0x364468865008a 0x1e04006800b07e5 0x2194022888b007e)))) (q (q (q (w 0x1941b4866f0fb6 0x7c41a888d0016 0x2194022888b0c26 0xd6c33d8a90801b) (w 0x9bc04586cd013a 0x20d440f88730fe2 0x27c074887f003e 0x4e0058079001a)) (q (w 0x19403c820d06a1 0x7c340888d0016 0x34074809f0026 0x21cc25386be8027) (w 0x3fa480187cf04de 0x4c445800b10fe 0x10440f801f106a 0x1446aa40238016))) (q (q (w 0x1f3c385881f0e62 0x20d407e8fe92006 0x3a400f86530016 0x3401180131116) (w 0x293c33486828027 0x8e009803f0b36 0x1fc432782cb05c9 0x5540c9832510e6)) (q (w 0x8c4468cfd1cc2 0x13c47f48019003a 0x343c17a825d1116 0x3a42cd8013007e) (w 0x34005801f106a 0x7455388728027 0x10627187308047 0x3f0c3d187630046))))))) (q (q (q (q (q (q (w 0x1fc4004887f106a 0x27b4488402382a6 0x1af4274879704f6 0xcf419d87a10f4a) (w 0x21cc58c8a5d094e 0x171c13280231176 0x3441a88871012 0x21fc445801f0026)) (q (w 0xfc00580650012 0x171c1b48b42801b 0x223403288871012 0x4c0058835001a) (w 0x3601f888b003e 0x19400680130769 0x195c40f400d8016 0x7c44684f1106a))) (q (q (w 0x11401a888a8027 0x1c8c3ec8a108047 0x1284446802304de 0x7c41a869f10fe) (w 0x128434587f08047 0x198c192881f10fe 0x20d4011868118d2 0x78401f869f003e)) (q (w 0x3444280451116 0xd6432800b110e 0x3a246de89010261 0x1cc401a809f09e2) (w 0xce4009877b00a2 0x9bc1408fe90582 0x27c445801f106a 0x4e0058191006a)))) (q (q (q (w 0x18742968c6b1a61 0x1e840b1838b10ae 0x207c20689810f16 0x3fa4278801f110a) (w 0x3401a809f1116 0x4e00580650026 0x34005801f01ad 0x89444540358026)) (q (w 0x2c0328013006a 0x19a454884848027 0x129c009801f106a 0x2f2c005807910fe) (w 0x221201ac03f0016 0x7c11c404b801a 0x15e006800b00ca 0x129c1378a790249))) (q (q (w 0xfc43f88071796 0x20d402b8ef100f2 0x194025801f0026 0x1a0470940578016) (w 0x12401a885b111a 0x12c00985c510ee 0x15c0c8887f00ca 0x2f2c00f883504de)) (q (w 0xd60058ef1007e 0x29c4033c20b03d9 0xf842d581bb011e 0x1e8c38a878b0466) (w 0x1c8c35e8bb90f32 0x221c40f826f0d7e 0x7c41a8305007e 0x129c025803500ca))))) (q (q (q (q (w 0x2c02b819110fe 0x9bc25180ce80d3 0x1afc3d285790aee 0x1f443c08a75180a) (w 0x1b625390030f9e 0x270c1b884ff02c5 0x74036825d089a 0x20d425380691116)) (q (w 0x194006801f0026 0x15c0c8803510fe 0x4c439804b0016 0x1252034c865006b) (w 0x235c61e87010e86 0x1e2c48a861d0376 0x1afc39187990f46 0x38fc2248c8d11d2))) (q (q (w 0x2ec34084710bfa 0x7c41a83050046 0x21fc00982ff001a 0x19401a869f007e) (w 0x2c03480451116 0x8c00588868047 0x9bc34084f68047 0x8c2e18bcb0cbe)) (q (w 0x222c01f81e10096 0x1a7c02b8069008a 0x4c0058835006a 0x1a62005c00d003e) (w 0x361518887047e 0x6ec18683d916d1 0x1e9438f8a71151e 0x1f3c3e887c914ea)))) (q (q (q (w 0x9dc029841d0926 0x4e2e3832d06ba 0x4c29684351715 0x211c445832d110e) (w 0x194004887f0016 0x27c2d282308027 0x21cc42b84f10026 0x1324670840e8027)) (q (w 0x13c401d838b0e62 0x4e151801310e6 0x207a00fc00b0c21 0x21fc43988090bd2) (w 0x8e00588470012 0x211c4458a071379 0x21fc253800b206e 0x1c7201ac8730012))) (q (q (w 0x207a01dc6810afe 0x211c40489d10e9a 0xfe340857f0016 0x22e42bb8a5914ad) (w 0xfc4658dbd10ca 0x21cc4c6894d0e12 0x294c782403f8d02 0xec72c404b9b7a)) (q (w 0xfc38a878b0096 0x1fc42bf800b0d02 0x2c6f688468077 0x75470b8240807f) (w 0x34c03a83090036 0x6e2c984ff0016 0x2e0c00e8035024d 0x1c5472c801b103e)))))) (q (q (q (q (q (w 0x15fc0058847007e 0x222c022886509fe 0x2e0c43940358fe2 0x1ea40eb823f03de) (w 0x207c604817916d2 0x1f2438f800910fe 0x15dc1dc8d0512fa 0x211c4de87cf0f02)) (q (w 0x174407488850016 0x1144328dbd10ae 0x1e042bb83b71152 0x3bdc4de85d10f9e) (w 0x13fc005884705f2 0x1fc4445804510ca 0x35f400d813e807f 0x6c3bb881e8037))) (q (q (w 0xfc4048035110a 0x211c445804510ca 0x2f3200dc7f10016 0x2c4238b6b0d02) (w 0xc9c81b8bee806b 0x207c16a800b108e 0xd401fc23f1012 0xd600587f10036)) (q (w 0x12e5ec85f516e5 0xd42458d7d06a9 0x4ea01ac01b0fe2 0x2fcc62a876f0296) (w 0x114c2ea808116d2 0x4b40ca902704fe 0x37c2ff8abd031a 0x2a4453a86bf0e42)))) (q (q (q (w 0x1f6c3ec87df10e6 0x2ae420883d5039a 0x223409783630bea 0xbdc13289d10d02) (w 0x6c40488850fe2 0x21fc250800b108e 0x14e01a88650022 0x79c0f585332099)) (q (w 0x16a42d58a57085e 0x314c486875b0892 0x17f43be87850b8a 0x126c44388731172) (w 0x1a042b48a8100ca 0x2c423800910fe 0x14c6be803510ca 0x11ca02bc01b0fe2))) (q (q (w 0x2024034c3630822 0x211c02b888d00a6 0x2c7ac40538016 0x2d8c2ce405780a6) (w 0x170c00590370fe2 0x15c3408009003e 0xfc02980350036 0x20d200fc00b00a6)) (q (w 0x1afc13b9037039a 0x12845c98ab90fb6 0x2194340887f111a 0x2e404f8c690022) (w 0x6c3f8800b108e 0x6c47744035803e 0xec44683631726 0x36f40058847110a))))) (q (q (q (q (w 0xd400d87f1003e 0x1e042b4849a806b 0x7c6de803501d2 0x5f455c403b8fe2) (w 0x1a04446803b0fb6 0x6c00f80350d4e 0x6e00588470fe2 0xbbc05580811a05)) (q (w 0x21fc3ed87170a42 0x2b42b4807908c2 0x2c42383630036 0x207a00fc873111a) (w 0x24943ec841301c2 0x223400f888b003a 0x88200fc00b108e 0x662cd806b0032))) (q (q (w 0x6c056800b091a 0x21cc004887f094e 0xd6445801d003e 0x37442b8c1b06dd) (w 0xc2c1868e1303d6 0x155c38286d910ca 0x1c6c193811b11be 0x207c246808b0e2a)) (q (w 0x20d411f8521206e 0xd4340801902b6 0x21fc2b484a7110e 0x2c423801f0012) (w 0x66439801b015a 0x9dc11f841f10e5 0x21fc00d88350596 0x7e00588470012)))) (q (q (q (w 0x1f6c00f8ee91119 0x2c11f85210e2e 0x64439801b015a 0x2045f08928806b) (w 0x215c72882270156 0x21cc00d80ad0bc6 0x29d43858035110a 0x22341b18ee90fb6)) (q (w 0xee00c800b108e 0x21fc5dd8e511e09 0x2e4c01a862d0076 0xd8c77487db14ea) (w 0x640058847111a 0x27f46f687608077 0x744328e5110ae 0x21cc0058847008a))) (q (q (w 0x137c21781e8803b 0x1e5c36c89150f9a 0x170c238878b0f22 0xefc44380bb1e0a) (w 0x2c42383931c92 0x1a04004887f094e 0x21cc442885707ba 0x40dc5298048807f)) (q (w 0x191442b8503007e 0x222c34086230c86 0x2443f84a7003a 0x2c01a82ef0076) (w 0x64442801b015a 0x2bc4b1401990e6 0x6c2e88a0f13ee 0x1c541778835057e)))))))) (q (q (q (q (q (q (q (w 0xbd440f84130e52 0x2c5200ec00b108e 0x1ef407a81f50a2a 0x40dc1778835111a) (w 0x2504423881f064e 0x89c383871f119e 0x6400e888b013e 0x6c05682f50016)) (q (w 0x72425082ae806b 0xd4334800910fe 0x89c47b870f0eb6 0x74445809f10ca) (w 0x6c056800b05ea 0x3174144401d8032 0x171432f88870a5a 0x1a0400588470b86))) (q (q (w 0x72442b809f10ca 0x8f43e640358cd2 0x243444380650b56 0x16c296877d1a0e) (w 0x253c2bb88f700aa 0x22e444280350e5a 0x724432838910ae 0x19a4056809f0d02)) (q (w 0x2c423800910fe 0x25f41db8738806b 0x20d43e787810aee 0x221404b80130c9e) (w 0x219427884091922 0x211c4458045065a 0x135400d80ad0016 0x4e004801d0032)))) (q (q (q (w 0x4c04f86f50069 0x21fc00e80190036 0x27c06440138012 0x267c13f81be806b) (w 0x1afc3d286a30972 0x1f843c0875714ea 0x2ae425087db0fba 0x22140088b9310fe)) (q (w 0x46432800b108e 0x1c8c3ec85690dd9 0x20d4005884704ee 0xd475f80110126) (w 0x4c44681bd003a 0x15a403c403b8032 0x4401d84a110fe 0x2194022888b1d7e))) (q (q (w 0x74009888d006a 0x222a008c1bd0032 0xd8c208401387f2 0x2c4238681111a) (w 0xcb477d4019910e 0x221c03280191116 0x2c42386430ad2 0x66008880904ca)) (q (w 0x2234439868112bd 0x21fc2ce8ab9094e 0x222c3cf80791282 0x1942e28e6914ba) (w 0x18a40058847110e 0x202400c85990ad2 0x1941e940198022 0x760058847110e))))) (q (q (q (q (w 0x20d400e8a1f0b19 0x1a04445832d0e26 0x1284439886512be 0x211c004887f094e) (w 0x221400888090016 0x53445940358032 0x66423a8453096e 0x29743128397073a)) (q (w 0x1e9435185830b0a 0x1f6c3ee87e114ea 0x22341b18b931572 0x2c4238265006a) (w 0x6c008880905be 0x5aa00cc019110a 0x346201ac929070e 0x17f41ad8787064a))) (q (q (w 0x242b4867b0936 0x222c340864509ea 0x13d42d28865008a 0x1914321801b05be) (w 0x11444582650d02 0xee008880910ca 0x207c15c81170a09 0x140c2cc801f16b2)) (q (w 0x1a0432186450076 0x2b443280451116 0x6400888090036 0x7a01dc00b108e) (w 0xfe00886810e5e 0x4cc41a8a1f0039 0x2d6440f803f1116 0x6c008880905be)))) (q (q (q (w 0xec00588470032 0x39c41a4019910a 0x211c1da85c5006a 0x19444380ad0016) (w 0x4400d88730ad2 0x1d3436b40358032 0x1484404800b108e 0x1bcc3788709119e)) (q (w 0x3c01a819314d2 0x21cc00c876710ae 0x202416f80ad0016 0x3e01d801b0022) (w 0x207c11f8569143d 0xcb41fc86d1003a 0x3c4af86811116 0xb7c00588470076))) (q (q (w 0x3e00d80111012 0x20240058069108d 0x3c44680110033 0x11d40a686b6803b) (w 0x18941ce81050816 0x1e9435189a114ba 0x1f6c3ee87e114ea 0xf545c982651572)) (q (w 0x202416f801d110a 0x22341b1801b0022 0x3e0058847001e 0x644428e1b0d41) (w 0x44404801b05be 0x3c175883504ee 0x126a00cc00b108e 0x20242b488871d22)))))) (q (q (q (q (q (w 0x1040be80111176 0x14b463e401d9176 0x2cc1c9866310ca 0x222c2c7839d0d02) (w 0xcb44a686f70e56 0x1c5438c8717064a 0x221472c800d0e26 0x2234004887f003a)) (q (w 0x99400d82df0032 0x9dc11f80111012 0x211c00782eb106a 0x2c841f7400d8016) (w 0x2b400682fb01f6 0x6600780110036 0x64446899117b1 0x207c404800b108e))) (q (q (w 0xfba00cc011001a 0x12c446868118ba 0x2c423881f110a 0x2b400682fb1012) (w 0x6400780110036 0x207c00888090026 0x44011800d801a 0x440058847179a)) (q (w 0x223402e84608023 0x148438b87db047e 0x6c056800d10e6 0x3c00882eb0016) (w 0xbac006801e8017 0x2e005800f0022 0x2222006c00910fd 0xd1470b400f8016)))) (q (q (q (w 0x11a41d08d8d15ee 0xafc82440119d3a 0x17ac44e82b7057a 0x4dc2fd40138016) (w 0xc6c1bb83228033 0x940a1401b9d52 0x32d200ec28b0402 0x5bc0dc801f8b22)) (q (w 0x224a011c37f057a 0x18c400740138026 0x3fa480187cf130a 0x6bc15f8cb50026) (w 0xdfc15b82e7057a 0x7416240138046 0x5c400d401d8516 0x241bf8013003a))) (q (q (w 0x2241298cb48027 0x4c019837f0012 0x15cc08980068037 0x93c0da831b0646) (w 0xbc00d82bd009e 0x4e1bf80090026 0x20ea00dc00b0d0d 0x760058e4d03a6)) (q (w 0x3302011c3dd063d 0xd637d86890412 0x3722008c0111d41 0x134201dcf1b0c2e) (w 0x15a455f403f91fe 0x11600585a28083 0x1422024c00b1049 0x2c43c404b8016))))) (q (q (q (q (w 0x14e0058506809f 0xbf202bc00b0d09 0x2c78a405d8016 0x1a60058ffa80cb) (w 0x3e62035c00b1021 0x2c181406d8016 0x1be16c881e8017 0x2c2a03cc52310fd)) (q (w 0xa4386407d8a92 0x1fe174832e8053 0xea2044c2cb0169 0xb1c1ab40098012) (w 0x23e49082a48117 0x21fa048c43d10fd 0x10e443f40938a8a 0x26e2a0887e812f))) (q (q (w 0x21fa04ec54710fd 0x14fc43f409f8a86 0x29e787887e814b 0x21fa054c52510fd) (w 0x142c07b40ab8a52 0x2d628584448167 0x12003c50b000d 0x95407140058a16)) (q (w 0x129c01140b99b2e 0xf8c2f0839a8047 0x13bc2b889011c7e 0x25205dce8900fa) (w 0x256613867f1bee 0xba48068d03021d 0x1ae2061c56d0ad6 0x1cdc15040c58ad2)))) (q (q (q (w 0x12c0db810100fe 0x13b427383eb0912 0x32d42b8856f1e32 0x6e2025c67f15ea) (w 0x28c15b82e70ae2 0x12c3248675198e 0x94080404b98ba 0xdfc33a84890166)) (q (w 0x42c276814515ea 0x15c47bf8f191e92 0x3462e804b0ade 0x1fe2e186b90097) (w 0x326778801b18b9 0x1fe062807f103d 0x2cc33382951e91 0x170405a802708be))) (q (q (w 0x186415e824f1a3a 0x18342b8856f1e32 0x397c0178033001a 0x15462d4027870a) (w 0x32401386b8805f 0x3142e1881f00fe 0x15617187f08067 0x261a03fc51f0d5d)) (q (w 0x3f5405440b589fa 0xb9c2ed40c595d2 0x25e4578829b053e 0x1e2064c3471a3a) (w 0x29c05540cf8852 0x19e11d806681a3 0x13b204ac0fb0129 0xf3475240d39e32))))))) (q (q (q (q (q (q (w 0x37606a832081af 0x37e02782dd0fdd 0x3c6a070c09100f1 0x180c21840e79c8a) (w 0x2a2074c5af0b56 0x198c1158079161a 0x47433340eb8cbe 0x3be01581d1099a)) (q (w 0xf9c1f680150f69 0x69c13381d881eb 0x540d080bf030a 0x3d42738c111f0e) (w 0xedc0324015804a 0x6840028427011a 0x304447d8099017a 0x144006881f00de))) (q (q (w 0x13941f38f87004a 0x2b4402284ef09ce 0xcc1db8f62800b 0x5c02e82bf084e) (w 0x1d462981890f62 0x3a2424c80050502 0x13941f38f8700fa 0x2b4402284ef09ce)) (q (w 0x41ec0794005801e 0x1c46298fb90e22 0x3e1c0028015030a 0x2b4427384e507ce) (w 0x1f4744849909de 0x562f380ee800b 0x1982012cd01110d 0xa9a032c65f1c6e)))) (q (q (q (w 0x53c678408d86ca 0x38fc1cb83990892 0x17dc49d4099864a 0x39242359028817b) (w 0x26c827805700d2 0x3c1668834817f 0x3ce1a682a081df 0x120a07ac0570cc5)) (q (w 0x62c80a40f78352 0xa6c14c80770056 0x3bc15f8c530d26 0xb8440440fb801e) (w 0x71c17640fd801e 0x40347a481190196 0x3f40c384d10792 0xafc18480750d26))) (q (q (w 0x15407d854901de 0x3b9c6fc4055801e 0x2b4483840cb856e 0x3be74489171202) (w 0x28674e84f30141 0x13bc2f380050999 0x1dc26840fb80fa 0x3f6333906719d6)) (q (w 0x12a080c4ef082d 0x12e2b48027804e 0x3c02082ccbd10e5 0x2112085ccbd1996) (w 0x42e08588771a82 0x2b4c55c410f9286 0x10042a64111908e 0x221c42b8885151e))))) (q (q (q (q (w 0x941db80688227 0x44e0898024822b 0x1e3c268811789c6 0x2ab42e186370f7e) (w 0x15431b87b9131a 0x46633385c3001e 0x3f608c856f01f9 0x1b614f818b00d9)) (q (w 0x1edc4a08ad3087d 0x20d208cc88d0c6e 0x46e44681fd128a 0x1b614f818900d9) (w 0x131c07c8dff1e35 0x22340fe8fba8243 0x1ae408b41218242 0x15431b87bf0f1e))) (q (q (w 0x1b40e84117801e 0x49635c88988247 0x338408bc00f022e 0x4be57684ce824f) (w 0x48e07e81270245 0x2cc27680310081 0x10602b83928063 0x14c01d40b3822e)) (q (w 0x15c4091804b0ade 0x45c07e81d10bc2 0x129c28e403b8166 0x3542e0842910e6) (w 0x14b42cb80290c92 0x1ee439080750136 0x17842a480a10c6e 0x2cc08b800f00aa)))) (q (q (q (w 0x74401d8d790436 0x1a4c2b48e5901fa 0x1edc467807501e6 0x45c0e8803b0c6e) (w 0xee007805501fa 0x28603c80c50995 0x3212059cf950209 0x21cc25381050ab2)) (q (w 0x1ee43db87211282 0x26c44680550c6e 0x31600780f50a5a 0x18cc3db89410165) (w 0x3d404d888d018a 0x2f5a062c00f00aa 0x48206ac4e3008a 0x138c31887b71282))) (q (q (w 0x15400780c501ea 0x3f6674887281e7 0x18cc3db88cf0aa9 0x1b40c483da822f) (w 0x13bc26783c7053e 0x3cc07a81d1018a 0xedc49c40c58076 0x13f46bc8173099e)) (q (w 0x3c02a80c500ea 0x9ec00c40c58076 0x22145f180890f66 0x1f0436788730fe2) (w 0x248400686370f72 0x15427180511f42 0x66062800f106a 0xecc065846703fd)))))) (q (q (q (q (q (w 0x106c07385e70182 0x199c271866305ce 0x22145c288088113 0x18dc3df87a5110e) (w 0x170c00784e300aa 0x31433380190112 0x31401d866701f6 0x41fc00b80d48113)) (q (w 0x30400280188183 0x7442a484c9098e 0x494062803b0112 0x191c2674005801e) (w 0x1d427e8d7902e6 0xec00780050033 0xedc111829e800b 0x170c007805509a2))) (q (q (w 0x1483380770cce 0x1b4670800480ef 0x26d2036c07703a2 0x17ac21485c10436) (w 0x129c2ac80fd0a32 0xec0808873111a 0x19642b8809b0a5a 0x25043dc87210726)) (q (w 0x1b40e886310f6e 0x1540078077000a 0x30630585c08113 0x302062c49908b6) (w 0x1092060c3fd0912 0x314060806b098a 0x12c02289b50436 0x41fc2b480170112)))) (q (q (q (w 0x7442a4865900da 0x141c9803b00ee 0x16007803b0032 0x3a00bc0a10999) (w 0x45a00cc0550232 0x10400c403b80fa 0x80c13b86b28033 0x211c01286b90772)) (q (w 0xe5c1318857106a 0x233c3dc8705131a 0x18dc3e186a30f6e 0x342248325047e) (w 0x21cc13b86008083 0x1f441a88470aaa 0xd1c00780550082 0x64006800518a6))) (q (q (w 0xc2c0b080348033 0x28fc13b86ab0106 0x1fc442382c3029e 0xe64130826310ae) (w 0x1c144c685a7072e 0x1a8c3db88cf0f72 0x112441a86370f86 0xc946298019047e)) (q (w 0x141a38055001e 0xd1c00780550076 0x1fea00cc00518a6 0xd63f787e909c2) (w 0x5e2a480e1002d 0x250401dc0b31119 0x5c31980418f6e 0xd1c007805500a6))))) (q (q (q (q (w 0x159200bc00518a6 0x19bc4bf8cb9046e 0xe5c1cc888d0ce2 0x1edc3e189410d46) (w 0x12e7ca888c808b 0x18cc26a8325008a 0xd1c00b8055001e 0x7c43554045800a)) (q (w 0x19bc3f88423029e 0x221c44685670ce2 0x250435183970732 0x3d22035c7b70f86) (w 0x15bc7bf8f190062 0xc61a783470ae2 0xd1c192804b00d5 0x3c62986330892))) (q (q (w 0x5c022803100aa 0x223200bc0050032 0x1edc4a088871d8a 0x3c6c2b686330096) (w 0x134403c8091012e 0x15241a3800f00aa 0x1462980170796 0x250403e803a808b)) (q (w 0x3c02a86330f6e 0x146298017068e 0x15c408a4017808a 0x3c02a805305ae) (w 0xee0028c530a92 0x53c253905f0d49 0x221c3f888731a7a 0x98c5bd83990f6e)))) (q (q (q (w 0x3b43e186a3072e 0x3422480550502 0x152400b803b0796 0x3c002832518a6) (w 0x1a4421785ae808b 0xab413f83070d76 0x34f425386a502be 0x221c43986a90786)) (q (w 0x1ee43cb87f1108e 0x1edc4e187bf0f4a 0x341a386b90c6e 0x1400b8637008a) (w 0xf2c076800f00aa 0x1462985490076 0x1efc3c781128077 0xcc01880950c66))) (q (q (w 0x5c006803b00fa 0x3c02a82810032 0x2fa00bc00518a6 0x314c2a480171d42) (w 0x18cc1a38041000a 0x314c2a480171d42 0x6602a800f000a 0xd1c00684a70895)) (q (w 0x21cc002800f0032 0x314c2a480171d42 0x5cc01f4019800a 0x1ee44c680190612) (w 0x152400b80750c6e 0x154007800518a6 0x5e0338914800b 0x2a200ccb1304f9))))))))) (q (q (q (q (q (q (q (q (w 0x2fb403c403196de 0x2504085888c8077 0x2aa01fc62f0f6e 0x2112020c4d117d6) (w 0x40e440e80df20da 0x1561719056808b 0x1342958cd30109 0x32fc4bd8fc5178e)) (q (w 0x129c01a8cbd0ab2 0x270c4a087b90e12 0xd602a86330f6e 0x13c42382710af9) (w 0xa5a024c88d0092 0x6600c88c5023a 0x197a01fc03f0091 0x1426684cb0032))) (q (q (w 0xc8200cc05300ae 0x19410f812f16de 0x14c02b80051c7e 0x12600c854903a2) (w 0x14400780350089 0x1524024803f06be 0x1402980190136 0x15c0754019911a)) (q (w 0x3f414689f2806b 0x18cc3db8941006a 0x64446800500de 0x15c0e584d10556) (w 0x41410f8a008033 0x26c0e886d31282 0x1bc31980190f6e 0x22340028065001e)))) (q (q (q (w 0x1bc087401980ae 0xfe00283b0806b 0x2c0c462811d0bbd 0x1401f82970cbe) (w 0x3a01fc01900ae 0x15a41e74035806a 0x250c07e81050cd6 0x26c01a800f00de)) (q (w 0x144468019007e 0x13cc5b7902e8033 0x26c01d80a900f2 0x69201ac019000a) (w 0x32040418b7f05b6 0x20d42bf826f0116 0x233c4a0811b1bbe 0x1c2440f8cd30f6e))) (q (q (w 0xee03786310f72 0x3941f88e7709d9 0xd6c0058d20807f 0x22143378a391a8a) (w 0xec151803f03fa 0x221c40f805119a6 0x1efc3c787b90e12 0x1bc31887b71282)) (q (w 0x10bc346400b8fe2 0xdac03388b30b62 0xc94712806b0cd6 0x170c2e681790cce) (w 0x13441db8577126e 0xc1400c87f10016 0x1e5c384855f0aba 0x18c43dc898d0c2a))))) (q (q (q (q (w 0x1440f888700de 0xa3408d400b806a 0x2c27987271702 0x1bc08c400b8032) (w 0xdf478c8ba88077 0xfe072856b06f6 0x13b462180a3000d 0x15cc33783b306b6)) (q (w 0x3e401d803f03fa 0x250400581d10a96 0xd400c86310f6e 0x7f2003c00500de) (w 0x19b41ad8b4501ca 0x18cc3db89410ce2 0x1c002806f0032 0x15c1554007801e))) (q (q (w 0x1e44680070017 0x2d7a00ccb4b108d 0x1ee4382830d0a2a 0x207c02583270c62) (w 0x640379037108e 0x1c01a801980de 0x1e446800f000a 0xd2471f83cb01e1)) (q (w 0xd604d800501ea 0x26c33684c31725 0x2d471f80f48077 0x1edc4a0803a807f) (w 0x1403780350c66 0xc42664035800e 0x26c01f803509de 0x2da018c007000a)))) (q (q (q (w 0x15b41f2856b006e 0xc1444381fd03ba 0xdcc44240358486 0x1aec39d80350ad2) (w 0x129c59a823512f6 0x1c84439881f0ace 0x3f4121866b1386 0x1edc4a081051282)) (q (w 0x1c1ff86330f72 0xc6018800500de 0x2c4428dd7110d 0x2b4431887bf0f1e) (w 0xc4277800500de 0x7dc06e4007800e 0x14b40e8865d0a36 0x1c007400b8556))) (q (q (w 0xd8c81a4007911a 0x1440f88470152 0x1ee400387050136 0x64002806f0c66) (w 0x22340078005000e 0x20d400f84b0800f 0x156c3f88b3d0132 0x6600688730aae)) (q (w 0x207c41a826f1159 0x7e006887300de 0x15b42b5859105d9 0x7c2b48cb507e6) (w 0x1ee44c6881f0032 0x1f0c35187b7119e 0x1c002806f0c62 0x221c2f589148033)))))) (q (q (q (q (q (w 0xd6c0338b210cfe 0x30243cb83050032 0x8d42ab855b131a 0x1ee40068873094e) (w 0x1c40f806f0c62 0x23c41a4019800a 0x17ac1ee85bd196a 0x129c00c8f05110a)) (q (w 0x1edc006887310ae 0x1c31887bf0f1e 0x339200cc00500de 0x7e00684a704de) (w 0xdfc15e81af07e5 0x221400f88350ad2 0x129c5a98a650102 0x207c006887310ae))) (q (q (w 0x1edc4e18019131a 0x1c03786310f72 0x174c51b4019800a 0x6600c800e803f) (w 0xa2a018cbe30019 0x15ac1f9837f0776 0x9bc2b488350ada 0x263440f8cfd0062)) (q (w 0xcdc205403190e6 0x1a241b983ad0466 0x32d42f5812d0b06 0x2f8c1378275106a) (w 0x129c11a8031110a 0x207c00688730ab6 0x1a8c3df878f0f72 0x1bc00386330f86)))) (q (q (q (w 0x9d439e4031800a 0x1ae46728be5055a 0x1edc4e184db004a 0x15a431987b9046a) (w 0x21cc25383ff0afe 0x2143f84035801a 0x2c72985f906f2 0x64c0b78fa912ea)) (q (w 0x9bc41a837f057a 0x221449783df17c6 0x136c11a8081006a 0x3443984a716a6) (w 0x1efc3c787b90e42 0xc431987b71386 0x1c002881f00de 0x24aa005c00f0032))) (q (q (w 0x5e41d2833700b2 0x1fc43918d3d095e 0x1e5c44380250d72 0x18c43dc870907a2) (w 0x18c43dc898d003e 0x215c00683051562 0x2df42b587528033 0x642798025076e)) (q (w 0x1c40f806f0016 0x2c04a8569000a 0x1646694019800e 0x12bc35d819d0a3e) (w 0xd9c04390588063 0x2dfc00f87230062 0x22141378137017a 0x263460488350fe2))))) (q (q (q (q (w 0x1efc3c7800d0e12 0x18c43dc87b7119e 0x1bc00c881f10ae 0x44a00fc007000a) (w 0x92c65a40318d72 0xc42b8856f01a6 0x1efc3c7800b003e 0x1403786310032)) (q (w 0x2bb429d401f800e 0x13cc2b880730a92 0x1efc3c78030806b 0x2c00f80350c62) (w 0x6600c800500de 0x38fc27780ef0029 0x2c00c80bb00fa 0x3eca005c00f000e))) (q (q (w 0x2c003800d094e 0x69200ac873000a 0x1d3419382451952 0x233c42388870586) (w 0x12b43dc87090f6e 0x1bc319844b095e 0x2542bf881f001a 0x140058007002a)) (q (w 0x2bc03140158ad2 0x33450780d90d8a 0x1a8c3d484af0d12 0x1c143918b7f119e) (w 0x5e43dc87b70f86 0xc9c49589570c62 0x12cc4238835047e 0x1bc003881f001a)))) (q (q (q (w 0x66005800515e6 0x1cd41ff8c2b0f99 0xc01880250d72 0x1e3c50684af02f2) (w 0x1c243cb8b7f0e46 0x221431887b90f7e 0x3481b8847110e 0x25d2001c4b3103e)) (q (w 0xc440d180db039e 0x147c34686ff0dd6 0xeb45b08179095e 0xc9c3a68a0d16fe) (w 0x40dc423888507a2 0x1e3c3dc87050e12 0x18c43e186a30f7e 0x207c00680030b4e))) (q (q (w 0x14037800b000e 0x3c00c82a3002a 0x16139838e8007 0x1e4048e1b18c9) (w 0x2e8208af11875 0x17bc6a18139002d 0x32200aca5517ee 0x250400a401781c6)) (q (w 0x6040bc87970f4a 0x1dfc3dc87bf0f6e 0x2ccc40d82d90c62 0x156c0948a5e8033) (w 0x12546788626803f 0xc62508b56804b 0x20ba01ac40b0049 0xd201bcb25128a))))))) (q (q (q (q (q (q (w 0xbcc00540358e8e 0xee1a38ca30532 0x5200cc01910d1 0x98c0c1403f87ee) (w 0x11ba022c3d715ba 0x1467240498122 0x127c0a084070d76 0x4b43db894119b2)) (q (w 0x1631987bf0f1e 0x12e22b845914ad 0x1adc347840b1459 0x7c1ce404d9166) (w 0x41c4aa401f826a 0x13e195839f0206 0x159c60b84071a41 0x1662288bf480ab))) (q (q (w 0x1aac02c804b15b9 0x2c42c08c8a8097 0x84c0a881c500f6 0x841948025073e) (w 0x1adc36e87470096 0x2534132804f003e 0x1efc37b87a50f72 0x270c49787c30d46)) (q (w 0x7e2fc86330f6e 0x8625085331881 0x3d2012c00310c9 0xd1c330404b868e) (w 0x1e5c01f8886809f 0x25043df87a50f72 0x1ee44c68c090f6e 0x18cc037888d103e)))) (q (q (q (w 0x223400c806f060a 0x15ac39b4019860a 0xac199856d0016 0x641a3804b08da) (w 0x2e00185c31626 0x2c02786b90031 0x2232005c0570006 0x2e00589990222)) (q (w 0x3ea40dd8d730029 0x1e5c4c688870d72 0x1efc3c787a50f72 0x27cc3db89411572) (w 0x3c317888d0016 0x37f200ac5690017 0x66683809d0126 0xd6c1b480171069))) (q (q (w 0x3f455c866f108e 0x2e4c31787b71282 0x6400a888d0006 0xa42005c0570016) (w 0x1594026805500be 0x14604836d06d2 0x25d44a386050cda 0x2e4c40f840707ee)) (q (w 0x1efc3c78865110a 0x1ee44c687b71282 0x54005806f0c62 0x160078003111a) (w 0x1d1c005c4950089 0xf3469e80d70dc2 0x9fc1de86e4802b 0x34f46728a210306))))) (q (q (q (q (w 0x3be429988f2802f 0x20342bc81731cda 0xa0452e8263002e 0x187c00680310942) (w 0x5dc01d8808802f 0x14cc25281c11afe 0x14425e88350a5a 0x5cc4a680311946)) (q (w 0x263451083bd1a7a 0x94250862f0f72 0x112c0018005001a 0x1400680250942) (w 0x12847c44019910e 0x211c31787b9001a 0x32201dc025000a 0xc1a3837f0012))) (q (q (w 0x17c400a4009800a 0xc45108017077a 0xf3414086b9140a 0x1edc423800d0942) (w 0x25343df87a5131a 0x221c432862f0f72 0x640048003000a 0x80c2528c5a8007)) (q (w 0x19fc501835b042e 0x1f0c4c688cf0d46 0xb3431787b90f6e 0x14cc6bf88350b86) (w 0x165c324800d0a5a 0x940018005068e 0x9e402d802e802b 0x85c7898ce50fe2)))) (q (q (q (w 0xafc2508835000e 0x328c0b980510536 0x1bdc35184bd00a2 0x1ee43df87c3129a) (w 0x19fc1ad862f13aa 0xd1c2cb86490ad2 0xc00684a1002a 0x1e01d8025000a)) (q (w 0x98c194812b0069 0x561de8c5b0d12 0x164736801f16f1 0x542bb857b0baa) (w 0x102c0058ae0802f 0xcc403086e10e8e 0x9fc00b82bf05c6 0x2214141893517c6))) (q (q (w 0x14cc14088730ad2 0x1ee44a6898d0a5e 0x1efc3c7873f0f4a 0x12843db83cd1386) (w 0x1f0c3518009108e 0x3401280070c5e 0x52005c0050006 0x1c8c7dc827f202a)) (q (w 0x23140b983c10526 0x27742518a030cb6 0x15a40198027110a 0x1e3c1e686a30016) (w 0x1edc3e188470f4a 0x14cc29787b90f7e 0x341c01284a10c5e 0xc140800d0a5a)))))) (q (q (q (q (q (w 0x2e0038009000a 0x14742ad80ff0069 0x1a443a284330a32 0x24d45f18ea504fe) (w 0x169c4398569110a 0x12f401889c30e42 0xf344a684bb077a 0x342508009108e)) (q (w 0x196c4894009800a 0x15a4019802713ba 0x1d54140800918ba 0x1efc3c787a50f6e) (w 0x1ee44a684bd00a2 0x2c00180070c5e 0x94002800d0942 0x201462282d08007))) (q (q (w 0xa46e1400790ce 0x3a004cc251f0e 0x316c1ba40038006 0x263411a8ce504ea) (w 0x18cc3dc894d0042 0x1ee44c684a11812 0x1440f800d0c66 0x3c012800300de)) (q (w 0x16067822e8007 0x2e05c80c71b2d 0x1ee2003c007105d 0x24da00ac62f007a) (w 0x339413a8c5b207a 0xd0423e86ab171a 0x1ee44b2833f131a 0x18dc3dc83f70c5e)))) (q (q (q (w 0x66001888a802f 0x1bc432881f002e 0x14d454a4017801e 0x8442bc401f8bae) (w 0x4062010c5dd0c9e 0x3e0c0bc810d00fe 0x2a8c142897d0c9e 0x259419f898d0ba2)) (q (w 0x5c25986310f72 0x5e001888b103e 0x3ada00dc0030035 0xc00940258006) (w 0x4e00b800e8007 0x5e04f80a50055 0x4e007806f0025 0x7e365801f0d59))) (q (q (w 0x9e326853110c9 0x4a015c01b0085 0x2c184402f8502 0x294585400b8026) (w 0x21cc01188348063 0x3da011c857110a 0x7a019c01305ce 0x44009401f8ace)) (q (w 0xd614380128023 0x1a2013c9d9004d 0xee009846508c6 0x20d4439822906c1) (w 0x26343df878f0ba2 0x1edc4e187b910ae 0x9a01ec8850c5e 0x1b5400c40279fd2))))) (q (q (q (q (w 0xfe31787b912ca 0x80c69a8f831cd9 0x20d444382cd06d2 0x233c7e3833d0676) (w 0x1ee43db898d12ca 0xbc7f4862f18ea 0x12e0618012808b 0x56056801510c9)) (q (w 0x4439388a7023d 0xe82026c01300ea 0x4a027c0131af6 0xb9c009405185d2) (w 0x15e0c3801280ab 0x4a02cc3430025 0x1d4009405b8536 0x1861a2801280bf))) (q (q (w 0x4a031ce6b0025 0x174009406592a6 0x19e789801280bb 0x4a014c0290025) (w 0xbc73640699b1a 0xbe017803880d7 0x4a01cc1550025 0x3c6c009406d8612)) (q (w 0x1ce349801280df 0x4a038c0710025 0x35e4009407589c6 0x1e64da801280ef) (w 0x132004c0090025 0x2e008800b0ba2 0x9a008c00d0049 0x2c00880250086)))) (q (q (q (w 0x342005c01b007e 0x174402740138792 0x358c6cc8024804f 0x1b40398059004e) (w 0x122021c03f00a2 0xec04880a50026 0x170c35c8061007a 0x19c038806900ae)) (q (w 0x17c005803f009e 0x128c02340138086 0xffc40485d1110a 0x1e943dc89650046) (w 0x18cc00887bf0f1e 0x2c0218013114e 0x2c00a80108017 0x102008c04b0017))) (q (q (w 0x1da009c029002e 0x174463a8325119a 0x229c31887b9131a 0x11200bc011004e) (w 0x4400581bd0ad2 0x11ca011c00d111a 0x18c43dc8797000a 0x440058023114e)) (q (w 0x27c4296800d111a 0x5c00a40058ba2 0x2341014005800a 0x7a005c68f00d6) (w 0x4631887b71282 0xfa002c0050031 0x14b469940158056 0x2a00bca950c62)))))))) (q (q (q (q (w 0x221c19d85790212 0x233c41a864f110a 0x14dc4c689650f2e 0x2a543dc87b70a6a) (w 0xc00e800d1dde 0x9400a8005007e 0xf12005c5d1037a 0x14c399800107fe)) (q (w 0x15e400b86af00d6 0x12cc00280210aee 0x5654a864f021a 0x1a942538511111d) (w 0x84035815f02ba 0x5e29b85350af2 0x1edc4c689650f2e 0x747778a950f72))) (q (q (w 0x3fa400b8fc6803f 0x86466805c802f 0x193c19288cd00f1 0x1ee44c689650ba2) (w 0x53401740238c5e 0x11c20188b30d8e 0x2b74119868f0d5e 0x201419d84a30aee)) (q (w 0x14dc29887ed10ce 0x174454a864f0a6a 0x25943d2878f0d9e 0x1ee43df87c1131a) (w 0x1401190150c62 0x8e012800d0016 0x14c44c68021000d 0x18c454a83250f72)))) (q (q (q (w 0x3fa400182d3005a 0x2c002803f0046 0x4a001c025001a 0x1d42b6856b014e) (w 0x2e2b48002800f 0x2a542bb84550029 0x1ee44c68965003a 0x367f480051dde)) (q (w 0x405454a852d0985 0x40ae80e88027 0x3e0c355806b0e82 0x221c4468d350422) (w 0x6f4000c10d1fd2 0x25947e3898d0f2e 0x3fa463a862f0f72 0x101c00840158016))) (w 0x15ac03080088023 0x15b4739892d0062 0x1e01f8005000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7343113766605299068981168558284840),(1,15436062841),(2,1253497),(3,8634116676221787906138),(5,15771607161),(6,70730056613286138986045480),(7,120),(8,945824578021034298513065082908),(9,571984821630703295554680356954),(10,1144007222474252378),(11,8377576110158918584963528565415976),(12,124),(13,257),(14,12215058489),(15,4746613740603038187641829902213160),(22,68727597400120),(25,963870936913961112),(26,127008022913193),(27,8634031089681154646100),(28,127007888736440),(31,1523833),(42,12416639145),(45,12617973908),(48,13691756731),(49,127006345191593),(50,127005875314838),(55,117111008805013),(82,121510330736730),(575,202317522362409),(609,127008358490202),(619,140754603008187),(971,3416427),(978,3481969),(1184,3383679),(1202,3416445),(1222,3416421),(1245,25502392380),(1354,563016481123303480),(1725,103912238424172),(1788,963877533245440151),(1911,206720401080441),(2019,208922913775708),(2036,15704498285),(2058,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441063 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x130c01c80a500c1 0x1c006400980aa 0xfc0de80090006 0x4a003c0030016) (w 0xfc7f48003000a 0xa003c00b000e 0xcec0084009806a 0x7454a8537005a)) (q (w 0x2504003800b1fd2 0x22340028eef0f6e 0x35ec02d400d8012 0xcc1be8df900de) (w 0xfc02a806500c6 0x6f4006801f000a 0x2c7f48003000a 0x44446400d800e))) (q (q (w 0x1edc29b89410676 0x40543188a95005a 0x1c0058fe9000a 0x1e5c0004005801a) (w 0x25947e389bb131a 0x21ba000c62f0f72 0x3f1c0008531006e 0x1ee44b280090016)) (q (w 0x60de80050c5e 0x400580170029 0x25944c687b7037a 0x631787b90f2e) (w 0x221c40485ef08fd 0x43df87a5111a 0x135a000c62f0016 0x401f80030036)))) (q (w 0xf0032 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u56 := (R (R (R Z4143 u48 48) u112 112) u120 120)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4034,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1053 u69 69),Z1800,Z2818⟩,⟨⟨Z474,Z4134,Z474,Z474⟩,Z1269,(R u7 Z1978 7),Z3291⟩,⟨(R u6 Z642 6),(R Z1426 u96 96),Z2269,Z3524⟩,⟨(R u50 Z863 50),Z1575,Z2613,Z3778⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4057,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),Z1848,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z516,Z4167,Z516,Z516⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z3337⟩,⟨(R u70 Z679 70),(R (R Z1479 u89 89) u125 125),Z2311,Z3591⟩,⟨Z916,Z1640,(R (R Z2694 u114 114) u120 120),Z3827⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4078,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),Z1892,(R (R Z3099 u122 122) u123 123)⟩,⟨Z557,(R u32 Z1376 32),(R Z2142 u58 58),Z3390⟩,⟨(R u71 Z720 71),Z1500,Z2361,Z3661⟩,⟨(R Z973 u52 52),(R u50 Z1707 50),(R Z2750 u125 125),Z3863⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4113,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z602 u5 5),(R u32 Z1393 32),(R (R Z2195 u44 44) u59 59),Z3488⟩,⟨(R u1 Z804 1),(R u32 Z1537 32),Z2399,Z3718⟩,⟨Z1002,Z1763,Z2788,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1828,Z2843⟩,⟨⟨Z481,(R (R Z4144 u48 48) u112 112),Z481,Z481⟩,Z1277,(R u71 Z1997 71),Z3317⟩,⟨(R u6 Z650 6),Z1442,(R Z2275 u112 112),Z3564⟩,⟨Z876,(R Z1581 u96 96),(R u113 Z2621 113),Z3784⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4062,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1852,(R u57 Z2928 57)⟩,⟨(R Z525 u67 67),(R Z1345 u59 59),(R u57 Z2078 57),Z3352⟩,⟨(R u7 Z691 7),(R u32 Z1483 32),(R (R Z2327 u105 105) u125 125),Z3615⟩,⟨Z926,(R u1 Z1655 1),(R (R Z2721 u49 49) u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1905,(R Z3103 u123 123)⟩,⟨Z569,(R u32 Z1380 32),Z2161,Z3417⟩,⟨(R Z735 u111 111),Z1516,Z2372,Z3690⟩,⟨Z981,Z1724,(R u56 Z2757 56),Z3873⟩⟩,⟨⟨⟨Z451,Z4118,Z451,Z451⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u70 Z1949 70),Z3211⟩,⟨Z616,Z1404,(R (R Z2220 u105 105) u123 123),Z3498⟩,⟨(R u65 Z824 65),(R u32 Z1541 32),(R u121 (R u113 Z2525 113) 121),Z3724⟩,⟨Z1019,Z1775,(R (R Z2805 u114 114) u120 120),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4046,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),Z1837,Z2850⟩,⟨⟨Z501,Z4155,Z501,Z501⟩,(R Z1293 u58 58),Z2011,Z3321⟩,⟨(R u70 Z664 70),(R Z1453 u61 61),Z2281,Z3570⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1585 u96 96),(R u113 Z2633 113),Z3791⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4067,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R Z1874 u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z532,Z1354,Z2086,Z3376⟩,⟨(R u7 Z700 7),Z1487,Z2335,Z3632⟩,⟨Z935,(R u65 Z1679 65),(R (R Z2726 u49 49) u61 61),Z3840⟩⟩,⟨⟨⟨Z421,Z4089,Z421,Z421⟩,(R u71 Z1150 71),(R u6 Z1920 6),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z578,Z1384,(R (R Z2168 u105 105) u122 122),Z3439⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1528 u96 96),(R Z2378 u112 112),Z3706⟩,⟨Z992,(R (R Z1744 u66 66) u114 114),(R u56 (R u50 Z2764 50) 56),Z3877⟩⟩,⟨⟨⟨Z459,Z4123,Z459,Z459⟩,(R u57 Z1223 57),Z1958,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z625,Z1411,Z2252,Z3508⟩,⟨(R u113 (R u65 Z837 65) 113),Z1546,(R u121 (R u113 Z2532 113) 121),Z3749⟩,⟨Z1032,Z1783,(R u56 Z2809 56),(R (R Z4024 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4051,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1843,(R Z2857 u120 120)⟩,⟨⟨Z507,Z4160,Z507,Z507⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3328⟩,⟨(R u70 Z673 70),Z1468,(R Z2297 u61 61),Z3577⟩,⟨Z905,(R (R u32 Z1610 32) u64 64),Z2681,Z3805⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4072,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),Z1883,Z3095⟩,⟨(R Z552 u44 44),(R (R Z1372 u89 89) u123 123),Z2135,Z3384⟩,⟨(R u7 Z706 7),(R u32 Z1494 32),Z2348,Z3644⟩,⟨(R Z947 u67 67),(R u50 Z1696 50),(R u113 Z2738 113),Z3859⟩⟩,⟨⟨⟨Z433,Z4107,Z433,Z433⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z3198⟩,⟨Z590,(R u32 Z1388 32),Z2185,Z3462⟩,⟨Z792,(R Z1533 u96 96),Z2394,Z3712⟩,⟨Z998,Z1749,(R u56 Z2768 56),Z3882⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4129,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z631 u69 69),Z1421,Z2259,Z3515⟩,⟨(R u50 Z854 50),Z1553,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3757⟩,⟨Z1041,(R Z1795 u67 67),(R u56 Z2813 56),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4036,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1056 u69 69),Z1812,Z2820⟩,⟨⟨Z477,Z4138,Z477,Z477⟩,Z1271,(R u71 Z1988 71),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R u6 Z644 6),(R Z1427 u96 96),(R Z2271 u112 112),Z3531⟩,⟨(R Z866 u2 2),Z1576,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4058,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),Z1849,(R (R u56 Z2883 56) u64 64)⟩,⟨Z519,Z1322,(R u57 Z2072 57),Z3339⟩,⟨Z682,(R (R Z1480 u89 89) u125 125),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3596⟩,⟨(R Z919 u3 3),(R u1 Z1644 1),(R (R Z2695 u114 114) u120 120),Z3828⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4079,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),Z1895,(R (R Z3100 u122 122) u123 123)⟩,⟨Z561,Z1377,(R (R Z2143 u44 44) u58 58),Z3403⟩,⟨(R u71 Z723 71),Z1512,Z2362,Z3663⟩,⟨(R Z976 u52 52),(R u50 Z1710 50),Z2753,Z3864⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4114,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1944 70),(R (R Z3207 u122 122) u125 125)⟩,⟨Z610,(R u32 Z1394 32),Z2205,Z3491⟩,⟨(R u1 Z806 1),(R u32 Z1538 32),Z2401,Z3719⟩,⟨Z1003,(R Z1768 u3 3),(R (R Z2800 u114 114) u120 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4042,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1069 6),Z1833,Z2846⟩,⟨⟨Z484,(R (R Z4145 u48 48) u112 112),Z484,Z484⟩,Z1286,(R u71 Z2000 71),Z3318⟩,⟨(R u6 Z651 6),(R Z1450 u61 61),Z2276,Z3566⟩,⟨Z882,(R Z1582 u96 96),(R u113 Z2623 113),Z3786⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4063,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),Z1860,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨(R Z526 u67 67),(R Z1346 u59 59),(R u57 Z2080 57),Z3372⟩,⟨(R u7 Z694 7),(R u32 Z1484 32),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3616⟩,⟨Z929,(R u65 Z1670 65),(R (R Z2722 u49 49) u61 61),Z3835⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z3158⟩,⟨Z574,(R u32 Z1381 32),(R (R Z2164 u105 105) u122 122),Z3432⟩,⟨(R u32 Z742 32),Z1517,Z2374,Z3691⟩,⟨Z985,Z1730,(R u50 Z2758 50),Z3874⟩⟩,⟨⟨⟨Z453,Z4120,Z453,Z453⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u70 Z1950 70),Z3231⟩,⟨Z618,Z1405,(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨(R u113 (R u65 Z828 65) 113),(R u32 Z1543 32),(R u121 (R u113 Z2528 113) 121),Z3733⟩,⟨Z1022,Z1777,Z2806,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4047,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),Z1839,(R Z2853 u120 120)⟩,⟨⟨Z503,Z4156,Z503,Z503⟩,(R Z1295 u58 58),(R u56 Z2023 56),Z3323⟩,⟨(R u70 Z667 70),Z1456,Z2287,Z3572⟩,⟨Z898,(R u32 Z1589 32),(R u113 Z2636 113),Z3792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4068,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R Z1875 u5 5),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z538,Z1365,Z2117,Z3378⟩,⟨(R u7 Z701 7),Z1488,Z2336,Z3635⟩,⟨Z939,(R u113 (R u65 Z1682 65) 113),Z2729,Z3841⟩⟩,⟨⟨⟨Z424,Z4102,Z424,Z424⟩,(R u71 Z1152 71),(R u6 Z1921 6),(R (R Z3182 u61 61) u64 64)⟩,⟨Z579,Z1385,(R Z2169 u122 122),Z3443⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1529 u96 96),(R Z2379 u112 112),Z3707⟩,⟨Z994,(R (R Z1745 u66 66) u114 114),(R u56 (R u50 Z2765 50) 56),Z3879⟩⟩,⟨⟨⟨Z460,(R (R Z4124 u48 48) u112 112),Z460,Z460⟩,(R u57 Z1225 57),(R u7 Z1962 7),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z627 u69 69),Z1415,Z2253,Z3509⟩,⟨Z845,Z1547,(R (R u113 Z2537 113) u114 114),Z3750⟩,⟨Z1034,Z1786,(R u56 Z2810 56),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4052,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),Z1845,(R u56 Z2862 56)⟩,⟨⟨Z510,Z4161,Z510,Z510⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3331⟩,⟨(R u70 Z674 70),(R (R Z1476 u89 89) u125 125),(R Z2299 u61 61),Z3578⟩,⟨Z907,(R (R u32 Z1611 32) u64 64),Z2682,Z3806⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4074,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),Z1884,Z3096⟩,⟨(R Z553 u44 44),(R Z1373 u123 123),(R (R Z2138 u44 44) u58 58),Z3385⟩,⟨Z709,(R u32 Z1496 32),(R Z2351 u48 48),Z3645⟩,⟨(R Z950 u67 67),(R u50 Z1699 50),(R u113 Z2739 113),Z3860⟩⟩,⟨⟨⟨Z434,Z4108,Z434,Z434⟩,Z1158,(R u70 Z1935 70),Z3199⟩,⟨Z596,Z1390,(R (R Z2191 u44 44) u59 59),Z3465⟩,⟨(R u1 Z795 1),Z1534,Z2395,Z3713⟩,⟨Z999,Z1752,(R u50 Z2770 50),Z3883⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4130,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z633,(R Z1422 u96 96),Z2263,Z3517⟩,⟨Z856,Z1571,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3763⟩,⟨Z1045,(R Z1796 u67 67),(R u56 Z2814 56),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R (R Z1820 u44 44) u52 52),Z2823⟩,⟨⟨Z478,(R (R Z4141 u48 48) u112 112),Z478,Z478⟩,Z1274,(R u71 Z1991 71),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u6 Z647 6),Z1428,(R Z2272 u112 112),Z3539⟩,⟨Z872,Z1578,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3782⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4060,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z1850,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨(R Z521 u67 67),Z1336,(R u57 Z2074 57),Z3341⟩,⟨Z686,Z1481,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3613⟩,⟨(R Z921 u3 3),(R u1 Z1647 1),(R (R Z2696 u114 114) u120 120),Z3829⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4080,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1132,(R Z1900 u69 69),(R (R Z3101 u122 122) u123 123)⟩,⟨Z562,Z1378,Z2154,Z3412⟩,⟨(R u71 Z726 71),Z1513,Z2363,Z3665⟩,⟨(R Z977 u52 52),(R Z1715 u2 2),(R u56 (R u50 Z2754 50) 56),Z3866⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z4115 u48 48) u112 112),(R Z446 u2 2),(R Z446 u2 2)⟩,(R u56 (R u32 Z1181 32) 56),(R u70 Z1946 70),(R Z3208 u125 125)⟩,⟨Z612,Z1395,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3495⟩,⟨(R u1 Z809 1),(R u32 Z1539 32),(R Z2404 u48 48),Z3721⟩,⟨Z1004,(R Z1769 u3 3),(R (R Z2801 u114 114) u120 120),Z4016⟩⟩⟩,⟨⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u6 Z1071 6),Z1834,Z2847⟩,⟨⟨Z490,(R (R Z4146 u48 48) u112 112),Z490,Z490⟩,(R Z1291 u58 58),(R u71 Z2003 71),Z3319⟩,⟨(R u6 Z653 6),(R Z1451 u61 61),Z2278,Z3568⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1583 u96 96),(R u113 Z2624 113),Z3787⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4065,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,Z1866,Z3052⟩,⟨Z527,(R Z1347 u59 59),(R u57 Z2081 57),Z3373⟩,⟨(R u7 Z695 7),(R u32 Z1485 32),Z2329,Z3619⟩,⟨Z931,(R u65 Z1673 65),(R Z2724 u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4087,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),(R u6 Z1912 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z575,(R u32 Z1382 32),(R (R Z2166 u105 105) u122 122),Z3434⟩,⟨(R u32 Z745 32),Z1525,(R Z2376 u112 112),Z3694⟩,⟨Z987,(R (R Z1742 u66 66) u114 114),(R u50 Z2759 50),Z3875⟩⟩,⟨⟨⟨Z454,Z4121,Z454,Z454⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u70 Z1951 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z619,Z1409,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3501⟩,⟨(R u65 Z830 65),(R u32 Z1544 32),(R u121 (R u113 Z2529 113) 121),Z3735⟩,⟨(R Z1025 u5 5),Z1778,(R u56 Z2807 56),Z4021⟩⟩⟩,⟨⟨⟨⟨Z187,Z4048,Z187,Z187⟩,(R u6 Z1077 6),Z1840,(R Z2854 u120 120)⟩,⟨⟨Z504,Z4157,Z504,Z504⟩,Z1307,(R (R Z2033 u8 8) u48 48),Z3325⟩,⟨(R u70 Z668 70),Z1457,Z2289,Z3574⟩,⟨Z902,(R u32 Z1595 32),Z2639,Z3801⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4069 u48 48) u112 112),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),Z1880,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R Z550 u44 44),(R (R Z1370 u89 89) u123 123),Z2122,Z3380⟩,⟨(R u7 Z703 7),(R u32 Z1492 32),Z2337,Z3641⟩,⟨Z942,(R u113 (R u65 Z1685 65) 113),(R u113 Z2732 113),Z3854⟩⟩,⟨⟨⟨Z425,Z4103,Z425,Z425⟩,(R u71 Z1153 71),(R u6 Z1923 6),(R (R Z3183 u58 58) u61 61)⟩,⟨Z580,(R u32 Z1386 32),Z2170,Z3445⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1530 u96 96),(R Z2381 u112 112),Z3708⟩,⟨Z995,Z1746,(R u56 (R u50 Z2766 50) 56),Z3880⟩⟩,⟨⟨⟨Z463,Z4126,Z463,Z463⟩,(R u57 Z1226 57),(R u7 Z1965 7),Z3246⟩,⟨(R Z628 u69 69),Z1416,Z2257,Z3510⟩,⟨Z847,Z1549,(R u50 Z2560 50),Z3752⟩,⟨Z1035,Z1789,(R u56 Z2811 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4053,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1846,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3333⟩,⟨(R u70 Z676 70),(R (R Z1477 u89 89) u125 125),(R Z2301 u61 61),Z3579⟩,⟨Z911,(R (R u32 Z1612 32) u64 64),Z2683,Z3823⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4075,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),Z1886,Z3097⟩,⟨Z555,(R (R Z1374 u89 89) u123 123),(R (R Z2140 u44 44) u58 58),Z3386⟩,⟨(R u71 Z714 71),(R u32 Z1497 32),(R Z2353 u48 48),Z3651⟩,⟨Z951,(R u50 Z1701 50),Z2742,Z3861⟩⟩,⟨⟨⟨Z437,Z4111,Z437,Z437⟩,Z1163,(R u70 Z1938 70),Z3200⟩,⟨Z599,Z1391,(R (R Z2193 u44 44) u59 59),Z3469⟩,⟨(R u1 Z798 1),(R u32 Z1535 32),Z2396,Z3715⟩,⟨Z1000,Z1754,(R u50 Z2771 50),Z3884⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4131,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1234 57),(R u7 Z1976 7),(R (R Z3261 u111 111) u125 125)⟩,⟨(R u6 Z635 6),(R Z1423 u96 96),Z2264,Z3519⟩,⟨(R u50 Z858 50),Z1572,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3775⟩,⟨Z1048,(R Z1798 u67 67),(R u56 Z2815 56),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),Z1827,Z2824⟩,⟨⟨Z480,(R (R Z4142 u48 48) u112 112),Z480,Z480⟩,Z1275,(R u71 Z1994 71),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R u6 Z648 6),Z1439,(R Z2274 u112 112),Z3563⟩,⟨Z873,Z1579,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3783⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4061,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1851,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨(R Z522 u67 67),(R Z1344 u59 59),(R u57 Z2076 57),Z3351⟩,⟨(R u7 Z688 7),(R u32 Z1482 32),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z925,(R u1 Z1649 1),Z2700,Z3830⟩⟩,⟨⟨⟨Z391,(R (R Z4082 u48 48) u112 112),Z391,Z391⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R (R Z3102 u122 122) u123 123)⟩,⟨Z568,Z1379,Z2156,Z3415⟩,⟨(R u71 Z729 71),Z1514,Z2365,Z3689⟩,⟨Z980,Z1721,(R u56 Z2755 56),Z3868⟩⟩,⟨⟨⟨Z450,Z4117,Z450,Z450⟩,Z1190,(R u70 Z1947 70),(R (R Z3209 u122 122) u125 125)⟩,⟨Z613,Z1403,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3496⟩,⟨(R u65 Z821 65),(R u32 Z1540 32),(R Z2406 u48 48),Z3722⟩,⟨Z1013,Z1774,(R (R Z2802 u114 114) u120 120),Z4017⟩⟩⟩,⟨⟨⟨⟨Z161,Z4045,Z161,Z161⟩,(R u6 Z1073 6),Z1835,Z2849⟩,⟨⟨Z493,Z4153,Z493,Z493⟩,(R Z1292 u58 58),(R Z2005 u111 111),Z3320⟩,⟨(R u70 Z661 70),(R Z1452 u61 61),Z2280,Z3569⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1584 u96 96),(R u113 Z2632 113),Z3789⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4066,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1869,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z528,Z1353,(R u57 Z2083 57),Z3375⟩,⟨(R u7 Z697 7),Z1486,Z2334,Z3620⟩,⟨Z933,(R u113 (R u65 Z1676 65) 113),(R (R Z2725 u49 49) u61 61),Z3839⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4088,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z577,Z1383,(R (R Z2167 u105 105) u122 122),Z3437⟩,⟨(R u32 Z751 32),Z1526,(R Z2377 u112 112),Z3696⟩,⟨Z991,(R (R Z1743 u66 66) u114 114),(R u50 Z2760 50),Z3876⟩⟩,⟨⟨⟨Z457,Z4122,Z457,Z457⟩,(R u57 Z1220 57),Z1952,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z622,Z1410,Z2251,Z3505⟩,⟨(R u113 (R u65 Z834 65) 113),Z1545,(R u121 (R u113 Z2531 113) 121),Z3746⟩,⟨(R Z1027 u5 5),Z1780,(R u56 Z2808 56),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4049,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1079,Z1841,(R Z2855 u120 120)⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,Z1312,Z2038,Z3327⟩,⟨(R u70 Z670 70),Z1462,Z2291,Z3575⟩,⟨Z903,(R (R u32 Z1609 32) u64 64),(R Z2645 u123 123),Z3803⟩⟩,⟨⟨⟨Z368,Z4071,Z368,Z368⟩,(R u7 Z1120 7),Z1881,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z551 u44 44),(R (R Z1371 u89 89) u123 123),Z2126,Z3382⟩,⟨(R u7 Z704 7),(R u32 Z1493 32),Z2339,Z3642⟩,⟨(R Z945 u67 67),Z1693,(R u113 Z2733 113),Z3858⟩⟩,⟨⟨⟨Z431,(R (R Z4105 u48 48) u112 112),Z431,Z431⟩,(R u71 Z1155 71),(R u6 Z1924 6),(R (R Z3184 u58 58) u64 64)⟩,⟨Z584,(R u32 Z1387 32),Z2181,Z3446⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1531 u96 96),Z2393,Z3710⟩,⟨Z997,Z1748,(R u56 Z2767 56),Z3881⟩⟩,⟨⟨⟨Z466,Z4127,Z466,Z466⟩,(R u57 Z1229 57),(R u7 Z1967 7),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R Z630 u69 69),Z1417,Z2258,Z3512⟩,⟨(R u50 Z849 50),Z1552,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3756⟩,⟨Z1039,(R Z1794 u67 67),(R u56 Z2812 56),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4055 u48 48) u112 112),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z1847,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z513,Z4166,Z513,Z513⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2067 57),Z3335⟩,⟨(R u70 Z677 70),(R Z1478 u125 125),(R Z2302 u61 61),Z3589⟩,⟨Z913,(R (R u32 Z1613 32) u64 64),Z2693,Z3826⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4076,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),Z1889,Z3098⟩,⟨Z556,Z1375,(R (R Z2141 u44 44) u58 58),Z3388⟩,⟨(R u71 Z717 71),Z1499,Z2360,Z3656⟩,⟨Z952,(R u50 Z1705 50),(R u113 Z2745 113),Z3862⟩⟩,⟨⟨⟨Z440,Z4112,Z440,Z440⟩,(R u56 Z1170 56),(R u70 Z1940 70),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z601 u5 5),(R u32 Z1392 32),(R (R Z2194 u44 44) u59 59),Z3472⟩,⟨(R u1 Z800 1),(R u32 Z1536 32),Z2398,Z3716⟩,⟨Z1001,Z1760,Z2787,Z3885⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4132 u48 48) u112 112),(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u6 Z638 6),(R Z1424 u96 96),Z2265,Z3521⟩,⟨(R u50 Z860 50),Z1573,Z2594,Z3776⟩,⟨(R Z1051 u69 69),Z1799,Z2817,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
