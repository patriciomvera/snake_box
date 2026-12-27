import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2390996 : Store4 := (node (node (node (node (node (lf 548883) (lf 68723570810925) (lf 136904835915945) (lf 11274616837)) (node (lf 1712273) (lf 128106595147973) (lf 1080995317913796782) (lf 12215058456)) (node (lf 12684861589) (lf 16174948559) (lf 3383707) (lf 128657088397396)) (node (lf 7315234853) (lf 14832853205) (lf 3359063) (lf 7315234853))) (node (node (lf 303109) (lf 13356277955) (lf 130857723322570) (lf 15704342533)) (node (lf 86321931657363) (lf 129207314800843) (lf 132506789224625) (lf 117659019165736)) (node (lf 2751766563) (lf 51132995510293) (lf 3424537) (lf 138553901154406)) (node (lf 1071953480082866342) (lf 1826911) (lf 3359079) (lf 1071953480082866342))) (node (node (lf 40134926082057) (lf 954873085387358340) (lf 8389501005) (lf 1523847)) (node (lf 6715326495144419672198) (lf 14832738507) (lf 140754200363192) (lf 136351522422836)) (node (lf 100617059377319) (lf 1540282755446358038) (lf 3326251) (lf 100617059377319)) (node (lf 1532051) (lf 122060556337312) (lf 3375473) (lf 1532051))) (node (node (lf 647185) (lf 118211393167559) (lf 7584211051) (lf 12080021521)) (node (lf 120409073868947) (lf 7449862223) (lf 141304224751857) (lf 15436562534)) (node (lf 8560118005452542083208) (lf 122610379350171) (lf 3162439) (lf 8560118005452542083208)) (node (lf 101716973658265) (lf 195720318304292) (lf 3187075) (lf 101716973658265)))) (node (node (node (lf 1335429) (lf 139100906021037) (lf 132506789159081) (lf 1490949)) (node (lf 1812127763) (lf 1044949476249747652) (lf 1974385) (lf 117657945423896)) (node (lf 14966595743) (lf 5839167571) (lf 3195149) (lf 126458199326806)) (node (lf 15906218155) (lf 121510733455565) (lf 3359067) (lf 15906218155))) (node (node (lf 1351813) (lf 1613893) (lf 130857655943338) (lf 16643981317)) (node (lf 117110136316053) (lf 1053962173398221003) (lf 9445818464106941382832) (lf 131952670539816)) (node (lf 3557105701) (lf 12544200348022960848916) (lf 3227941) (lf 136355548954736)) (node (lf 7583703081) (lf 1576312102422495310) (lf 3359083) (lf 7583703081))) (node (node (lf 7379382255801213173892) (lf 47833655337027) (lf 132507057873101) (lf 14362402902)) (node (lf 101715094462613) (lf 14832738501) (lf 2072701) (lf 14228570196)) (node (lf 127005875364007) (lf 122060220711062) (lf 3391797) (lf 127005875364007)) (node (lf 169328347742228) (lf 140752254009504) (lf 3482023) (lf 169328347742228))) (node (node (lf 1695879) (lf 127008023044291) (lf 7449960551) (lf 1523729)) (node (lf 6241361947) (lf 13893198023) (lf 141304157634800) (lf 16912957564)) (node (lf 129204361732267) (lf 120960977551514) (lf 3375433) (lf 129204361732267)) (node (lf 833265998702641304) (lf 1892455) (lf 3416479) (lf 833265998702641304)))) (node (node (node (lf 1597575) (lf 851282596235411612) (lf 1080992019110232232) (lf 13422362629)) (node (lf 10403111059) (lf 1663051) (lf 1657386792527724592) (lf 131951596797976)) (node (lf 2214830105) (lf 6107619411) (lf 3326221) (lf 138552827412566)) (node (lf 12684992677) (lf 139103053766813) (lf 3318163) (lf 12684992677))) (node (node (lf 188423) (lf 46734412161093) (lf 7315742797) (lf 1105937)) (node (lf 47830433718291) (lf 7315497035) (lf 2039929) (lf 12483723316)) (node (lf 99517413531813) (lf 14765695124) (lf 3326247) (lf 99517413531813)) (node (lf 132503030833321) (lf 14967038159) (lf 3178861) (lf 132503030833321))) (node (node (lf 630801) (lf 56630687899719) (lf 139104396091597) (lf 15704580202)) (node (lf 828750302635278472) (lf 5436465223) (lf 1711436585126035516) (lf 15704965226)) (node (lf 1384489) (lf 122060220711062) (lf 3522869) (lf 1384489)) (node (lf 12416639127) (lf 811043) (lf 3473779) (lf 12416639127))) (node (node (lf 927837191354318982) (lf 8486466157489704943750) (lf 132507192090855) (lf 14362001425)) (node (lf 6241361941) (lf 16040714439) (lf 3219847) (lf 126457259802696)) (node (lf 102816082649251) (lf 68725718605909) (lf 3342667) (lf 102816082649251)) (node (lf 12550758555) (lf 130857454854342) (lf 3359103) (lf 12550758555)))) (node (node (node (lf 873787397950718084) (lf 4765294659) (lf 13355938164705535475754) (lf 14362001413)) (node (lf 46732801122323) (lf 120410282221763) (lf 132507192074417) (lf 12215189544)) (node (lf 2885984291) (lf 6107586579) (lf 3260687) (lf 138553095848026)) (node (lf 16040468655) (lf 16980353229) (lf 3391845) (lf 16040468655))) (node (node (lf 1237127) (lf 97926090784102505085681668) (lf 7584194637) (lf 12080701492)) (node (lf 118209782161559) (lf 6241755205) (lf 3080313) (lf 119858847760436)) (node (lf 56627600613411) (lf 1761367) (lf 3457321) (lf 56627600613411)) (node (lf 1532087) (lf 14967087313) (lf 3162479) (lf 1532087))) (node (node (lf 1417373) (lf 98531217785703672605851654) (lf 1080994218401956012) (lf 16644104312)) (node (lf 120407194837147) (lf 6375989323) (lf 140754468700348) (lf 13423296584)) (node (lf 1333091880732508168) (lf 12765570287955625000986) (lf 3473729) (lf 1333091880732508168)) (node (lf 136901614297269) (lf 7315677221) (lf 3424633) (lf 136901614297269))) (node (node (lf 663569) (lf 1477224663142154308) (lf 132507192058031) (lf 16643981329)) (node (lf 12684861595) (lf 62127843434569) (lf 3449251) (lf 138551887888456)) (node (lf 1417261) (lf 68725718556749) (lf 3391829) (lf 1417261)) (node (lf 4094074909) (lf 136905372803303) (lf 3473791) (lf 4094074909))))) (node (node (node (node (lf 548899) (lf 68723570810909) (lf 128108608430249) (lf 11275378728)) (node (lf 1204243) (lf 128107132035271) (lf 1080995317913600174) (lf 12483493912)) (node (lf 14832345237) (lf 14027432137) (lf 3178761) (lf 131955623329876)) (node (lf 7315365933) (lf 14832853197) (lf 3408215) (lf 7315365933))) (node (node (lf 565253) (lf 13624713411) (lf 130857723322538) (lf 15704563818)) (node (lf 117108257235091) (lf 129207314768067) (lf 9445818464107210014928) (lf 119858042454056)) (node (lf 3557072931) (lf 1531274456545771588) (lf 3195163) (lf 131957099724906)) (node (lf 1450033) (lf 6376087639) (lf 3408231) (lf 1450033))) (node (node (lf 79790579942186610048679940) (lf 954875284410613892) (lf 8389500973) (lf 13422362631)) (node (lf 7896026205551422750854) (lf 15906480331) (lf 17181909176) (lf 138550545711156)) (node (lf 127005338443943) (lf 1540282755446259734) (lf 3178801) (lf 127005338443943)) (node (lf 1482805) (lf 140752388325536) (lf 3408241) (lf 1482805))) (node (node (lf 148439304372230) (lf 127008023060679) (lf 7584211047) (lf 12080783412)) (node (lf 837756402579759250) (lf 14027448519) (lf 17249050873) (lf 15704997994)) (node (lf 8560118009301034123400) (lf 122060556427466) (lf 3211591) (lf 8560118009301034123400)) (node (lf 136901614280873) (lf 195719646969892) (lf 3219847) (lf 136901614280873)))) (node (node (node (lf 1597573) (lf 139100906021021) (lf 136904835670185) (lf 1491077)) (node (lf 10134659219) (lf 936859236700815496) (lf 1657386792662171728) (lf 119856968712216)) (node (lf 10671579287) (lf 6107603027) (lf 3244301) (lf 128657222615126)) (node (lf 11879686309) (lf 139103053766869) (lf 3391835) (lf 11879686309))) (node (node (lf 1613957) (lf 4899512387) (lf 1941613) (lf 16644087928)) (node (lf 117110136348821) (lf 1679437) (lf 9445818463007429755056) (lf 136350717116456)) (node (lf 3557138469) (lf 1531274456545656852) (lf 3309861) (lf 138554572243056)) (node (lf 11216124826914660876304) (lf 14967070935) (lf 3391851) (lf 11216124826914660876304))) (node (node (lf 7379454313395251101828) (lf 56629748359235) (lf 132507057873069) (lf 15435874311)) (node (lf 101715631349911) (lf 15906480325) (lf 208915598770268) (lf 14362787926)) (node (lf 6715398561535624495238) (lf 14899929238) (lf 3424565) (lf 6715398561535624495238)) (node (lf 1387141674136010772) (lf 843875) (lf 3359091) (lf 1387141674136010772))) (node (node (lf 1433759) (lf 127008023109831) (lf 7449960527) (lf 1523857)) (node (lf 2214830101) (lf 14966972619) (lf 3162371) (lf 116561655005256)) (node (lf 102815948431523) (lf 122060489179290) (lf 3457353) (lf 102815948431523)) (node (lf 12685107371) (lf 1612349146651181126) (lf 3441021) (lf 12685107371)))) (node (node (node (lf 1335443) (lf 499761) (lf 1117020816129196200) (lf 13422862408)) (node (lf 1269907) (lf 58829979639883) (lf 132507192107217) (lf 136349643374616)) (node (lf 10805813401) (lf 5839151171) (lf 3162383) (lf 126458467762266)) (node (lf 15906349229) (lf 14832804045) (lf 3342687) (lf 15906349229))) (node (node (lf 319495) (lf 5167980613) (lf 7315742765) (lf 11274616839)) (node (lf 1252013892092182534) (lf 5436448837) (lf 3080313) (lf 109963242962996)) (node (lf 810740302977712260) (lf 14295793812) (lf 3375401) (lf 810740302977712260)) (node (lf 797232803100295312) (lf 14967038111) (lf 3244397) (lf 797232803100295312))) (node (node (lf 630813) (lf 56630687883331) (lf 139104396091565) (lf 16107044871)) (node (lf 828750302635262088) (lf 6376005711) (lf 141304224522429) (lf 16107618416)) (node (lf 26940786663461) (lf 1794139) (lf 3350935) (lf 26940786663461)) (node (lf 101717107859607) (lf 7181492323) (lf 3252619) (lf 101717107859607))) (node (node (lf 139273) (lf 1646665) (lf 132507192090831) (lf 15435874321)) (node (lf 6241624093) (lf 16040845519) (lf 3227907) (lf 128656283091016)) (node (lf 129204361715875) (lf 51133398294557) (lf 3178833) (lf 129204361715875)) (node (lf 103366643761306) (lf 130857454854310) (lf 3383707) (lf 103366643761306)))) (node (node (node (lf 1089541) (lf 5033730115) (lf 13355929156955920744490) (lf 14362386518)) (node (lf 29139004497941) (lf 129206375243971) (lf 141303419347177) (lf 12483625000)) (node (lf 2886000675) (lf 1744981) (lf 3293455) (lf 128658296356966)) (node (lf 11745452199) (lf 16980353181) (lf 3424613) (lf 11745452199))) (node (node (lf 1368199) (lf 117111478853827) (lf 7584194605) (lf 1490951)) (node (lf 118208171532435) (lf 7315497029) (lf 3080313) (lf 126455917625396)) (node (lf 1324080283297005574) (lf 52232641470535) (lf 3522857) (lf 1324080283297005574)) (node (lf 1499299) (lf 17248805085) (lf 3285391) (lf 1499299))) (node (node (lf 1679517) (lf 98531217821735768159698950) (lf 1135039063399170220) (lf 16912449543)) (node (lf 120409073885339) (lf 7449731147) (lf 139104060407996) (lf 14228602964)) (node (lf 1333091880732491784) (lf 12765561280206010400794) (lf 3522881) (lf 1333091880732491784)) (node (lf 101717107875993) (lf 6644342821) (lf 3449251) (lf 101717107875993))) (node (node (lf 1187977) (lf 1477220814650114056) (lf 131407411994831) (lf 16912449553)) (node (lf 14832345243) (lf 62127843418185) (lf 3482023) (lf 117661971955796)) (node (lf 3288703013) (lf 68725718556701) (lf 3424597) (lf 3288703013)) (node (lf 8389107765) (lf 132506789404873) (lf 1105925) (lf 8389107765))))) (node (node (node (node (lf 9518817198302440767492) (lf 103916399665325) (lf 136905372803273) (lf 12080021509)) (node (lf 1543675923) (lf 128107132035269) (lf 1080995317645164718) (lf 109961363914776)) (node (lf 8117414157133615939732) (lf 16174948553) (lf 3211529) (lf 136353669906516)) (node (lf 11879686315) (lf 16980353243) (lf 3424599) (lf 11879686315))) (node (node (lf 1122437) (lf 13624729795) (lf 1071986469458493610) (lf 16107044869)) (node (lf 117108525670547) (lf 981897982156300482) (lf 8892402629997261095088) (lf 126455112319016)) (node (lf 29140078370853) (lf 1531274456545771540) (lf 3244315) (lf 136355146301546)) (node (lf 3288703017) (lf 6376087631) (lf 3424615) (lf 3288703017))) (node (node (lf 110512261243017) (lf 954875284611965060) (lf 110016824881924623630434348) (lf 13422878792)) (node (lf 1253401) (lf 14027432133) (lf 16712007864) (lf 1523894)) (node (lf 127005875314855) (lf 122609976533143) (lf 3309873) (lf 127005875314855)) (node (lf 169328817643556) (lf 1153043565163184288) (lf 3441009) (lf 169328817643556))) (node (node (lf 1302663) (lf 118211393151171) (lf 62129856897103) (lf 1490961)) (node (lf 1286173) (lf 14966989007) (lf 17249050865) (lf 16107651184)) (node (lf 163830185680930) (lf 122060556427418) (lf 3227975) (lf 163830185680930)) (node (lf 136901614280857) (lf 1603340847549022244) (lf 3375485) (lf 136901614280857)))) (node (node (node (lf 1204359) (lf 139100905971885) (lf 1117024664621465800) (lf 1523717)) (node (lf 10403094675) (lf 1044949476249747592) (lf 1657386792662171696) (lf 126454038577176)) (node (lf 14966579355) (lf 5704933443) (lf 3260685) (lf 131955757547606)) (node (lf 12685025453) (lf 121510733455517) (lf 3277149) (lf 12685025453))) (node (node (lf 1105927) (lf 5167947843) (lf 7584194667) (lf 16912449541)) (node (lf 6641530511650192507012) (lf 5167996997) (lf 811091) (lf 138549740404776)) (node (lf 88253503491431971867082756) (lf 14765695172) (lf 3227943) (lf 138555109113976)) (node (lf 132503030849709) (lf 14967070927) (lf 3441003) (lf 132503030849709))) (node (node (lf 237585) (lf 47834058006599) (lf 139104127639757) (lf 15436144742)) (node (lf 88520954912905) (lf 15906611405) (lf 208915598770236) (lf 14631223386)) (node (lf 8486285992611741450374) (lf 14430027926) (lf 3473717) (lf 8486285992611741450374)) (node (lf 846777897163456660) (lf 876643) (lf 3391859) (lf 846777897163456660))) (node (node (lf 1695903) (lf 8486430125394151096454) (lf 7449927759) (lf 13422362641)) (node (lf 6241394717) (lf 16040714443) (lf 3187075) (lf 117661166649416)) (node (lf 129204227498147) (lf 1810525) (lf 3162443) (lf 129204227498147)) (node (lf 12685107355) (lf 1612349146651181094) (lf 3473789) (lf 12685107355)))) (node (node (node (lf 1597587) (lf 175925887369248) (lf 1925227) (lf 14227767301)) (node (lf 1220629) (lf 12175256455500821782594) (lf 141303419363561) (lf 138548666662936)) (node (lf 725166411895472272) (lf 5839151123) (lf 3211535) (lf 128657491050586)) (node (lf 8707709976289488486564) (lf 16980353237) (lf 3514795) (lf 8707709976289488486564))) (node (node (lf 581639) (lf 5704851525) (lf 68726792478797) (lf 11275395112)) (node (lf 118207768879251) (lf 6241787981) (lf 3080313) (lf 116560312827956)) (node (lf 810742502000967812) (lf 120960574849172) (lf 3408169) (lf 810742502000967812)) (node (lf 1499317) (lf 122610245099727) (lf 3309933) (lf 1499317))) (node (node (lf 630829) (lf 56630687948871) (lf 1135039063399416012) (lf 16107233392)) (node (lf 50029725442067) (lf 7449747535) (lf 140754468831452) (lf 16644489336)) (node (lf 1333091880732508196) (lf 51133398278219) (lf 3408193) (lf 1333091880732508196)) (node (lf 101167352037526) (lf 6913024035) (lf 3375481) (lf 101167352037526))) (node (node (lf 270353) (lf 44535120453701) (lf 132507192090799) (lf 15704342545)) (node (lf 10805813403) (lf 8781650092566125297862) (lf 3350935) (lf 131954818023496)) (node (lf 129205167055019) (lf 68725718605901) (lf 3342673) (lf 129205167055019)) (node (lf 1548349) (lf 127558852591782) (lf 3408255) (lf 1548349)))) (node (node (node (lf 73733) (lf 5033746499) (lf 13355938164155175485482) (lf 15435874309)) (node (lf 46732801155093) (lf 129207314784459) (lf 132507057856721) (lf 109962437656616)) (node (lf 1368227) (lf 51132995625029) (lf 3326223) (lf 131956831289446)) (node (lf 16040452267) (lf 139103053717709) (lf 3457381) (lf 16040452267))) (node (node (lf 1630343) (lf 117111747289283) (lf 68727060930637) (lf 1491079)) (node (lf 118209782145171) (lf 7315628109) (lf 141303956185273) (lf 128654940913716)) (node (lf 1324114368157466630) (lf 52232641372183) (lf 3195179) (lf 1324114368157466630)) (node (lf 1499283) (lf 17248788641) (lf 3309935) (lf 1499283))) (node (node (lf 1679533) (lf 118210990497987) (lf 1957999) (lf 16912539772)) (node (lf 120407194820755) (lf 6375989319) (lf 909407) (lf 14362820694)) (node (lf 101716168335497) (lf 12765570287405265141786) (lf 3195205) (lf 101716168335497)) (node (lf 136901614297257) (lf 7315431461) (lf 3473785) (lf 136901614297257))) (node (node (lf 1319057) (lf 1477224663142154248) (lf 131407411994799) (lf 92369177608216)) (node (lf 10805813397) (lf 12396576851988690042896) (lf 3514795) (lf 119860995244116)) (node (lf 4094042157) (lf 12839352759550854397980) (lf 3473749) (lf 4094042157)) (node (lf 8389107757) (lf 132506789404841) (lf 1089543) (lf 8389107757))))) (node (node (node (node (lf 1204357) (lf 139100906021045) (lf 136905372803241) (lf 12080685108)) (node (lf 1812111379) (lf 128106595131529) (lf 1076488969238724782) (lf 116558433779736)) (node (lf 10805829787) (lf 8855378520966094717072) (lf 3178765) (lf 138552693194836)) (node (lf 12684992683) (lf 14832853149) (lf 3473751) (lf 12684992683))) (node (node (lf 1220741) (lf 111063963566275) (lf 129758144315562) (lf 16107217008)) (node (lf 117108525703317) (lf 1053955576194228418) (lf 9445818464107209818288) (lf 128654135607336)) (node (lf 3020234789) (lf 1531270608053633044) (lf 3277083) (lf 138554169589866)) (node (lf 7583703085) (lf 6376054863) (lf 3457383) (lf 7583703085))) (node (node (lf 6198790635083801870468) (lf 1630279) (lf 139104396091627) (lf 14228185172)) (node (lf 1261025489527685140) (lf 15906513101) (lf 140754200363192) (lf 13423263816)) (node (lf 127005875298467) (lf 14899929286) (lf 3375413) (lf 127005875298467)) (node (lf 169328817643540) (lf 140752388227232) (lf 3457393) (lf 169328817643540))) (node (node (lf 1433735) (lf 127007486173379) (lf 7584211023) (lf 1491089)) (node (lf 1946378261) (lf 16040730831) (lf 17249018097) (lf 16644522104)) (node (lf 102816082665643) (lf 999920078253801626) (lf 3342663) (lf 102816082665643)) (node (lf 136901614182553) (lf 195720318058532) (lf 3391869) (lf 136901614182553)))) (node (node (node (lf 1335431) (lf 139100905971869) (lf 1117024664621465768) (lf 1523845)) (node (lf 1220755) (lf 1044949476249731208) (lf 1657386792661942320) (lf 128653061865496)) (node (lf 14966579351) (lf 5704933395) (lf 3293453) (lf 136353804124246)) (node (lf 15906250925) (lf 139103053766861) (lf 3342685) (lf 15906250925))) (node (node (lf 73735) (lf 5704818755) (lf 8389501035) (lf 16912523388)) (node (lf 1237015) (lf 6241755211) (lf 24831082578) (lf 12215287860)) (node (lf 95119098552483) (lf 120960574849172) (lf 3309863) (lf 95119098552483)) (node (lf 132503030849705) (lf 14967070879) (lf 3457387) (lf 132503030849705))) (node (node (lf 368657) (lf 56630151028807) (lf 139104127639725) (lf 15704342535)) (node (lf 101715631349909) (lf 8707854109071898132676) (lf 208915598639164) (lf 15436529766)) (node (lf 8486322021408760414342) (lf 122060220711062) (lf 3506485) (lf 8486322021408760414342)) (node (lf 12416639143) (lf 811075) (lf 3424627) (lf 12416639143))) (node (node (lf 1695919) (lf 8486466157489772093574) (lf 13503521126143666995278) (lf 14227767313)) (node (lf 4093878293) (lf 14966972615) (lf 3195139) (lf 119860189937736)) (node (lf 129205167038635) (lf 51133398294605) (lf 3195211) (lf 129205167038635)) (node (lf 103916399583387) (lf 1612345298024710182) (lf 3539325) (lf 103916399583387)))) (node (node (node (lf 1597603) (lf 1597507) (lf 13355938164705535475786) (lf 14228168788)) (node (lf 29138736029715) (lf 12175328513094859710530) (lf 132507192074449) (lf 98967321215016)) (node (lf 2617548835) (lf 6107586627) (lf 3244303) (lf 131956025983066)) (node (lf 11879702695) (lf 14832803997) (lf 3375461) (lf 11879702695))) (node (node (lf 1122439) (lf 5704884293) (lf 8389533805) (lf 12080021511)) (node (lf 118208171548823) (lf 7315529805) (lf 3080313) (lf 117659824472116)) (node (lf 1368103) (lf 120960574849172) (lf 3424553) (lf 1368103)) (node (lf 1532085) (lf 122610245099679) (lf 3342701) (lf 1532085))) (node (node (lf 9887797121271134814212) (lf 98530627489893313900199942) (lf 1135039063399415980) (lf 16643981319)) (node (lf 155033018785810) (lf 5302214727) (lf 140754468831420) (lf 16912924796)) (node (lf 10920688686960707141640) (lf 12765570287955625001034) (lf 3440961) (lf 10920688686960707141640)) (node (lf 101717107974313) (lf 7315677253) (lf 3408249) (lf 101717107974313))) (node (node (lf 401425) (lf 44535120437257) (lf 132507192058063) (lf 16107044881)) (node (lf 10537361557) (lf 1712209) (lf 3416479) (lf 136352864600136)) (node (lf 129205167022243) (lf 68725718605853) (lf 3375445) (lf 129205167022243)) (node (lf 4094074925) (lf 130857387475110) (lf 3441023) (lf 4094074925)))) (node (node (node (lf 172037) (lf 5570617411) (lf 131407546245323) (lf 15436128358)) (node (lf 46732801187861) (lf 120410416439491) (lf 141303419314385) (lf 116559507521576)) (node (lf 1351717) (lf 46734814781461) (lf 3277079) (lf 136354877866086)) (node (lf 16040452263) (lf 139103053717661) (lf 3506533) (lf 16040452263))) (node (node (lf 1122313) (lf 918844288368394372) (lf 68727060930605) (lf 1523719)) (node (lf 118209782210711) (lf 13758980293) (lf 17181909224) (lf 131953475846196)) (node (lf 127004935774371) (lf 1540282755446358086) (lf 3309867) (lf 127004935774371)) (node (lf 1532067) (lf 140752388325584) (lf 3342703) (lf 1532067))) (node (node (lf 918828892453732484) (lf 127007083520195) (lf 62129856929895) (lf 11274616849)) (node (lf 120409073901723) (lf 7449731143) (lf 25636487262) (lf 14631256154)) (node (lf 6789194545579406164104) (lf 122610379350219) (lf 3342661) (lf 6789194545579406164104)) (node (lf 136901614297241) (lf 195720318304324) (lf 3539321) (lf 136901614297241))) (node (node (lf 1450129) (lf 1477224663142137864) (lf 1080995317913796814) (lf 98966247473176)) (node (lf 12684894365) (lf 12396716465226540220432) (lf 3547567) (lf 126458065109076)) (node (lf 4094009381) (lf 12839492372788972978204) (lf 3490133) (lf 4094009381)) (node (lf 8389107741) (lf 136904835915977) (lf 1089553) (lf 8389107741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd32397c14507e9 0x17cc2ea47318172 0x1cce25784b50b96 0x132c39ac4f90bd5) (w 0x1ce628a80628e6f 0x18c27785e30a29 0xa7c113473b800a 0x1cf61318346853f)) (q (w 0x10dc39fc1fb0999 0x113c226805e8e83 0x14042ea84b2889b 0x13ac2f085068e87) (w 0x1d1e002874580ae 0x123a4c2a3084d 0x117c1f644eb89d6 0x15c27885088e97))) (q (q (w 0x113228ac5150a13 0xe3c02f474d8416 0x1409587448e9f 0x160428085768e8b) (w 0x1d4627d859c8aef 0x169a3a9c0e106c9 0x17a42eb47558b92 0x7ca3acc5990eaf)) (q (w 0x7b41b2475b82ce 0x1d7e16184d48ebb 0x1d86161818900bd 0x16a23b1c3cd0839) (w 0x1d962f285a98be6 0xf34217873f082e 0xf3421784168ecf 0xf3421684188ed3)))) (q (q (q (w 0x13bc1e780048ed7 0xb043af44f189e2 0x1db61e583e08ebf 0x16823b7c23507c5) (w 0x139c25f47718be6 0x15223bac3f90ee7 0x1dde25c87578eae 0x15923bcc30b064d)) (q (w 0x176c2fb45658ba6 0x12ea3bec5850ef7 0x1dfe29c84fb0bba 0x7223c0c2630699) (w 0x18323c1c021003e 0x14b23c2c6090372 0x17242ee452d8ba6 0xf2c1f147878ad6))) (q (q (w 0x175c27b85990f13 0x1e3612783ea8f17 0xf8c3c7c7590971 0x1e4e3b885d48f23) (w 0x17cc2f8479587d6 0x15323ccc5d50f2f 0x7241f1879b8ea2 0x78c262479d8796)) (q (w 0x1e862f485788f3f 0x153e2bf85950a9d 0xc9c2ce85c90af9 0x1e8e27184c28b2b) (w 0x12da27ec4fd0afd 0x175c25b457f8f32 0x15e43d2c4f70f33 0x154627f85508f4f))))) (q (q (q (q (w 0xd423d4c38106c9 0x13dc2d147ab876e 0x8c00f87788f5b 0x1ebe2f485e68ef3) (w 0x12ec26787b18bae 0x14e627d85388f67 0x8c00f8309064d 0x1ede23384de8f6b)) (q (w 0x1ee619f82df09bd 0x148a3ddc4370ed9 0x176425a45238bc6 0x13e42ec47bd89f2) (w 0x1766131834e89f3 0x17a3dfc405097d 0x17a42cc47c188a6 0x1f0e1d5834a8b33))) (q (q (w 0x15223e2c57f09bd 0xb5426f45498bd2 0x1f260ec84c28f8f 0xfc23e5c24707d5) (w 0x166429a47cd84c6 0x1f3e0a283f28a6b 0x1f461e5846307d9 0xfaa3e9c3cb07dd)) (q (w 0x1f5e23187d58796 0x152a3ecc7350af5 0x11443e047db8e6a 0x8c01087888f83) (w 0x1f6e3ed84ce8fbb 0x14da3efc7970b2d 0x11b426f45378bb6 0x14ee27f853a8fc3)))) (q (q (q (w 0x132a3f1c1d90989 0x88413647e5886e 0x1fa63ee861c8fcf 0x14723f5c7df09bd) (w 0x164c28ec06309ea 0x1f1e16987c68b27 0x165a3f6c25107d5 0x6a40ad47ef8ee2)) (q (w 0x1fce0f284c28fe3 0x16122c0c5f30b01 0x1df419f45858bb6 0x1fd63cb85e48efb) (w 0x15f427d859d07c5 0x15f623187ec89f7 0x15aa2cec45d0f89 0x1e9c193456b8b92))) (q (q (w 0x18543d387b48fef 0x12ac0cc84a28ff3 0x1fee0d784a88957 0x1dba3fec45d09bd) (w 0xe443a747ff895a 0x20060a281628e9f 0x136426b839f0f81 0x88c15f82429007)) (q (w 0x15b62f0856c900b 0x166a3d2c7a50bcd 0x20261ef88078e6e 0x132a405c1fb099d) (w 0x94419f480d885e 0x13ae27684ea901f 0x175c27b85e70e7d 0x16541ef44ed8972)))))) (q (q (q (q (q (w 0x8d43c783de9023 0x8d41ef4813885e 0xc2404e8324902b 0x141e2838056902f) (w 0xfb22d0c7430b41 0x10bc39f474388d2 0x106415882949033 0x13d42b8441d883a)) (q (w 0x18a27ac541052a 0x178c27745158a2a 0x44404d80c689df 0x31e21683de8137) (w 0x10bc2664111879a 0x10c411b83de8a83 0xc3c3a3481b879a 0x139426a481d861a))) (q (q (w 0x20861d08362903f 0x166a411c23307bd 0x54c24647358e6a 0x209e23483ea904b) (w 0x165227fc4ff0ab5 0xf822adc815046a 0x20ae1e688298f1e 0xdaa3bbc7770395)) (q (w 0xf341f0482d854e 0x20c61c284d8905f 0xfda419c14707e9 0xc243994147828e) (w 0x20de1848324906b 0x137a41cc78f0edd 0xc24191483b88c2 0x20fe11a8322907b)))) (q (q (q (w 0x1752420c1a90919 0x4a40e448438b02 0xcfc2bb8322908b 0x15de1848251046a) (w 0x211e2c185e90b99 0x140628085cb095d 0x172e33381b90cd5 0x4a40e2879b0edd)) (q (w 0x16962ed85a48cd7 0x1eb42e648498bee 0x212e04e81c88f5b 0x20fa426c42b07bd) (w 0x1db227bc4f70af2 0x118c3e245798252 0x21463d287e4909f 0x34a3fac7f509bd))) (q (q (w 0x17cc2e048538152 0x17c624585c18be2 0x15462f785510389 0xf7a3edc7db0389) (w 0x1e944054855886e 0x1d963b2841890af 0x20b600a80e11059 0x169e2e485a707d5)) (q (w 0x94442cc33f0b0e 0x217607380d690b7 0x18a3cac7950965 0x13dc2eb45178a2e) (w 0x1df426f44f78966 0x2186216882e90bf 0x171a3d3c7a70645 0x4fc1f945c78b92))))) (q (q (q (q (w 0x137c3bd85ce827f 0xf2c231877b895e 0x9e611a827890c7 0x21961e584371029) (w 0x122a433c09301c5 0x7d43d94869886e 0x176c2a581c690d7 0x17e2436c80b0bd6)) (q (w 0x176c29045a78b4e 0x166e2ed859a8a43 0x8d419187370af5 0x15ee2ed857a8e6f) (w 0x215239bc4370e6d 0x6a424848558796 0x13ee27d832290df 0x2cc28c85bb0a3d))) (q (q (w 0x17842dc40b380c6 0x9c01583348a33 0x12bc423833e8a3f 0x9c08087c08b73) (w 0xfac3f783de908f 0xa9e11182a68fdf 0xfaa289c5e10a25 0x1eb612884af0f5a)) (q (w 0x21c61e583cd0e35 0x20fa439c23509f5 0xc2c439483f8616 0x17362e684ae90e7) (w 0x21d602d805d0421 0x17a43bc2d1067d 0x17a43cc3990736 0xd0a43dc39f073a)))) (q (q (q (w 0xd0e12884b31086 0x64c07c875f00bd 0x1364421c36506c6 0x16422c487d8716) (w 0x17842b0487f80b6 0x115402e84568ac3 0x13343d785c288ab 0xf2c1f64457891a)) (q (w 0x220623484de8bc3 0x1332441c40b098d 0x1c022f3c5e90bce 0x178c2ae4885885a) (w 0x13be27780048abb 0xf7a443c7bd0b89 0xc4419f4889895a 0x1644287488b8746))) (q (q (w 0x80c267450f80ae 0x144e2898062911b 0x17a447c0f1099d 0x175a448c4490896) (w 0x17a42d545e78bce 0x152e2ed854a8b57 0x16ba2f3c5e7096d 0x9d424545af8b92)) (q (w 0x201601588048b93 0x4ca153c2bf054d 0xa409a41338052 0x4d601582448053) (w 0x90a11fc02b047d 0xec0a642438056 0x53e01d814e829b 0x52a061c0390185))))))) (q (q (q (q (q (q (w 0xe4060414b8076 0x12601b80488183 0x452023c037008d 0x1fc0d9407d80fa) (w 0x9e01380ac80ff 0x12a040c081060d 0xac1204037806e 0x12e01e826c8057)) (q (w 0x9c2056c03d04dd 0xf43f34115807a 0x90603c82fe8367 0xbf200ec01d0085) (w 0x8c11c404380f2 0x91601a82588473 0x95a12cc03504b5 0xcc09e4257806a))) (q (q (w 0x4ee019813a827b 0x6aa096c0210259 0x79c44141ab80ee 0x9b61e587ee84b7) (w 0x15a002c4f30009 0x142c02b426f8a1a 0x15e288805684e3 0x12ba031c51b00c5)) (q (w 0x173c25742fd8ba2 0xc1e2f9858885ff 0x1732257c5e90b15 0x176c17f44f38bd2) (w 0x142e2f1853c85ff 0x14a2286c5e30add 0x174c00245118ba6 0x9be2dd826e800b)))) (q (q (q (w 0x14c2031c59100c5 0x154c02b451b8aa6 0xe601c801880af 0x62034c0690031) (w 0xb400c45298bf6 0xee01d8018805b 0x6201ec03d0031 0x19c00c406580ca)) (q (w 0x14c6318801880cf 0x6229ec6410031 0x193400c45538c6a 0x162631c80188adf) (w 0x622c5c6450031 0x196400c45918ca2 0x173632e80188b77 0x622e7c63d0031))) (q (q (w 0x192400c45d18c8e 0x6632a80188ba7 0x1c2006c00d00e1 0x44038400f801e) (w 0x1cc017801c8023 0xbe0128048803b 0xda023c025008d 0x6c2944025804a)) (q (w 0xb62fe802c8037 0x14f201bc5ff0a61 0x180c2a940498c1e 0x14a630f856e80e3) (w 0x162a298c6070b11 0x188c2c8453d8c26 0x15be31585ba8aa7 0x173a2c4c62f0b99))))) (q (q (q (q (w 0x185c2e8458b8c16 0x16ee30d85d28b23 0x1db200cc6270031 0x62421445cd824e) (w 0xa8c11341898842 0x17461ff84c48b9f 0xa741af823f0659 0x77c35745d38546)) (q (w 0x62422d45db8cfe 0xec1fb445b8842 0x16c07145e3807a 0xccc081832c8bd3) (w 0x9603d80248207 0x1ee21b842f0e45 0xf7a2f9c3cd07bd 0x17f643885fb885e))) (q (q (w 0x105a2ffc10d01c5 0xf4c3a1445f88be 0xf401c834c8c07 0x182e1fd83f08c0f) (w 0x108a309c8910841 0x56a30bc1771122 0x10bc368461b8082 0x5a60b484248c3f)) (q (w 0x1c22212c5230e71 0xf2c37f46238796 0x18ae11b83228c4f 0x89c16582c909a9) (w 0x10cc2e6462f8ebe 0x109621280d68c63 0x12fa31ac1df0985 0x11a43bd463987fe)))) (q (q (q (w 0x15b4283463d87a6 0x19160d4848e8c83 0x1f12092c1250389 0xbdc253464788d2) (w 0x193609c873a8c93 0x1452328c0b90695 0x16da32ac6730c96 0x1232cc44500ae)) (q (w 0xc3c27543198632 0xc7c1f1465d861a 0x11c41f8431f895a 0x1dee1b7862a8e87) (w 0xcc23f3c3cf052d 0x2342ff47ef8716 0x40402f875f06d2 0x64c28f887d0fde))) (q (q (w 0x147e1c584d909aa 0x135a2ffc2eb054d 0x210c26a47ef889a 0x4a41f3484389b2) (w 0x220e2eb859910fb 0xea449c04104fd 0x71a44ac011001a 0xc241a04897813e)) (q (w 0x5b60b684229133 0xf9a44dc3cd0e15 0x1ffc191489d846a 0xf3439247ff846a) (w 0x1cc03b815a913f 0xc3418784ee9143 0x13c61e884f09147 0x9ea452c3fb0f99)))))) (q (q (q (q (q (w 0x118435f48a7846a 0x118c35d48a98d7a 0xf3435e48ab8d7e 0x22be11b8514915b) (w 0x1df61d3877d0fc1 0x1ee2458c2df067d 0x26419247b9874e 0xc541a048b3861e)) (q (w 0x3c2b74085810a 0x22de0078070916b 0xdf61be826f0b19 0x163637f84630e05) (w 0x34008800f0a61 0x110c26646638cc6 0x173622185cc9173 0x175c422c5491089))) (q (q (w 0x22f613e866c9177 0x9a45dc8bb0969 0xfda45fc0f7011a 0x4341b441498292) (w 0xd64157835c9183 0x23064608362855f 0xa061108281047d 0x11b412785a70fc1)) (q (w 0x169e04a8334849f 0x8fa461c8bf0669 0xfb2462c223057e 0x1db209cc3d50272) (w 0xf563e88437104a 0x131221fc43f0999 0x12b419f482587f2 0x10e443e48c787d6)))) (q (q (q (w 0x15c2ba48c9846e 0xf4c27948cb8086 0x233e1ca84d8919b 0x2282468c3950661) (w 0x8d408848a18252 0x1e403b848e91a7 0xbf63a882fc91ab 0x44446bc7df1075)) (q (w 0x225246dc6a711b3 0x10a46ec3b30762 0x153c19348df8ae6 0x2186094886091c3) (w 0xcc21d4c5930751 0x88411f45938702 0xccc1c9828091c7 0x10445348e58662))) (q (q (w 0x239e0c98210914f 0x202474c3090d3d 0xb9416284bf050a 0xe5419b83c90786) (w 0xc1c1ab42e589c6 0x10dc24848eb8bca 0x217a476c07900ee 0x71a42fc467049a)) (q (w 0x2743abc4b70eae 0x23c6045802691df 0x19b2479c3a509bd 0x23d603c807304fe) (w 0x6ca47bc2290659 0xfca47cc34d05de 0xe943f048fb88e2 0x3c008803891fb))))) (q (q (q (q (w 0x1d2e1e9874a91ff 0x7ec480c54b0389 0x25e04b81c69207 0x5860a281dd02c1) (w 0x302482c2dd0e71 0x153c19249078216 0x3cc0be85088a9f 0x17b426584cd120a)) (q (w 0xbec13a83df0ea2 0xf2c21b848b091a 0xcb20bec03508c6 0x132c114866f06da) (w 0x166c3d783df10ca 0x10dc46a85c50b86 0x142448248658796 0x5fc11980f31213))) (q (q (w 0xf7c3ee84cb099a 0x170c2cd87af0eda 0xd41e584370b8a 0x17b410984cc8467) (w 0x12340be87dd0ea2 0x219423184370466 0x17241ef417d88c6 0x17dc2fc859b0b8e)) (q (w 0xf2c21b817d09be 0x1cfc096417d88c6 0xae4079850f0a56 0x133446a817f022e) (w 0x1f743e883d50996 0x1ebc2e3876d07be 0x17d42fc859b0b4a 0x118c1e584370bee)))) (q (q (q (w 0xb7415980428467 0x132c15a804287ab 0xf541ef87510bda 0x235424585130ae6) (w 0x5f401a83cb086e 0x118c11984df05ba 0x14ae01a890887ab 0x13bc11c830f05fd)) (q (w 0x172615c81170aba 0x158c12b833b05fd 0x1f4426582190b92 0x1ebc3b683df0fba) (w 0x17142e1859b0b4a 0xd40be82dd07aa 0x8cc26f83cb086e 0x84c246417d88c6))) (q (q (w 0x16943d785c5099a 0x118c0be83eb0b46 0x13ca0bec4370796 0x80445c423387a2) (w 0x158e091874487ab 0xf7a2e4c3d105fd 0x40417242fd85fa 0x42403e42e581fe)) (q (w 0xb1c084c3bf0792 0x13640c982e500be 0xda2172c39509aa 0xe0445f83650ba6) (w 0xad446545d38b26 0x133426581ff03fa 0x1d162cc85c28bf3 0x11841ef88659082)))))))) (q (q (q (q (q (q (q (w 0x4a448048b9879a 0x592485c1fb1213 0x221c245490d8236 0x243e18283c8910f) (w 0xda208ac2210229 0xb2c02f491181b6 0x136426a82090416 0x1352489c51f0716)) (q (w 0x82c43d805f0596 0x83c02f49158412 0x95439d4917841a 0x4ac417491984a6) (w 0x246e1758368905f 0x1d1a48ec4370031 0x27c3a3c237045e 0x193632683ee923f))) (q (q (w 0x1332307c1b90c1d 0x12b419349218bd6 0x24960d481549247 0x2382493c1e70985) (w 0x8d43b781c9095a 0xf4427548e18252 0x183c2c54929879e 0x1e0058009000e)) (q (w 0x20aa004c1291051 0xf5c191400b8252 0x722307c7a109e6 0xf6c193482b8642) (w 0x1ebc30784ca9257 0x24b60ba84228c1f 0x24be2c581b90091 0x24c609581f70389)))) (q (q (q (w 0x20da42fc3a710bd 0x20f2499c0f301de 0xc9249ac2b3056a 0xf3439949378616) (w 0x86e10d82949273 0x10fa49dc3790995 0x21c06b443f8402 0x24fe15c84ca927b)) (q (w 0x144a4a0c44110fa 0x52c1fb494388d6 0x251e27184d8928b 0x13124a4c40703d1) (w 0x93419f494b8802 0x7e444b424d874e 0x253616e83ea912f 0xc92092c1f70249))) (q (q (w 0x20524a7c30b06e2 0x902491c2351246 0x9fc120c27b05a2 0x254608b81c484f7) (w 0x155626687af0aa9 0x115e0d481fb08ad 0x254e1b182f30841 0x13520b0c40102c1)) (q (w 0x11cc210495589c6 0xe8c1a049578542 0x8ac1e783e28683 0xd06188834092b3) (w 0x1f824adc17d0031 0x15240e4495d874e 0x694093815492bf 0x69648585ea82ab))))) (q (q (q (q (w 0x4ac0e549619016 0x138c25f41f783ee 0x117409b83f292c7 0x8d42ca88e092cb) (w 0x259e1fe87ce8b2b 0x13324b4c3a31075 0x224a0fec44303fa 0x24b2120c0410482)) (q (w 0xc7c279496b88fa 0x131a18fc59912be 0x16524afc1dd080e 0x25be184896d813a) (w 0x158a4b8c1230391 0x13422b1c237045e 0x178c29444d183f6 0x1ce24b9c45d08c6))) (q (q (w 0x1c4b9497585a6 0x25de22e83f692e7 0x137a4bcc0f901c5 0x1e3c088497b8746) (w 0x25fe165823e92fb 0x11323a6c0070e99 0x1c02f444d800e 0x1d86003876080bf)) (q (w 0x1f023a7c0070e9d 0x1c40147c1800e 0x224600388909007 0x21ea43cc00710f1) (w 0x1c2f1487b800e 0xf6003803c8bc7 0xea303c0070c0d 0x1c034403b800e)))) (q (q (q (w 0xe6003803880d3 0x184a032c00700c9 0x1c0334613800e 0x185e003861680cf) (w 0x210a44ac0071129 0x1c1724843800e 0x1fbe00387ee85cb 0x237247fc00711fd)) (q (w 0x1c48b48dd800e 0x24560038914922f 0x1452003c0071225 0x246c1b24913834e) (w 0xf661ec81c49237 0x2606011802107cd 0x3c00680110b15 0x110441146678cce))) (q (q (w 0x260e0a183f29047 0x13624c2c305077d 0x1f02107c44d041e 0x261e26c84d50416) (w 0xd741ab80e90849 0x1f0410484d681d3 0x10964c3839b10f2 0xc624c4c0f501c5)) (q (w 0x7940234317862e 0x1604463404783c6 0xc5432643198ee2 0xcfc23684ad0626) (w 0x19363b885810632 0x162a3b8c4010f3d 0x105a3cfc1bf0382 0x6d436248c7885a)))))) (q (q (q (q (q (w 0x10824c6c1b71317 0x454147498f844a 0x2a41984115851a 0x34404580c2851f) (w 0x1e5c3db40c381a6 0x1d442f6873e81a3 0x264e07083689323 0x132a4cac1f50395)) (q (w 0x10dc404499786e2 0x80c44781ca9013 0xf82447c5490f5e 0x111c40f4999885e) (w 0x137c4a18506903f 0x267604e855a9337 0xd8a4cfc1a90429 0x24ac42549a18546))) (q (q (w 0xb4c170848a9257 0x1fc602087f09347 0x1ee62c087970f71 0x72a170c2e11161) (w 0x69439f48b1813a 0x269e18487a6934b 0xc8a4d4c1df0989 0x133a4d5c3790462)) (q (w 0x26be0ff89ad86f6 0x13524d8c4850845 0x89402549b3888e 0x26de21d8506936b) (w 0xc8a4dcc3090a01 0x5401348899112 0xf2c2cc83de9377 0x45c1f049bd8bae)))) (q (q (q (w 0x6ac10a49bf87a2 0x1e842cc88889383 0x5de0bb84229113 0x136a4e1c7cb0515) (w 0x4a42a84207840e 0x52a268c4d1138b 0x4c013414b823a 0x225600788948027)) (q (w 0x34008800f0bc5 0x1cdc36349c78b96 0x3400885288e6f 0x241a4e4c5cb001e) (w 0xba44da49078122 0x241601a8904936b 0x209a4bac07912e9 0xf34463482787a6))) (q (q (w 0x195630e8654918f 0x158a48cc0351231 0x1bc24045638042 0x3dc02f447f88fe) (w 0x10cc41744818b96 0x17f620a85fc905f 0x1a9245cc42d1171 0x172c44a49cb9216)) (q (w 0x273605f834a912b 0x162244ac19f1129 0x172c0078011001a 0x27461e583de939f) (w 0x23fe2e5800d11fd 0x38a4e9c80b0d7d 0x10dc37249d58122 0x2766094869a93af))))) (q (q (q (q (w 0x276e11a825104d9 0x17ea4eec251104d 0xa443b445fb879a 0x1fd63fa880c93bf) (w 0x1fa4f0c23504d9 0x5f435f49e3830a 0x42c048898893cb 0x262617b848a8123)) (q (w 0xd6a05dc0bb00c9 0x11a435e493d927a 0x3cc0bf851493cf 0x10bc40683e11046) (w 0x1f24f4c3cd0a82 0xf2c40a49eb81fa 0x42e08589d493db 0xa9617482250549))) (q (q (w 0x83e2e5820f09a9 0x3c00680110091 0xe5c02f49d58b96 0x3024f7c5cb0726) (w 0x3ec08549f18116 0x172c00888b693e7 0x172c2268422916f 0x1efe27387be93eb)) (q (w 0x22d62e580111169 0x17a4ccc3cd1331 0xe262e5838d0712 0x4ac3b681830389) (w 0x1d362e5874c93ef 0x17a226c5cb0899 0x172c017405f8b96 0x1d862e58760805f)))) (q (q (q (w 0x1f023a7c5cb0e9d 0x172c40147c18b96 0x211e2e588469007 0x21e2448c5cb1121) (w 0x172c43d48798b96 0x462e5801090f7 0x3a006c5cb0019 0x172c309400f8b96)) (q (w 0x185e2e586168c27 0x210a28fc5cb0a3d 0x172c17248438b96 0x1fbe2e587ee85cb) (w 0x245a46ec5cb11b9 0x172c48a49178b96 0x1e2e58006922b 0x10924c3c5cb130d))) (q (q (w 0x172c02344258b96 0x15042178764808f 0x139421245cb879a 0x1d96104805e884b) (w 0x127c1e149f98416 0x5ce0b9800e893f 0x245a4fdc3770a29 0x136426a845188a2)) (q (w 0x27fe216870a93fb 0x135c26a839d122d 0x1312228c80308a2 0x280e2058a0183ba) (w 0xd8c06d829d00bd 0xc242dc4a0586ca 0x3400785ba8b73 0x3401e45bb8022))))))) (q (q (q (q (q (q (w 0x9c2503c26904d6 0x11e447f45118a22 0x11ec47f4a0988ee 0x21941f04a0b88fa) (w 0xec40404a0d885a 0x9a41fb4a0f8792 0x284e134803c9423 0xcb250ac2a30841)) (q (w 0x97c3974a178776 0x40c013472f8806 0x15144e040278666 0x218421688649433) (w 0x6f40dd892e9437 0x4c609881cc943b 0x23fa0e6c7a50e81 0xda23d2c47308ea))) (q (q (w 0x135a47fc91b054e 0xf22106c20d08a6 0x178248dc2c50592 0xa7430945a18b42) (w 0xa141df4a1f80be 0x288e4fc84da9443 0x289638681110e15 0x289e38088d90e05)) (q (w 0xd8a514c3cd0f21 0x1f7c1ef4a2b875a 0x1ca400586be8fbf 0x1c6a005c7230d52) (w 0x4a43534a2d9172 0x28be1f185fd0d7a 0x28ce2cd8a3190e2 0x28d636e83090db5)))) (q (q (q (w 0x28de38183090e19 0x38a51cc5991461 0x5f43724a3b81ee 0x1a94516871c947b) (w 0x1c9c216872a945b 0xb1409a4a3f80f6 0x542f44a41850a 0x1ca2015c02b026a)) (q (w 0x1ec26645e982fa 0x1c9c063872a80f7 0x2360468a3a818f 0x251251dc97909b5) (w 0x25f437249458802 0x1c82521c6e30dce 0x181a522c72708d2 0x291e1da8011001a))) (q (q (w 0x1ac24f3c9e70d75 0x88c03449d993b2 0x21244134a49854e 0x1b8423186e49497) (w 0x293e24189c6949b 0x29263a98a4906c5 0x17a639685e90e3d 0xd94528c08d0661)) (q (w 0x1ebc26580c694a7 0x269c39640c78b32 0x1c3a52ac7070e22 0x17742598705107a) (w 0x295e2cf875109fa 0x296639688090e51 0x1e64063ca3f018d 0x29763c785f294b7))))) (q (q (q (q (w 0x297e1a7810b06d5 0x1e9a530c14507ed 0x1c42531c6db146a 0x17a532c7070612) (w 0x28e42eb4a67870e 0x6fc0994a398966 0x7040df860694d3 0x29b6204823e94d7)) (q (w 0x1c8a537c16f084d 0x170c246872b101a 0xf7c3a885990bda 0x1c941e68a588ea3) (w 0x1c94088872894b3 0x29c652b8a25134e 0x29c438181110e01 0x101411f4a5794ae))) (q (q (w 0x29a60db8a6894e3 0x29ce16483810485 0x29d638e84690e45 0x29d423184610e35) (w 0x29de40686e294eb 0xa9a514c1291451 0xa9e1b18a5300da 0xd8a529c1290d85)) (q (w 0x29e6462823f0592 0x29ee368861f0be5 0x1b8c23485fd0e41 0x17542cc879709be) (w 0xda253ec4b30bae 0x29ea53fc3af10ce 0x12d437485d70b32 0xe8453e4a818dce)))) (q (q (q (w 0x11a43f54a7d8452 0x1c94396871f0bfa 0x1fae11483a114fa 0x122086c10d0119) (w 0x192024c1bb037a 0x29fc1b1416d82da 0x104c238842094fb 0x4341b44a7f918a)) (q (w 0x1243624a8386c6 0x3740b6805e8093 0x2a0c19840d981b2 0x5b60b9842281bb) (w 0x5ce1a6808b0c0d 0xa9c47f810d0661 0x181e18482fc854f 0x1f7e53a87df09bd))) (q (q (w 0x362541c17d0da5 0x62542c06b090a 0x273c4e4800f10aa 0x256a42ac78f001a) (w 0x344e789c9001e 0x10840ce842692b7 0x1fdc07887a6950f 0x4b6288812c9513)) (q (w 0x1812288c09d0fed 0x267c35247838f06 0x28ae1508a2a933f 0x28ac1d78a8506c9) (w 0x219e07c8866950b 0xf124a9c2a112a5 0x3640838495092e 0x224a06cc3af06ca)))))) (q (q (q (q (q (w 0xbbc02544958f0e 0x1b8c23486e08097 0x224e07682148f0f 0x1e4e23487930fd9) (w 0x1ac2545c3ab06c5 0x202c3584a8d83f6 0x17ac2cd8a7a951f 0x2a4e2cd85f29523)) (q (w 0x19c034806512b5 0x1084543848492b7 0x166453d86d6890b 0x29ee36a84b30bae) (w 0x19c034806510a9 0x191c3904a958ade 0xf4c3c94a978e5a 0x1c4439386f90966))) (q (q (w 0x23623c9c72d0e42 0x154c52480190742 0x2a6e0db80489533 0x19c0348065149d) (w 0x12cc21b8882953b 0x14c42c4801900e2 0x294c35648838ade 0x1c4514855294a7)) (q (w 0x2a72514c56f0a62 0x8a454c4a9f837e 0xbbc17983f69533 0x3840df8a989543) (w 0x28a254cc04911fe 0x23144c981bf0452 0x2a6c54c83fb07fa 0x1d4c4414a298092)))) (q (q (q (w 0x644b987c49107 0x25ce1d081c10ade 0x12454d82291106 0xe842ce856e9107) (w 0x231453c89930842 0x28a402488830806 0x281410484da8b3b 0x16744b988838092)) (q (w 0x29fa2ceca290092 0x16724b9c3fb07fa 0x1245148973037e 0x14a432385528b3b) (w 0xe842ff89930ade 0x154e2ce80491492 0x154a323ca7509bd 0x1e2a2a9c049037e))) (q (q (w 0x14a403884b50252 0x6523c5c56f0a62 0x1d742118a690932 0x28140b7859d081e) (w 0x215224cc5530092 0x29b40df856f00ce 0xafc15080df0932 0x1d4c1b183651106)) (q (w 0x154c2ce80490452 0xda40f784268933 0x7ac03389b083df 0x6fc4a981eb8382) (w 0x8a40e0878a90ab 0x1e2e2ce80491536 0x1e5c3fec7fd143d 0x264c2b784b50baa))))) (q (q (q (q (w 0x29b402d805d057e 0x154c02481bf0f16 0x2a5224cc4990742 0x6fc11484db0382) (w 0x21542ce84990092 0x154c2ce80490932 0x17402d87fc8933 0x1e5c53c83a114e2)) (q (w 0x14c409487890b2e 0xfe429482291536 0x23144c9840700e2 0x1c624c8049080a) (w 0x256a298c049037e 0x154e46283ff0382 0x154c1b481f1084d 0x14c402481bf0932))) (q (q (w 0xffc0f5453189b6 0x6fc24c82eb118a 0x14c402481ef0092 0x1d7402481bf00e2) (w 0x162a038c0490a62 0x17fc0df89930372 0x7ac0df8a4883d7 0x42038c0710092)) (q (w 0x7ae4608953150e 0x1b3c0f7c4690da1 0x65c1fb42eb8f8a 0x14c6184880e8933) (w 0x7ac11481b914f5 0x1f7a2a9c0710446 0x1b4a2c5c871147e 0x17ca2cec6d11076)))) (q (q (q (w 0x1e2e392872911ae 0xda40f684db0aa5 0x1d922a9c0710446 0x1e2a11ec4db047a) (w 0x1d963928729085a 0x1e2e35a81290d3d 0x15fc3efc78709bd 0x11e40a48a808ffb)) (q (w 0x8843f583ad0022 0x154c11188c103d6 0x1b8a3f5c22900e2 0x12cc2eb85990be6) (w 0x8a41d08a3f0eca 0x88c2a981eb0fd6 0x230451d476580e2 0x542a9876506d2))) (q (q (w 0xf022a9c0710446 0x17ec374449f893e 0x1d961e687268bf7 0x1c4111855306c5) (w 0x1b3c0f784de8aa7 0x28cc3f5c5f703df 0x8a40dc81b70dae 0x203e1fc84070742)) (q (w 0x1b2436589b90b2d 0x21c40dc86d7145e 0x88c543880e90ab 0xebc1d680110aa6) (w 0xac1b4480f80e2 0xebc20280dd0057 0x1c42a9880f0446 0x203e2a984e709aa))))))))) (q (q (q (q (q (q (q (q (w 0x220e0f68a690329 0x1af4380896f0d1d 0x235e37986a70e16 0x254e2f9887d0d4d) (w 0x1b5a24cc1990931 0x26c651689939506 0x254e4a985f30d79 0x28fc2fb89b98b36)) (q (w 0x6e40db859d143f 0x162a514c2290742 0xe841148a290802 0x88c0f58553101e) (w 0x26e42f5458b80e2 0xeb41d780109373 0xae035802a9453 0x26c432381b5143d))) (q (q (w 0xac20583ff0742 0xa9c51482230452 0x1c411181eb0aa6 0x25e2015c58b101e) (w 0x136c1b488c103da 0x7ac015836283d7 0xae03880150446 0x2a1c514407194e6)) (q (w 0x7ae038802b06be 0x2152153c3810055 0xd8411481f3040a 0x11e40ce81eb0756) (w 0xe1c02f81ad094e 0x1c451483bb0772 0xac16481350812 0x1ebc53b4205854e)))) (q (q (q (w 0xe8452a84df0bea 0x129c22e82050756 0x7ac1b68229035a 0xeec0388a29054e) (w 0xb241c3805f0772 0x236438640718056 0x289c52c89a70e16 0xdb411483ab00e2)) (q (w 0xa9c0f583a10056 0x4d2038c02b070a 0xac16484050702 0x31c2fa41eb80e2) (w 0x2a1c1ff88710c8e 0x29cc1c08a29026a 0xe84164836d0452 0x7ac038802b06be))) (q (q (w 0x1ad2038c02b070a 0x7ae34f87011436 0x4d2102c4050269 0xe41a7435f87fe) (w 0x269c3804039807a 0x202c35e434f8e4a 0xd3e1a7870a86c3 0x1b5a1dcc4cf14a9)) (q (w 0x102436a81b71472 0x154c52d85e88aa7 0x4d41b682290372 0xe1c02f8a6f10e2) (w 0xac16482a7100a 0x162e0fd86c08aa7 0x154c52f8a630dcd 0x2014140836d0452))))) (q (q (q (q (w 0xb241538071070e 0x68c3a845538056 0x168c1f681370342 0x21c40638a75145a) (w 0x440b3847f147e 0x17c537847f05ea 0x8a41b5838701be 0x2014140807106da)) (q (w 0x102c10282431482 0xac16481350aa6 0x2a4453b40c7854e 0xf1c25e81d50dae) (w 0x1ac0838485029a 0xe1c08580e300da 0x1c41b6822906d6 0x5c00a8a41100a))) (q (q (w 0x154c20582050486 0xa9c01582c9026a 0x269c3844017818e 0xe1400b40c78dfe) (w 0x2a4c2f540178056 0x29bc1a78a3f0996 0xd1c52a838700be 0x8a4402813507f6)) (q (w 0xa0400b807106da 0x536153802b0592 0x8a409a83fb14ad 0x38c3d5836d0702) (w 0xdac07d810b002a 0x42e16482810446 0xe0452084e9078d 0x38c083810b12e6)))) (q (q (q (w 0x54111836b01f6 0x1c4015814d0092 0x1c60158385002e 0x38e00880df06d5) (w 0xac164838106bd 0x1c92015c01700e2 0x38a038c71f104e 0x5ac0b3803d04ca)) (q (w 0x216207dc36b01c2 0xe04196410b88d2 0x5ae1c18a66829b 0x1e7a102c4751259) (w 0x3445a42238372 0x36c14c805e8487 0x89a132c36506c6 0xe241b242a784ba))) (q (q (w 0x1b4c23186ce85eb 0xe04147434f89be 0x17142d2882686bf 0xd2223fc9a305ba) (w 0x180c39143498756 0x13d40b244858e3a 0x45c3b4841905ba 0x150410c82b902fe)) (q (w 0x10bc3018827101a 0x1b5c517899909ba 0x21c417586d10d9e 0x175c2d587af0b32) (w 0x45e25a85dd0eaa 0x20341b689df06c5 0x13d640c86ba85d7 0x7ec09483210395)))))) (q (q (q (q (q (w 0x1a9c3808361145e 0x1b6a190c8710d7a 0x233453b85fb063a 0x45c3d785990372) (w 0x152419084f506a6 0x12d42eb87af0b32 0xa2c066832e822f 0x41c07a802b00fa)) (q (w 0xe044c2849f0936 0xbaa066c7a9060a 0xe84175c5ab0f5e 0x1ebc27a84690f8a) (w 0x72a190c4b50bae 0x4a41b682290b4e 0x1a9c1b08a2f03f6 0x21c408b83210d7a))) (q (q (w 0x175c2a487af0b32 0xa543b14117896a 0x142c2868219121a 0xc8648283e30862) (w 0x294c417800905ba 0x29143618603104e 0x1c8439386ad152e 0x16ac3aa81170cf6)) (q (w 0x12d42eb85dd0b32 0xea208bc87106a6 0x5ac1df432f85ba 0x8642ae823889eb) (w 0x1d543e283eb120a 0xc8210cc4b50bba 0xb7445080090252 0x25c409d4321905e)))) (q (q (q (w 0x206c283852f013e 0x197c34f851300c6 0xb74019882f0642 0x154e45184f28643) (w 0x1a5c35a89050272 0xd4c3ee83210cc2 0x16ac2a4859910e2 0x209c01985390bae)) (q (w 0x1d5430184690f8a 0xcb2190c4b50bba 0xe2c421849b0056 0x45c3e283a10642) (w 0x3d403e432188d2 0x136c04a899481eb 0x1b822fdc38b066a 0x45c1908751884a))) (q (q (w 0x1f142a989048643 0x1d5409c83eb0bae 0x11122a9c4b50bba 0x11b428985b113ee) (w 0x2415d85490aa6 0x12d42eb859907c6 0x17ec38085538252 0x12d401585d70a92)) (q (w 0x1a9c00481290856 0x193c310871b0d7a 0x45c26483210cea 0x199208bc8710912) (w 0x87c12b4321836a 0x159427982dd0676 0xb74019821f8a2e 0x17743aa88270642))))) (q (q (q (q (w 0x12d42d087c50bae 0x1596438827308d2 0x1d5441382dd043d 0x87e25a85d70bba) (w 0x86a2fdc4250d35 0x5fc07982d70c82 0x17f42a087690572 0x17dc2cd87f51332)) (q (w 0x137c2fa85ab0f5e 0x45c2b284128c83 0x1d8e16c821a8acb 0x15c43b181650835) (w 0x3cc28780570a7e 0x15040bf81210572 0x16ac4cc85fd101a 0x187433985990f5e))) (q (q (w 0x36c1b24763885e 0xe1427289fc8f3f 0x175c3b187ab8e42 0x1d8e43883530966) (w 0xae4079857f1335 0x17f44068541024e 0x19cc2cc87af1332 0x1e643d5861d0c96)) (q (w 0x45c2b286a50ec6 0x8dc22083de8acb 0xdec49984ce8bfb 0x1eae39c85090ec7) (w 0x1b8a402c9af0a29 0x213400b480f836e 0x21360a688198452 0x45e08b8565101d)))) (q (q (q (w 0xb3a2b2c2031359 0xe1440f480f853a 0x21563a78a04903f 0x25041f184dd0431) (w 0x9cc35a878b0cde 0x175c2cc87af0796 0x21663d583a88433 0x216245ac8a10cc1)) (q (w 0x17841f5803305ba 0x1f743d787a109ba 0x16642fe85dd0eaa 0x173442cc3cb0bae) (w 0x23061a985d70b32 0xce01a803307dd 0x1c1a01ac8c10431 0x22d401a86c30aa6))) (q (q (w 0x1f7429c84150912 0x1d5401985d70b32 0x224a01ac3cb0bba 0x7fc3c483b902a6) (w 0x13fc3d7852b0472 0x16642e687dd0bbe 0x27420a9c66f0bae 0x1ebc2cc8441127e)) (q (w 0xce412981528433 0xb7448283a90aba 0xcc26e85e107d6 0x19bc1e585dd0eaa) (w 0x175c10c827306a6 0xaf41ef41539182 0xfbe0db86e884a7 0x45c01a832102a6))))))) (q (q (q (q (q (q (w 0xe201ac4b30826 0x98412e80bd02da 0x13d20a9c3470696 0x1e940a9844b0936) (w 0x54e18287c3017e 0x175c3d781fd10b1 0x197c1a9816d896a 0xd601a86ad0d3e)) (q (w 0x1bfc11b8379018d 0x19cc38483a70f56 0x1bfc3d0861d0c96 0x31e2eb87af03fa) (w 0x1b3a130c5fd0a11 0x12cc1d080c702a6 0x45c20980350e42 0x201201ac117103e))) (q (q (w 0x1b0a063c7af0432 0x31c1f7c3ef0aa6 0x17543cb84150fc2 0xcc2eb85990fba) (w 0x12242ee87550796 0x17341f7452b896a 0x1f7420a84890a56 0x1d5401985d70b32)) (q (w 0xfbe1e584b50bba 0x1b6c295c1b90d91 0x22d21f7c3ef0aa7 0xd41f7855d8642) (w 0x12d42ee8539022e 0x1ebc0fe80c687df 0x12d43e285d708da 0x1a7c32f86330c02)))) (q (q (q (w 0xd601a83ef0d5a 0xfaa1f7c91709b5 0x3445b45e185a2 0x45c40f80348c03) (w 0x1b840dc86ce806b 0xac0a64035806a 0x164a3d2c0350c67 0xcc207ec3c901fa)) (q (w 0x3f23d5c3890156 0x126c24e88910712 0x45c01a87a50896 0x3f615182a6806b) (w 0x7f208bc3891409 0x1b9a153c5cd0e6a 0xeac0a945cd836e 0x1e9601a85cc82a7))) (q (q (w 0x22d6236825507d5 0x240445bc5eb1009 0xee2460c2a70252 0x8dc1bc85fd0e6a) (w 0x1c3c1d388c10773 0x18a42c586d502a6 0x1cb41e586790cae 0x1cd635587050d82)) (q (w 0x24042fb87e1116d 0x19e432b86290772 0xee6382872d0796 0x162c15386d502a6) (w 0x4a4396871f0826 0x1cd401a86ab0d82 0xd43d2871f0826 0x6fc50a856e82a7))))) (q (q (q (q (w 0x54e31981528e6b 0xd1c2d1824700e1 0x1c7c392846905d6 0x7fc2cd82608f4b) (w 0x10bc20c85cb0b5a 0x4e446685a284c3 0x1ce4285826102ca 0x195c31483a70612)) (q (w 0x1cb415383cb0cf2 0x98638f872508d2 0xe8413087a50e1d 0x26442bc42618e5a) (w 0x1c1413086aa8b97 0x137c424807084c3 0x11a433c86290c82 0x3323d2c71f0e4a))) (q (q (w 0xbac2d18071048e 0xe84392871f08d2 0x1e9413083530f4a 0xd4c3968153019b) (w 0x1b9c21280350826 0x5ac5024153806a 0xee2424c3a104c3 0x4a439682a70b16)) (q (w 0x9841d581b70d82 0xee638f86ab1092 0xee43d585cb0d81 0x1aac38f844b1122) (w 0xd439681530856 0x1cb42098353019a 0x33601a86e7006a 0x126c01a89870dcd)))) (q (q (q (w 0x3340a984530e9e 0x16240b68590806b 0x20e429e40cd806e 0x6540e0811f025e) (w 0x1ad20a9c86b025f 0x9fa0b6c15310ae 0x141c1dcc01d056e 0x15ac44b88ef0a06)) (q (w 0x177432e85491112 0x48c3d381f50bae 0x20e411a812f0966 0x19ec37c87070d86) (w 0x5e40a8862d0cb6 0x5bc3a4836d02da 0x5b6102800e825f 0x4bc3a981bf0199))) (q (q (w 0xd4c0b781b10e92 0x6dc13083cb0742 0x3361d080350812 0xdb419184ad02a5) (w 0x1d2425985d70f42 0x6fc294412f82de 0x4bc209c75302a7 0x8d40b781b10e92)) (q (w 0x4be37f86f10e42 0x4bc0b589a10825 0xe8401a8409019a 0x255c10280e2819b) (w 0x1fb4197412f8546 0x17743aa84dd07d6 0xdc0d8c3cb096a 0x5b4294802d0a7a)))))) (q (q (q (q (q (w 0x1ea4515875301be 0x4bc20483530702 0x33601a80cd0742 0x1c8437c89ed0e0d) (w 0x132c1b68a04825f 0x16643d7812f0856 0x112c08b84b30bae 0xd420480cd0856)) (q (w 0x23d442c40cd8742 0x1b642ee856b046a 0xd4c37084b30db6 0x102406686e902f2) (w 0x2d41a54117806a 0x7413f40398072 0x111404e83b8816b 0x15ac2d985030656))) (q (q (w 0x1432e87a11112 0x175c2ee830f061a 0x20e425987a70246 0x1c1c36183cb046a) (w 0x18b432d87210df2 0x268406c8a5082db 0x45c02e83810f52 0x216206cc0cd0742)) (q (w 0xf2c3c889d10302 0x1b6c33486e1046a 0x175c2cc83530db2 0x2a2428741178812) (w 0x33408b8034840b 0x120419a41178966 0xe2417a8363053a 0xbd408b86e885eb)))) (q (q (q (w 0x36401580cd0742 0x126c1d084f4819b 0x336066844b093a 0x6c206cc78f025d) (w 0x1bcc327867506a6 0x27a437841178e36 0x11a423586730c96 0xe8421782eb1302)) (q (w 0x175c08b87af0b32 0x33401a84b30812 0x107408d813a822f 0x92c28b850d0a5a) (w 0x180c41382dd120a 0x175c2ee85ab0eaa 0x1c9c37c8a450966 0x45c32d867b0e42))) (q (q (w 0xd4204815106a6 0x2072066c0cd10e2 0x45e1958323013e 0x126c24e844b09e9) (w 0x1b9c0dc86d4825f 0x31a066c0cd0363 0x102436c424b8886 0x175a16ec1b7006a)) (q (w 0x18fc33484b3018e 0x205422186db0c1a 0xf2c25985d70b32 0x3341e5824f0db6) (w 0x205216ec2dd036e 0xb74370424b8496 0xb760db86e9036e 0x18443d783d5018d))))) (q (q (q (q (w 0x1bac359866d0c86 0x23d40c080c685d7 0xf2c11a8839102a 0x286217ac5990fba) (w 0x202c1be806301da 0x1ad41dcc3d503f6 0x1f7401982f50cde 0x1e5c27f87e105d6)) (q (w 0x1ebc10c856b0eaa 0x17742ea85df0b32 0x12241a984b30bae 0xbae1e5840902a2) (w 0x16c42da865d0409 0x48c0b682bd088a 0x1b0c11a88390256 0x19ec37c870701b2))) (q (q (w 0xf2c175862d0cb6 0x105420481510912 0x208c25689aa81b3 0xb7c16a827882db) (w 0x5b4283851908de 0x1e5c1ea856509be 0x16643d087af0ad6 0x12cc2eb85dd0baa)) (q (w 0x1bc437f87210d76 0xb7406c86730c3a 0x33401a84090912 0x197427940d9882a) (w 0xf542b281230a0e 0x16643d7876f0bfa 0x4bc39a42058796 0x14c438781c10756)))) (q (q (q (w 0x117437387050dee 0x8142c185f509be 0x1cb438285cd0d82 0x195c33c871f0dee) (w 0xd420480d90c52 0x244444840d9819a 0x9f200bc017118a 0x1e4039867104a2)) (q (w 0xe0400b832c825f 0x5e06c80350812 0xe0454588c50299 0x16641e5884c840b) (w 0x36425986e10bae 0x5c37340d9802e 0x1664125401781b2 0x1bcc38084b30bae))) (q (q (w 0x11a433a864f0c42 0x15fc43884df0fc2 0x92e52287c481b3 0x1bc438d88130dfd) (w 0x366125887101b2 0x20a4125c17f0999 0x81406c42798886 0x5c06680350812)) (q (w 0x137c3208a4a81b3 0x19b4379820588d2 0x19c410242d58c22 0x2702102c70b0c32) (w 0xd840fd82dd81da 0x75c2a2850913ce 0x1b440ea80630e72 0x4bc41387d3026e)))))))) (q (q (q (q (q (q (q (w 0xc6427f87dd04f2 0x1ebc10c856b0eaa 0x17742ea85df0b32 0x12cc05780310bae) (w 0x93c10282510686 0xc6438815105aa 0x20342a080f31335 0x1ebc3cb882304f2)) (q (w 0x12cc2eb85d50b32 0x192c30e86f10e36 0x1e4c43880310ce6 0x1024066801701b2) (w 0xc61a98489006a 0x5c01887a50e59 0x210a00bc353019a 0x207c00b403189ca))) (q (q (w 0x2be28280b4806b 0xc205ac425002d 0x852018c017070a 0x1ff203ac07500ee) (w 0x5c01884250742 0x2d43734017806a 0x11d40b44017802e 0xc2436440319122)) (q (w 0x3e447f8334806b 0x26cc26a87c1108e 0x135205ac38b1006 0x5f438840cd908e) (w 0x5f438340d98e1a 0x2441b2412f8e06 0xf0c1df82830692 0x5c51e86e88123)))) (q (q (q (w 0x84c2484169836e 0x171c3dc84cd0bf2 0x17742ea83090f5e 0x19cc25987090bae) (w 0x75e21b86ff0c3a 0xdb40eb81b70121 0x5a438e872110a2 0x13a42f4840d04e6)) (q (w 0x5f44e94091802e 0x1f5c19784de82d3 0x5a4395867b08c6 0x1ebc3aa87970066) (w 0xd4c2eb85dd0baa 0x17a425983390796 0x8161e584f282d3 0x85625982138bae))) (q (q (w 0x5a416ac0d90612 0xd1a0b4c5e906da 0x13a41df82838506 0xb5400b840d02d2) (w 0x24400b85e9025e 0x1c840e686ba82d3 0x2440b482d58e3a 0x31a048c0170bd2)) (q (w 0x118c33b872b04f2 0x1f743d783cb09be 0x1e5c01988b50b32 0x175c2ee85d50eaa) (w 0xf2c09780d90966 0x1c740eb8720818f 0x2441d083ab018e 0x5c2f4840d04e6))))) (q (q (q (q (w 0xe04510814c8123 0x2ac1428108818f 0xe041af8593065a 0x86427f83b88157) (w 0x175c2ef846d0f5e 0x194c35f84b50f8a 0x5a60be86770c4a 0xd4c0b4884f0e55)) (q (w 0x2ac16a831b02a2 0x103c04880c70742 0x5c27485e9081a 0x2ae2c7837e8123) (w 0x87c44040c780ae 0x1c8c10f87c482d3 0x29d433b86530e3a 0x87e181880e83af))) (q (q (w 0x24213cc1b70d89 0x113426d4285870a 0x8dc063883685ab 0x254053870d0e06) (w 0x36c50281050756 0x394312867706a6 0x4ac372811300b2 0x136c21583e113a2)) (q (w 0x175c2cc87a105aa 0x1c7435f83cb096a 0x6e406142df8992 0x118c40c89c28187) (w 0x1e5c1a742eb8796 0x30c0ed84b50baa 0x28141d083ab075e 0x30e0898059008a)))) (q (q (q (w 0x1d5424582f705d5 0x175c2ee85990b8e 0x29c2c942f588c6 0xbd617a84b28633) (w 0x5c206840f008a 0x30c1a1c6e1065f 0xb7c16a84db0856 0x24400b840d081e)) (q (w 0x20a2061c285131a 0x27e437242df8796 0x1d343724349843e 0x175c2cc88190692) (w 0x103438e83cb096a 0x30c1428091002e 0xd3e0ed86c48693 0x1d543e8813702be))) (q (q (w 0x12cc0c681910bba 0x4041a780d282bf 0x1b840af82110226 0x244015821f13f2) (w 0xa142078045131a 0x5c20683490186 0x10ac3a6834281a7 0xd24061809101a6)) (q (w 0x2441c284da8187 0xda4151806681a7 0xebc0508243037e 0x36c5028105075a) (w 0x113422786e70226 0x30c048838501a6 0x6364fc86e682bf 0x6461c2802b043e)))))) (q (q (q (q (q (w 0x57c0c8874d0dcd 0x24400b840d0186 0x21c419781d68187 0x5c20682730186) (w 0x15b410d415f8856 0x16ac02184170ae6 0x1f142eb82b305a6 0x6464be84b5110e)) (q (w 0x34c215815f0e36 0x21c40eb8a7506a6 0x5c20682730186 0xc0c4fc86e281a7) (w 0x17742cc875505d6 0xcbc21684b70bae 0x21c40eb80450122 0x34c20782730186))) (q (q (w 0x642069c017081a 0xd4c069871b085a 0x30c43881d714ea 0x6c400b840d04e6) (w 0x20ec14888208187 0x17542d58797118e 0x27e426b40d38bae 0xa0c1e0415f871e)) (q (w 0xeac542836501ea 0x30c01580fd043e 0x3d600b840d050a 0x136c4fc8a3509e5) (w 0xf2c0a684b30bae 0xac14280f5043e 0x3d600b840d0122 0xe1410f8a230dc1)))) (q (q (q (w 0x24400b840d01ea 0x5a434740f58056 0x5a60b4870081fb 0x1af4069c0d30965) (w 0x23bc0b441918d7e 0x1e5c46a803301fa 0x17742ea85c70eaa 0x7d425b81d714ea)) (q (w 0x9cc0a6819109b6 0x9cc0eb40fd94ea 0x1c74069871a82d3 0x21c453a828501fa) (w 0x5c206802b01ea 0x34e061898d0122 0x5ec07ac2d11195 0x123424587d7046e))) (q (q (w 0x16642e3875513a2 0x12cc41485d70bba 0xa1c17a40fd8796 0x9cc07e86b5029a) (w 0x1afc45586050cc2 0x15c05588b281fb 0x1c0c055c2370ac6 0x1db44e8814d0256)) (q (w 0x175c2cc87a11032 0x19dc3128653096a 0x5ee1e584c906a6 0x1f5c09582b301e9) (w 0x1db44e888d50916 0x16642e387550fba 0x3d623185d70bba 0x3f4139817b0966))))) (q (q (q (q (w 0x34c215844d01ca 0x5c2068091131a 0x5ee45f88fe81fb 0x5a20d8c593029a) (w 0x144c2b941698796 0xcc3eb82d10086 0x1d5402680530916 0xf2c2ee80f50b8e)) (q (w 0x64421581690966 0x34c1c280fd14ea 0x1034048898d04e6 0x4ac0554033802e) (w 0x1e842cc882907be 0x24aa055c4b50bae 0x1e8404e80ab095a 0x2ae25a85d70a92))) (q (q (w 0x29411d81530dc1 0x2ac37f8593029a 0x19cc21584c906a6 0x1aec346861d0c96) (w 0x2634061844d01ca 0xcc00b80d3081a 0x14344ba40ab8122 0x20ec15987c70436)) (q (w 0x1c6c1ef8887118e 0x1e5c055887114ea 0x175c2ea85990b56 0xcc325871d096a) (w 0x5c1a980d30856 0x87c0c684da8067 0xcc00b840d0056 0x1b9a055c091070a)))) (q (q (q (w 0x31a069c3ab10aa 0x1e842a4881703ee 0x22d428940f5813a 0x170c24681a70a0e) (w 0x8dc23180f50b46 0x2741e583091022 0x13241a9870501eb 0x1a4c33c86570c52)) (q (w 0x1c3c22680e50856 0x15bc0df86e681fb 0x164c0a680a50476 0x113422780d301fa) (w 0x30c048840d0156 0x5c394898d0d82 0x1362055c0330e3e 0x34e22683910e9a))) (q (q (w 0x1f42e189890781 0xd9446380df0b56 0x10b454583ab0522 0x25c48c807080fb) (w 0x16b42a585a50b92 0xe841b18291118e 0x1c7c23186790c52 0x3f60fc83090e4a)) (q (w 0x1c20a9c3090c79 0x14842d2809b067a 0xb3c14888c70b5a 0x54c26d89f90606) (w 0x13241a9870f01ea 0x118c33c86570c52 0xe14392842d0e3e 0x1c6349814d0e0a))))))) (q (q (q (q (q (q (w 0x1c41d5879f00f9 0xe14392871f08c6 0x1b04055802b0dce 0x2440618729131a) (w 0x1c60198017081a 0x54a03ec07d0dcd 0x1f438780f501fa 0x195c31484c906a6)) (q (w 0x10b438f84630cf2 0x1c443f87290e4a 0x2441c280170156 0x1a4c4c686c10e0a) (w 0xe140d880c30066 0x2ac061898d0122 0x231c3de85ac802f 0xb041b540338522))) (q (q (w 0x1f6083808c80e3 0x132a046c2cd06c5 0x3c48e409193ae 0xa840c4409b801a) (w 0x30e1e9845e8157 0x94a07ac3cb0d75 0x3e402f40fd8572 0xd8c4f9836a820f)) (q (w 0x54e3e18347136a 0x1ea424f807d0661 0x54060407d8702 0x62611a8a3082d3) (w 0x1b120c6c8e90d41 0x64600b84e70f92 0x1df44808379116d 0x8d415381fb09f6)))) (q (q (q (w 0x1b6435889d904a2 0x1a6c36d8a350c7e 0x64430686690dba 0x10140a984070796) (w 0x1b84374807d002e 0x1caa03ec6e9147a 0x8d437a415388c6 0x1b820c8c3df0e06)) (q (w 0x138c3e4407d80fa 0x245c161808c8363 0x138c1c2883109aa 0xf0a046c07d002e) (w 0x13540c9821101fe 0x23427183851062 0x1a5a00bc01700fa 0x10b435e407d9082))) (q (q (w 0x1a8450d870a811b 0x286c37141d78d6e 0x131210dc69b0d62 0x5c25f421f83ce) (w 0x25b436c424389ce 0x1bfa129c69b0d06 0x28f4370412f825e 0x5c4b186e90486)) (q (w 0x90e0f68866802f 0xc2141c38b0659 0x4404d403180b2 0x95612a877c8137) (w 0x982068c3a701a1 0x21e44fe426180b2 0x291a106c4e5041a 0x70454f4285876e))))) (q (q (q (q (w 0xb3627182e4850f 0xb3e21d812b0ed9 0x1b9a172c09f0649 0x68c32442eb802e) (w 0xc96007859085eb 0x34008800f0a79 0x340088324865f 0xcf64338368864b)) (q (w 0x12aa1a1c5790d51 0xd262738405060a 0x1cfc1a7c2ff0bd5 0x28f437483490856) (w 0x9442dc43498dd2 0x22ba1a4c3490db2 0x16941ef82cf116a 0x118c24585c50b36))) (q (q (w 0x243c1e486e505ee 0x138c334860d0c7e 0x1e1c4ed43538856 0xd7e21586db088e) (w 0x1d541af857d0dc9 0xd4c36c85310b0e 0x64c10880e501fe 0xe1427184d509b2)) (q (w 0x275436d81c30692 0xebc1d086dd146a 0xbae37082eb075a 0xbae17583cb0dc1) (w 0x1d7c00b83af0679 0x138c1c284d9122e 0x131c0238114867b 0x11e20284e7060a)))) (q (q (q (w 0x93c3d781fd1009 0x14c42bb858306f2 0x1ba451e80470db2 0x19a430686dd0c7e) (w 0xe8419e86e10796 0x1ac400b86db075a 0x45615180e2808f 0x135219ec40b043d)) (q (w 0x21942bc415f82be 0x34e069815e8693 0xd8a165c2cb0269 0xdaa1a9c347136a) (w 0x10b4369435f920e 0x23435f437f8da2 0x1b4c50d8698811b 0xe3e53a86af0da2))) (q (q (w 0xed41db800f0509 0x1cac50d86ac850b 0xd7a1c8c7270d86 0xd7e1a3834b136a) (w 0xed6265842f06c1 0x58a1dbc407043d 0x14520a0c1af0282 0x58e310864f0cea)) (q (w 0x6be35d89e50d85 0x57c4fc82c7077d 0x57e27183851062 0x456035806d0229) (w 0x4540e081bf00c9 0x10364c986ce8773 0x104e0af840f8372 0x1a42229ca830d9d)))))) (q (q (q (q (q (w 0x1c2222fc68d02fa 0xd436540d981b2 0x120627180d2806b 0x12fa24dc1b9081a) (w 0x1b1a24fc9270822 0x166c36886d311a6 0x126c0dc87eb0d92 0x11a209c4130742)) (q (w 0x12c4209804785d6 0x59c132806685d7 0x12fa0b8c75302e2 0xbac209c4e7080e) (w 0x1adc3b387108937 0xee424344ab8e16 0x1dcc175448780da 0x1ab44b7869489d3))) (q (q (w 0x1c4438386f90d86 0x160c3d7880489f7 0x15dc298824f06f2 0x6c01680370796) (w 0xcbc19289c9054e 0x273c300800f0b76 0xeb41d78a29001a 0xc243d6400f8742)) (q (w 0x1b3c36884690956 0x37c1b5829110e2 0x1b1c36484250772 0xbac212800f0372) (w 0x984448401b8936 0x8d401a82fc805b 0x1b1c364803790e2 0x139c253842b005a)))) (q (q (q (w 0xc04333402d801e 0x17ac1b0402d805a 0xdc11a842f1466 0x1b1c36483bf06da) (w 0x63c25081850846 0x1b5c00d802d00fe 0x3c27484e70372 0x6e17584250936)) (q (w 0x167c27e883d0d95 0x1b1c36482350312 0x6e436b866708e6 0x125c24383bf06da) (w 0x3c27484e70036 0x6dc17584250936 0x6fc2e78066801f 0x4740dc814e8037))) (q (q (w 0x5ac0b381ad0342 0x622016c4e7077e 0x4740a740378b36 0xed203fc1710342) (w 0xdc2f5807f06da 0x6e436b86c70d92 0xb42508a410036 0x126c17584250382)) (q (w 0x13a4007806f015a 0x4d40e0801a805b 0x6e0ba84230892 0x1b240f780370bed) (w 0x6c0dc86d70d8e 0x2b424d82eb084a 0xb41d0800f00de 0x1b3c30f89da8037))))) (q (q (q (q (w 0x1b5c36386c90d96 0x6c22e84750372 0x6dc00782eb084a 0x1aba007c4b1008e) (w 0xc0c084401b8e7e 0xe1426c820b13f2 0xe3a016c40d09c6 0x3c27180d304b6)) (q (w 0xb40dc840d0372 0x19a016c1b9001e 0xb201bc1c1037e 0x11c00787bf036e) (w 0x2784390400f8962 0x1174229802d8df2 0x256c3a484290856 0x4bc12381bf0372))) (q (q (w 0xd4c0b580fb02be 0xd1c4da836b01c2 0x11e00783ab002e 0x4bc2298a450059) (w 0x91c02381b9147e 0xeac00b815f068e 0x6fc01e402d801e 0xd1c016825d0382)) (q (w 0xb600783ab002e 0xf1c24e84a11105 0x3ec0dc835f0196 0x26d4203816b06d6) (w 0x1efc25f84c306a6 0xeac1a5834709ce 0x3c1d58017005a 0x1741c18a04801f)))) (q (q (q (w 0xfcc17883f4802f 0xbb417483f0805b 0xfd444a83f0808f 0x19e230870080bb) (w 0x120a03fc4831289 0x2b61fa83f1033e 0xf2065c267053d 0xd9406f805d044a)) (q (w 0xf41fa40d386c6 0x1c4416403b8076 0x192038c0e10ea6 0x116a032c1150382) (w 0xec151801108fa 0x3c00b80650382 0xa8c22d40fb82be 0x115c00c41098bc6))) (q (q (w 0x273c00886010136 0x42422e847d0cc6 0x5c0db80650382 0x3c07d840102be) (w 0x13742ce4017837e 0x1bd423086f280cb 0x4cc121819481f7 0x6dc0cb814308aa)) (q (w 0x90a084c16700d6 0x714357406b80d6 0x1b5c26785eb0a96 0x1af446986b2822b) (w 0x7ec08ec6bf0d6a 0x1b5c26585eb0b36 0x6540dc811f022a 0x59c1b681b700d6)))))))))) (q (w 0x3c1f9819902d6 0x4240af8455147e 0x97c0b580e306d6 0x1c401e80d3044a) (w 0x5c0af800f015a 0xd7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,1153060607526346949),(4,544994935116832809),(5,74962256307203669542961260),(6,113261375897747),(7,136904634491092),(8,113262785314974),(9,810737553594581141),(11,616566683784265888821763752123),(12,1080970574069645424),(13,1711467926039535724),(14,145138219417609),(18,13423149193),(19,959374484850278546),(20,98967590576290),(21,129758010237125),(22,127558852665510),(23,13423018121),(24,1085496716369977517),(25,914297252393893995),(26,117661972742227),(27,13020651695),(28,999917327796682905),(29,1044962120163410066),(30,109414427410578),(33,1513254010252525640),(35,127558852665547),(36,1589434),(37,1035950523265114306),(43,15089778950057228369924),(46,1044962120969011358),(47,13691617436),(49,222656339247110),(50,1720507014755827823),(51,1053958868621451348),(52,113812473921682),(53,5050914272654011796516916776362146),(56,8634076146023695605907),(58,21475328017),(61,1711499815500619836),(62,111227816989079286699622452),(63,41377089726536749782906875334668697762),(64,1080978823360118984),(66,1540282755445858323),(70,1080992565509857332),(72,1711499812279394396),(75,1387141674135920659),(77,8855364992571938938989),(85,1071985918628978861),(87,118486831746674119514849304),(89,2877800174535338754054),(90,1153060609002791125),(93,968380583385489559),(96,819742003801809042),(97,13355951675504417628234),(99,307037240588836579333829165060),(101,1040451924338966723),(102,9445872508950931808405),(104,227056735150159),(108,1135039062929490006),(110,990912328840593594),(116,7017946483096951631759786144563206),(122,126455917600820),(125,1080992566852051016),(126,195719647174733),(129,14295793821),(131,112162871017627),(133,32342566145374960958980166),(134,122608030015637),(136,195720653922372),(139,462799306858620840592785710223284575977476),(142,107603253436816251594113076),(146,169328347815977),(150,1541591888941272553707278082113540),(151,1135039062929473620),(152,6936804533563641110676),(153,98967322140834),(154,116561924391109),(156,1612349146650714147),(157,161630893957154),(158,161635054706722),(159,1071984270166532259),(160,72846340749794557503545480),(163,1071983718196240547),(164,1071983718196240559),(165,100067236446375),(166,14698586308),(169,1135039055815106663),(170,162730741145638),(175,1139547609822355643),(176,9187518980837935972488),(177,8633553650942625546268),(180,878301993499820183),(181,14832853164),(182,13135613073079688339529),(185,968382784556253333),(187,1071986469458370723),(189,70730278001244871293337749),(190,8389533799),(198,963886879764799528),(200,107603253337730456816025698),(210,209465354133545),(213,1369155862660481064),(215,1135039062929211444),(216,139104932520117),(217,1035941177416278213),(230,68727597834293),(235,70730056464659653896028246),(245,70729982677683359057821780),(251,169328347815956),(254,25502392365),(258,27985240146),(259,1139540462862295221),(262,16980517045),(263,1153060608600146101),(265,25300885586),(266,8121016402),(268,229256563843149),(269,8633913994994082783342),(271,136904768299161),(273,1589435),(281,27985068067),(284,11953868503918762827842),(286,626468994619286449688080244892),(287,112163609419970),(288,831994842449396930543895257113),(289,12684869787),(290,12027736546106405347394),(293,1711436585125650469),(294,1540278906820091977),(295,463924643997802569),(297,60453153926215184675389493),(298,56630687973455),(299,12027664488512367419458),(300,12027736550504854511682),(306,8191345281054673428652),(310,495455339551440964),(311,14794631044877875544068),(312,14610163604140780027908),(316,1491125),(317,101561870416186148748034056),(320,128106796474565),(321,139102919499972),(322,122610245099694),(323,1080992568933105851),(327,120960574726297),(338,119860459299015),(339,68726389317673),(343,12765570287405265166362),(357,130306356609221),(358,1139547611030266008),(359,1603343596663513133),(362,1139539913106489500),(366,792373507637423628017304141853),(367,66527702081572),(368,1540292101295194191),(370,12544200348022960726045),(378,9445818464107208777777),(382,59380205240388),(383,28253634642),(387,3383643),(395,14647124667723489001476),(396,120410818715801),(399,1878054926387945508),(400,1482769),(414,136902687924377),(416,188022595969046),(417,107603253139523694431625269),(420,4169459615997909966889),(423,25569280082),(446,230284051237417362433687814148),(447,131957100298349),(452,121510733455532),(456,76171182126818298717765742),(468,3505286745255512768518),(475,136905372278937),(490,208915598319661),(492,1387168615258095669),(503,1139540462862434485),(518,138554573111478),(519,138554573111483),(521,16712081577),(526,7343049350197241128486661276581930),(530,16980517051),(543,1711436585461260333),(550,139104127639708),(552,1153060609002741941),(553,131956831862909),(554,138554573168874),(555,4612194985665668489257),(559,1080990364607684632),(575,4169450608248899756111),(576,1139547610694770875),(578,13208949749344904282150),(586,13909205359683929710617),(588,127006882013359),(591,9445854494003337691289),(599,3416411),(616,4612172457768705761321),(629,14351864145614343290884),(630,68727597793333),(631,14499438098204019703812),(632,1769969080590188548),(633,27985199186),(634,1153043565096075436),(635,544986138151632969),(636,3449209),(637,623986465153501347355651407996),(638,3514709),(639,3547457),(640,27716763730),(643,14315015698961427202052),(644,14499483139698522718212),(645,3219755),(646,3219787),(647,14942204997467551956996),(648,4464494916890578559001),(649,213860246224902),(650,23576857585758250599497732),(651,217708536922118),(653,3350823),(654,224855362502662),(655,1153060607526346938),(657,3219739),(661,14228611156),(662,3252519),(666,2924841),(667,3449129),(668,3481897),(669,3547433),(672,208915598762044),(676,3416373),(677,3449141),(679,1391662868097286164),(680,209460992057380),(681,1736788),(682,176480005750844),(685,3984938119419493163028),(686,19864559633),(688,3187015),(689,210470662604424519479910858758),(690,1711436583582212125),(693,3481929),(694,3187019),(700,1603340847884443689),(701,3449173),(703,3137657),(704,3383639),(706,3449175),(709,1116991672023973949),(710,1080990368634101844),(713,14698586260),(714,3136315827835799674900),(716,3416421),(717,3449189),(718,1720507014755827806),(720,66527836299302),(722,3449191),(723,120960574849045),(724,3383659),(725,3416427),(727,3481963),(736,3137905),(739,3481969),(740,28253503523),(744,136904701452472),(745,8670956120073295003800),(748,1040453574143320214),(749,1121498024120844312),(752,13208364209366475874383),(755,68727597793340),(760,1724940787072729168),(761,195720318378052),(765,139104395526184),(766,1603350193397997645),(767,128657827389637),(768,927837192025522216),(769,196819762864166),(771,486442641664942148),(773,1085498367583789254),(775,1878069770264944722),(777,1085498367852232860),(779,8892402629444485013660),(781,10920801280799883427865),(783,128655075287149),(785,126458199302230),(787,126458065084500),(789,1531274456545771597),(791,1153060606586699971),(792,1603340298128564265),(793,129758010237141),(794,140754199961753),(796,140754200355017),(802,1657386792661942313),(803,1720507014756221022),(806,8376890210369199483113970046386180),(808,122060220588185),(810,8485961683954439651356),(812,2515296122368746694291070814126084),(814,14351949740946371952644),(817,927840490963058740),(821,3615944684551599988777),(919,1040442027928903849),(920,118210789040281),(921,8120975442),(923,60453006158586371015090258),(924,215509513666566),(925,23576488605835282576621572),(926,127008492937417),(927,208915598770229),(928,208915598811189),(929,1085496718383702214),(930,3023205),(931,1724175665335251888982071854546948),(933,1612350796187099174),(934,1139541013624758459),(935,139103053766828),(936,139104396034150),(938,3481959),(939,66524480446484),(940,3088741),(941,846779546028318874),(942,999920078253695163),(943,140754468577483),(944,130305752391836),(945,14021056788617881100317),(946,138554169589859),(948,1630371791967707210),(949,1630365194897940522),(950,195720318345252),(951,1603335349118509092),(952,136904701288617),(953,16712081640),(954,16712081639),(955,544968543817728020),(956,186923084324869),(957,1531273906789957709),(959,2433145),(960,127008023060630),(961,20671004677),(962,5),(963,128658297012335),(964,195719982514212),(965,954862088324022309),(966,13208364209366475857993),(968,66527030706212),(970,544996034964373574),(971,3383679),(972,3407993),(973,2924853),(974,463908148571570196),(976,3416405),(977,16980582584),(979,544986138151632964),(983,3416445),(984,3121529),(985,68727597662268),(986,186922815889413),(987,210014304976975),(988,227054990278735),(989,1603350194404778020),(991,16712081609),(992,139104396091548),(994,8121073758),(995,25636249679),(996,140754199961781),(997,1612398075388420194),(998,1071984270166909129),(999,1071984270166646953),(1000,196820165517350),(1001,196819494158374),(1002,196819964190790),(1003,196820165517382),(1004,3121493),(1005,563000534983155748),(1007,1720503715952541790),(1008,210013633888335),(1009,136904768413877),(1010,208915598811228),(1011,12175328524639866028107),(1012,23892639749),(1015,1153060608599883932),(1016,10920981438528873594905),(1017,140754199945369),(1018,563010433742258268),(1019,544982289659494420),(1020,116556353429509),(1021,77380144857964063808151721),(1023,13135613054937746448420),(1024,70126220762173494508462216),(1025,1153060609002741948),(1026,7707625160090007807352810932060164),(1027,196271215050844),(1028,563012082405703748),(1029,208915598639157),(1030,208915598762076),(1034,1603340847549161545),(1035,12544200349122673680409),(1037,195720251088973),(1042,136905372786872),(1043,196819762864198),(1044,66527702040612),(1045,11363613230904304377892),(1047,195720250826797),(1048,140754468692156),(1049,1044962120432017571),(1050,66527030861909),(1051,1531274456680013844),(1052,544989436686442532),(1053,210014305083486),(1054,1531274456680013892),(1055,1531274456948449353),(1056,1657386792662171689),(1058,229251731496980),(1061,1387155418031357977),(1064,68727597834332),(1065,7859141737248246145160),(1069,33249260510085932840009801),(1070,155032951627794),(1071,508954592152248393),(1072,1603343596931948585),(1073,62129319952466),(1076,1657393389933281360),(1078,563000534983155732),(1079,1657386792527724585),(1080,15705358435),(1081,3615976219646274117668),(1082,112712626946228),(1083,12617996332616565530703),(1084,16980353196),(1085,139103053717676),(1086,1603340845535633449),(1087,131957302050973),(1088,210013902397534),(1090,1053958868621434964),(1091,544997684701659216),(1093,188022595969094),(1094,1711436584051974173),(1095,1878069767647297565),(1096,132507057873052),(1097,1441203012076175389),(1099,169330495365149),(1100,1540282755446382614),(1101,128657222557782),(1102,1603340846676647972),(1103,136355146301539),(1104,162731278016529),(1105,14499523693536048365572),(1106,1085498367583903945),(1107,12101446958458664722457),(1108,1080992565509873716),(1109,1080990366486618164),(1110,128654940856372),(1112,11363577188362316185625),(1113,1531274456545533971),(1114,1612345298024849487),(1115,8518921544236074624310700983500804),(1116,62129588174889),(1117,66524010586132),(1118,12101964876264102830088),(1119,98966449619093),(1121,8117526766917053014168),(1122,13624737989),(1123,1630365194897940554),(1124,13134590733973505613865),(1126,229255355883602),(1127,140754468643004),(1128,16980287636),(1129,1603343596932210761),(1130,202317723713553),(1131,579420623739227657459282935914),(1133,8633832893362184159272),(1134,1004420926081917090),(1135,1747441190875791432),(1136,13134464626585258762260),(1137,112163609436357),(1138,128107400454292),(1139,1067457028019355804),(1141,14056842373115293614154),(1142,202318529044497),(1143,544982288182976537),(1144,810733705035440277),(1145,210014103625807),(1147,14765695045),(1148,8486506694834220736662),(1149,1085496718383702182),(1150,210013633863759),(1152,231451224612900),(1153,231455586689060),(1154,215510654967824),(1156,231451224612905),(1157,231455586689065),(1161,279798025736104218375938424836),(1162,9445872493556225515707),(1163,139101912670389),(1164,31133049908319793159733252),(1165,140751247286432),(1167,14124447072712326717601454937149063172),(1168,230905831325756),(1169,13135613063733839470612),(1170,1333127614860410916),(1171,140754199847065),(1172,1751954682080706564),(1175,13020446866),(1176,20669964333),(1178,1531271707766693965),(1179,1531274456948449300),(1180,8121049170),(1181,1711436585125978189),(1182,856739739850376763800601985045),(1184,14021128846211247677481),(1185,1751961285123244038),(1187,139104932823228),(1188,75264524651094624347521176),(1189,136904701313193),(1190,13208364209366475989071),(1191,1531292598890307604),(1192,1387141674136035363),(1193,13135135721761327120452),(1194,139104932954332),(1196,195717969240100),(1198,210013633830991),(1199,1153058409979240617),(1200,68725651185705),(1201,16980582632),(1202,127558851878951),(1203,1085498367583641769),(1204,1720437187243892823),(1205,1062978720179380399),(1206,3136315827835799674905),(1208,169328347734036),(1211,127006881923183),(1213,210014103625815),(1214,66528037658692),(1215,130305551278274),(1216,23891640325),(1217,1071984270166581417),(1219,1153060609002799291),(1221,1523893),(1222,181),(1223,1071986469458469059),(1225,138554572718183),(1227,1711436585126027349),(1228,195721459228708),(1230,32644613074284487991795737),(1231,96722551828111107021045792),(1233,1657386792527847503),(1234,68726724927529),(1235,544986138285875268),(1236,136904768413849),(1239,208915598581789),(1241,1153060609002922204),(1243,117269973957713831009583108),(1244,14057472925446804701252),(1245,878300893853974677),(1246,207265190436932),(1247,195720317820963),(1250,209460992057385),(1251,1071983718733037726),(1253,15533194430345103851573),(1254,122060220588191),(1255,1135020367473262716),(1256,195720318345284),(1258,113262181335198),(1259,131953878605933),(1260,102266662354981),(1262,1612347497383649353),(1265,97318457401512),(1269,88521290481813),(1271,14832804012),(1272,819742003801809045),(1274,1139541563380416668),(1276,139101912670395),(1277,2535531484809706314330612072235012),(1279,1053959968133062742),(1280,136904768413865),(1281,136902688039081),(1283,8523364145386782736542),(1284,1085498917339250839),(1285,1076489519061254295),(1286,4169459615447818510372),(1287,633897843891530345502507335840),(1288,1071983719337189542),(1289,1040449724778561682),(1291,141302211190980),(1293,508967238213476393),(1294,1589431),(1295,115763945468106458602471492),(1297,1139540462862434491),(1298,13135162773048992120900),(1300,122610244935854),(1306,117661972774995),(1307,1080981572541087827),(1310,131953878605927),(1311,138554573144173),(1313,1117024664688214084),(1314,1135035764393869423),(1318,131956831895663),(1319,8855491124700808331422),(1321,1135006073419169829),(1323,74962256307222364193259588),(1326,66527702114372),(1328,1071983718196240553),(1330,1135024768069632083),(1333,14429995195),(1338,131957100691567),(1342,990912328102264988),(1348,544982289659494429),(1350,102266662002749),(1351,1711470125062791260),(1357,1589429),(1358,8855491124700002926738),(1360,127008559980710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2390996,get4 s2390996 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2390996 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5c03287690da1 0x133c2f685e50b5e 0xdac1b682910dae 0x7d40dc81ed0eba) (w 0x1fa056c15f002e 0xd94112816b0eb6 0x1fe0388a9d06d6 0xd8c0ca82250931)) (q (w 0x19424640d384ca 0x17943cb85ed0b8e 0x6540d186d30996 0x293c069836d02d6) (w 0x1b5c03f80df03e2 0x115451f80ad0372 0x1ac20081b70266 0x3c00b8071153a))) (q (q (w 0x108a00bc1bf02be 0x5a032c16f0896 0xd8a00bc00f0eea 0xa8423d80ab02d6) (w 0xa340ae84c480d7 0x26e42654071826a 0xb9c0388391147e 0x89c1f8822908ba)) (q (w 0xe0c070806904ce 0x11c1b1836b06da 0x5c0db806b005a 0xa1a016c15f001e) (w 0xb422a802b0196 0x3c00b806b02be 0xb613583468057 0x1c0a015c1bf0055)))) (q (q (q (w 0x63c27a404780ce 0x11dc18084a90946 0x5c01583f909ce 0x6e40a54017801e) (w 0xbbc17983f10802 0x5c007806f1542 0x17d43d7801a8057 0x6dc1d086d70b3a)) (q (w 0xfca00dc017147e 0x6a033c19b033a 0x3401d401b8372 0xf201dc3af1452) (w 0x5d421481c10546 0x17401d801b08fa 0x3c0158017075e 0x117404d84568077))) (q (q (w 0x271c4e786010032 0xebc514800d0cc6 0x10a41518036801b 0x6c006847d02ea) (w 0x10040db802b002e 0x360df800f0076 0x27e4121829906d1 0x2a7427183851062)) (q (w 0xebc240800f0382 0x1dd40df800d002e 0x1004500400d801e 0x6623e8982802f) (w 0x10a2003c0070505 0x10bc396401b918a 0x24356402b8e4a 0x245426c40378d86))))) (q (q (q (q (w 0xf643f88e68077 0x1c82034c9bd0965 0x228432f406b8faa 0x1140a0406f8cc2) (w 0xf426a404583b6 0xf3441c403d89b2 0x1c637186d913b2 0x1fda03fc2350ded)) (q (w 0x24d4489409b846a 0x23543da848d0916 0x2b621e893a8157 0x231a065c07f0e09) (w 0x70c54740d388c2 0x4262b1832681c7 0xf2208ac399122d 0xdf208fc4d5058e))) (q (q (w 0x80c2798271062e 0xf34406854101fa 0x2664091882f0f5e 0x1d2c39241338b32) (w 0x91209ac7290e3e 0x226419f80b30002 0x628e85670612 0x21e2059c4010981)) (q (w 0x50626b84d50412 0x113c43c414389c6 0x10e44db414b89b2 0xd2c025834c829f) (w 0xccc013808b002a 0x541ce823e804f 0x564f880c10662 0x1b408781b3068d)))) (q (q (q (w 0x23e41a5404b802a 0x12e013804b00db 0x22e37287d70dc1 0xd341a3810f0029) (w 0xee1ca803a802b 0x1be2060c3b30695 0x34362415d846a 0x59e480892082bf)) (q (w 0x28220b5c30b0c1d 0x2de3c088a5016e 0x1761a2810f00b9 0x16602c816f13e9) (w 0x46008822313a9 0xa5a0a5c74d0295 0xe8c074833f043a 0x52c0a040e98622))) (q (q (w 0xde421a84ca8297 0x5c621686f282df 0x61626c839b0fdd 0x62635381dd0da1) (w 0x1e72085c3a30215 0x234419680950452 0x1bea0c7c129072a 0x1a2435086ed12da)) (q (w 0x65e46e8350832b 0x66623c84770021 0x6760a283fd11f5 0xd1a0cfc4610e51) (w 0xec402ec34d00ba 0xa220d0c269068e 0x253a0d1c25f0476 0x29449741ad8fb2)))))) (q (q (q (q (q (w 0x6ce1c6800e814b 0x6120e0c2c10549 0x261a08ac20f022a 0x7b64fc84e1073a) (w 0x7be19882c90665 0x14220f8c1fb1161 0x122a104c4ef045a 0x2802105c4650bc2)) (q (w 0x23ac265420f8806 0x8962718634843b 0x8b623984750021 0x87a121c4e712bd) (w 0xf34506421f8802 0x594031853e848b 0x534006425b85b2 0x49c090816484c3))) (q (q (w 0xa4c39c850b048a 0x170c2d5876b118e 0x18dc330842d1082 0x8a445c41219436) (w 0x1ac409086b904c2 0x13e425a8a1b0d82 0x48621688410b8a 0x98c39e82f300b9)) (q (w 0xe8c389405d87fe 0x1fec00842458e12 0x277435042618332 0x12fa132c6a70d3a) (w 0x65435b426789c2 0x1ae418586b4832b 0x13840f6880284d7 0xe5406688d083db)))) (q (q (q (w 0x2d400740cd9006 0x2d613383f909c2 0x1b22141c4250d89 0x261c0f6836d10e6) (w 0x2d436683cb09c2 0x99c20386990252 0x99c20286c70d8a 0x99c1fc87510d5e)) (q (w 0xa1e18886cc83db 0x5408789f10665 0x12a00ac347069a 0x2d414386cb08a2) (w 0x1384133840507f2 0x13843f981ec8097 0x63c35b404b8096 0x1c4a087c6a10e12))) (q (q (w 0xc4435186b9031e 0x99c1fc8407021e 0x43e2708451016a 0x9c26181d100d9) (w 0x101431a87c9031f 0x43c270826707f2 0xc2c345404b8096 0xc2c34f410f8d0e)) (q (w 0xc2c37541d18d46 0x109436d42878dde 0x212a146c04b0513 0x4a4146876f0f36) (w 0xa1c20381d1095a 0x18d40878267080a 0x43e05a804b09c2 0x12c08781b504d5))))) (q (q (q (q (w 0xc2c366404b816a 0x12e05a804b051a 0x261c27e836d107d 0x4a43c486830b3e) (w 0x1ac2087c23512da 0x7b431a810f084a 0x101c2fd804b09c2 0x25b4346410f84ce)) (q (w 0x1a2a135c6bb0d4a 0x43c35186b912da 0x99c1fc840704d6 0x7b431a804b016a) (w 0x1b62087c20d09c2 0x99c202810f084a 0x99c20286d8821f 0x114408786c884d7))) (q (q (w 0x1b6a0f6c1ed09c2 0xa1e270810f08a2 0x111c30d82f504f9 0x1b8c22e85330ad2) (w 0xe8c085885b0c9a 0x944306863f0cd2 0x1a0c14389d90082 0x1b8436e83cb0c6a)) (q (w 0x1384135869b0dbe 0x2d413383f9080e 0x10621281ed0096 0x10141fc818f0db5) (w 0x10431a810f04ce 0x1f2421284e103da 0xb34020c1ed09c2 0x3fc50783c28097)))) (q (q (q (w 0x104271887909b2 0x12fc4a484c2816b 0x43e12986da8217 0x1d020c7c09d0359) (w 0x1c00641a5834a 0x147a0f6c4e3035b 0xfc2129c1ed09c6 0x64c4a3426784d2)) (q (w 0x255402082c308b2 0x94c0068a7c84d7 0x21fc1f7426b84d6 0x9ae020826b00b6) (w 0x3413584e30079 0xf61c2804104a6 0x57e0af8017001d 0x1cfc129c1fb0aa1))) (q (q (w 0x9f61e686e284d7 0x584400818b0051 0x17602e87cc8053 0x164c0a6838102f5) (w 0x10040ee8028829b 0x58612383468053 0x78c0a6417b8742 0x57c262814d83ce)) (q (w 0x22040bd88268317 0x1154319818a82f7 0x57a0c5c15f007a 0x101c27384c7029a) (w 0xffc02e414d8316 0x6f40dd8a1280bb 0xef4429415f8e62 0x1b4a0c5c1e5051e))))))) (q (q (q (q (q (q (w 0x1fba0dec6e50372 0x1fca0f1c4d9073e 0xf7a012c0250316 0x62e25684cb063a) (w 0x1b2a143c3090f71 0x293426f428d8746 0xdbc15987a68527 0x8c43d342998616)) (q (w 0x24ba118c30b06de 0x23c49740838106 0x24e049892e811f 0x24ba070c0e1125d) (w 0x28449740a38146 0x2f605e892e8143 0x82a14fc72f1439 0xec41a3420b8796))) (q (q (w 0x822152c08105c6 0x13c41f083df0246 0xace256831e8413 0x137a160c0990391) (w 0xb0e1d0834512ee 0x2012163c2190a29 0xaec26542c982de 0x175c3d78379134e)) (q (w 0xa6c04142cd896e 0x48c15982328537 0xb8e11286c485b3 0x139c31a42e78dd2) (w 0x1b1411286e9147a 0xdb42a742e98dc2 0x10ac0fa84d50396 0x1ac41a48185013a)))) (q (q (q (w 0x6c434d89d90436 0x118c3748a0309c6 0x86e34186e5147a 0xdc4547818f0d61) (w 0x10427386e90f92 0x63e341830b0436 0x1f241b8834f151d 0xc2c02084e70dd2)) (q (w 0x130c0ee84108437 0x28f437484e312c6 0x1b6c1e5818f0436 0xba400786e10dbe) (w 0xb8c025418f8d8a 0x1b8451e86e9031e 0x8b414289cc8437 0x6cc1c486130062))) (q (q (w 0x86c50e82a301ba 0x1f2c1a34031831e 0x1fd42f583a10b4a 0x10bc1e5836d0996) (w 0xd1c1d0888081bb 0x9b42cb8797048e 0x374196822907be 0xc43718787085e)) (q (w 0x10437486e10796 0xc6362818f0436 0x110440588fd13f5 0x269415385eb0bee) (w 0x1ac44ec869b1206 0x1b1427387c912be 0x19a431f80310dbe 0x10437486e10c1a))))) (q (q (q (q (w 0x174c36f40318436 0x257439c850906ee 0x1b8c2f585f71016 0xa9c220842f1206) (w 0x276434d8405134a 0x18d44af84bf0d62 0x1834334863f0f92 0x63c27380410dd2)) (q (w 0xc436e821b0dc2 0xeac1a340318d8a 0x27640f840dd84c6 0x1eda0c7c6b10a96) (w 0x10fc40281b3874e 0x1b940c785eb0bee 0x1a0c31c8a0309ce 0x19a431f86c51352))) (q (q (w 0x1b741bc86b10c1a 0x1ba41b886df01ba 0x201206ec03112c6 0x1b942f5885f087e) (w 0x12fc0ee84e7031e 0x18fc34186c5098a 0xc24358860d0cd2 0x1b1210dc9630dd2)) (q (w 0x1ba41bc821b1352 0x37606e86d912c6 0x37436e81a10091 0x2d422640dd8062) (w 0x61443a89550326 0x1ba427188b90dc6 0xdb434d86b1034a 0x8d41fc86e50802)))) (q (q (q (w 0xc406e83ff0db2 0x43c0d282e6816b 0x1b9434d80b5146a 0x3741fc840107fe) (w 0x262c18d80310d62 0x37616282a4816b 0x1a6c10dc1a50dd1 0x1dd4372821f044a)) (q (w 0x1b6a136c6c50062 0x1ac413680b50096 0x1dd437286b10436 0xc436280170d36) (w 0x18e205ac6c5036a 0x138c10d426d89c6 0xa1635886e50d36 0x1b140ef8635104a))) (q (q (w 0x87e4c58031043e 0x1b943f8826d0db1 0x87c34180310082 0x10bc26842c58a76) (w 0x1b941fc88fb0dc6 0xb14374821b151a 0x262c35880b50062 0x2d407186e88437)) (q (w 0x12c071c98b0d62 0x86e10f821b0bde 0x1040e782850985 0x73e4c585ef01c6) (w 0x38e374825301c5 0x1ac410d81cf058a 0x73e4c589d90d36 0x1e8c4c580e30d61)))))) (q (q (q (q (q (w 0x262c4ec81cf03d2 0x5c36240e3843e 0xc2071c03101c6 0xbc01441cf8eea) (w 0x83c4d481bb036a 0x43c14286348053 0x1b140e780e30d62 0x43e2718114805f)) (q (w 0x15ec2f580910dd2 0x73c05a802f0646 0xf343718017095a 0x1b6411a80310d8a) (w 0x1ac2017c0e30db6 0x258c3f186e9034a 0x5c34d802f07fe 0x1b140e786e50062))) (q (q (w 0x7d433586b0805f 0x1ba427181850f92 0x2d445c88090dc6 0x1b1400b869b005e) (w 0x38c36d82350062 0xbe36c81cf0dca 0xba048c1df0ba1 0x63a08ac03104da)) (q (w 0xffc36d8a030fc6 0x1b1401780910d06 0x275c26585eb0062 0x45437480b5039e) (w 0x22cc48f402f81c6 0x20aa018c8370646 0x11b43c640b587b6 0x12cc3d8856481c7)))) (q (q (q (w 0x9fc04e801c822b 0x141c15e82b70656 0x4ac091865d0a06 0x12b43c888150252) (w 0x21f40574185846a 0x15415e82b50412 0x1f84236894c815f 0x53c09583e6831f)) (q (w 0x99c05e41cf8a0e 0xdc40b541998332 0x1e0405f819882d7 0x6661fd82631066) (w 0x77e21781b90dc5 0x83e1d883b30021 0x187a060c0bf0181 0xddc446421b83be))) (q (q (w 0x94e1bb87b2843f 0x79434c89a50bb5 0x25ea133c0c503ce 0x47a13fc8410b82) (w 0x47e4fc8337019e 0x6f413384370dad 0x1b5c4b184c51352 0x1aba133c9631352)) (q (w 0x6f436b8699034a 0x57e133841102be 0x1004142c40f005d 0xcb20afc26702be) (w 0xe5406783c901ba 0xaa2067c4e311a2 0xd1c31782270762 0xb2c0a58a6b04d2))))) (q (q (q (q (w 0xbc271814103da 0x138c261849f019e 0x6dc01740cf82be 0xcca067c0cf0283) (w 0xecc4f88169047e 0x23a0afc347069a 0x40c134808f8026 0x9e0a080cf004e)) (q (w 0xa0402dc05b011d 0x50406780270442 0x9e25f88e5097e 0x27ac1e4891b0549) (w 0x23e067832d0662 0x4e4dd801302e5 0x52423e8a1f0585 0xe5400983330452))) (q (q (w 0x74c208808f072e 0x130c0a080cf03ba 0xec4008834d097e 0x4e01383470766) (w 0x4c0af89f103dd 0x9c1a3834d0766 0x6e40174013819e 0x5f40d286a4804f)) (q (w 0xecc01389f0811f 0x33c1988347069a 0x50402d823e8207 0x40c1108331019e) (w 0x238c199405b865a 0xe5c1a5834711e2 0x4c02d83bb0726 0x1292009c0cf0282)))) (q (q (q (w 0x1f1202dc06713c6 0x1f3a033c467074a 0x250c47941038806 0x8bc1f1415f8a26) (w 0x52e271814a82d3 0x29d20a9c1530e41 0x3ac32a417387fe 0x7be009870a83a7)) (q (w 0x8d413a87011116 0x3541ad42278de6 0x1ce42b884f1052e 0x188432781630a3a) (w 0x3561e784ad0cea 0x49c06a837702c5 0xbec11383df07ce 0x16142e3830710de))) (q (q (w 0x17ac2f685e50b36 0x58a06ac7230de6 0x132c0fe837706ea 0x1a9c38a846701aa) (w 0x118451f87230e4e 0x6f453a81730802 0x49e006802e81ab 0x35606a84550c66)) (q (w 0x118446b82250da1 0x29d41ff840101aa 0x1a3c06781bd0386 0x118435386f312da) (w 0x10041ff8047037a 0x504454417394ea 0x118438a417382e6 0x4c38642278e2e)))))))) (q (q (q (q (q (q (q (w 0xc4453a83ff08c2 0xf4113830b008e 0xc4402381ef01aa 0x89c53a83ff0616) (w 0x12a0f7c0d5007a 0xe5401d88cf023e 0xbc01dc4e30986 0x12e0f7817301aa)) (q (w 0x76436840d5897e 0x35627180d4823f 0x12c230811f0989 0x47c0d288a8823f) (w 0x62423080d50e4e 0x6f4230804b098a 0x356058873a8097 0x10a003c007001d))) (q (q (w 0x324036411f8aea 0x8f2036c32d0662 0xcc419680a7089a 0x16e02d84228193) (w 0x2024194808709e1 0xab4117829682e7 0x119c39c850d02e6 0x1e5c2f5857b09be)) (q (w 0xd6421b84cb0bca 0xe8c0be871882e7 0x17f20ecc0d9048a 0x420f7c441100e) (w 0x18a439d422792d6 0x125425d423d8cae 0x1ae522806a848b 0x282a133c23b0665)))) (q (q (q (w 0xc8403740bf817e 0x54425a85dd0a72 0x19ec0a5866884eb 0x1bc29b85c511da) (w 0xfe433b81510642 0x2282140c2750cf2 0x23ea152c6790efe 0x177429c8159026e)) (q (w 0xa0403b8073096a 0x562154c0410cf2 0x171c29c88d512ca 0x1dc03984b50bba) (w 0x56615486770502 0xfc4210874f0381 0x10ac22e805909b6 0x124446a866903ea))) (q (q (w 0x14dc2ac85c500ea 0x1dc03c806f0a72 0xa04154867702a2 0x1660ac8679021e) (w 0x4a403b807302ad 0x14e42ac8074821f 0x23ec09b810f03f6 0x198402c867b0502)) (q (w 0x198448585c4821f 0x10dc24880590cf6 0x1dc03c810f0cee 0x1664c680590cf6) (w 0x10bc0fd855500e9 0x228429a886080ef 0x1de03b867a821f 0x58a0abc23b0659))))) (q (q (q (q (w 0x1440268059021e 0xc84330804f00c2 0x10403b410f8cee 0x198413a8679021e) (w 0x13c02c81630642 0x1660308051009a 0x1d42ab853700dd 0x1be0a881c303f6)) (q (w 0x1bc03bc3210cc1 0x1d60fd807480df 0x23542e285370ab9 0x19ec020867708c6) (w 0x14402c865500de 0xa940278061009a 0x55c50e405980ee 0x91c20188bc80df))) (q (q (w 0x19cc0a283f70f9e 0x197c039807908c6 0x15ac46a845d00b2 0x1ce25b85dd0b8e) (w 0x19a403a84250cf5 0x198425b85df09fe 0x1cc33b4075836a 0x1992039c66500ea)) (q (w 0xa4332407583ba 0x197c03986790802 0x5f433d402980b2 0x130c33c40778cee) (w 0x139c03b407980e6 0x144014865509c6 0x19e40278061009a 0x197c03a807900e6)))) (q (q (q (w 0xa6039867900b2 0x1b5a026c3790c55 0x138c003404f8e6e 0x1cfc0ce81de800f) (w 0x18ec0dc863e80a3 0x2a6c054826680b3 0xc1c41d817280c3 0x87426585e50f2e)) (q (w 0x1641b8830b086e 0xa428340738052 0x1de014850880eb 0x15a03cc02904e1) (w 0xa428740578052 0x55e014826e821f 0x18e02c802900c5 0x56602c80290a39))) (q (q (w 0x5ce01480590a25 0x6d602c80290a2d 0x70602c80290e71 0x120efc05909d5) (w 0x164277400580b2 0x99e014837c843b 0x1972137c05909e1 0x164451427180b2)) (q (w 0xa06014891884eb 0x158a152c0291209 0xc5a154c0590052 0x16449442ad80b2) (w 0xa402c8116856f 0x1640148804822f 0xa402c83a88587 0x16401488b6858b)))))) (q (q (q (q (q (w 0x31e01480c68597 0xb8e02c80291225 0x2aa173c0290cb1 0xa409640ab80b2) (w 0xa402c8132825b 0xa402c81088267 0x16401487468213 0x164014800085d3)) (q (w 0xa402c80e88003 0x53e014814e81d3 0x96e02c802904b5 0xb2602c80290591) (w 0xb1e0148059058d 0x82601480590411 0xc601480590061 0x57e02c802902bd))) (q (q (w 0x3520e7c029039d 0x2ba06ac0590052 0x612057c0590052 0x8f202cc0590052) (w 0x76438b40298052 0x1d20c2c0d90746 0x77c03a41d982e6 0x67e0cf872483bf)) (q (w 0x99a11ec21b0995 0x12c0cf42eb81e6 0xfac16b80c2833f 0x17dc2fa85a50b56) (w 0xf4c231847f09be 0xbb60b988de85af 0x21ec26981e10261 0x14b409d41318152)))) (q (q (q (w 0x52c01741e1836a 0x21bc3a2887c85df 0xbce23381c085e3 0xbc17ac1b90d99) (w 0xc0e0fd81c485f7 0xc1e25a875907cd 0x77e04c809f03bd 0x1ba218bc50b0381)) (q (w 0xc7e36b831d8372 0x20f2190c2b707c5 0x782192c23706de 0x151c0c787d112e2) (w 0x13cc28085a30bea 0x5040f4432f8796 0x138c26189630816 0xcfe230812083d3))) (q (q (w 0x10ac0a143458362 0x1c6c35e86e30692 0x7a40d8826d068a 0x6f402082ef0096) (w 0xcba177c31f0082 0x1a7c0e8832f813a 0x1a9433e802f0076 0x6c417786a90d2e)) (q (w 0x9b4003804103d2 0x1e18f89630816 0x12c367842b0691 0x104017814b0286) (w 0x8940de86af0d32 0x258c20580070fe6 0xc7c271804104da 0x8d41d188da800f))))) (q (q (q (q (w 0x10ac0f581d704fe 0x50c01d804b0d8e 0x1fcc17d802f0296 0x138c11280cf124e) (w 0x202067c041037a 0x44c1e183c9075a 0x20c44aa8875089a 0x1041c2803d03da)) (q (w 0xf606784e30fe6 0x1b241e6830b1339 0x1b4435786810d8e 0x1a9c0c480b28103) (w 0x25b44ce83cd10e2 0x33e0ee84c28167 0x1a3c34888b90cfa 0x52c02082350166))) (q (q (w 0xbec18581430856 0x1c01e84e3035a 0x33c34e40b3863e 0x12c37a86f30242) (w 0x33c0f541218082 0x12c01d81b70e06 0x62627180410296 0x1af419f80cf0d2d)) (q (w 0x4840c480b30d7e 0x52c0db80070082 0xbec040831f09c6 0x50c0d6803b0856) (w 0xf427181b70296 0x1e017831f000e 0x19f201dc08710b9 0x7c194403d9212)))) (q (q (q (w 0x23c0de40418046 0x13240a08081835e 0x684111408f80ba 0x1032067c40b0167) (w 0x132404780cf1406 0x4a4350408f8f7e 0x152c01e881703e2 0x202c0fd85eb0af6)) (q (w 0x1b2c1d18072807b 0x1f942f5857b0082 0x244020c3710616 0x1efc00682fb037a) (w 0x1afa039c31b011e 0x6e4020403d807a 0xbec1b88073007a 0x23c3df8141001a))) (q (q (w 0x1efc0a080810636 0x5c340403d8992 0x1061b8881708be 0x10406c80170d95) (w 0x5c35740418992 0xbea00bc4c9035e 0x15ec00b833d0082 0xf40de87e50bd6)) (q (w 0x50400682fb06e2 0xbc18d808f0f7e 0x5e273810a801b 0xbec1858371009d) (w 0x1b4c093800d0992 0xd3c267400d8636 0xf2c185837103f6 0x1dd400786cf05f6))))))) (q (q (q (q (q (q (w 0x9c00686af0636 0x8dc176400d8282 0x1af404e868e807b 0x13e00686c88083) (w 0x13c4af878b0fb5 0x70c264812f09ce 0x5ca027c00d03f6 0x24042fb407391fa)) (q (w 0x1e2c153807500e6 0x7ec30a81c30d3e 0x13c1ba83770dfe 0x3e006800f0dfa) (w 0x4bc00782430d91 0x4a007c00d0992 0x364027c40d1406 0x1e5c264804b12f6))) (q (q (w 0xbec10d873f0bca 0x257c00b404b829a 0x70c02584e7076e 0x1cfc2f589cb001e) (w 0x5ec132404b8436 0xd0a040c5790d4e 0x166c04087bf02fa 0x17943cb85eb0b4a)) (q (w 0x12e025821b0e7e 0x534323804f0309 0x17943cb804b0826 0x3c264821b0e7e) (w 0x13e26482848097 0xc6444840818826 0x23e27384bf0c66 0x1544405837703b1)))) (q (q (q (w 0x4a41d1824f0882 0x1b2c1e582a7134a 0x7ec34c86090d8e 0x23c17d80810f7e) (w 0x12c02781c3002e 0x271434c404b801e 0x1b2047c1fb1016 0x5c025808f06da)) (q (w 0x3c27384c30386 0x9c040804f0f7e 0x3c01386ce801f 0x9e11a8a5c801f) (w 0x1c7c007c00f000d 0x155c27c84b50097 0x72c23381d2809f 0x10ac26d81f5133e))) (q (q (w 0x4f4296807880db 0x267c0e5895101d6 0x7d426d40818c3a 0xaf421d806c811f) (w 0x5441b6848f10de 0x202036c1a90252 0x14dc49284db03ea 0x10ec390806d0b8a)) (q (w 0xdb42158437057a 0x1bfa036c12902a2 0xf8405a81c90b4e 0xbc42e282290b36) (w 0x4a41b6806d0922 0x1b6027871d0352 0x267c23380ed0ca9 0x10ec39084db03ea))))) (q (q (q (q (w 0x21bc2158437057a 0x1b42a685c7091e 0x6a40a8836d009e 0xdb4047404f8e3a) (w 0x2040d2842b0e42 0x24c42ee8539124a 0x175c2a485df09fe 0x54409482b5096a)) (q (w 0x9dc05a823880db 0x1b4004887d079e 0x20407980570abe 0x13fc498892502b6) (w 0x177c2cc85490a72 0x1c7c25a85d70bba 0x6a402782b5001e 0x4a40a8861d0e3a))) (q (q (w 0x15e09481c4809f 0x175c2a481290605 0x1094390406d896a 0x12c02786e100da) (w 0x13e0ff88928097 0x2332036c37900ed 0x1b4a040c7050616 0x1abc3b9808f834a)) (q (w 0x1b5c0f3869903ca 0x139c047409192c6 0x211416781de811f 0x33e11b822f0b32) (w 0x366364800d000d 0x3c1fc81a50379 0x249c34c84bf000e 0x138c075c7f30d5e)))) (q (q (q (w 0x24604884c481db 0x3ac076808f0dad 0x252c007408f8d32 0x3ac04884bd011e) (w 0x8a440486d6801f 0xa3c199836d0262 0x252c36986cf0796 0x3ac04884bd080e)) (q (w 0x92047c0d90152 0x9606c808f00c2 0x3e012800f0d5d 0x96003841308a5) (w 0x874137822b07bd 0x240c09180d10382 0x182436380130d96 0x166c21b800d0d92))) (q (q (w 0x17ac2a580970bca 0x3c34086d30e82 0xbfa006c00703f6 0x1b2c091821d0626) (w 0x152c04b860904de 0x1dd436987410bd6 0x1abc0fd800f0d02 0x9ac00380250ee2)) (q (w 0x1abc3ba86d3086e 0x70400380250ee2 0x17943cb86cb0366 0x1abc3ba86d30e82) (w 0x17401280070ee2 0x1dd43b886af001a 0x9e4357400d804a 0x1b4c0068699034a)))))) (q (q (q (q (q (w 0x5a006c775000e 0x13244c9800f0282 0x1e003800d0d9e 0x762006c1e10fa5) (w 0x12dc2ea87b9059a 0x268c43b8886801f 0x16042ee85c705c2 0x9c427940138baa)) (q (w 0x1cfa00bc4b70bae 0x150c0d540258436 0xf2c0c782c680bb 0x23e18a84f280c3) (w 0x28a048c2f50dbd 0x26bc00740a38192 0x2a61ca806e801f 0xc9c15c889700e9))) (q (q (w 0x722064c83703ee 0x366544809f07ba 0x1e9c04c80af018d 0x8d402c85110fee) (w 0x1e842cc8931015f 0x17742b585d70a92 0x152444b40eb896a 0x1fda076c4b50bae)) (q (w 0x1072085c4ad07b6 0x46e09d811b0006 0xa02090c2bb05cd 0x3bc0a7408f811e) (w 0x4a400488bb038a 0x28e0518330824f 0x1a097c02f0dcd 0xc5c0b240078372)))) (q (q (q (w 0x1e003802e8263 0x16fa017c1710de9 0x1c38f414182b2 0x52e00386928287) (w 0x1c120a6c0070d81 0x1c3874165800e 0x5ee00386f682e3 0x1ca20c2c0070e59)) (q (w 0x1c36a4189800e 0x6ae0038724834b 0x1aaa0d6c0070c51 0x1c52141b1800e) (w 0x7460038a568387 0xaa0e9c0070b15 0x1c005402b800e 0x1fe003807e8017))) (q (q (w 0x4d2065c0070195 0x1c44f4135800e 0xa6003802883af 0x752003c0070101) (w 0xd9c0484081828a 0x7561b18090828b 0x6b2040c0b90101 0x76c04041dd8ff2)) (q (w 0x11620480448103 0xba2096c0210259 0x1e1406a41db8046 0x7e00f81de81ab) (w 0x33201bc0370309 0x260410440cd89ca 0x79614e809083bf 0x2420f3c2a30121))))) (q (q (q (q (w 0xe0404841e98542 0x7b61c2809083d7 0x2420f8c3870121 0xeb404841f78756) (w 0x8961d780908413 0x242115c38b0121 0x36c04840df81be 0x386070809081b7)) (q (w 0x24211cc3650121 0xec4016409186d2 0x8e01180ce805b 0xb12067c20f0ca1) (w 0x1e8416989350532 0x1c0a121c4b30bae 0x10b40c4424f910a 0xab403c42658356))) (q (q (w 0x754086809084d7 0xf741388326821b 0x225c425897100ea 0x22d408d426d813a) (w 0x81a13bc3d30c06 0x89411c420783da 0x8241e2427981be 0x1094097427f8602)) (q (w 0x38411c402b8056 0xdb449b81ec8503 0xa3e0f681d4850b 0x242015c02b04c9) (w 0x7a4210426581b6 0x2840f3809083d3 0x28606d81bf020a 0xbe423385f10365)))) (q (q (q (w 0x1940f2805e820b 0x11ec0f4405f8842 0x83c0d080388367 0x7a60f384208073) (w 0x36c0f4861701c1 0x1064235829481c3 0x231419a42958836 0x8e43af81068533)) (q (w 0x135426c819303aa 0xb5407b8298820f 0x1d840f940f78456 0x44434741938122) (w 0xafc50b41118d22 0xcc445f80910472 0x25fc110801483e7 0x1b9200ac32d09b6))) (q (q (w 0x1e5c36e86e312d2 0x8e2115c4bb0baa 0x3a214cc0910bfe 0x22fc19840b18162) (w 0x1daa0c9c87f0326 0x22fc11c41318262 0x136c0c986c4853b 0x2420c9c98d072a)) (q (w 0x7cc3af89151186 0x7ce362839513f2 0x8e20c9c98d0326 0x36c46282a1942e) (w 0x136416a86c504ca 0x26340f98193072a 0x1b441bf85f28327 0x175c2cc832d0452))))))))) (q (q (q (q (q (q (q (q (w 0xaba0f9c395096a 0xf4410e80770112 0xe8c1a0873305e6 0x5fc365831112f6) (w 0x1abc36981c70392 0x2540df80a5042e 0xb54362833101ca 0x15240f98193072a)) (q (w 0x16043cb85d7095e 0x263425b87850baa 0x3a414d84208113 0x117417981bf0a1a) (w 0x1b2c155841512f6 0x27e43a686d300ce 0x1e5c2eb84af0d8a 0x22425b85d50b02))) (q (q (w 0x21d2044c1f30326 0x4044dd823f14d6 0x2344196898d002a 0xa0c0d283950112) (w 0x234445f8298802b 0x1b12044c395065a 0xe54196823b0446 0x28a00ac015014b)) (q (w 0x109a051c395037e 0x8440c380e9918a 0xb5422680a30327 0xcc419680a703e6) (w 0x5600a8395131a 0x28e16a844d0325 0x29414180150349 0x8cc06a8110802b)))) (q (q (q (w 0xc4407d82e10492 0x28944bd83411116 0xe5404488f70b32 0x17542c087970bae) (w 0x52044c98d0966 0x43419840a58372 0x231407b82a081f7 0x3de1ca81e301f6)) (q (w 0x3e419a88c50121 0x285c14e40918202 0x61c26a80e9066a 0x3dc0488211089a) (w 0x19f2048c395131a 0xf4445d80d514c2 0x13cc12386b108ba 0x222c4bd83410f72))) (q (q (w 0x287410b86dd0622 0x16043cb898d002a 0x1b6412886e081ab 0x16042eb888b01aa) (w 0x22404884b30baa 0xcc2044c0a50dba 0x2261ca8089012a 0x29408680a30455)) (q (w 0x234419680a7118a 0x2260448395131a 0x54048c1b9025d 0x22600a80a90112) (w 0xa4c0cd8a111439 0x175422e87970036 0x8a40e184b50f8a 0xf041d0820f025e))))) (q (q (q (q (w 0x6e41ca832d01ba 0x22446880c113d6 0x541ca806f002a 0x1cc41108a1c8037) (w 0x22400d8395065a 0x8b200ac0cd002a 0x29aa00dc0e101be 0x23a037c34704d2)) (q (w 0x7e40a740898466 0x1c0c4b486fa8147 0x170c05540a58e02 0x16642ad80f109fa) (w 0x41418481d10b3e 0x59406588d3033e 0x5ec0eb81710312 0x4c2053c02b0356))) (q (q (w 0x2a641d84611346 0x2a437988150e01 0xf8409581230322 0x35606c80c6819b) (w 0x28940e88309057a 0x20e411a80210302 0x1664066802f049e 0x171c2eb85ab0a92)) (q (w 0x12cc2ea87970bba 0x1c0407680ea8043 0x841e687830de6 0x175c2cc811d0a92) (w 0x225c03b40218966 0xc9414381c11262 0x1de418587331136 0x15243d08021014a)))) (q (q (q (w 0x166408e85d50f2e 0x6dc05384b30bae 0x9a010c0150992 0xbe37a82070856) (w 0x206c08b8897018d 0x189411a882f05b2 0x15243d085990e46 0x1bd438184b70bae)) (q (w 0x1c8c264802f0d7e 0x1c8a017c0150e06 0x1c0c017830b1272 0x1e5c054402f802a) (w 0x4ac09185ab0b8e 0x20a42eb85dd0baa 0x1ad41e680a5896a 0xcc0ea40a7910a))) (q (q (w 0x118401081f703da 0xc2c49c4033805e 0x540538033019b 0x762019c1b7005e) (w 0x24c4075823100ce 0x13240db86bd01da 0x12cc2eb85490c42 0xcc380802f0de6)) (q (w 0x7dc147402f802a 0xcc18582fc8067 0x165c2d480d30522 0x8403f81d70be6) (w 0x5940c481ab0056 0x1b94010c02f002a 0x1b6446986da805f 0x4bc25985d70b32)))))) (q (q (q (q (q (w 0xbe0108015005e 0x1c06182910065 0xbc37140078b56 0x50423740218042) (w 0x36c4fc82d4805f 0x7b4019823903ca 0x6fc140407f83ee 0x30e0f6828f03ce)) (q (w 0x1242069c26f1029 0x1dea06ec04305c6 0x53c06e40e18616 0x79420f8a2281bb) (w 0x11ec00880df028a 0x53c06940df88fa 0x8d404d8a89010a 0x1b1c3048035010b))) (q (q (w 0x2c444c40d38d96 0x212000c0e10002 0x1b7430686d9146a 0x5cc2a980d30372) (w 0x166423384dd05e6 0x12cc2ea85810bae 0x2c61128010810b 0x2aa069c0150aa5)) (q (w 0x2a240b980ab829e 0xd411a80d181a2 0x1232074c6cb0c12 0xe940b982e3029e) (w 0x1de407084df1512 0x6e407440eb8616 0x3a40dc86c681d3 0x8d418480d081d3)))) (q (q (q (w 0x11ec05880de81a3 0x5407440df88fa 0x17742e385d70f42 0x34436c40e98baa) (w 0x34c07486dd0c1a 0x17543d085c7010a 0x5425985d70bba 0x3b44988076810b)) (q (w 0x6dc03f86af01c2 0x1f9c40a40d38c12 0x2a2401d814f06ba 0x6e406940e98136) (w 0x12cc2eb85490f42 0x6f404282f30aa6 0x24a069c0150042 0xcc11c81bb03ce))) (q (q (w 0x3a2019c1f703da 0x12bc019830b0462 0x12cc11a85d70b32 0x34c30686d90d8a) (w 0x5cc291850d0aa6 0x5423384dd05e6 0x840de8085082a 0x34e00a852a8127)) (q (w 0x1b1c11a80eb00fd 0x1e842e387970372 0x12cc2eb85dd0baa 0xca069c08501a6) (w 0x1e842e3879701d6 0x8d42eb85dd0baa 0x1b6c36c86c50966 0x54042809301a6))))) (q (q (q (q (w 0x88a010c1bd0042 0x440ba842903ce 0x30c06f82250412 0x2440d2403383da) (w 0x372010c021010b 0x4c17640938ae6 0x1c0c1e688348027 0x2640ef40c38e46)) (q (w 0xbcc0b980c9013e 0x24c43d0830908ce 0x12cc2eb85990a92 0x77402388a90193) (w 0x29e0538700808f 0x171c24589350025 0x12cc2eb85dd0f42 0x4e02380a70612))) (q (q (w 0x1ada023c0c304e6 0x1c2c386889b014a 0x20bc0544047808e 0x16ac11985c70f2e) (w 0x175c2ee85d50b32 0x30e17f85f6814b 0x6c4069c29f0349 0x11c0d58189067e)) (q (w 0x21c441a8702808f 0xc2c16240138026 0xb5c25b80a50f8a 0x1c3437d87090d6e) (w 0x4e53a80130e16 0x78408d85c90b59 0x14bc27985a3026a 0x25ec0e080630a1a)))) (q (q (q (w 0x6240cf814305ae 0xc2406181ab0612 0x6240b28171067e 0x11c43880130356) (w 0x57c063401384e6 0x8cc01880d900ea 0xc2439184330862 0x1ed42ea87970a92)) (q (w 0xac25b85d70f42 0x3641438162808f 0xc24216843b0872 0x12dc2eb85490baa) (w 0x23412780470056 0x132400a80210026 0x27fc3864047836e 0x540db8013008e))) (q (q (w 0x100c05940138042 0x29616c80a8808f 0x118403e848d034e 0x7c0e4407d8b56) (w 0x4a4464822f07a2 0x1a9c4a989310012 0x171c3cb807d0d7a 0x17742ea85990a92)) (q (w 0x1f625a80a70bae 0x1f40d5833f0361 0x27c0e4400b8016 0xb6416083e303b6) (w 0x1aa421983cd0252 0x1f62a485990e46 0x7241e883cf003d 0xbdc145822907c6))))))) (q (q (q (q (q (q (w 0xfc1fb845d0c8a 0x4a4492815b026e 0x1a9c21d84390352 0x171c29c807d085a) (w 0x175c2ee85990a92 0xac127808d096a 0xfe13180470016 0x20bc20c825b082d)) (q (w 0x175c2cc85ab05b2 0x1c0c35f87c5096a 0x29d443881890e46 0x25f43e3803c808f) (w 0x15fc53a803d910e 0x4ec28d85668153 0x1f5c105822f04ae 0x16642e3875507be))) (q (q (w 0x16842eb85dd0246 0x1c6c35e84b71052 0x21c419c80a70152 0x29e005815114ea) (w 0x1944185832f0295 0x20ec0d283a1058a 0x50c16b81510672 0x1c2fa40a98356)) (q (w 0x50c00a81650152 0x11c053814d0356 0x6dc01f82730016 0x1e00a80210026) (w 0xb640a8818f03c1 0x21c438e807d090a 0x1e5c2ee87550bae 0x2e01584b50baa)))) (q (q (q (w 0x11e21c843b04d9 0x2c21681b90da1 0xfc003824f011a 0x840098015036e) (w 0x2e14f86c4800f 0x15fc21684610079 0x9cc36d86e50dc6 0xf6107873c8027)) (q (w 0x540038013025d 0xfa401740078042 0x81438e4013882a 0x160417085d70026) (w 0x4e38684b70baa 0x1c741e580890f29 0x1e5c009897b0066 0x28dc25b85d70baa))) (q (q (w 0x1c00a86250e1a 0x1a7c3c589248027 0x1b24297813d0206 0x1774119853900c6) (w 0xcc25a83110bae 0xfe00a86fb0dfe 0x1e8425785810001 0x12cc1d185d70baa)) (q (w 0x1f608186ca8003 0xb0413781690439 0x8cc03e86a10252 0x12d42eb85990a92) (w 0x143400086190d6e 0x9cc019830b05e6 0x119c231845d082a 0x53c2a480d88003))))) (q (q (q (q (w 0x12cc06485d702e6 0x1c2430e88ab0612 0xfc23384630002 0x11742318467036e) (w 0x600980070042 0xfe26f833b0111 0x7844df80a312a1 0x15242cc8173024e)) (q (w 0xfaa03ec4b50bae 0xcc31386ff007e 0x17543aa879712f6 0x1bec25a85d70bba) (w 0x400380150c2a 0x122c1eb84f2807f 0x2ac0298a890086 0x1e8414381730ae6))) (q (q (w 0x9cc00a81dd0612 0xc2c27940898042 0xf6c1b78328811b 0x225c160809900ee) (w 0x19c0e0808d04de 0x24c43d080330616 0x8c3c440338a92 0x16840c781e10252)) (q (w 0xb6401987090c46 0x22435b86190b32 0x17542e387550f2e 0x1c25985d70bba) (w 0x6dc01f80010026 0xaec15e883c8003 0x8e0dc81a48027 0xdbc157803b0651)))) (q (q (q (w 0x5cc2918093046e 0x8a01dc46705e6 0x8dc4e840018002 0x7040b98077029e) (w 0xfe00a86da8047 0x53a044c98b0d61 0x1b6c18480c901b2 0x22425a85d70a92)) (q (w 0x774372846702e6 0x22600086dd002a 0x10c322800b0d35 0x1e842e380ab00a6) (w 0x12cc2b985d70bba 0x1b9430683a702e6 0x15fc13986db09be 0x84c370400b8dba))) (q (q (w 0x5436d83090966 0x22400a800b0dba 0x4ba005c0010042 0x24a000c00b0002) (w 0x2e0b9802300aa 0x1abc36486090065 0x6f400a84b50bae 0xf2011c007036e)) (q (w 0x8a019c2630292 0xf2c04640238372 0x12d42eb86cf0d92 0x1444346403d802a) (w 0x9bc160865107b6 0x6dc021c6bb011a 0x16643f485490742 0x15618584b50bae)))))) (q (q (q (q (q (w 0x39c14b822f0651 0x14c1b9835906ae 0x163418580550076 0x12bc3d0827308c6) (w 0x70428685dd0b8e 0x175c2cc87e900ce 0x1f41f6403b896a 0x1d5431386ff0d6a)) (q (w 0x175c2cc87e90bba 0x15240214055896a 0xc2c1d084b50bae 0x6dc02a830b040a) (w 0x19c0e0803b09be 0x16643f485d50f2e 0x8c01e84b50bae 0x8400a81bd082a))) (q (q (w 0x8e003800100fe 0x117423180330dc1 0xcc05f85d88077 0xf40b0808a807b) (w 0x1d5401d84df0742 0x12d42ea87970bba 0x1c00081bd0d8a 0x83a011c0230042)) (q (w 0xce019803d08fa 0xd1a01dc1bb0179 0x8c0d2403d83ee 0x151c44b800a8087) (w 0x14042e283a50b2e 0x6dc0a682ff10c6 0x6b4139807f0616 0x50c1e581650312)))) (q (q (q (w 0x4021812f0066 0x8c00a8021000e 0x2003c20d0003 0x86362800b884a) (w 0x9fc1e2822504c1 0x136426a87c101fe 0x26ca011c4e503da 0x259a021c4e503da)) (q (w 0x139426a80230926 0x1a6a011c3fd03da 0x10ac358827d0012 0x8340f684e509aa) (w 0x1b72004c4250046 0xfc37183cd106a 0x26a011c001084a 0x1ac436c8683013a))) (q (q (w 0x1b6c03880810616 0x2401180070332 0x840008015084a 0x1f7c1d081068013) (w 0x13940f685d50f2e 0x2c00484b30002 0x5e4117801e8043 0xdb443c82850646)) (q (w 0xc2c1b982e48047 0x3844178074807f 0x1664358815f007e 0x17543cb85d70f42) (w 0x16643f486e30966 0x33a01fc4b30bae 0x116384868d008a 0x54003803f0db5))))) (q (q (q (q (w 0x1e00580210012 0x1dda004c0150511 0x5604e80970212 0x26cc11980e10045) (w 0x1e8410684e50d62 0x12cc2eb80430616 0x400384250012 0x4005812e8003)) (q (w 0x175c2d580a48003 0x17543cb85dd0b8e 0x7c08581c8800f 0x24c411983cf0013) (w 0x175c2a487a101c2 0x86399800b896e 0x1ada011c0d706b9 0xada01fc6b50612))) (q (q (w 0x1aca021c1cf0132 0x15633f8697114e 0x248a021c043064d 0x1a020c6f30082) (w 0x175c2cc842d105e 0x5940658606800f 0x63409482b280cf 0x1d43dc817280e3)) (q (w 0x1c41ea804d032a 0x17542eb87af0f42 0x13ec08a84b30f0a 0xa1c16440718002) (w 0x1ad435b807f83fa 0x175c3d786c30d7a 0x425b87850baa 0x1d9453284f28113)))) (q (q (q (w 0x22e00084b70bae 0x12dc2eb87af004a 0x7f400740898112 0x1b0c35a86b7007e) (w 0x12dc3c285d70f5e 0x97c50e400f8002 0x1c4046c4710c16 0x7ec00a4071833a)) (q (w 0x224038800e802b 0x1c1c3c5830280e3 0x2240ce800f00e2 0x425b85d70a92) (w 0x436b400f8122 0xc9c05a873280e3 0x1e8404e897104e2 0x22625b85d70a92))) (q (q (w 0x52049c00f0d5d 0x15942a487a1006a 0x1a0425b85d70f5e 0x1b24049800f00e2) (w 0x3e00781a5001e 0x1b0c10d88ad1029 0x85c05e40158002 0x51c2b0819704b2)) (q (w 0xb442b983f70292 0x1541228241048e 0x540ce84710d2e 0x16643d0856b02da) (w 0x8d425985d70bba 0x1b0c35a867f0d66 0x66419c83e90912 0xc7201ac001001e)))))))) (q (q (q (q (q (q (w 0x22403a40558002 0x5bc11e87850113 0x16643d087af0082 0x179c2eb82010406) (w 0x1a12020c21b096e 0x86c020868f004e 0x25b2013c19900aa 0x1a6c34186d90566)) (q (w 0x12e42eb81b913b2 0x9e0cc8027033a 0xd401381b90db5 0x7dc39e400f801e) (w 0x86c00a89970d66 0x1aba00ac0010d86 0xde41954027801e 0xc3c13882a900ea))) (q (q (w 0x25c4425810b0e66 0x1ebc2a483d50aca 0x182425b85d70f42 0x3c0388681013a) (w 0x3e00786c9004e 0x3e00781a50122 0x175c2ea87af00fd 0x436186bd0c0a)) (q (w 0x16643d780150d6e 0x13b200ac4b30bae 0x22c00a80278436 0x1ba40fb806e806b) (w 0xd2a020c001019a 0x104393405583ee 0x5ac2eb40418002 0x9c020407f896e)))) (q (q (q (w 0x287200ac015006a 0x284546402783d2 0x2244266811303ea 0x13dc1b680270856) (w 0x1b0c238808d0d66 0x1ebc0b586af0002 0xd601f80010d86 0xd40fb86510d5d)) (q (w 0x3c25985d702d6 0xd600086c3002a 0xf64009818305cd 0x16543b7889d013e) (w 0x1e842a4808d0df2 0x294c25c85d70b32 0x1054244819d0d5a 0x299436b80010c5a))) (q (q (w 0x401a80150e22 0xb3414382ca8027 0x1ebc1ea86cb0083 0x12dc2eb85d509f2) (w 0x54046808b8c12 0x2272046c013006a 0x7d405086d913b2 0x22442f3811303e2)) (q (w 0x11c40b580270856 0x67425c85d70b32 0x4c0468015001e 0x4c0458034811b) (w 0x60c00f4013811a 0x1ffc4ac81c5057a 0x1ab452988e110fa 0x4fc01c408b8002))))) (q (q (q (q (w 0xe623883fd0032 0x1be40ae82d90115 0x42a487a10b32 0x276454681c48117) (w 0x1b12046c0390372 0x23403f81f700de 0x12e42eb808b0a92 0x4c05b80150072)) (q (w 0xc82009c035001e 0x2504160807503b6 0x152416c83d50aca 0x12d42eb85990f5e) (w 0x4c2a940158252 0xb0411780288027 0x152c2e487b907ca 0x1cfc2f585e50b36))) (q (q (w 0x40948309030a 0xa606981710362 0xa40eb802b00cd 0xac0b28171029a) (w 0x9a014c01303ae 0x26944b0842b06e2 0x6740d88001030a 0x53401481a508e2)) (q (w 0x2582014c01302ca 0x2e40d8805506e2 0x69400081850102 0x5940a6800f0052) (w 0x92c16f400f8026 0x1ebc3b182c70886 0x12cc12a85d70f42 0x1b0c30286b7007e)))) (q (q (q (w 0x3d439940138002 0x15412e803a8053 0xa4015c30b007a 0x3c35d80130d5e) (w 0x60430282c28027 0x1ebc11a80690882 0x1b0c35984b30bae 0x1d5407188390002)) (q (w 0x1acc07a84b30bba 0x4e00780130d76 0xa653282150e41 0x5c03a40358002) (w 0xf542cc81150bfa 0x5e25985d70f5e 0x13430780890d19 0xb6400b84ad0796))) (q (q (w 0x1ebc1ea87a1022a 0x16643f484b30bae 0xd401cc4b30bae 0x1c840158214806b) (w 0x1c2015c0390002 0x3c01a802b0072 0x3c014402b8026 0x10438440298002)) (q (w 0xd41e58016806b 0x1ebc16c87e907aa 0x175c2ea84f90b32 0xb6400b4035896a) (w 0xe625d85d7002f 0x4c00780350051 0x7dc32886d68053 0x12d42eb84f30616)))))) (q (q (q (q (q (w 0x439080010796 0x1a9402286ce806b 0xb2a01dc339018a 0xf61e58219031e) (w 0x1fa41ea80150076 0x16643d787550f2e 0x175c2ee85d509f2 0xa401a800f096a)) (q (w 0x5600780130056 0x9ec07988ef0039 0x14c2818573022e 0x13cc2b5805904e2) (w 0x48c09585990f42 0x20e42eb85dd0252 0x1c841e5801d8966 0x122431686f902ba))) (q (q (w 0xf5400f40298002 0x1e843d7809b02da 0x12b41e883cf0b32 0x8d4259801d0bae) (w 0x5a00ec61d0de2 0xf2c2eb85990fd2 0x54014801d0966 0x4e244800f0026)) (q (w 0x8e406d88910035 0x1ecc0788756802b 0x1ebc1ea82c70406 0x17543cb818f0bae) (w 0x1bfc25985dd0eaa 0x430a86b50e0e 0x4e00780130c4e 0x110c100812b02cd)))) (q (q (q (w 0xdec04f886c802f 0x17f4161401b8406 0x17d42cb85e5031e 0xf2c27985010b46) (w 0x7e1bc81ee803b 0x7140c7854b0595 0xb6409185a30bea 0xc3c1868079000a)) (q (w 0x6c0d681d3003a 0x6141e5801f029a 0x5340c280170002 0x3c0b281430002) (w 0x134004400f8026 0x2625683d1079e 0xf5400487830071 0x175c3d085490f5e))) (q (q (w 0x6e43574009896e 0x35401840138d62 0x18b43888a650042 0x175c16c85490f42) (w 0x22a00bc001096a 0x1a5400b80330102 0x1e8431680470872 0x175c39585491262)) (q (w 0x5e000800f096a 0x221c0ac8243023d 0x32414380d10f8a 0x175c3d0862d0e22) (w 0x12d42ea85dd0b8e 0x2c057401d8002 0x1be4076881500b2 0x18b400b801d0066))))) (q (q (w 0x24c42ee856b0f42 0x1c9c2eb85990a92 0x3c39584b5000e 0x400986d70002) (w 0x1f2003c0130012 0x1c842d083cb031e 0x17743aa81530e56 0x16643f485d50f2e)) (q (w 0x40d784b50bae 0xf5401e871c8013 0x1fa400481cd0f5e 0x13e42cc87550f2e) (w 0x12d42eb85dd0baa 0x3c0038001035e 0xf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,253),(2,1787965338231652356),(3,116560313131093),(6,13208332670423309549602),(7,16174973108),(8,13825851550),(9,1474612),(10,8892389111500992110682),(12,1058473471284469929),(13,68725181423645),(17,856739739924163740095440191506),(18,208922913775669),(19,1071986469458337882),(22,15503909071),(23,504464188275212366),(27,9297969753449839820898),(33,484618584977394653929560391133286231146500),(36,1589434),(37,1035883995629789225),(39,1441220606476812317),(40,114856845234465430179913781),(43,169328817643561),(45,596759038729742039199465996456),(46,1747458231359602728),(47,72846562344939210748952666),(48,1032557458388212109709316161540),(49,3317838),(50,1085498367852109997),(53,13209003792540432826438),(54,118781573882037241345441796),(57,213880648032347),(58,1747438439814627332),(59,1769956437951479812),(60,1783467236833591300),(61,1711499815500619836),(62,36574175448898838886408196),(65,13020446739),(66,120),(71,126034317165504872633876484),(86,1711436585461522509),(88,122609372348506),(90,11363640256901188984885),(93,968380583385489559),(96,14429905055),(126,195719647174733),(135,1823999633479925764),(144,307042983687591145357162283012),(146,169328347815977),(150,22971509232241996432949276),(153,15385147566256697024516),(156,1612349146650714147),(159,1071984270166532259),(166,12080578612),(170,162730741145638),(171,1805985234970443780),(172,3350606),(175,213880648065115),(178,14228062292),(179,563009331076177956),(185,3186766),(187,1071986469458370723),(190,8389533799),(194,16912449656),(196,16107110512),(197,14021128846213328314451),(199,1720571877149917263),(206,1085496718316200105),(208,127558852731075),(209,8560329698827103183043),(214,983045),(215,1135039062929211444),(217,1062978720179544154),(218,3244110),(222,1966192),(224,3211342),(230,68727597834293),(233,98964436090941),(239,118790096345335697382801426),(244,1071986469458436186),(245,14832803930),(251,14967038042),(254,25502392365),(258,27985240146),(263,14967038126),(268,229256563843149),(269,15704498285),(271,1711436583984865309),(275,8707921675710759395486),(278,132507192090782),(286,208922913775708),(294,1540278906820091977),(297,563016479982190621),(307,28110846098317549125206020),(309,27506124898046812728033284),(314,1769961388371099652),(315,60154828729034836581767337278528217128),(316,120958829715546),(320,8191345267310241005658),(326,117659958763611),(330,7343049349592778218679346555011114),(338,26307452999),(342,1787979085415464964),(354,52232842821710),(355,126035128844757164376686596),(366,792373507637423628017304141853),(371,307042983687591149205452980228),(373,28110846098317550266187780),(377,26307600495),(385,169333179719716),(387,66527701794852),(399,2064508),(490,208915598319661),(492,1387168615258095669),(599,3416411),(630,68727597793333),(633,27985199186),(639,3547457),(640,27716763730),(646,3219787),(662,3252519),(668,3481897),(672,208915598762044),(676,3416373),(690,1711436583582212125),(694,3187019),(701,3449173),(704,3383639),(716,3416421),(717,3449189),(725,3416427),(792,1603340298128564265),(927,208915598770229),(928,208915598811189),(929,1085496718383702214),(938,3481959),(946,138554169589859),(950,195720318345252),(961,20671004677),(964,195719982514212),(971,3383679),(972,3407993),(976,3416405),(983,3416445),(985,68727597662268),(989,1603350194404778020),(994,8121073758),(995,25636249679),(1000,196820165517350),(1012,23892639749),(1029,208915598639157),(1064,68727597834332),(1076,1657393389933281360),(1095,1878069767647297565),(1110,128654940856372),(1117,66524010586132),(1176,20669964333),(1182,856739739850376763800601985045),(1205,1062978720179380399),(1208,169328347734036),(1213,210014103625815),(1222,181),(1223,1071986469458469059),(1228,195721459228708),(1271,14832804012),(1283,8523364145386782736542),(1294,1589431),(1314,1135035764393869423),(1321,1135006073419169829),(1350,102266662002749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2390996 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1ad438381cd0e05 0x1e000800f000e 0x1e8427980b50085 0x15942cc818b0a92) (w 0x1ebc05684370996 0x6240b2814d035a 0x40038185001e 0xbcc3e388688013)) (q (w 0x264194400b8382 0x1b403b81df046e 0x15ec00582750036 0x17ac091812b0b36) (w 0x17d40e9874102ce 0x5340d680090b86 0x3c0c4843702ca 0x1e0008007030a))) (q (q (w 0xc444bd824d005d 0x16a004c5810f2e 0x2e238830507f6 0x304008896b0d61) (w 0x1acc00486b7005a 0x9c35f83e90016 0x10ac10d842f08e2 0x1b0c25a85d50d7e)) (q (w 0x6e4546400b8002 0x1b0c005800f899a 0x425a85d70f5e 0xa541aa841a8017) (w 0x15b400181190a02 0x3f40798075025a 0x86c11e89990a82 0x5440ce86bd115a)))) (q (q (q (w 0x1ebc2d581fd0016 0x12d42eb85d50b32 0x435f86050d86 0x175c3d7800e8007) (w 0x1b0c0018437096a 0x72a001c6af0002 0x1d2005c0f101e6 0x431682e702be)) (q (w 0x3c0fc81c4801f 0x17543cb85d70a92 0x263c50e400f896a 0x1c9c09b847107ee) (w 0x1ab4215843302aa 0x21c00240118002 0xf3c49e835b0a4a 0xf8c0e484ad07a2))) (q (q (w 0x14c15d82bd0562 0x400886d6800b 0x12bc29c8005001e 0x175c2ee85990a92) (w 0x18b43958a53096a 0x1a6a002c0010006 0x7ec02b86990372 0x1425a85d70a92)) (q (w 0x27bc19b40058006 0x11c404a86e900ca 0xc1c3b282291176 0x1cac3568a53006e) (w 0x40028003000e 0x16001800509da 0x8a008c001063d 0x11bc188808305b6))))) (q (q (q (q (w 0x137c36286cb037e 0x55c2de8527051a 0x86c220819d021e 0xc140d1873f07d2) (w 0xff41ea821f0f2e 0x1b1c00486ca802f 0x1e0c099801700a2 0x1ebc1f480070636)) (q (w 0xd2a004c4af0a92 0x4fc503820f0176 0x68423887430032 0x1ebc004802507fa) (w 0xc2eb85d5037a 0x1625a8011000a 0xa02004c00b04cd 0x7a44b581770162))) (q (q (w 0x122005c4710366 0x86c238800b03d2 0x13b400381eb0856 0x2e00280030022) (w 0x89a00bc0010dd1 0x1b9421582790366 0x175c3d784cd00f6 0x1c00281eb096a)) (q (w 0x4395800303f6 0x73400140058016 0xb12001c011000a 0x18c4216808f001e) (w 0x1ac39387c50272 0xf2c0c7862d148a 0x1c842cc87890576 0x49422240058002)))) (q (q (q (w 0x1b0c24481590b6e 0x1e2415d83cb031e 0x105439086ad14a6 0x1f43e8400b8002) (w 0x14005800f8e56 0x15243aa8797031e 0x175c2ee85d50b32 0x1b0c31684b5006e)) (q (w 0x1c841e58a530d5a 0x94a002c0010006 0x1e5c039807503fe 0x202a005c4b50baa) (w 0x13a008c6a50096 0x202c163817300ba 0x18200cc7af07aa 0xf5400c8129111e))) (q (q (w 0xf2c0c784890f5e 0x1e5c2ee87550022 0x1fa42ef84ff0baa 0x12d42eb87af0b32) (w 0x73438e40118006 0x202c00580088033 0x5f410c86a90252 0x1c18d80110032)) (q (w 0xf542cc87e90a92 0xc25a85d70f5e 0x9da002c0050026 0x6d429685ab12f6) (w 0xd1c3884009831e 0xe84152850d0012 0x1c9c03587c5048e 0x17743aa85d7148a)))))) (q (q (q (q (w 0x1c8425a85d50f2e 0x23c00640098002 0x17743aa85d70796 0x3bc090400b896a) (w 0x24c40e2876d07c6 0xf2c316812312e2 0x63c005400d8002 0x17543cb85dd0eaa)) (q (w 0x13ca005c3cb096a 0x18b40da8011855a 0x4e00083cb031e 0x7ac0fb8015002d) (w 0x3400587110026 0x1664361862d0912 0x17743aa85d70a92 0x105425a85d50f2e))) (q (q (w 0x63c004800f0002 0x17742ea87550f2e 0x140a88007096a 0x1c841e586c30c5a) (w 0xf82004c0010006 0x2e22184cd02fe 0xf6418181230021 0x87c03c854903f6)) (q (w 0xf5430e873f0882 0x3600186bb0f5e 0x9e4072822d00bd 0x11041b6800d04ce) (w 0x202c370871b0856 0x1ebc2a083d50e7e 0x7ec30e80070636 0x243cc80030d76)))) (q (q (q (w 0x151416e87b2801b 0x63c030806303fe 0x2c2ef84ff0796 0x175c1e585990f5e) (w 0x17543cb85dd0eaa 0x12240a8800b896a 0x12d42eb85990fd2 0x240028003001a)) (q (w 0x3cc13582ea801b 0x1eec26680fd0246 0x166421b8851040a 0x12d42eb87af07aa) (w 0x1fa400c800b0796 0x6bc25a85d70b32 0x140a88009001a 0x400180070636))) (w 0x98d010a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h89 h108 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u25 := (R u89 Z1216 89)
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2390996 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1499,Z2682,Z3905⟩,⟨(R u71 (R u70 Z345 70) 71),Z1828,(R Z2854 u127 127),(R Z4017 u27 27)⟩,⟨(R u70 Z676 70),(R u112 Z2045 112),Z3341,Z4118⟩,⟨(R u6 Z1076 6),(R u112 Z2356 112),Z3716,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u65 Z1670 65),(R (R Z2747 u113 113) u125 125),Z3929⟩,⟨Z448,Z1892,Z2904,Z4038⟩,⟨(R u50 Z849 50),Z2135,Z3434,Z4156⟩,⟨(R Z1158 u95 95),Z2382,Z3784,(R Z1158 u95 95)⟩⟩,⟨⟨Z161,(R Z1743 u114 114),(R u50 Z2770 50),(R Z3952 u29 29)⟩,⟨Z521,(R u70 Z1940 70),(R (R Z3100 u122 122) u123 123),Z4060⟩,⟨Z929,(R (R Z2193 u44 44) u59 59),Z3525,Z929⟩,⟨(R u121 (R u89 Z1261 89) 121),(R u112 (R Z2483 u108 108) 112),Z3826,(R u121 (R u89 Z1261 89) 121)⟩⟩,⟨⟨(R u7 Z287 7),Z1777,(R u63 Z2808 63),Z3983⟩,⟨Z625,(R u7 Z1978 7),Z3301,(R Z4084 u29 29)⟩,⟨Z1001,Z2306,Z3642,Z1001⟩,⟨Z1415,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3866,Z1415⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1516,Z2692,(R Z3909 u27 27)⟩,⟨(R u1 Z379 1),(R Z1846 u108 108),Z2859,Z4022⟩,⟨(R u71 Z721 71),(R u57 Z2067 57),Z3373,Z4126⟩,⟨(R u70 Z1093 70),Z2360,Z3733,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1693,(R (R Z2752 u113 113) u125 125),Z3933⟩,⟨Z463,(R Z1902 u69 69),Z2910,Z4044⟩,⟨(R u50 Z860 50),(R Z2142 u58 58),Z3491,Z4162⟩,⟨(R u32 Z1181 32),(R (R Z2404 u15 15) u48 48),Z3801,(R u32 Z1181 32)⟩⟩,⟨⟨Z189,Z1748,Z2782,Z3960⟩,⟨Z556,(R u70 Z1949 70),Z3158,(R Z4066 u27 27)⟩,⟨Z942,(R (R Z2218 u105 105) u108 108),Z3564,Z942⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),(R u112 (R Z2487 u108 108) 112),Z3830,(R (R (R Z1293 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z310 71),Z1786,(R u63 Z2817 63),(R Z3987 u29 29)⟩,⟨(R u6 Z642 6),(R u71 Z1997 71),(R (R Z3312 u96 96) u127 127),(R Z4088 u29 29)⟩,⟨Z1034,(R (R Z2327 u105 105) u125 125),Z3652,Z1034⟩,⟨(R Z1422 u96 96),Z2594,Z3875,(R Z1422 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1528 u96 96),(R Z2696 u114 114),Z3915⟩,⟨(R u65 Z405 65),Z1852,(R (R Z2885 u52 52) u64 64),Z4028⟩,⟨(R u32 Z751 32),(R u57 Z2076 57),Z3380,Z4130⟩,⟨(R u70 Z1100 70),Z2365,Z3756,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1704,(R u50 Z2759 50),Z3941⟩,⟨Z478,(R u6 Z1915 6),Z3052,(R Z4049 u29 29)⟩,⟨Z882,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3506,Z882⟩,⟨Z1202,(R u112 Z2413 112),Z3810,Z1202⟩⟩,⟨⟨(R u6 Z257 6),Z1754,Z2793,Z3970⟩,⟨(R Z578 u108 108),(R u7 Z1965 7),(R (R Z3184 u58 58) u64 64),(R Z4072 u27 27)⟩,⟨Z951,(R (R Z2222 u105 105) u123 123),Z3570,Z951⟩,⟨(R u89 Z1351 89),(R u57 (R u50 Z2497 50) 57),Z3839,(R u89 Z1351 89)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1798,Z2833,Z3995⟩,⟨(R u6 Z651 6),(R u71 Z2003 71),Z3320,Z4107⟩,⟨Z1041,Z2335,Z3670,Z1041⟩,⟨(R u89 Z1471 89),(R (R Z2641 u113 113) u123 123),Z3880,(R u89 Z1471 89)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u1 Z1644 1),(R Z2722 u61 61),Z3919⟩,⟨Z431,Z1883,Z2892,(R Z4033 u27 27)⟩,⟨(R u1 Z798 1),(R u57 Z2083 57),Z3386,Z4138⟩,⟨(R u71 Z1146 71),(R u112 Z2369 112),Z3776,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1715,(R u50 Z2765 50),Z3948⟩,⟨Z510,(R u6 Z1923 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4054⟩,⟨Z902,Z2170,Z3512,Z902⟩,⟨(R u121 (R u89 Z1255 89) 121),(R u112 Z2463 112),Z3818,(R u121 (R u89 Z1255 89) 121)⟩⟩,⟨⟨(R u70 Z277 70),Z1769,(R Z2802 u114 114),Z3974⟩,⟨Z610,(R u7 Z1973 7),(R (R Z3207 u122 122) u125 125),(R Z4078 u29 29)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2299 u61 61),Z3617,(R (R Z976 u28 28) u52 52)⟩,⟨Z1405,(R u50 Z2548 50),Z3860,Z1405⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1820 u44 44) u52 52),Z2839,Z4009⟩,⟨(R u70 Z667 70),Z2017,Z3333,Z4111⟩,⟨Z1057,Z2346,Z3708,Z1057⟩,⟨(R u32 Z1493 32),Z2678,Z3884,(R u32 Z1493 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1500,Z2683,Z3906⟩,⟨Z368,Z1831,(R Z2856 u127 127),(R Z4018 u29 29)⟩,⟨(R u70 Z677 70),(R u112 Z2048 112),Z3351,Z4119⟩,⟨(R u6 Z1077 6),(R u112 Z2357 112),Z3718,(R u6 Z1077 6)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u65 Z1673 65),(R (R Z2748 u113 113) u125 125),Z3930⟩,⟨Z451,Z1895,Z2906,Z4039⟩,⟨(R u50 Z854 50),(R (R Z2138 u44 44) u58 58),Z3443,Z4158⟩,⟨Z1163,(R u63 Z2394 63),Z3786,Z1163⟩⟩,⟨⟨Z162,(R Z1744 u114 114),(R u50 Z2771 50),Z3955⟩,⟨Z526,(R u70 Z1941 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4061⟩,⟨Z931,(R (R Z2195 u44 44) u59 59),Z3545,Z931⟩,⟨Z1269,(R u112 (R Z2484 u108 108) 112),Z3827,Z1269⟩⟩,⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z1780,(R u63 Z2811 63),Z3984⟩,⟨(R Z627 u69 69),(R u71 Z1991 71),(R u112 Z3302 112),(R Z4085 u29 29)⟩,⟨Z1002,(R (R Z2323 u105 105) u125 125),Z3644,Z1002⟩,⟨Z1416,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3868,Z1416⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1517,Z2693,(R Z3910 u27 27)⟩,⟨(R u65 Z396 65),(R Z1847 u108 108),(R (R Z2880 u52 52) u64 64),Z4023⟩,⟨(R u71 Z723 71),(R u57 Z2070 57),Z3375,Z4127⟩,⟨(R u70 Z1095 70),Z2361,Z3735,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u50 Z1696 50),Z2753,Z3934⟩,⟨Z466,Z1905,Z2911,Z4045⟩,⟨(R u50 Z863 50),(R (R Z2143 u44 44) u58 58),Z3495,Z4163⟩,⟨(R Z1186 u23 23),(R u112 Z2409 112),Z3803,(R Z1186 u23 23)⟩⟩,⟨⟨Z190,Z1749,Z2783,Z3967⟩,⟨Z559,(R u70 Z1950 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4067 u27 27)⟩,⟨Z945,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3566,Z945⟩,⟨(R (R Z1295 u28 28) u58 58),(R u57 (R u50 Z2490 50) 57),Z3833,(R (R Z1295 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z311 71),Z1789,(R u63 Z2820 63),(R Z3988 u29 29)⟩,⟨(R u6 Z644 6),(R u71 Z1999 71),Z3317,Z4102⟩,⟨Z1035,(R (R Z2328 u105 105) u125 125),Z3656,Z1035⟩,⟨(R u89 Z1459 89),(R (R Z2615 u52 52) u59 59),Z3876,(R u89 Z1459 89)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u31 Z1589 31) 32),(R Z2697 u114 114),Z3916⟩,⟨(R u89 (R u65 Z411 65) 89),Z1866,Z2888,Z4029⟩,⟨(R u112 Z778 112),(R u57 Z2078 57),Z3382,Z4134⟩,⟨(R u70 Z1103 70),(R u112 Z2366 112),Z3757,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u50 Z1705 50),(R u50 Z2760 50),Z3945⟩,⟨(R (R Z495 u15 15) u27 27),(R u6 Z1918 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4051⟩,⟨(R Z895 u114 114),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3508,(R Z895 u114 114)⟩,⟨(R Z1210 u96 96),(R u112 Z2415 112),Z3813,(R Z1210 u96 96)⟩⟩,⟨⟨(R u6 Z262 6),Z1760,Z2794,Z3971⟩,⟨(R Z579 u108 108),(R u7 Z1967 7),Z3200,(R Z4073 u27 27)⟩,⟨Z952,Z2276,Z3613,Z952⟩,⟨Z1356,(R u57 Z2499 57),Z3854,Z1356⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1799,Z2835,Z4003⟩,⟨(R u6 Z653 6),(R u71 Z2004 71),Z3321,Z4108⟩,⟨Z1043,Z2336,Z3689,Z1043⟩,⟨(R (R Z1478 u95 95) u125 125),(R (R Z2642 u113 113) u123 123),Z3881,(R (R Z1478 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z35,(R u1 Z1647 1),(R Z2725 u61 61),Z3920⟩,⟨Z433,Z1884,Z2896,(R Z4034 u29 29)⟩,⟨(R u1 Z804 1),Z2117,Z3388,Z4153⟩,⟨(R u71 Z1148 71),(R u112 Z2371 112),Z3778,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1721,(R u50 Z2766 50),(R Z3949 u27 27)⟩,⟨Z513,(R u6 Z1924 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4057⟩,⟨(R (R Z919 u23 23) u27 27),Z2181,Z3515,(R (R Z919 u23 23) u27 27)⟩,⟨(R u121 (R u89 Z1257 89) 121),(R u112 Z2464 112),Z3823,(R u121 (R u89 Z1257 89) 121)⟩⟩,⟨⟨(R u70 Z278 70),Z1772,(R Z2805 u114 114),Z3975⟩,⟨Z616,(R u7 Z1974 7),(R (R Z3209 u122 122) u125 125),(R Z4079 u29 29)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2301 u61 61),Z3619,(R (R Z977 u28 28) u52 52)⟩,⟨Z1409,(R u50 Z2551 50),Z3861,Z1409⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1823 u44 44) u52 52),Z2844,Z4011⟩,⟨(R u70 Z668 70),Z2023,Z3335,Z4113⟩,⟨(R u6 Z1069 6),Z2348,Z3710,(R u6 Z1069 6)⟩,⟨(R u32 Z1494 32),Z2679,Z3896,(R u32 Z1494 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1512,Z2690,Z3907⟩,⟨(R u1 Z370 1),Z1837,(R Z2857 u127 127),Z4020⟩,⟨Z682,(R u112 Z2054 112),Z3352,Z4120⟩,⟨(R u70 Z1086 70),(R u112 Z2358 112),Z3719,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u65 Z1679 65),(R Z2750 u125 125),Z3931⟩,⟨Z454,(R Z1900 u69 69),Z2908,Z4042⟩,⟨Z856,(R (R Z2140 u44 44) u58 58),Z3445,Z4159⟩,⟨(R u32 Z1174 32),(R u63 Z2396 63),Z3787,(R u32 Z1174 32)⟩⟩,⟨⟨Z187,(R Z1745 u114 114),Z2777,Z3956⟩,⟨Z527,(R u70 Z1944 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R Z4063 u27 27) u29 29)⟩,⟨Z933,Z2214,Z3550,Z933⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),(R u112 Z2485 112),Z3828,(R (R (R Z1291 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z308 71),Z1783,Z2812,(R Z3985 u27 27)⟩,⟨Z633,(R u71 Z1993 71),(R u112 Z3304 112),(R Z4086 u29 29)⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),(R (R Z2325 u105 105) u125 125),Z3645,(R (R (R Z1025 u5 5) u23 23) u29 29)⟩,⟨Z1417,(R (R u50 Z2566 50) u58 58),Z3873,Z1417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1525,(R Z2694 u114 114),(R Z3911 u29 29)⟩,⟨(R u65 Z399 65),(R Z1850 u108 108),(R (R Z2881 u52 52) u64 64),Z4026⟩,⟨(R u71 Z727 71),(R u57 Z2072 57),Z3376,Z4128⟩,⟨(R u70 Z1097 70),Z2362,Z3746,(R u70 Z1097 70)⟩⟩,⟨⟨Z88,(R u50 Z1699 50),(R u50 Z2754 50),Z3935⟩,⟨Z468,(R u6 Z1912 6),(R u57 Z2926 57),Z4046⟩,⟨Z866,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3501,Z4165⟩,⟨Z1193,(R u112 Z2410 112),Z3805,Z1193⟩⟩,⟨⟨(R u6 Z255 6),Z1751,Z2787,Z3968⟩,⟨Z564,(R u70 Z1951 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4068 u27 27)⟩,⟨Z947,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3568,Z947⟩,⟨(R Z1321 u122 122),(R u57 (R u50 Z2493 50) 57),Z3835,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z312 71),Z1795,(R u63 Z2823 63),Z3991⟩,⟨(R u6 Z648 6),(R u71 Z2000 71),Z3318,Z4103⟩,⟨Z1037,Z2329,Z3661,Z1037⟩,⟨(R u89 Z1460 89),(R (R Z2616 u52 52) u59 59),Z3877,(R u89 Z1460 89)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2700,Z3917⟩,⟨Z421,(R Z1874 u5 5),Z2890,Z4030⟩,⟨(R Z786 u96 96),(R u57 Z2080 57),Z3384,Z4135⟩,⟨Z1105,(R u112 Z2367 112),Z3763,Z1105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u50 Z1707 50),Z2761,Z3946⟩,⟨Z504,(R u6 Z1920 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4052⟩,⟨(R Z896 u114 114),(R (R Z2168 u105 105) u122 122),Z3509,(R Z896 u114 114)⟩,⟨(R u121 (R u89 Z1246 89) 121),Z2419,Z3816,(R u121 (R u89 Z1246 89) 121)⟩⟩,⟨⟨(R u6 Z263 6),Z1763,(R Z2800 u114 114),Z3972⟩,⟨Z587,(R u7 Z1968 7),(R (R Z3205 u122 122) u125 125),(R Z4074 u27 27)⟩,⟨(R (R Z973 u28 28) u52 52),Z2281,Z3615,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R Z1373 u95 95) u123 123),(R u57 Z2503 57),Z3858,(R (R Z1373 u95 95) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1800,Z2836,Z4005⟩,⟨(R u70 Z661 70),Z2005,Z3328,Z4109⟩,⟨Z1045,Z2337,Z3696,Z1045⟩,⟨Z1481,(R (R Z2644 u113 113) u123 123),Z3882,Z1481⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u1 Z1653 1),(R Z2726 u61 61),Z3927⟩,⟨Z437,Z1886,Z2897,Z4036⟩,⟨(R u89 (R u65 Z832 65) 89),Z2122,Z3390,Z4154⟩,⟨(R u71 Z1152 71),Z2372,Z3780,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1724,Z2767,(R Z3950 u27 27)⟩,⟨Z516,(R u6 Z1925 6),Z3096,Z4058⟩,⟨(R (R Z924 u23 23) u27 27),Z2188,Z3519,(R (R Z924 u23 23) u27 27)⟩,⟨(R u121 (R u89 Z1258 89) 121),(R u112 Z2477 112),Z3824,(R u121 (R u89 Z1258 89) 121)⟩⟩,⟨⟨(R u70 Z279 70),Z1774,Z2806,Z3976⟩,⟨Z619,(R u7 Z1976 7),(R u63 (R u31 Z3231 31) 63),(R Z4080 u29 29)⟩,⟨Z985,(R Z2302 u61 61),Z3633,Z985⟩,⟨Z1410,(R u50 Z2560 50),Z3862,Z1410⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1824 u44 44) u52 52),Z2845,Z4015⟩,⟨(R u70 Z670 70),(R Z2033 u48 48),Z3337,Z4114⟩,⟨(R u6 Z1071 6),(R Z2351 u48 48),Z3712,(R u6 Z1071 6)⟩,⟨(R u32 Z1496 32),Z2680,Z3897,(R u32 Z1496 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1514,Z2691,Z3908⟩,⟨(R u1 Z373 1),Z1841,(R Z2858 u127 127),Z4021⟩,⟨(R u71 Z714 71),Z2060,Z3372,Z4121⟩,⟨(R u70 Z1091 70),(R u112 Z2359 112),Z3721,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1687 u105 105) u113 113),(R (R Z2751 u113 113) u125 125),Z3932⟩,⟨Z460,(R Z1901 u69 69),Z2909,Z4043⟩,⟨(R u50 Z858 50),(R (R Z2141 u44 44) u58 58),Z3446,Z4160⟩,⟨(R u32 Z1178 32),(R u63 Z2399 63),Z3789,(R u32 Z1178 32)⟩⟩,⟨⟨Z188,Z1746,Z2781,Z3958⟩,⟨(R (R Z550 u28 28) u44 44),(R u70 Z1947 70),(R (R Z3103 u108 108) u123 123),(R Z4065 u27 27)⟩,⟨Z939,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3563,Z939⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),(R u112 (R Z2486 u108 108) 112),Z3829,(R (R (R Z1292 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z309 71),Z1784,(R u63 Z2814 63),(R Z3986 u27 27)⟩,⟨(R u6 Z638 6),(R u71 Z1994 71),(R u112 Z3307 112),(R Z4087 u29 29)⟩,⟨Z1032,(R Z2326 u125 125),Z3651,Z1032⟩,⟨Z1421,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3874,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1526,(R Z2695 u114 114),(R Z3912 u29 29)⟩,⟨(R u89 (R u65 Z402 65) 89),(R Z1851 u108 108),(R (R Z2884 u52 52) u64 64),Z4027⟩,⟨(R u71 Z730 71),(R u57 Z2074 57),Z3378,Z4129⟩,⟨(R u70 Z1099 70),Z2363,Z3749,(R u70 Z1099 70)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u50 Z1701 50),(R u50 Z2758 50),Z3936⟩,⟨Z474,(R u6 Z1914 6),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R Z4048 u27 27)⟩,⟨Z872,(R (R Z2165 u105 105) u108 108),Z3505,Z872⟩,⟨Z1196,(R u112 Z2412 112),Z3806,Z1196⟩⟩,⟨⟨(R u6 Z256 6),Z1752,Z2788,Z3969⟩,⟨Z565,Z1952,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4071 u27 27)⟩,⟨Z948,(R (R Z2221 u108 108) u123 123),Z3569,Z948⟩,⟨(R u89 Z1350 89),(R u57 (R u50 Z2496 50) 57),Z3837,(R u89 Z1350 89)⟩⟩,⟨⟨(R u71 Z313 71),Z1797,(R Z2829 u23 23),Z3993⟩,⟨(R u6 Z650 6),(R u71 Z2002 71),Z3319,Z4104⟩,⟨Z1039,Z2334,Z3663,Z1039⟩,⟨Z1462,(R (R Z2618 u52 52) u59 59),Z3879,Z1462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1640,(R Z2721 u61 61),Z3918⟩,⟨Z424,(R Z1875 u5 5),Z2891,Z4032⟩,⟨(R u1 Z795 1),(R u57 Z2081 57),Z3385,Z4136⟩,⟨(R u71 Z1142 71),(R u112 Z2368 112),Z3775,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u50 Z1710 50),(R u50 Z2764 50),Z3947⟩,⟨Z507,(R u6 Z1921 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4053⟩,⟨Z898,(R (R Z2169 u108 108) u122 122),Z3510,Z898⟩,⟨(R u121 (R u89 Z1249 89) 121),Z2421,Z3817,(R u121 (R u89 Z1249 89) 121)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1768,(R Z2801 u114 114),Z3973⟩,⟨(R (R (R Z601 u5 5) u15 15) u29 29),(R u7 Z1971 7),(R (R Z3206 u122 122) u125 125),(R Z4075 u27 27)⟩,⟨(R Z974 u52 52),(R Z2297 u61 61),Z3616,(R Z974 u52 52)⟩,⟨Z1403,(R u50 Z2547 50),Z3859,Z1403⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1812,Z2838,Z4007⟩,⟨(R u70 Z664 70),Z2011,Z3331,Z4110⟩,⟨Z1048,Z2339,Z3707,Z1048⟩,⟨(R u32 Z1492 32),(R (R Z2646 u113 113) u123 123),Z3883,(R u32 Z1492 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u1 Z1655 1),Z2729,Z3928⟩,⟨Z440,Z1889,Z2902,Z4037⟩,⟨Z845,Z2126,Z3427,Z4155⟩,⟨(R u71 Z1155 71),Z2374,Z3782,(R u71 Z1155 71)⟩⟩,⟨⟨Z141,(R Z1742 u114 114),Z2768,(R Z3951 u29 29)⟩,⟨Z519,(R u70 Z1938 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4059⟩,⟨Z928,(R (R Z2191 u44 44) u59 59),Z3524,Z928⟩,⟨(R u121 (R u89 Z1260 89) 121),(R u112 (R Z2482 u108 108) 112),Z3825,(R u121 (R u89 Z1260 89) 121)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1775,Z2807,Z3981⟩,⟨Z622,(R u7 Z1977 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4081 u29 29)⟩,⟨Z998,Z2304,Z3641,Z998⟩,⟨Z1411,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3864,Z1411⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1825 u44 44) u52 52),(R Z2853 u127 127),Z4016⟩,⟨(R u70 Z673 70),(R Z2035 u48 48),Z3339,Z4117⟩,⟨(R u6 Z1074 6),(R Z2353 u48 48),Z3713,(R u6 Z1074 6)⟩,⟨(R u32 Z1497 32),Z2681,Z3901,(R u32 Z1497 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
