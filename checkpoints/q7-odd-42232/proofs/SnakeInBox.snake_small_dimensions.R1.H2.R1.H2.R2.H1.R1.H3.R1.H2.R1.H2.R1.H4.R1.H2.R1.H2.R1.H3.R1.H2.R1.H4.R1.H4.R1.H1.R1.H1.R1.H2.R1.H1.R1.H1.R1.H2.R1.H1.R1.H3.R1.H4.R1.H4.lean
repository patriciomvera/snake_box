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
private def s2422355 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455112319016) (lf 286725) (lf 286725)) (lf 129204227498147) (lf 16040714443) (lf 132507192090855)) (node (lf 1433735) (lf 33538661720085) (lf 16711868629) (lf 17249050865)) (node (lf 6715326495144419672198) (lf 401441) (lf 1576312102422495310) (lf 3195211)) (node (lf 11476967587) (lf 43985364631620) (lf 136904835670185) (lf 1491079))) (node (node (node (lf 1089541) (lf 14228570196) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 8855378520966094717072) (lf 62129789599792)) (node (lf 1543675923) (lf 101167352135846) (lf 2039961) (lf 3244301)) (node (lf 102815008792731) (lf 14161633475) (lf 1712289) (lf 3342701)) (node (lf 99517145063587) (lf 120410416455883) (lf 130307900137643) (lf 16107233392))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 14430134467) (lf 9445818463007429755056)) (node (lf 29138736029715) (lf 1116994424628641944) (lf 999920078253801626) (lf 3195163)) (node (lf 4093911069) (lf 918844288368394372) (lf 1053968771877191842) (lf 12080021509)) (node (lf 127005875314855) (lf 5436448837) (lf 68726792478797) (lf 14228267092))) (node (node (node (lf 9887797121271134814212) (lf 138552827412566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557187619) (lf 121510330671253) (lf 8389492828)) (node (lf 99516339658901) (lf 8389107741) (lf 16980353243) (lf 3244337)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 128108608413863) (lf 15704342533)) (node (lf 22542538801160) (lf 1695823) (lf 139104396091565) (lf 12483493912)))) (node (node (node (node (lf 548899) (lf 12215287860) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 8781650092566125297862) (lf 132507192058031)) (node (lf 1695919) (lf 32988905898004) (lf 1761433) (lf 3187075)) (node (lf 13745439023113) (lf 4765294659) (lf 14967038159) (lf 3211601)) (node (lf 15235080355) (lf 128106595147973) (lf 1117024664621220008) (lf 13422878792))) (node (node (node (lf 565253) (lf 15704965226) (lf 565253) (lf 565253)) (lf 12684992683) (lf 5704933443) (lf 141303419363561)) (node (lf 3422740499) (lf 100617260679318) (lf 51133398278219) (lf 3162383)) (node (lf 102815008776339) (lf 46734143692867) (lf 843875) (lf 3252619)) (node (lf 810740302977712260) (lf 129207314784459) (lf 1071986469458690250) (lf 10201735192))) (node (node (node (lf 79791760533807327459983364) (lf 131954818023496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 8043744303020015894674) (lf 6577340466)) (node (lf 29139004497941) (lf 103916399583387) (lf 51133398294605) (lf 3211553)) (node (lf 6241624093) (lf 1630279) (lf 7315431461) (lf 1523717)) (node (lf 127005875364007) (lf 7315497029) (lf 7584194605) (lf 15435874321))) (node (node (node (lf 1286277) (lf 136354072559706) (lf 1286277) (lf 1286277)) (lf 12550840499) (lf 51682885648454) (lf 141304224653533)) (node (lf 7822122132367603810436) (lf 103916399665325) (lf 121510733455517) (lf 3277107)) (node (lf 2214830105) (lf 127007486173379) (lf 1044962122311188646) (lf 16912449541)) (node (lf 101716705222823) (lf 5302214727) (lf 1135037413930401964) (lf 119856968712216)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 1053944578930204834) (lf 12396716465226540220432) (lf 1080995317913796782)) (node (lf 270353) (lf 103916265447573) (lf 1745097) (lf 3252619)) (node (lf 17593863946248) (lf 6644359235) (lf 1004422578034032798) (lf 3195229)) (node (lf 2751766563) (lf 15638077641) (lf 495455339820105770) (lf 14362402902))) (node (node (node (lf 1613957) (lf 14228602964) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 5839151123) (lf 132507057856721)) (node (lf 10403094675) (lf 101717107875993) (lf 423388398255423514) (lf 3293455)) (node (lf 837756402579759250) (lf 5704818755) (lf 7181492323) (lf 1106053)) (node (lf 56627600613411) (lf 129207314768067) (lf 1071985919098699946) (lf 12080783412))) (node (node (node (lf 7379382255801213173892) (lf 126458065109076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7583703081) (lf 51132995510293) (lf 15168323762)) (node (lf 83417800140907063963435012) (lf 103366643761306) (lf 68725718605853) (lf 3211559)) (node (lf 10805813397) (lf 56630151028807) (lf 7248314404) (lf 14227767301)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 8389500973) (lf 16107044881))) (node (node (node (lf 1679517) (lf 138553901154406) (lf 1679517) (lf 1679517)) (lf 12282388643) (lf 423386199232135190) (lf 140754468700348)) (node (lf 1252047976952643590) (lf 139100906021021) (lf 16980353229) (lf 3178821)) (node (lf 725166411895472272) (lf 8486430125394151096454) (lf 132506789404873) (lf 1187975)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 7584211051) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 14027432137) (lf 1974385)) (node (lf 1319057) (lf 846777897163571348) (lf 14295834777) (lf 3211529)) (node (lf 12416393365) (lf 15235326147) (lf 1810641) (lf 3342687)) (node (lf 3557105701) (lf 58829979607107) (lf 131407546245347) (lf 15436144742))) (node (node (node (lf 319495) (lf 15704997994) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 14698586323) (lf 9445818464107210014896)) (node (lf 12013756563) (lf 136901614280873) (lf 122610245001371) (lf 3211543)) (node (lf 1946378261) (lf 5704884293) (lf 15504007363) (lf 10200743941)) (node (lf 100616656707747) (lf 1679437) (lf 62129722712109) (lf 1523857))) (node (node (node (lf 368645) (lf 119861129461846) (lf 368645) (lf 368645)) (lf 132503030833321) (lf 414377900465750036) (lf 16712016057)) (node (lf 99516071190675) (lf 4094074925) (lf 12839492372788972978204) (lf 3195179)) (node (lf 14832607389) (lf 56630687948871) (lf 60480052543526) (lf 14630469637)) (node (lf 26940786663433) (lf 14832738501) (lf 132507057873069) (lf 16912621692))) (node (node (lf 1302673) (lf 1482805) (lf 118211661586583) (lf 909407)) (node (lf 118209782161559) (lf 1135011022429847708) (lf 1826911) (lf 3162439)) (node (lf 3422855203) (lf 1646665) (lf 128108608430249) (lf 11275395112)) (node (lf 1400875) (lf 14966989007) (lf 7449960551) (lf 109962437656616))))) (node (node (node (node (node (lf 548869) (lf 128654135607336) (lf 548869) (lf 548869)) (lf 129205167038635) (lf 14966972615) (lf 132507192090831)) (node (lf 1695879) (lf 32988906012708) (lf 14430150809) (lf 17249018097)) (node (lf 7895918115861830975622) (lf 4094042145) (lf 14967070935) (lf 3244363)) (node (lf 15235063971) (lf 40136872591368) (lf 1117024664621465800) (lf 1523719))) (node (node (node (lf 73733) (lf 14362787926) (lf 73733) (lf 73733)) (lf 7315365933) (lf 1728595) (lf 62129655382064)) (node (lf 1812111379) (lf 101167352135830) (lf 1117010369560772760) (lf 3260685)) (node (lf 120407194837147) (lf 15235375299) (lf 2105505) (lf 3162479)) (node (lf 99517413499043) (lf 129206509478091) (lf 131407411962027) (lf 16912449543))) (node (node (node (lf 1630343) (lf 119860189937736) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 14430134419) (lf 811091)) (node (lf 46730922074131) (lf 1116994424494424216) (lf 990912328639266970) (lf 3244315)) (node (lf 6241394717) (lf 954873085387358340) (lf 7315677253) (lf 12080685108)) (node (lf 100617059360931) (lf 6241787981) (lf 68726792478765) (lf 14362001425))) (node (node (node (lf 1286289) (lf 126458467762266) (lf 1286289) (lf 1286289)) (lf 3557187603) (lf 990909030104334484) (lf 8389492796)) (node (lf 117110136316053) (lf 68723570810925) (lf 14832853149) (lf 3309873)) (node (lf 14966579351) (lf 127007083520195) (lf 131407143297191) (lf 15704563818)) (node (lf 26391030841352) (lf 5436465223) (lf 1135039063399416012) (lf 109961363914776)))) (node (node (node (node (lf 9518817198302440767492) (lf 12483723316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 1712209) (lf 131407411994831)) (node (lf 927837191354318982) (lf 103916265447603) (lf 16711868617) (lf 3195139)) (node (lf 18143619768329) (lf 5033730115) (lf 14967038111) (lf 3244369)) (node (lf 15235113123) (lf 15638012103) (lf 1925227) (lf 14227767303))) (node (node (node (lf 1122437) (lf 16107618416) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 5704933395) (lf 132507192074449)) (node (lf 5570224147) (lf 101717107974313) (lf 423388948615282762) (lf 3211535)) (node (lf 120407194820755) (lf 4899512387) (lf 876643) (lf 3187075)) (node (lf 810742502000967812) (lf 120410416439491) (lf 1071986469458690218) (lf 11274616849))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703017) (lf 1744981) (lf 1859795)) (node (lf 46731190542357) (lf 102816351084699) (lf 68725718605909) (lf 3195173)) (node (lf 10805813403) (lf 47833655337027) (lf 7248560196) (lf 1523845)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 68727060930637) (lf 15436226662))) (node (node (node (lf 1417349) (lf 138553095848026) (lf 1417349) (lf 1417349)) (lf 12148170915) (lf 51682885648406) (lf 141304224653501)) (node (lf 1237015) (lf 103916399665309) (lf 139103053766861) (lf 3309875)) (node (lf 1297054836503805968) (lf 127008023044291) (lf 1071984270166769830) (lf 16912523388)) (node (lf 128105521160359) (lf 6375989323) (lf 1135039063399170220) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 119858847760436) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14027448525) (lf 1080995317913600174)) (node (lf 401425) (lf 103915996881045) (lf 2040021) (lf 3260675)) (node (lf 17593863929864) (lf 3615931174303144902723) (lf 1827037) (lf 3277149)) (node (lf 3557072931) (lf 8560226109437932765320) (lf 495455339819909162) (lf 14630469639))) (node (node (node (lf 1105927) (lf 14362820694) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 6107586627) (lf 132507057660081)) (node (lf 14161191059) (lf 136901614297257) (lf 122610379350171) (lf 3326223)) (node (lf 981871590655615122) (lf 46734412161093) (lf 6913024067) (lf 1187845)) (node (lf 1324080283297005574) (lf 981897982156300482) (lf 1941613) (lf 1490961))) (node (node (node (lf 237585) (lf 128657088397396) (lf 237585) (lf 237585)) (lf 11216124826914660876304) (lf 50583239802948) (lf 2039929)) (node (lf 83418980732527781374738436) (lf 846779546229620890) (lf 68725718556749) (lf 3227943)) (node (lf 12684894365) (lf 56630687899719) (lf 1892455) (lf 14228168788)) (node (lf 1384489) (lf 15906480331) (lf 110016824881924623630434348) (lf 16107315312))) (node (node (node (lf 1679533) (lf 131957099724906) (lf 1679533) (lf 1679533)) (lf 12282388627) (lf 14967038163) (lf 1153060608667254972)) (node (lf 100615582834835) (lf 139100905971885) (lf 16980353181) (lf 3195205)) (node (lf 1335331) (lf 8486466154191170060422) (lf 132506789404841) (lf 10200743943)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 7584211047) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 132505178579145) (lf 62129856946257)) (node (lf 1450129) (lf 828761849185206420) (lf 16711852185) (lf 3227913)) (node (lf 12416458905) (lf 13624729795) (lf 2105565) (lf 3178861)) (node (lf 3557138469) (lf 12175256455500821782594) (lf 131407546245323) (lf 15704342535))) (node (node (node (lf 581639) (lf 16107651184) (lf 581639) (lf 581639)) (lf 11879702699) (lf 14295916739) (lf 8892402629997261095088)) (node (lf 14161240211) (lf 136901614280857) (lf 120410684874907) (lf 3227927)) (node (lf 4093878299) (lf 97926090784102505085681668) (lf 15504007331) (lf 10201636888)) (node (lf 127004935774371) (lf 5167996997) (lf 8389501035) (lf 13422362641))) (node (node (node (lf 368669) (lf 126458199326806) (lf 368669) (lf 368669)) (lf 797232803100295312) (lf 50583239688212) (lf 140754200363192)) (node (lf 117108257235091) (lf 4094074909) (lf 12839492372788570325020) (lf 3309867)) (node (lf 8117414157133615939732) (lf 98530627489893313900199942) (lf 56631426072614) (lf 14630821978)) (node (lf 26940786647049) (lf 15906480325) (lf 139104127639757) (lf 92369177608216))) (node (node (lf 1433745) (lf 33538661834789) (lf 999917328870719638) (lf 901214)) (node (lf 100615985488019) (lf 1135011022027194524) (lf 6376087639) (lf 3227975)) (node (lf 2886000675) (lf 44535120453701) (lf 136905372803273) (lf 12080021511)) (node (lf 163830185680930) (lf 16040730831) (lf 7449960527) (lf 116559507521576))))) (node (node (node (node (node (lf 286739) (lf 131952670539816) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 16040714439) (lf 132507192090799)) (node (lf 1433759) (lf 32988906012692) (lf 1761481) (lf 141304157634800)) (node (lf 7896026202252887867526) (lf 4026925088) (lf 14967070927) (lf 3342667)) (node (lf 11476983971) (lf 43985364631560) (lf 1117024664621465768) (lf 1523847))) (node (node (node (lf 172037) (lf 14631223386) (lf 172037) (lf 172037)) (lf 11879686315) (lf 5839167571) (lf 141303419363565)) (node (lf 3422724115) (lf 828762948696850582) (lf 1794139) (lf 3293453)) (node (lf 102814874558611) (lf 8338874188302428700867) (lf 1153043565163184288) (lf 3285391)) (node (lf 99517413531813) (lf 120410282221763) (lf 131407411765419) (lf 16912539772))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 14698569923) (lf 811059)) (node (lf 46731190509587) (lf 103916399648939) (lf 999919527894007962) (lf 3277083)) (node (lf 4093878293) (lf 954875284410613892) (lf 7315677221) (lf 1490949)) (node (lf 127005338427555) (lf 7315529805) (lf 8389533805) (lf 14362484822))) (node (node (node (lf 1417361) (lf 128657491050586) (lf 1417361) (lf 1417361)) (lf 1378130076700524562) (lf 1761367) (lf 8389361724)) (node (lf 117110136348821) (lf 68723570810909) (lf 121510733455565) (lf 3195187)) (node (lf 999887088878043286) (lf 127007486189767) (lf 1071984270166999238) (lf 16107044869)) (node (lf 26391030824968) (lf 6376005711) (lf 1135039063399415980) (lf 116558433779736)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 62127843418185) (lf 131407411994799)) (node (lf 1187857) (lf 101716973740197) (lf 14430052505) (lf 3219847)) (node (lf 17593863946260) (lf 5033746499) (lf 122610245099727) (lf 3342673)) (node (lf 8338730055520019054755) (lf 128107132035269) (lf 61030211084363) (lf 14228185172))) (node (node (node (lf 1220741) (lf 16912924796) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 6107619411) (lf 132507192074417)) (node (lf 3422773267) (lf 101717107974297) (lf 423388948615282714) (lf 3244303)) (node (lf 120409073901723) (lf 46734412128323) (lf 811075) (lf 3219847)) (node (lf 810742502202318980) (lf 129206509461699) (lf 1071986469458493610) (lf 11275477032))) (node (node (node (lf 110512261243017) (lf 117661971955796) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672361) (lf 51132995625029) (lf 1859763)) (node (lf 46732801155093) (lf 103366643826858) (lf 51133398294557) (lf 3227941)) (node (lf 10537361557) (lf 56629748359235) (lf 7248560164) (lf 13422362629)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 68727060930605) (lf 15704342545))) (node (node (node (lf 1679493) (lf 128658296356966) (lf 1679493) (lf 1679493)) (lf 12148170899) (lf 47834259308566) (lf 140754468831452)) (node (lf 47830433718291) (lf 139100906021045) (lf 139103053766813) (lf 3309885)) (node (lf 10805829785) (lf 127008023109831) (lf 1071983720075411622) (lf 1187847)) (node (lf 128105521160357) (lf 7449731147) (lf 1957999) (lf 128653061865496)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 132505178595529) (lf 1080995317645164718)) (node (lf 663569) (lf 6936804533563976614036) (lf 1745049) (lf 3350935)) (node (lf 10805780631) (lf 13356277955) (lf 1827025) (lf 3342685)) (node (lf 29140078370853) (lf 1663051) (lf 486447590205374506) (lf 14630838362))) (node (node (node (lf 73735) (lf 14631256154) (lf 73735) (lf 73735)) (lf 15906218149) (lf 6107586579) (lf 132506789224625)) (node (lf 10403111059) (lf 136901614297241) (lf 121510733439131) (lf 3227925)) (node (lf 981886983952621714) (lf 5167980613) (lf 6913024035) (lf 1089553)) (node (lf 1324114368157466630) (lf 1053955576194228418) (lf 7584194667) (lf 1491089))) (node (node (node (lf 368657) (lf 131955623329876) (lf 368657) (lf 368657)) (lf 132503030849709) (lf 50583239802900) (lf 17249018089)) (node (lf 83418980840616371454885892) (lf 102816283967642) (lf 68725718556701) (lf 3309863)) (node (lf 12684861589) (lf 56630151012419) (lf 61029808136231) (lf 14362001413)) (node (lf 26940786663461) (lf 14027432133) (lf 139104396091627) (lf 16644186232))) (node (node (node (lf 918828892453732484) (lf 138554169589866) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550824099) (lf 14967038103) (lf 139104060407996)) (node (lf 118207768879251) (lf 139100905971869) (lf 139103053717709) (lf 3227973)) (node (lf 2617548835) (lf 8486466157489772093574) (lf 136904835915977) (lf 10201653272)) (node (lf 8560118009301034123400) (lf 14027448523) (lf 62129856897103) (lf 12215189544)))) (node (node (node (node (lf 1597603) (lf 1523894) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 16174948557) (lf 62129789829200)) (node (lf 1712273) (lf 846776247694688404) (lf 2040009) (lf 3178765)) (node (lf 1269787) (lf 14161600707) (lf 1810593) (lf 3244397)) (node (lf 88253503491431971867082756) (lf 12175328513094859710530) (lf 131407546245291) (lf 15704580202))) (node (node (node (lf 1122439) (lf 16912957564) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 14295916691) (lf 9445818464107209818288)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 999920078253867210) (lf 3277079)) (node (lf 6241361947) (lf 112713432342723) (lf 15772442819) (lf 11274616837)) (node (lf 100617059377319) (lf 6241755211) (lf 7315742797) (lf 13422960712))) (node (node (node (lf 630813) (lf 128657222615126) (lf 630813) (lf 630813)) (lf 1080961229026328720) (lf 14832803989) (lf 2072701)) (node (lf 117108525670547) (lf 8389107765) (lf 14832853205) (lf 3326251)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 128108608643239) (lf 15435874309)) (node (lf 216195324652584968) (lf 15906611405) (lf 139104127639725) (lf 98966247473176))) (node (node (lf 1695889) (lf 33538661834773) (lf 1761493) (lf 141304224751857)) (node (lf 118209782145171) (lf 499761) (lf 6376087631) (lf 3342663)) (node (lf 3422871587) (lf 40136939708425) (lf 136905372803241) (lf 12080701492)) (node (lf 102816082665643) (lf 13893198023) (lf 7449927759) (lf 117659019165736))))) (node (node (node (node (node (lf 548883) (lf 138549740404776) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 16040845519) (lf 132507192058063)) (node (lf 1695903) (lf 29140413874196) (lf 2040023) (lf 3162371)) (node (lf 1253401) (lf 1597507) (lf 14967070879) (lf 3178833)) (node (lf 12013854883) (lf 43985364615176) (lf 1117020816129196200) (lf 13422362631))) (node (node (node (lf 303109) (lf 15436529766) (lf 303109) (lf 303109)) (lf 11611234469) (lf 6107603027) (lf 132507192107217)) (node (lf 1812127763) (lf 101167352037526) (lf 52233044189259) (lf 3326221)) (node (lf 120409073885339) (lf 1613893) (lf 1859683) (lf 3342703)) (node (lf 774711505958748292) (lf 129206375243971) (lf 129207851638955) (lf 10200743953))) (node (node (node (lf 79790579942186610048679940) (lf 128656283091016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1071953480082866342) (lf 14698569875) (lf 679987)) (node (lf 46732801122323) (lf 103916399648923) (lf 1810525) (lf 3178785)) (node (lf 6241361941) (lf 954875284611965060) (lf 6644342821) (lf 1491077)) (node (lf 127005875298467) (lf 6241755205) (lf 7584194637) (lf 14630920282))) (node (node (node (lf 1679505) (lf 131956025983066) (lf 1679505) (lf 1679505)) (lf 12282405043) (lf 52232641470535) (lf 68726725247036)) (node (lf 6641530511650192507012) (lf 11658900734476825231388) (lf 139103053766869) (lf 3227955)) (node (lf 1318945) (lf 127008023060679) (lf 1071984270166999206) (lf 16107217008)) (node (lf 128104447402149) (lf 7449747535) (lf 1080994218401956012) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 12396576851988690042896) (lf 1080995317913796814)) (node (lf 139273) (lf 103916265447589) (lf 16711868569) (lf 3227907)) (node (lf 13745371906056) (lf 5570617411) (lf 122610245099679) (lf 3178845)) (node (lf 1351717) (lf 15638012101) (lf 495455339820105802) (lf 14362001415))) (node (node (node (lf 1351813) (lf 13423296584) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 5839151171) (lf 141303419347177)) (node (lf 10134659219) (lf 136901614297269) (lf 414381199000682522) (lf 3260687)) (node (lf 120409073868947) (lf 5167947843) (lf 811043) (lf 1089543)) (node (lf 1368103) (lf 129207314800843) (lf 1062978719843958954) (lf 12080021521))) (node (node (node (lf 6198790635083801870468) (lf 119860995244116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7583703085) (lf 46734814781461) (lf 1728691)) (node (lf 46732801187861) (lf 103366643826842) (lf 68725718605901) (lf 3309861)) (node (lf 12684861595) (lf 47834058006599) (lf 6577225764) (lf 13422862408)) (node (lf 8486322021408760414342) (lf 13758980293) (lf 8389501005) (lf 15704662122))) (node (node (node (lf 1417373) (lf 131956831289446) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 51682885550102) (lf 140754468831420)) (node (lf 1252013892092182534) (lf 139100906021037) (lf 16980353237) (lf 3350935)) (node (lf 10805813401) (lf 7896134315035445444742) (lf 136905372803303) (lf 1105937)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 62129856929895) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 128654940913716) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 16174948559) (lf 1076488969238724782)) (node (lf 1187977) (lf 846777897163571364) (lf 16711852233) (lf 3178761)) (node (lf 12416393367) (lf 13624713411) (lf 2105567) (lf 3318163)) (node (lf 3020234789) (lf 50033081278531) (lf 495454789460115498) (lf 15435874311))) (node (node (node (lf 188423) (lf 15436562534) (lf 188423) (lf 188423)) (lf 15906349229) (lf 14430150867) (lf 9445818464107210014928)) (node (lf 14161207443) (lf 101716973658265) (lf 122610245066907) (lf 3277077)) (node (lf 1286173) (lf 5704851525) (lf 15772475619) (lf 1187973)) (node (lf 96218610196643) (lf 1053962173398212802) (lf 68727060930667) (lf 1523729))) (node (node (node (lf 630801) (lf 138552693194836) (lf 630801) (lf 630801)) (lf 132503030849705) (lf 46734747664404) (lf 17249018041)) (node (lf 86321931657363) (lf 1548349) (lf 12839352759550854397980) (lf 3162411)) (node (lf 14832345237) (lf 56630687883331) (lf 60480052543558) (lf 14362386518)) (node (lf 22542605918217) (lf 15906513101) (lf 132507057873101) (lf 16912449553))) (node (node (node (lf 148439304372230) (lf 138554572243056) (lf 148439304372230) (lf 148439304372230)) (lf 12550824083) (lf 122609976631447) (lf 1153060608667254972)) (node (lf 100615985504407) (lf 851282596235411612) (lf 139103053717661) (lf 3342661)) (node (lf 2885984291) (lf 8486466157489704943750) (lf 136904835915945) (lf 11274616839)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 7584211023) (lf 12483625000)))) (node (node (node (node (lf 873787397950718084) (lf 13423263816) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 16174948553) (lf 62129789829168)) (node (lf 1204243) (lf 846777897163456660) (lf 1646745) (lf 3195149)) (node (lf 155033018785810) (lf 15235342531) (lf 2105553) (lf 3309933)) (node (lf 95119098552483) (lf 12175328519692063703115) (lf 130307900334251) (lf 16107044871))) (node (node (node (lf 1237127) (lf 116561655005256) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 14698602707) (lf 9445818464106941382832)) (node (lf 1220629) (lf 833265998702641304) (lf 999920078253867162) (lf 3162395)) (node (lf 2214830101) (lf 117111747289283) (lf 15772442787) (lf 11275378728)) (node (lf 127005338443943) (lf 7315497035) (lf 7315742765) (lf 14227767313))) (node (node (node (lf 630829) (lf 131955757547606) (lf 630829) (lf 630829)) (lf 1466419) (lf 14295802005) (lf 68726792364093)) (node (lf 117110136283283) (lf 8389107757) (lf 14832853197) (lf 3178801)) (node (lf 10671579287) (lf 98531217821735768226848774) (lf 131407277777063) (lf 15436128358)) (node (lf 26391030841380) (lf 8707854109071898132676) (lf 139104396091597) (lf 12215058456))) (node (node (lf 1302663) (lf 29140480991253) (lf 14430150857) (lf 17249050873)) (node (lf 118209782210711) (lf 499745) (lf 6376054863) (lf 3162443)) (node (lf 11208532131) (lf 44535120437257) (lf 132506789159081) (lf 1490951)) (node (lf 102815948431523) (lf 14966972619) (lf 13503521126143666995278) (lf 119858042454056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a243cc1c10ad1 0x1da43dc319062e 0x1cb4355487d8d56 0x21fe00580770d16) (w 0x198a440c3ab0649 0x22162e2888385ba 0x1d243cc64d10f1 0x1a72443c5dd0bb6)) (q (w 0x222603086870e56 0xec42d7488b8016 0x1a1c005488d8a7a 0x224634480c7111f) (w 0x224e030868d0d3d 0xf4c03a48958d56 0x225e2d585b1046e 0x226613a8277003d))) (q (q (w 0x222244dc2f1110d 0x1942444c00b0336 0x4bc25f489d8a6e 0x22860fe82d0913f) (w 0x228e32782c7097d 0x130a452c3d30cd9 0x6bc0c648a787a6 0xf4c11580749153)) (q (w 0x22b629585969157 0x163a457c5bb1105 0xa72458c52b0b76 0x115c2a780bf031e) (w 0x14ac2da85909167 0x22de10585b0916b 0x22e637f872b0de1 0x1a34345852d0015)))) (q (q (q (w 0x22961e888a49177 0x22f62e585cd00c1 0x153a45fc5290a99 0xabc15248c1866e) (w 0x109c22b48c384ce 0x1bee39486fa918b 0xd6423483f30aad 0x9c0128286918f)) (q (w 0x1a34360811e9193 0x233612f86489197 0x1d143a4826f0551 0x1b4a467c1af01d6) (w 0x14a42a748d18e52 0x23561a8855691a7 0x235e21c84dd097d 0x231601480251189))) (q (q (w 0x99c39e82ab0545 0x99c15782a291b3 0x2376212845691b7 0x237246fc4170c79) (w 0x1d02470c029004a 0x8c14481dd11b2 0xa8a0eec027004a 0xb3a46cc2b304de)) (q (w 0xbfc0ee48e385da 0x1d1446780eb0602 0x233e2fb867a83bb 0x239623483f10cf5) (w 0x1b02473c5c5117d 0x9a416748e98e5a 0x1afe39586be91d7 0x19ea476c5e100e9))))) (q (q (q (q (w 0x8c08948ef87ce 0xd9c2b248f1804a 0x7760ee88f091e7 0x159a478c4050c7d) (w 0x17cc2ac48f58382 0x14a42ad48f78a52 0x23ee294855691f3 0x23fe1a988fd8be6)) (q (w 0x23b2480c26f059d 0x9c46948ed8bbe 0x17f433d49038052 0x241e09782d4920b) (w 0xb3a484c5c50cc1 0x191c22b490b85ae 0x243e481875c921b 0x1d42488c64d0b55))) (q (q (w 0x1a54359491391c2 0x1c6638c86b380ee 0x155a477c3e511dd 0x245e298891586a6) (w 0x79248cc41307bd 0x6bc152491b84a2 0x247e4708754923b 0x196a490c5370ac9)) (q (w 0x16ec3b049238576 0x249e2f6867a924b 0x159a494c2570c7d 0x190c460492b8ae2) (w 0x24be1b28564925b 0x18fa498c0450225 0xf641a249338c12 0x12742438840926b)))) (q (q (q (w 0x1d427985e8926f 0x7142b3493987ba 0x7040fa493b8c12 0x19bc27b88ec927b) (w 0x10e425f493f8ce2 0xc5c1e783449283 0x1bfe39586fe9287 0x19924a2c3370a95)) (q (w 0x19043e9494785ba 0x252e2dd86609293 0x223a4a6c35308d1 0x16ec4a2488f8d12) (w 0x25460668454929f 0x1a740304953884a 0x255e0e082a892ab 0x1ef44acc5b51289))) (q (q (w 0x25760d7855892b7 0x1f124afc1f10bda 0x33446e496188fa 0x258e2fc855891bb) (w 0x26c04b81ef035e 0xaac3da49658a56 0x25963e7896512cf 0x165c2c883bf0735)) (q (w 0x1a4436981b292d3 0xd44348c0770d5a 0x6bc0f8857f0f7a 0x25c04685590aae) (w 0x17e40e9876d0136 0x14ac4b287b10326 0x21f2369c18f0f9e 0x11524b2c76d011a)))))) (q (q (q (q (q (w 0x31421582850292 0x18419d80c584c6 0x1a2c34f86f30016 0xdec1f189650d1a) (w 0x155c30e83090782 0x1a363b68733011a 0xcdc4b5c4930f81 0x1a344b387b092db)) (q (w 0x6bc0ba821b03de 0x25c2a585590c3e 0x16d42f7818f0136 0x1f3c29586d30fa6) (w 0xe6c34a87048d1b 0x7043da46958dba 0x225403b46d383e2 0x1a2e396868a8dbb))) (q (q (w 0xa1444ac25f0551 0x1a7403080c905b6 0x3b400586870d12 0x1db4399808d01d6) (w 0x5a4064810c92cf 0x11b41be810e92df 0x1a1c00584310182 0x25bc030869d0d12)) (q (w 0x1f0423e87c512ce 0xcd419581930336 0x1ef43d887a9128a 0x7bc2bc82ab0562) (w 0x15243da81c103e2 0x1ccc04d8097011a 0x63c3e7852b0eda 0x1f4a1bec68d0f96)))) (q (q (q (w 0x14ac2b9854b0b6a 0x25c62da854a92cf 0x259c36949738a56 0x1f3c04d809706fa) (w 0xdf634687cb031e 0x12043de83370f81 0x19b43ec468d8916 0x259e33e866c8da7)) (q (w 0x222a4bac3230ca1 0x1ccc04680c30196 0x12743de49778eda 0x198a4b6c96d12f3) (w 0x25f63ec897b8b76 0x26c2d985b51291 0x19642a58949813a 0x25fe3e7852b0cae))) (q (q (w 0x233422b80bf0535 0x23324c0c52b084a 0x11743e3829b085a 0x1f643e9896709ce) (w 0x152c2d985bb0b6a 0x26043e087cf0a56 0x10a44bb445d8f9e 0x131c22d84531307)) (q (w 0x16d43ec87d312ce 0x152c2d985bb0b7a 0x123c24087a90f82 0x25b44bf845d0f8a) (w 0x65c0c787cf0a56 0x1eb40cc87b10322 0x16f44c1445d86fa 0x14ac2a5845b08a6))))) (q (q (q (q (w 0xa7c13680e892cf 0x25b60318737052e 0x25fe18281db0225 0x109c29285030f8d) (w 0xcdc22d8457098e 0x26434084850f7a 0xce42a54983813a 0x7a4c2c52b0b7a)) (q (w 0xc1c4c3c26b04da 0x1cdc05f89770536 0x12144ad49898ee2 0x26144c489830fa6) (w 0x65c0c7852b0f82 0x11f40cc87b10322 0x256e1be87ad0f9e 0x260e214842b1115))) (q (q (w 0x256e4ad84890f51 0x26264a284850f79 0x1f642dd847d0f82 0x256e3e7852b12b6) (w 0x262e14e82670581 0x161c160855f0551 0x252431e84750516 0x131c34085251316)) (q (w 0x16cc2da89670fa6 0x12143de8945066e 0x14ac04e809b0132 0x1f043d887a90f9e) (w 0x6443e2895b12c2 0x1eb40c78199032e 0x19da145c45d06fa 0x259c3e984c70d02)))) (q (q (q (w 0x251419b85b30b6a 0xa2c14884850f7a 0x1ea43d887cf0a56 0x1f144ad89610f82) (w 0x1eb40cc81970322 0x16ec4c4428b86fa 0x25843e0828b0fb2 0x12243e287cf0a56)) (q (w 0xab43da428b8f8a 0xa7416b897a8523 0x1a1c005809f01d2 0x1354030869d0d12) (w 0x127c3d4897708aa 0x152c4a283310f7a 0x23403187370b76 0x1094295876d0e66))) (q (q (w 0x25fa22ec7c1130a 0x1a2434e806102d2 0xcc4228800b0d0e 0x65c3b68733011a) (w 0x1a0433644758322 0x1ee233bc5b30abf 0x256e3ec894985da 0x1f0421288cd08ba)) (q (w 0x6643d8828b0a56 0xdf43d681970322 0x25da22ec7cf031e 0x26144b384550662) (w 0x133426187c692cf 0x1a1c344869d00c2 0x2cc058800b076a 0x3a4198801b013e))))))) (q (q (q (q (q (q (w 0x131c22e829d1166 0x1cdc14887a912ce 0x23403e806700c6 0x23340c7876d0e66) (w 0x1f044c2852b084a 0x6440cc87b10516 0x1f3c1be87ad032e 0x3a404f847488bb)) (q (w 0x1ef422a849f0f52 0xa5c19b80bf05ae 0x233422e89810536 0x1cdc3e08425130a) (w 0x63c3e7852b00c6 0xdf43d681990f62 0x25f43e7445d8516 0x1eb40cc87b11292))) (q (q (w 0x1ec223ac2d706fa 0x99c3da48b39292 0x63c23a829712cf 0xdf43d681990f62) (w 0x25f624887bc88eb 0x2606087897f808a 0x223a4c4c4f90979 0x25fc22e498b885e)) (q (w 0xe0a4bfc37d0f5a 0x152a4c6c32b0696 0x1842de898f866a 0x2c34386890d3a) (w 0x5a424887bd131a 0x2604076897f0226 0x1db4399808d017e 0x6440cb87cf0a56)))) (q (q (q (w 0xa2c1be87ad08ba 0xa2c4b3829c8517 0x1eb40cc87b1031e 0xa443d4428b86fa) (w 0x11d40cc87b10516 0x256a145c37d0f5a 0x6643d882d712f6 0x1f3c1be87ad0516)) (q (w 0xa462fc85568517 0x1f3c1bec52b0a99 0x11d614487b088bb 0x11d2343c28b08b9) (w 0x252416b80bf0516 0x1f3c34385bb0fb2 0x16ec33787d888eb 0x11d623a85b30f9e))) (q (q (w 0x11d2343c3b50989 0x16d43ec87d30d02 0x19c223ac7cf0b76 0x71c2b4468989c2) (w 0x256e0e3856c8d3b 0x11524b3c4250c91 0xae432d497f884a 0xa2c23a845c9303)) (q (w 0x11d629588c088bb 0x1ef43e7828b12d6 0x264e22381309323 0x24f24cac5f10cf5) (w 0x265e04d80970566 0x26424ccc5ed0aad 0x60c3284991893a 0x267621284529337))))) (q (q (q (q (w 0x187a4cfc33708a5 0x2dc08149a184a2 0x25624d1c0790ee2 0x109423549598a56) (w 0x269e0cc8286934b 0x19924d4c1990511 0xd141c949ab85ae 0x1dc4033873706ee)) (q (w 0x26b604e809700fa 0x15024d7c4251299 0x16a24d8c0190036 0x33414349b38a6e) (w 0x26de2d9854a936b 0x24063dc89010f69 0x19424dcc199117d 0xd244cc49bb9362))) (q (q (w 0x22de29f88b69333 0x18f24dec5f30cf5 0x19ec33085ed0b66 0x1f2a4dfc09d0136) (w 0x199a4e0c5710a52 0x17142a546678b8a 0x223416584c49387 0x15324e2c64f0762)) (q (w 0x271444c49c78b6a 0x1cdc2d1859d0ca2 0x4bc34345a38ee2 0x252c3e746878036) (w 0x27162db86609133 0x47a4e4c2670ca1 0x27364bf89cb8272 0x19943e9813b1179)))) (q (q (q (w 0x13bc3ec89bf0cc2 0x1b0434f89cd0f82 0x29c03b86ab0e5a 0x19ec234846b07e2) (w 0x23439984c7095a 0x1f1c216851b0eda 0x1a7e1a9846c8277 0xdf2355c6ad00ed)) (q (w 0x1ab63e785b50516 0x4ee3e384fb0275 0x1b0600c801d0891 0x23ea45ec5b506f9) (w 0x109c4cf49bf86a6 0x12143e087bd139b 0x131c09d87c508fa 0xdfc0f2413b8f8e))) (q (q (w 0x27462f685a8939f 0x1f3a4e9c1bb0acd 0x16cc2dd863b0c02 0x4ea4eac09d0136) (w 0xcdc1c049d789c2 0x276e19b845a93b3 0x275c4eec9090fb1 0x17144a249df898e)) (q (w 0x40423d49e18a52 0x4c2080c01b06d6 0x1e4031826f04e6 0x279605c813093c7) (w 0x17c43e585370f9d 0x169c16a49e78be6 0x27ae2e2861c93d3 0x1f3a4f6c4dd0275)))))) (q (q (q (q (q (w 0x16cc31e86010b76 0xb324f7c09d0136 0x24043dc89e30b46 0x27bc16b863d0c2e) (w 0x131c33086650b66 0x27404d807b00fa 0x1f4c09d843f0a26 0x146c3da87d913be)) (q (w 0x1942289c7c513ae 0x10944cf45a384de 0x27be341863e93bf 0x1f0421284c7133d) (w 0x25e4289813b09ba 0x1cdc3b8898692f3 0x270e29489c2930f 0x1af24f8c2510c45))) (q (q (w 0x1dc07786af0e4a 0x1c8e395872293e7 0x1f4c4eac57113a9 0xcdc3de86610b8a) (w 0x13743e0842508a6 0x1f64289813b098e 0xc4231413b93ae 0x55447649f5805a)) (q (w 0xc5c1da49f7805a 0x1aa639586a893f3 0x21b24fdc14f0985 0xed24fec5290a56) (w 0xc8625f84c10642 0x26024ffc43f097d 0x14a44a24a018afa 0xa5c0aa80e89407)))) (q (q (q (w 0x1cc17b4a058536 0xf8c2344a0780e2 0x13c427980749413 0x13dc27a80749417) (w 0xfdc202863a941b 0x9bc1664a0f86de 0x1a7629d869c9423 0x1d2509c35308dd)) (q (w 0x12f411b814f114a 0x139c3388941142b 0x1bc2f34a178872 0x71c1544a1980e2) (w 0x28760e082a09437 0x15342a8852d0675 0x1be639586f8943f 0x179205dc0bb1375))) (q (q (w 0x225a2f1c5e300e6 0x179616a82cd029e 0x15624ddc0eb054d 0x10b44274a218a52) (w 0x28962e288549447 0x1942513c5c50c3d 0x9a41664a29887e 0x28b627c867a9457)) (q (w 0x19ea517c20b0599 0x90416a4a318bf2 0x28d611382cc9467 0x28de0c381850599) (w 0x1bca51cc5b510a5 0x1ca437a46f38e5a 0x244648882cc8deb 0x18fa345c68b0015))))) (q (q (q (q (w 0xb3a51dc63907ae 0x190c2a54a3d8c9e 0x29062168468947f 0x1c5c3524a4389f6) (w 0xb9414246a580c2 0x14dc2b64a458192 0x29261728664948f 0x1da525c22b041d)) (q (w 0x51c33246a98d52 0x293e10182cc949b 0x29462eb85d900e9 0xb3a529c42d1099) (w 0x13ec4274a5582c2 0x14dc30585a894af 0xfec3204a59875e 0x1cc17d43fb8c72))) (q (q (w 0x29761378a1c94b7 0x27e24a1c0311285 0xbc0d449f9879e 0x69e01781a68353) (w 0xd1a0d5c02f0355 0xc41a043478062 0xd1601883448683 0x7420e6c0410399)) (q (w 0x1040e741d18082 0x6b601781ac839f 0x72a12ec09b04b9 0xfc08241cb8082) (w 0x40e01f8102820b 0x14210ac21503f5 0xf40274051807a 0x13e04c8170807b)))) (q (q (q (w 0x3a20b8c09b04b5 0xb407340e9805a 0x96e04e842081cf 0xdc21a1c0310685) (w 0x10c1ba43718086 0xdce021837286eb 0xdda1b7c04306dd 0xc449a43778086)) (q (w 0x24d62bb89968843 0x12a068c02501a1 0x254208404b8046 0x11e01180468823) (w 0x103a024c0230091 0xa419d440f812a 0xd7601d835c8677 0xd821afc03b06bd))) (q (q (w 0xec1ad43618076 0x6d601c81b486b7 0x3ba0d9c0390365 0xdc07840ef806e) (w 0x676013819c81e3 0x34a06ac02501a9 0x2440b540d3804a 0x94e049825282d7)) (q (w 0x238a49dc53b1275 0x9c450d48e384d2 0x286e2f78916932f 0x402343c4470d0d) (w 0x2e405d4101802e 0x283e0218a0e8177 0x2a347c68f0015 0x1a8c030400b8d26)))))))) (q (q (q (q (q (q (q (w 0x1a8635080608d27 0x1da030c6a700c1 0x1ac403b46a38d5e 0x1a9e375826480ef) (w 0x992357c6e704c9 0x1ba413246b18dca 0x1b5e39586d684cb 0x1b62365c72d0d95)) (q (w 0x1cb438046d98e5a 0x1b9e39687108dcb 0x1a6a358c72d0d61 0x1ca435a469b8e52) (w 0x1aee39486ba8d6b 0x1a3a366c7290d99 0x1ca4357468f8e52 0x2e392800a8d5f))) (q (q (w 0x1a8a349c7250d25 0x1c5c03b46a38e4a 0x186377806080ef 0x7a01fc03f003d) (w 0xcc00f40838106 0x106020801e8067 0x7a021c043003d 0x20400f407f80fe)) (q (w 0x1ba63b7801e8103 0x7a375c771003d 0x1e1400f46ef8f2a 0x1c463bc801e8e03) (w 0x7a38bc799003d 0x1df400f47258eea 0x1cae3c4801e8e53 0x7a396c79d003d)))) (q (q (q (w 0x1e0400f476f8f4a 0x1dd63c6801e8ee3 0x7a3bcc791003d 0x4c045401f8f42) (w 0x5600a808a8027 0x22a00bc0170115 0xd4025408b8e62 0x11e01a80468097)) (q (w 0x12a024c0350091 0x23c023404b811e 0x1260478048808f 0xf2028c02b00a1) (w 0x1cbc019403d8056 0x1ba639a86e88067 0x22a375c7370dd5 0x1d6c377408b8e6e))) (q (q (w 0x1c063a587008ddf 0x1c5a388c73f0e21 0x1cec39247178ebe 0x1ca63a187288e4b) (w 0x1cb2395c74f0e55 0x1dac3b7472d8ec6 0x1cde3a387708e63 0x1de23adc7530ee9)) (q (w 0x1d9c00f476b8eae 0x4062208100803f 0x16c23b7c197117d 0xc923b8c5a90456) (w 0x8cc0d347758762 0x17aa3bcc29b0532 0x15b23bec5a90ee2 0x4c23c0c0430082))))) (q (q (q (q (w 0xe2c2c4478580e2 0xa8a1c5c5670ada 0x10f4328478981fa 0x14e42b2478d84da) (w 0x1e560b181028f23 0x1e6621d853d0ca1 0x1e7629f826b0ca1 0x1e86017802d0535)) (q (w 0x1e962e285bb10e5 0x1cb452fc52b0a95 0x298e2dd854a94c3 0x5840984a6593fa) (w 0x29a62f7858e94cf 0xc924b1c53112c5 0x1592535c40307fe 0x29442d44a6d8ae2))) (q (q (w 0x82c52885aa94df 0x29ce0e2856c94e3 0x29d612182450319 0x4ca53bc04503c9) (w 0x16ec4144a7982c2 0x29f610585e494f7 0x21f253fc42d08d5 0x14a442d4a8191d2)) (q (w 0x1c0e34787029507 0x114a542c52910a1 0x16fc3b74a878672 0x2a2e15a865a9513) (w 0x1bba540ca81023d 0x1f1c00b8013002a 0x2a3635a86a08f8f 0xa8a547c0eb0545)))) (q (q (q (w 0x10141b74a918c9a 0x2a5629886489527 0x6d254bc2510c41 0x2a660f281e302ea) (w 0xa8a0cac1950505 0x6c443f4a9b81f2 0x17be2f789a0953b 0x2a7e3e487970db9)) (q (w 0x1c862e980610e41 0x223a21ac4350d1d 0x153a550c4290856 0xa1c227c643089e) (w 0x2a9630085649547 0xe72553c4c9150d 0xc5c4fd4aa98a5a 0x125c1ed834100ea))) (q (q (w 0x10e427389f508c6 0x2c453349fb846e 0x55403a88a50986 0x10e44fa8a1713f6) (w 0x139c338866d046e 0x285e1ff89f893f7 0x12fa555c8870cdd 0x2856338866d142a)) (q (w 0x1642556c1990aa1 0xe1a557c52b0b7a 0x4c0204ab1808a 0x33c1424ab3802e) (w 0x14fc10085aa956b 0x2ade295885c8403 0x192255cc3370aa1 0xcb42294abb8846)))))) (q (q (q (q (q (w 0x31c22a432d8852 0xce44aa4abd8856 0x2afe22a845b1542 0x24b619b892d08a5) (w 0x2b06047809303c9 0xd74561c33708ad 0x1bf435d80ef018e 0x2aca562c6b30d56)) (q (w 0x782563c1c706da 0x223c34d81b10092 0x33c06389550d42 0x2b2e0c2820c9593) (w 0x2b36214842b0d15 0x1a2a45dc52f1175 0x32c0618955065a 0x23ce2b888f2959f))) (q (q (w 0x44a568c3370705 0x17c440c4ad38196 0x17cc40a4ad5902e 0x14ac40b4ad79032) (w 0x2b6e19c86dc95b3 0x11a256ec4ff1209 0x13fc4724adf87e2 0x2b862e8889291cb)) (q (w 0x2b8e21880a708d5 0x9401181dd021d 0x284218846a95cb 0x34e54680d295cf) (w 0x1c4a546c0150e21 0x1ca2574c4d70d26 0x1ec40098017002a 0x2bb62e8866295d7)))) (q (q (q (w 0x1eea577c5d10edd 0xf2c4454af1870a 0x39a579c52f0a5a 0x78257ac14d0162) (w 0x2bde01a80390332 0x130a57cc1c90ad9 0x1141c14afb82c2 0x12b41de84b095fb)) (q (w 0x2c0629f865095ff 0x9cc3284b0384e2 0x2bec25e4b05888e 0x2c1e212846895f7) (w 0x2c2612685cd0c3d 0x118a585c42f08d1 0xd2c5854b0d817e 0x2c462138452961f))) (q (q (w 0x118a589c3530701 0x65c50f4b1595ea 0xd0250fc6f31126 0x156258bc317079e) (w 0x198a58cc5350362 0x190c2344b1b8b9a 0x22444aa4b1d8aae 0x2c7e030870c9123)) (q (w 0xdc2364b21881e 0x13bc3384b238076 0x2c9e0cc8ac0964b 0x2ca604a80930c41) (w 0x2cae47783ef13b1 0x2cb628585091565 0x21b2597c707081d 0x2cc633d89950be6))))) (q (q (q (q (w 0xdba599c1991179 0x140259ac31b07fa 0x33456145018e32 0x2cde0228ad08e33) (w 0x1fea59cc23705ed 0x3340874b3b884a 0x2cfe0668284967b 0x2d0627784dd10d5)) (q (w 0x12b25a1c6810ce1 0x13f433d4b45884e 0x23c1c387ba968f 0x18042b34b49812a) (w 0x2d3627e89049697 0x2d3e00a8017007d 0x2d4606082630509 0x2d4e0e082b303e5))) (q (q (w 0x2d56217834b08d9 0x1cb25abc3ef10f9 0x152a5acc5390a76 0x14a42e2861d06f6) (w 0x224c5ab437b8be6 0xfbc1e0840e96b7 0x187435487070a96 0xec29485c51652)) (q (w 0x17cc33d83ef06f6 0x2d6e01d8b5a86f7 0x155a5aec2af0541 0xdee29485f306f6) (w 0x2d7e29782610c91 0x2a92576c2e315d9 0x64c4444aa58a6e 0x2d861dd833a9113)))) (q (q (q (w 0x15345b1c6450505 0xb7c1e18b2096cb 0x2d9e331866105c2 0x2da617081690609) (w 0x287e2078a1f0e11 0xb525b5c17b03f5 0x115a5b6c2cf0452 0xf6c03a4b6f819a)) (q (w 0x19c433682ef05e2 0x19b25b8c9fb09ce 0xbc4506807507b6 0xbd403a4b7385de) (w 0xd6443f4b7585e6 0x1bc2f44b7786ae 0x38c14c4b7980e2 0x2df60cd837c96f7))) (q (q (w 0x7a5bfc3ff0985 0xcc44454b818b8a 0x33c5c2c3391707 0x2e2654e855a970f) (w 0x15b45c5c57506dd 0xcdc46e4b8d8ace 0x2e46137874a971f 0x187a5c9c64308ad)) (q (w 0x9440ef4b958be6 0x7dc11e825c972f 0x1ac015802f03e6 0x14b4297888e9733) (w 0x15a430481ca9737 0x8f40b84b9d8aca 0x26943ab4b9f8ace 0x345c887369743))))))) (q (q (q (q (q (q (w 0x15325c8c011001e 0xd9c3af4ba38332 0xdf60cc837c86cf 0x2e96324854308a5) (w 0xa1a479c60111e5 0x151c22b4ba788a2 0x2e965d286609753 0x16aa5d5c3930e55)) (q (w 0x9bc3804bad8412 0xb641414baf8e6e 0x1a043984bb18336 0x2ed627f88ce9767) (w 0x2ede0a4814512fd 0x2ee61e083c31339 0x11525ddc0450e9d 0x3e45d04bbd884e))) (q (q (w 0x12c0874ba181d6 0x11ec23f8370977f 0x2f0e29586489783 0x19825e2c30b0735) (w 0x2f262e78bc789a6 0x3c00684930eb5 0x12543ad4bcb8022 0x34008800f179b)) (q (w 0x115c2a38648979f 0x10e42314bd1884e 0xb45eac4e717a7 0xf0c1c04bd78062) (w 0xb8c58d4381866a 0x2f6e051811e97b3 0x2ab45eec3c70cc1 0x33419d4bdf8b9e)))) (q (q (q (w 0x1bc637886970092 0x15b25f0c5fb0d51 0x17c445a4be38396 0x2f9e33f867097cb) (w 0x2d5a5f4c2dd167d 0x2b443a74beb8d16 0x140c23d84850692 0x2d565aa868a97db)) (q (w 0x26742a88af30a9d 0x2bce39a872f0042 0x2fbe27f834f08d1 0x155a55ac2db1569) (w 0x82416a4bf187de 0x2fd64a3873097e7 0x11a20cac2d90329 0x132c22a45558aaa))) (q (q (w 0x132c3324bf7884e 0xf2c566845297f3 0xce4469854b0322 0x15641f8887d1126) (w 0x1cd439780210ab6 0x2ff625c85ac97f7 0xa725ffc2d70539 0xb40178c0185da)) (q (w 0x2e4c4a24c039722 0xf8c2084b93866e 0x301e1c38c058706 0x30260be81750505) (w 0xa8415480f90585 0xaa2605c7471722 0x98c3244c0d839a 0x3425b8a78981f))))) (q (q (q (q (w 0x11b43ab4c1180d2 0xaa41a4847901d6 0x108c3a38b910ada 0x304e042810288f3) (w 0x305625e84070b51 0x11b260bc29b0e85 0x105c5d54c19884a 0x3dc3ab808b06a6)) (q (w 0x156c1a482a301f2 0x7dc0f98257035e 0x44007800d005e 0x1d1c5c880310056) (w 0x15dc5a94bab8a52 0x306e33f866c96a7 0x1e8260ec6830cb5 0x180c2d447a19722))) (q (q (w 0x109434f4c1f875e 0xa8c07580f90eae 0x11aa610c7471722 0xa8c0758c2389f6) (w 0x2f5c3778c25885a 0x343ab87471722 0x1b72613c011001e 0x8421684d117de)) (q (w 0x25ba614c7350e5e 0x1d3c6148ae9151e 0x220c57685cf0922 0x2e4439a8021128e) (w 0x1e84394844b0e8e 0x1c94007800d0022 0x44007800d0eae 0x3c24a8c270e62)))) (q (q (q (w 0x1e8623e8011001a 0x2872613c49d0e55 0x23da615c7471722 0x30ac38b82a1035e) (w 0x3c00687471722 0x6bc1504c2b8022 0x66412881df185b 0x1d1c5c88c2b0e22)) (q (w 0x30ae008800f001a 0x115c55a81951121 0x1914297852d0796 0x23044968aad0c86) (w 0x1cd43978021066e 0x3345644c2f8332 0x1cbc0108287032a 0x792618c1990e6a))) (q (q (w 0x3343788ac9043a 0x66439a872f0042 0x1a82378c3310672 0x1bc414482d905b6) (w 0x98c130888f0d1e 0x234c19c83311862 0x1cac2b887171372 0x840068199185e)) (q (w 0x1cd43978011001e 0xf2c55a89549867 0x115c22d86471542 0x30d639a872f0042) (w 0x223c023834d0705 0x8444989550d32 0x11a61bc7350e5e 0xcb41c3888f0d2e)))))) (q (q (q (q (q (w 0x33c61b83c50796 0x64c61a80c7019a 0x14a42a588c10442 0x15cc3a78717066e) (w 0x1d9c619873f0afe 0x1d4c39780211856 0x44007800d0f42 0x2e44016802f182e)) (q (w 0x30ae4778410865b 0x1ac034829b05f5 0x30ce5c8802d005e 0x3e43a787190e49) (w 0x44007800d090a 0x308c3ab4c378e8e 0x30de0758427186e 0x30dc37784e10cd9))) (q (q (w 0x1a04008800f001a 0x1d4c3a38b910546 0x4460187290f42 0x23e261bc00f001a) (w 0xe4c0d787170692 0x1cfc20f81f30382 0x16cc4a28ba30e56 0xbc3b1852b186e)) (q (w 0xcb43a380310056 0x300c39487a10ea6 0x30de007800d0022 0x18dc202860106ed) (w 0x4420f84850726 0x1a3a61cc0310056 0xd340c986ab16a2 0x17f447c88c10e4a)))) (q (q (q (w 0x6bc29485591756 0x1cfc0f981c10ebe 0x175461c874f185e 0x840178681186e) (w 0x1d1c39a872f0056 0x1ca419687a10ea6 0x3c00680111806 0x2c4a5d5c2d71866)) (q (w 0x102c20f874f066e 0x23e4075891c9867 0x24763a38b9108da 0xc4015841f0725) (w 0xd24547846c986f 0x1d1c5c88c371873 0x1e843a98425065a 0x1c5c1a9891c986f))) (q (q (w 0x30bc39f81f30382 0xac2128c370e9e 0xcb43d087530e8e 0x2e4401682950e52) (w 0x3c0068011005e 0x308439d491d9756 0x64c0cd8c35019a 0x1c5c29489451182)) (q (w 0x30bc39f81f30382 0x1d1c015802f066e 0x3c00687a10ea6 0x1caa39fc32d0022) (w 0x24743b5873f090a 0xbc5d582950e52 0xb4008800f001a 0x30e214ac74b1722))))) (q (q (q (q (w 0x1d4c21287471722 0x24843af47a18f42 0x16d42f685f30e5a 0xe4c2058623152e) (w 0xac008800f001a 0x1daa48ec2510062 0xd243d088fd06ce 0x7c5cc8711123a)) (q (w 0x3c006832d052a 0x1cfc60b42958022 0xb401782950e9e 0x98444742959722) (w 0xcb6397802104c6 0xd9e195852d0a9d 0x1cfe20582490c75 0x6644d386451181))) (q (q (w 0x24762168c228f43 0xa22490c37b003d 0x2dda064c2e50192 0x3fc6064b9981da) (w 0x1d1c5c8800f010a 0x132c23e875a9757 0x73260bc2d70cca 0x2e440078c0b1466)) (q (w 0xcb44aa4a338aa6 0x841e48c218662 0x242c1444c238e6a 0x12043928753019a) (w 0x9e40cc8a33056a 0x1c4414a87471722 0x242e008800f001a 0x300c3988c17059d)))) (q (q (q (w 0x4400786ef1722 0x242c3944a33801a 0x4cc008800f1466 0x3403485531756) (w 0xb6c611490b8e96 0x234c14482870446 0x30c2519c1991372 0xf2419886f1065a)) (q (w 0x2eae24382c28de3 0x173c61580cb163d 0x25145588221021e 0x1d3c19b88c1008a) (w 0x1cd401080eb090a 0xdec39287110a52 0x2eac3a58c030e62 0x3c00682950912))) (q (q (w 0x12145dd4bab8022 0x1c943888bab17da 0x34485843f0912 0x118a5d5c011001e) (w 0x10fc5d5875b09ba 0x44007800d1216 0x27d2485c031005a 0xd4c59b49f589ba)) (q (w 0x7840cb8bfa9757 0x44c0768169153a 0x1cd43978021021e 0x109422b83310a52) (w 0xefc2c6839e9777 0xcc418986e50a96 0x155c0768a9d10fa 0x1cbc010846d11f2))))))))) (q (q (q (q (q (q (q (q (w 0x1c4429488c70e6a 0x1094008800f001a 0x2e622c6c90b0eae 0x2e6639a872f0042) (w 0x5a426c8ae1117d 0x2eec086833903ae 0x1b9c061897f08ae 0x1cbc010887d16ee)) (q (w 0x6c45cc84250e6a 0x343888529118e 0x1d5c2128011001e 0x2bca570c58d1216) (w 0x8412581db15b6 0x2dda56dc7350e5e 0x30c56d81df0322 0x8408681110196))) (q (q (w 0x3438887350e5e 0x242c3ab8011001e 0x92c0cb81de95e7 0x2bcc0b48bfa8497) (w 0x14a42c68425118e 0x2b84125890b0eae 0x3438884a50e4a 0x18f2579c011001e)) (q (w 0x1d9c26a8c331766 0x9241288adb12fe 0x7840ef85b30212 0x3b45cc8191117e) (w 0x2b842ac85ed15e6 0x14a439288c70b1a 0x44007800d0e22 0x242c3ab8425094a)))) (q (q (q (w 0x234c46086f08b1b 0x1ca45d181991466 0x1d4c2c686f1855a 0x14a414a874713ea) (w 0x44007800d0e22 0xa54378874693eb 0x3c00687110a52 0x2b6c0ef46f18022)) (q (w 0x28ce06180cb03c2 0x8454e80ed1239 0x14a446387350e5e 0x44007800d0e22) (w 0x2b6e4858757085a 0x25fc43e84cd1125 0x231c56d824b1466 0x10b439a872f0042))) (q (q (w 0x1bc4392890b0eae 0x234c19883390a52 0x44007800d0e22 0x2b3c26488929467) (w 0x21f43548bbb0196 0x1cd4397802103ae 0x2dda0ebc191032e 0x1cd439780210186)) (q (w 0x133426486dc959f 0x75c47c8acf12fe 0x28cc0cb8191118e 0x1cbc01086f10e4a) (w 0x3438885290e6a 0x1d5c2168011001e 0x199439841d79216 0x118c16b84c709de))))) (q (q (q (q (w 0xc4016802f053a 0x44007800d1722 0x28cc24a82c29467 0x1bbc0eb875b0926) (w 0x44007800d13ea 0x3ac15441d7852a 0x23e423681af13eb 0x242c3ab87471722)) (q (w 0x1122519c1d70846 0x1cac24887530b1a 0x1d5c0838a3306a6 0x3c00681d71216) (w 0x1bc45e641d78022 0x1636008800f001a 0x342c681d70e49 0x2fd20ebc011001e))) (q (q (w 0x3c00684c709de 0x13ec4a6458d8022 0x1da485c42d0de3 0x1b54345842f118e) (w 0x2d4460481b30da2 0x1bbc5eb873105ba 0x1d3c1a988f91216 0x8423e87570922)) (q (w 0x74c29487350e5e 0xaac39482b10e4a 0x343a3829503ae 0x11ea368c011001e) (w 0x66c1444a3386e2 0x3b45df4acf85b2 0x2554449888f0d32 0x2b6e39a872f0042)))) (q (q (q (w 0x255402581690225 0xcdc198832d0d2e 0x8432384570672 0x1362196c0cd0e6a) (w 0xce4349871317a2 0x152a570c7350042 0x64c55f8ae1186a 0x14a439a872f0042)) (q (w 0x2b3c1968ab517d2 0x1b443a981d3019a 0xaac39482b10e4a 0x3c3a3829503ae) (w 0xcb4143800d0022 0x1b443a980cd159e 0xac415587250e52 0x3c00681d703a6))) (q (q (w 0x75e14a87470022 0x1b4622b8c35147d 0x1cac56d84850ed5 0x1b4419c83370662) (w 0xcb41438ab50326 0x334008800f001a 0x115c19c8c20865b 0xa1c144864705b6)) (q (w 0x309a368c7350042 0x44007800d066e 0x9e408381d30586 0xa1a55fc32d052a) (w 0x115a56dc1990c8e 0x3341968adb157e 0x283a196c0cd159e 0x7240b8863b083e)))))) (q (q (q (q (q (w 0x12042b78aa50ace 0x1d1c03580110586 0x23d255fc5370c02 0x14dc55f8adb8ae6) (w 0x16ec3b3872d0c02 0x3c00685b30b8a 0xa5444187470022 0x2afe13c81d70ebe)) (q (w 0x19b4570c6270a49 0x11f432587950ace 0xaa42c6868108c6 0x7c4124830502ce) (w 0xbc16181c10ae6 0x2e44018802d0056 0x1d1c0eb875f052a 0x41c55f873104f2))) (q (q (w 0x44007832d0eb6 0xae1968bcb001a 0x1d5c018c4fb1329 0x1bbc015801f08fa) (w 0x41c55f873117ae 0x44007832d0eb6 0x179a015c763001a 0x163433a86710d02)) (q (w 0x2afc398806b00da 0x44083832d0eb6 0xac16b800d001e 0x16360af81028057) (w 0x3c5eb891d0ddd 0x1d5c075800d0022 0x1cc429b8651086e 0x75c3af8107157e)))) (q (q (q (w 0x3c196875b1722 0xb0a55fc00d0022 0xa543a381c11796 0xcb413c81d70ebe) (w 0x2e4455f82a9020e 0x1d2a015c02b0e8e 0xac3a1832d9806 0x2afe16f86628e97)) (q (w 0x1d2c3988af38ba2 0x1d2e008800f001a 0x77c39581af1255 0x44007800d14ee) (w 0x2e6620f863a9257 0x2ece0eb875f0ae2 0x7840d784790ca1 0x9245d9874f008a))) (q (q (w 0x17143b386011256 0x14dc5c886630b66 0xaac388897b0e5a 0xa543a3802b0e86) (w 0x44007800d0e62 0x199223cc1d70ebe 0x10e43ab86ef1852 0x1d2c5c88651086e)) (q (w 0x344bd872d0a6e 0x75c3af8011001e 0x135458f84108eaf 0x1d2c39a80210cca) (w 0x1d5c3ad492b8b9e 0x2ac41c183e31256 0x11e40ed85cf0a92 0x1d0c155871104a2))))) (q (q (q (q (w 0x1cc414a87470056 0x1d5e008800f001a 0x16cc3ab8bb30e55 0x9443b386010cc6) (w 0x1cb40eb875f0492 0x1d0c155871112f6 0x1cc414a87470056 0x1d5e008800f001a)) (q (w 0x18042b88b9f1765 0x1ac2d985c50ece 0xa5401587430556 0x75c3af85370e8e) (w 0x1146028ab09257 0x1d3c5cfc709163f 0x173c2a4892b1126 0x1d5c5b486630b8a))) (q (q (w 0x844bd872d08f2 0x1d0c15587110e6a 0x1d2c14a87470056 0x3400780110e62) (w 0x2e44016802f17fe 0x103a016c02b0e86 0xcb4016402f87ce 0x1942015c02b0e86)) (q (w 0x14dc5c882cf1822 0xcb60d7824a805b 0x2e840678c230552 0x19143a98ba30a9e) (w 0xbec144828317ae 0x1ac034802d05ae 0x1c040eb875f1722 0x1ca415887110332)))) (q (q (q (w 0xa54015873b055a 0x44007800d0e8e 0xffc1d9402d89f2 0x19145d185b30b52) (w 0x19ec16b85ed0506 0x13e40168a79059e 0x14dc5c8806900da 0x66438081d70ebe)) (q (w 0xab439482b10e22 0x1d1c14a802b0e76 0xb60068011001e 0x12c41f081471501) (w 0x16a41ca83b30956 0x1cbc036867b0bda 0x75c3af85370e6a 0x191c14480a50dde))) (q (q (w 0xa0c3228ba30b66 0x1ca415887110332 0xa54015873b055a 0x44007800d0e8e) (w 0x33c1968c2280d7 0x13ec3b58bcf1816 0x19145d1854f00d6 0x66416b82890506)) (q (w 0xac438882ad0e52 0xa54015873b056a 0x4400786ef0e8e 0x220c398406b801a) (w 0x18042d485b30baa 0x6bc0ef82510ece 0x21c07b83b30552 0x1b403582cf0266))))))) (q (q (q (q (q (q (w 0x1d7c29b8b9100d2 0x1c440cc870103ae 0x1cec15687290562 0x3c3a382950056) (w 0x2242034c00d0022 0xa1c3a982db0672 0x14b45eb81950506 0x154439886450a5e)) (q (w 0x8400688830a9a 0x1cd43978011001e 0x5b40b240218332 0x3c38080f7025a) (w 0xac39d8011001a 0x18345d6406b8e8e 0x1ac045406d8a6e 0x842d98a5900da))) (q (q (w 0x75c3af802d00d2 0x1ca415887110e02 0xa54015873b055a 0x34008800f0e8e) (w 0x33c61186488043 0x2f3c2a786d1089e 0x1d8c2958ba30b7e 0x1ca438881990042)) (q (w 0xac39d82ad0562 0x44007800d052a 0x3fc151400d8e8e 0x4606687a0801f) (w 0x860c98261050d 0x65c015c1911115 0x3b41f1846c805b 0x1a84386868f081e)))) (q (q (q (w 0x1c2c017406980c2 0x3b40ed868f0c3e 0x1a40a1810d0226 0x50c076888a805f) (w 0x188c0ed8113021e 0x15340cb8191005e 0x77c10e8892805f 0xaa034ca9d10fa)) (q (w 0x11aa015c8bf0ede 0xe4a035c46d07de 0xaa045c41f0ae2 0x2faa015c02d00d2) (w 0x155c2ac830902fa 0x1a632280a50cf6 0x65619c83311111 0xa6414e82b9034d))) (q (q (w 0x17cc3c0871683af 0xf9443e42958bda 0x11e627d867a889f 0x157a14ac00d0529) (w 0x53c09846d189de 0x1c2e1ed83408ddf 0x221a397c00d1135 0x3444b4735801a)) (q (w 0x1d600680748e77 0x23b23a1c00d1155 0x3449c4747801a 0x1d3e006893e8e97) (w 0x29423a9c00d1409 0x342f24757801a 0x1d7e0068a0a8bcb 0x1e023b1c00d1419))))) (q (q (q (q (w 0x340214767801a 0x10600680408087 0xfa041c00d0105 0x3403f403f801a) (w 0x1e060068a6e80ff 0x29f2040c00d0101 0x345384887801a 0x22460068ab29113)) (q (w 0x285244bc00d158d 0x34555489b801a 0x23b60068b4e9157 0x2dd2495c00d1659) (w 0x345b94939801a 0x360068b70927f 0x1b72502c3091615 0x19640f74a0b849e))) (q (q (w 0x7be04d809703e2 0x283614d80b30ea5 0xa8250ac15501cd 0x4c3924a518c9e) (w 0x1c963d48015002e 0x250205bc0b70f29 0x4ca537c43916fe 0x2d8a538c0df01ca)) (q (w 0x1e9c3524a798a8a 0x9c2a84a7d8e72 0x5c39b4aab8052 0x2ace3da80150026) (w 0x159a563c5cf131d 0xbd43384b0b837e 0xbc43a34b2d8e6a 0x2a025a7c6710cda)))) (q (q (q (w 0x4f625884ab027a 0x1d7c3a382ef0cdd 0x2a025b8cb4f09e6 0x2d141f680a30272) (w 0x14242044a818956 0x10cc21a4b738c0e 0xf740ac80748867 0x5e4131888a886b)) (q (w 0x114414482850442 0x151432443298652 0x10c45c4488b84fe 0x11a42fe8643085e) (w 0x9dc39b4b75963a 0x8dc03a4b7f84ea 0xba417580749713 0x2e8613482971723))) (q (q (w 0xa6c14b81551711 0x2ece10585ae9713 0x163a5ddc01b01d1 0xbb45154bbf8b6a) (w 0x15f4159865a9797 0x2f3e18d85a8979b 0x2f462a78645050d 0x1ee45ebc2690ca1)) (q (w 0x2c1324be98f62 0x194421e86ea8017 0x1ee2132c26f0f32 0x1c2a5f6c2d7059a) (w 0xc641a04bf58632 0x2ffe09784c297f7 0xd124f3c9e70cf5 0xdec3ec4c038632)))))) (q (q (q (q (q (w 0xb5c1444c058cfe 0x16cc2e286d29817 0x160432a87ad1372 0x1f2c4bc8497135a) (w 0x2bc15982a2892f 0x1f040f7846303a2 0x152c4dc83370f5a 0x192c293807b0b66)) (q (w 0x9e40d589790c9a 0x14fc29e86eb00ca 0x301433641ef8f96 0x27844b5458192f2) (w 0x2fec0f785810fb2 0x19c29e84970f7a 0xa2c4e341ef8f96 0x19540fb44978f9e))) (q (q (w 0x1f643d6866d0cae 0x153c4f085b30332 0x1a343de87c10a96 0x1f2c0d5848b0902) (w 0x125c29b853f03de 0x26c04b806504f2 0x26420f7c9790a4e 0x30143e544978a6e)) (q (w 0x25243384581892e 0x7bc3d889790b02 0x26b418f839283df 0x1f641bd87ca8b03) (w 0x27ba0f7c49703de 0x190232bc09d0136 0x264432b85990d06 0x7bc3e9809d0136)))) (q (q (q (w 0x1f1427c89ae8b33 0x27404c84870a4a 0x195424b87cb12f2 0x15ec2c045998b32) (w 0x300c2cc87bd0916 0x27404b80670f82 0x124c24b81ef0fa6 0x122e265866083df)) (q (w 0x1ed224bc12f0f71 0x3f43da45818552 0x167c5f686628b33 0x18f232ac64d0b66) (w 0x1f3c32a86578a2e 0x1f4c33d85ed0bf2 0x27404d87cb06f6 0x16ec2a6465589f2))) (q (q (w 0x1b4e3e7828b0d1b 0x195629386550a6e 0xa22369c5270da5 0x1f1a4a4c2e5149a) (w 0x37c25f87c117ee 0x1e403e80bf0162 0x25ae32a864b00f6 0x15fc1c989990c75)) (q (w 0x23043e985b30f7a 0x26c04b88e70a9a 0x227a4c8c527013a 0x2fe43e349998c96) (w 0xa7416b82f91332 0x1f44c8818f135b 0x1ec03c806500c6 0x25ac32a865d0c9a))))) (q (q (q (q (w 0x271c0d389ac938f 0x1f403387c11806 0x1ec03c806500c6 0x25ac32a865d0c9a) (w 0x14fc37585370f96 0x12445fd49ad8a7a 0x25ac4d68463138f 0x14fc375864b00ce)) (q (w 0x18ea4b5c6d30a7a 0x6643e987ad12be 0x153c1c785b30b8a 0x19c1938bfb0a96) (w 0x149c04e809b012e 0x257e36985370f96 0x11a24d6c35312f9 0x26b621689ad09f6))) (q (q (w 0x14f429b864b1781 0x27be267866093c3 0x1f1c4f089ad0f89 0x118c05880af1282) (w 0x14f437586550c96 0x6ac4af85370f96 0x2bac03286d30a7e 0x1f403d807912d6)) (q (w 0x13542698b82935b 0x1ccc010897f08ae 0x2786212876d011a 0x149c2a5888b0a9d) (w 0x264456487ac9117 0x222c19b8331032a 0x10943b6808d0e66 0x33457689e1019e)))) (q (q (q (w 0x28ca445caed13c2 0x3d6325848d01ea 0x2fdc3e389990f71 0x1f1407a87a9019a) (w 0x26b43e08bc91116 0x25ac57581ab12be 0x14f43e586eb013e 0x1f436985370a7e)) (q (w 0x195403d807900ca 0x195629f889881eb 0x3d2369c12f05a5 0x26440d3488b93da) (w 0x198416b8549053a 0x195432680650cca 0x25443d88455017e 0x1ef4601849f0f52))) (q (q (w 0x1f2c0338453066e 0x222c3e084c7084a 0x3d607a85130276 0x19b232ac9e70fa5) (w 0x17542af488b8a2e 0x7bc24885831133 0x192c231845d0a6e 0x257e07a87d913ae)) (q (w 0x1ed40f882c30549 0x1f141a9855b035e 0x25c248847d0f7a 0x2bc32685270136) (w 0x1bac06f81ab01b6 0x1f2c032853f0a7a 0x275c231845d0a6e 0x7bc32580f50fb2)))))))) (q (q (q (q (q (q (q (w 0x36e03389c712be 0x7340e881eb0545 0x154c326807b0312 0x7bc326858083df) (w 0xdde18f837683df 0x16cc2ea828b117d 0x1f644eb86810cda 0x2d425f445d81ea)) (q (w 0x247429e86eb0f8e 0x11743e986ad0a7e 0x7bc075846b09f2 0x25c03d80790726) (w 0x1f644eb864b013a 0x10940338c0301ea 0xddc06d87c10f8a 0x1b7204bc07d0aa6))) (q (q (w 0x267422b8381028e 0x251419b83530442 0x231c04b87bd1182 0x23439987c5084a) (w 0x36c3e085270eda 0xdc20f7c485012f 0x1664375431f863e 0x11ec145853f0a7a)) (q (w 0x7bc3de88c1063e 0x1f04325852700fa 0x13e404b855301b6 0x2cfc066890c83df) (w 0xa6c0578752863f 0x19b4340865486e3 0x12143de89450b66 0x3d43ec89d70a4e)))) (q (q (q (w 0x36c3e081ef012e 0x16d42af87d2812f 0x3d43ec89d70b66 0x25c3e585370f9e) (w 0x14dc14585270a9a 0x255204bc0970f96 0x251206dc67b17c2 0x21f445d88930b92)) (q (w 0x17dc06580c30992 0x109c33d845708a6 0xcdc3b6808d0e66 0x7be10586ea81eb) (w 0x9bc07a8a290f8d 0x1ec03c807d0f72 0x1ea43de87c1012e 0x3d6244848508fa))) (q (q (w 0xd7413c80090d4d 0x1bf415182c30c92 0x1dc2b681c11176 0x17dc3e5887d0d66) (w 0xd2433d85ed0be6 0x269423480eb01da 0xde424887c1084a 0x25c3b6808d0e66)) (q (w 0x1ea43dc826f0ca6 0x9944d1899686ef 0x99613780970ca2 0x128c13288ff0f95) (w 0x1f3c32983770f7a 0x9963dc87c5132a 0x115c35d8ae701dd 0x10944d283370d56))))) (q (q (q (q (w 0x12543de87c1119e 0x1f141328107093e 0x1f4c3b6808d01ea 0x45c08140f58f6a) (w 0x45e4cb843f0542 0x996375836f12b5 0xe543e581170979 0x16442c98a370a62)) (q (w 0x4bc16681f9041e 0x19448087b913c6 0x1963e7807b00f2 0x162208bc9d70ce9) (w 0x7ae2b6856503d6 0xc121bbc9d70cd9 0x3b4562438184a2 0x19ec2fb887d1176))) (q (q (w 0x23439985290622 0x1094234846b0eda 0x1a6402581128623 0x6540cc868b0286) (w 0x115c14480210662 0x1ea407680cd12a6 0x23439987bd093e 0x1f4a22ec4250eda)) (q (w 0x1544188828b0baa 0x16cc22e8337128a 0x11ac33882d706ee 0x2644eb852509f2) (w 0x21f2188c425013a 0x175434587d3119e 0x234399828b0326 0x2d945a88b0f0eda)))) (q (q (q (w 0x125424887a90f7a 0x16cc27c83110f82 0x149433882d706ee 0x22cc04e809913ae) (w 0x2fa2145c9d70ce2 0x1f043de8b93019a 0x122423e84850f52 0x25c14587c508e6)) (q (w 0x27404c89d70a4a 0x21f2145c3770b66 0x23439980c71176 0xec425e43118eda) (w 0xa74327898706ef 0x63c18884738f62 0x25145c98551017e 0xc4635687bd066e))) (q (q (w 0x11ce05f80cd08e5 0x9ec22ec45d12dd 0x2bac4b38263032a 0x1eb43da82ab0b03) (w 0xce41988547005e 0x63c239845708aa 0x1ab43b6808d0e66 0x127c3d48379084a)) (q (w 0x1f1c2d9866b0622 0x1e403d807d09f6 0x3d427c87d309fe 0x19fc3ea89d70d02) (w 0x6bc1c5402f8516 0x268412885ed03be 0x1f4c04b82ab0f5a 0x77c4da8aea83bf)))))) (q (q (q (q (q (w 0x22fc32287cb0f6a 0x127c3d4802f0a9a 0x1f1c2d9866b0622 0x1e403d807d09f6) (w 0x3d427c87d309fe 0x19fc3ea89d70d02 0x111c074402f8516 0x18c13382990ca2)) (q (w 0x2ea44da41df812e 0x77c57580cd0717 0x1ec03c807d0c8a 0x6520efc7a90896) (w 0x25b42c0445d88ba 0x1ccc2a5854d031e 0xde4225876d011a 0x19ac188849f0f52))) (q (q (w 0x1f427d87c70b66 0x1f4c27f807900f6 0x275c34080f509f2 0xbc145867f0faa) (w 0x11cc0ef87b488e7 0x19ac188849f005e 0x1f1c3e984ff0b66 0x1e403d807d09f6)) (q (w 0x1f5434080f509f2 0x109414589d70cfe 0xde422e8288805f 0x128c5a880cd063e) (w 0x1db404687330f52 0x2bac16b844b08ca 0xbc08b87b905da 0x19fc03e807b00f2)))) (q (q (q (w 0x3bc5aa41df8516 0x1aac22b86bb018e 0x1ef419b8b5f10fa 0x2bac0ef8107093e) (w 0xbc08b87b905da 0x1db40468733084a 0x1e403d807d09fe 0x19fc3ea868101ea)) (q (w 0x261c328402f8516 0xec41a0846315ea 0x25042488439097a 0x1ab401787c1092a) (w 0x1f403384fb0f8e 0x1f4c04b807b00f2 0x1f5434080f509f2 0xbe4eb828b0cfe))) (q (q (w 0xa744c382670201 0x3340c787cb0f62 0x2e4c2a88529017e 0x1e42d9866b128a) (w 0x22ca080c3370f52 0x40408b82d7063e 0x1ef423e87c1066e 0x1f1424487a9090a)) (q (w 0x1f5407a84f9005e 0xbe14586810cfe 0x3d61f283f30c39 0x220c19984d50651) (w 0x1ccc16e831f128e 0x7ba080c76d011a 0x87c4bb41178762 0x1544296852f09a6))))) (q (q (q (q (w 0x25145c986630cc2 0x25dc22b41df866e 0x7be321852d0a5e 0xa2e0b984970dd5) (w 0x1b3c6158ab1033a 0x32c03086a50e1a 0x1a3a188c08d0e66 0x10a421586a10516)) (q (w 0xc444ed845709aa 0x10fc25f84bd0762 0x17143b6808d0e66 0x173c2e885bb0f9e) (w 0x144c24287bd066e 0xa2e01787d90f8a 0xa2c3e384cb1621 0x174408081ef1182))) (q (q (w 0x1ef419b81df0b9e 0x1ec03c807d090a 0x4063e2802f0fb2 0x109c22a8a810cf5) (w 0x13e428187c70996 0x1ec03c807d0202 0xbc3ec876d011a 0x2772080c7a90f8a)) (q (w 0x11448d41df805e 0x23456e887c83df 0x27543e5428b8eda 0xf2411188930516) (w 0x32c22986650cc2 0x1f4c34184a308aa 0x112c046873303be 0x1ea4232802f0fb2)))) (q (q (q (w 0x227a0efc101084a 0xfcc56f4311888e 0x1ccc57988928653 0x77c26984d5011a) (w 0x77e4b2802f0fb2 0x77a1f9c2df1635 0x77e080842511ca 0xb5222ec4450ca1)) (q (w 0xb52239c2690302 0x144e2b48497830a 0xdbc239829b0cb2 0x111425b80e90dd6) (w 0x18c1348651088e 0x1f403c8511012e 0x1eb2031c4650f72 0x3343da89350f42))) (q (q (w 0x112c03d806315d6 0x26f43e5807d00f2 0x14943d487bd09f2 0x27404c8979093a) (w 0x1b72031c10103be 0x2f64239c4d509a6 0x1db4046873312a6 0x109401787d911ca)) (q (w 0x19222c0c7a90202 0xd74004852d0d4e 0x3b435580770df6 0x19ec23584690be6) (w 0x164e1bc876d011a 0x172c17088930515 0x4ec33086650f96 0x164c27c8525098e))))))) (q (q (q (q (q (w 0x128c472858107e6 0x264046873300c6 0x1ea4232844b013a 0x1f6408081df084a) (w 0x1a43244063805e 0x190431e89c10bda 0x198409d85b30f96 0x234399845508a6)) (q (w 0x131c3b6809d0136 0x1f4c212802f0fb2 0x11944bc84a300c6 0x1a622581df0202) (w 0x1ef43d68bab0f95 0x1ea424e857d0ade 0x3b4353413b8202 0x26e4235819100ee))) (q (q (w 0x1eb432488e50a9a 0x15c44e0857f0f96 0x18fc2d9813b0946 0x13e433d85ed0c7a) (w 0x18c3e980690a4a 0x27404d8099011a 0x1ea4232844b0eda 0x18e0ef8101084a)) (q (w 0x134c034c33308a5 0x198c10e83048137 0x1b1c4aa816b05be 0x1f64083808d0e66) (w 0x2343548063005e 0x1f1421288e50eda 0x1992080c0630912 0x77e170813b89aa)))) (q (q (q (w 0x10940ef809b0201 0x122424f87c50f7a 0x18e01787d900c6 0x40603189ed0f81) (w 0x26408085110a49 0x11f403c807d013a 0x1ee204cc0630f82 0x10e404b87b50b46)) (q (w 0x26604c80630f82 0x16aa04ec0190261 0x22dc375421d8c2a 0x10e421e843b0766) (w 0x1ed2033c07d00ce 0x4bc4a0428b84de 0x25c14586508667 0x18c3e085ed00ce))) (q (q (w 0x10f421d826480cf 0xa2c3e587b50ca2 0xde404b807d0bf2 0x11f403387cf0bda) (w 0xb32033c0630f82 0x198c16b8065022e 0x12f401787d90f6a 0x26428b83330872)) (q (w 0x19603187c10202 0x224c2e081170f9d 0xb5c17082df059a 0x94a04bc08d0e66) (w 0x2da40a381431262 0x19941e584d700b6 0x12f41998065012e 0x1f1c37386df0872))))) (q (q (w 0x13fc27d89650d52 0x145c3d4867b0516 0x1ec03c807d092a 0x18c3e0876d011a) (w 0x18643ec80670202 0x26401786530d0a 0xbe03187c112c2 0x1f0401784930fa9)) (w 0x1f044be87b900c6 0x1754336402f80c6 0x196165865080c7 0x33c5c912a9))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,19949194714727321077596164),(6,77380587629354282248609936),(7,968375087236792479),(8,382846104058011673),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(16,3557056532),(21,17115392661866711454090151683187326980),(22,1541626550355567458638367574507524),(23,145),(24,62129588363351),(25,106663500726279),(30,92369178460297),(31,106663500767378),(32,106663836401810),(33,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,88521290514584),(40,109961364504713),(48,15089778950057228369924),(49,1153060609002922204),(50,1017928977057407131),(51,117269973957713831009583108),(52,414377900465823817),(53,47834259382294),(54,1062978720179380399),(58,112161730035856),(59,222656339247110),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,8892371085556134215816),(77,562996688169050185),(78,837759151493054619),(91,1004420378809008279),(93,128658296758419),(98,46732801187859),(100,562979092895604761),(104,10182836931263069331474),(105,1703910586891928834940339568640004),(106,10182981059645553156114),(109,264947580967935595595710906372),(115,810733705035423890),(116,954848893111279762),(119,152833727062034),(120,152837887811602),(122,62129655504975),(129,963857191877664914),(130,963870386017198226),(157,68725181480989),(158,232760233473665074037199601670),(181,158331889221656),(184,97318457409704),(202,1724175668055445663579429754945540),(206,10773132750418941878306),(211,94569275629730),(212,98967322140834),(213,98967590576290),(214,98967590600869),(217,161630893957154),(218,161635054706722),(229,819750800968704162),(230,1035923583082487970),(231,1035927981128999074),(232,1035927981531652258),(235,75262569062031781549850772),(238,1677910021),(239,8389304349),(245,614090803816416128958354473145),(247,508946892819038233),(256,1071986469458256035),(266,163830521225250),(270,594282554151345461889311555754),(293,3020234790),(297,1369155862660481064),(301,1080978823360118984),(302,131953275027628),(328,58830785101894),(330,8338802108714667876463),(392,999920078253678739),(399,382843355748802585),(400,70730351792736862132076698),(404,61028734484559),(406,11207548969),(413,11953868503918762827842),(416,112163609419970),(417,116561655931074),(418,116561924366530),(419,116561924391109),(429,12027664488512367419458),(430,12027736546106405347394),(431,12027736550504854519879),(432,12027736550504854511682),(435,4899495972),(439,963883583378350274),(440,64079857656643871470452887),(441,1035945575462789314),(442,1035945575865450695),(443,8670969634721743126723),(445,8389533799),(446,59380808982569),(448,62126433837088),(453,29924050351278912555917332),(505,8389533741),(509,9445818463007429746864),(519,1513254010252525640),(520,1513271052884099148),(528,121510263562434),(537,14647124667723489001476),(538,1067474620406661264),(551,1765463286167502854),(558,124259512377522),(569,309513120482948906344981250052),(570,58829576937508),(572,7382720599),(581,68726725238869),(587,842270998061670554),(640,3505286745255512768518),(649,574474002033319329247253520538),(682,4095641106808025268263),(687,139104396083420),(710,963855542610223250),(721,124258908332215),(753,138554573168874),(754,71939757254701411453976720),(759,508966138702258217),(811,8892402629996657115312),(819,68727060791356),(827,139104395952237),(835,70730351788226115544768659),(836,140754468692156),(837,14499438098204019703812),(838,68726658187300),(839,14647012050793696116740),(840,2877872240926543446022),(841,14794631044877875544068),(842,11031558322930829582402),(845,3252489),(846,1044962120432017571),(847,463918595878494230),(848,14610163604140780027908),(849,220457315991558),(850,14942204997467551956996),(852,213860246224902),(853,217708536922118),(855,1787957642791239698),(856,1769943244281757714),(857,224855362502662),(858,3252501),(863,3186971),(864,981902380739748003),(869,3219749),(870,3252517),(872,139104396083413),(873,8080520683831013228691),(875,3186987),(876,3219755),(878,23576857585758250599497732),(882,3219787),(883,3219805),(884,106663500726289),(887,851282594758877330),(888,463920795237367881),(889,3219781),(890,3252549),(892,3187015),(893,3252551),(895,3187019),(896,106665111470226),(897,12212041833064035303428),(901,130305551278274),(904,873790697559441448),(907,1035934577795940454),(908,382851053202612249),(912,2515296122368746694291070814126084),(913,3187055),(914,927837191354384408),(916,873797294629208116),(917,900826588974825544),(918,1053948976305422442),(919,9335119983614021296272),(920,1135013769598091388),(922,1139541013624488080),(923,106664843034770),(925,71939757254702510428618896),(927,8892402629997260054577),(929,1067464723593920656),(931,1139543212781961360),(933,1067481769379725456),(935,9445872508950462038160),(937,64079857656643871470452882),(939,1085497818096042128),(941,954869784503271508),(943,139103053381776),(945,1139532216055201936),(947,8781690634857503539346),(949,963876983758012502),(951,59380540481577),(952,1071985919098699949),(954,71032730817084561135534275),(956,6789217068525479542932),(958,76171182144862937689981130),(960,72846562340430664325890192),(962,923340188796805266),(964,968375087236792467),(966,124259109609619),(968,1071984270166769859),(970,1004420374849577106),(972,129206912049330),(974,129206710608035),(976,382846104058011668),(978,131957099831405),(1084,8560329690579088072873),(1085,1071986469458452675),(1086,215509513666566),(1087,23576488605835282576621572),(1088,68312389428000567644946627),(1089,8389492789),(1090,8389533749),(1091,71939757254701411453919376),(1092,596759038692807993911825105040),(1093,139104060432604),(1094,1062978719374139562),(1095,14351864145614343290884),(1096,7600842276523591581840),(1097,14499483139698522718212),(1098,100616455241779),(1099,571993285255278369058466283664),(1100,139104396075228),(1101,77380587507757642468180112),(1102,129208120131762),(1104,846779546028318874),(1105,8191345281054270775475),(1106,140754468577483),(1107,8744747603266966757530),(1108,8338730055519884828711),(1109,9445872505650249171088),(1110,60480320782378),(1111,8389484597),(1112,68726859587658),(1114,62129789820970),(1115,1071985917487964323),(1116,2711877),(1117,1769969080590188548),(1118,7584178212),(1119,7248601124),(1120,53881774612516),(1121,1121496924677259414),(1122,6107602949),(1123,463924643528065103),(1124,3557179397),(1125,216055914127378),(1126,12013289554),(1128,3252519),(1129,6912770084),(1130,495452590436900937),(1131,122060489269402),(1132,1121499123834757270),(1133,136901480063126),(1134,391859901389250585),(1135,9445818464107209810096),(1136,5839167493),(1137,139100771754138),(1138,5839142991),(1139,68727060881444),(1140,3219739),(1141,103366643851418),(1142,7600842271575050961040),(1143,663631),(1144,77380144830929271837483184),(1145,8892389116449197318345),(1146,8781695141208057634985),(1147,7584145446),(1148,6912786470),(1149,7382818886),(1150,7584145478),(1151,62129319895113),(1153,843781),(1154,6912983119),(1155,986391134678106259),(1156,8389533788),(1157,56630956449865),(1159,1884165),(1160,8781713157803040268458),(1161,14227791877),(1162,495452590436966473),(1163,495454789795766345),(1164,8707854108522142318788),(1166,6107619350),(1167,14361993221),(1168,8855310942778535420007),(1169,1153058409375244441),(1170,128651249950725),(1171,1957982),(1172,77380144857964063808151721),(1173,8228216226463064801424),(1174,50583239729188),(1175,8781695141208057831625),(1176,328785314934104084),(1177,77380144830941916288123055),(1179,16710811720),(1180,1139522868595826832),(1181,1085495069048692899),(1182,70126220762173494508462216),(1183,77380587467212599424671888),(1184,999920078253891738),(1185,14228742341),(1186,59380205264969),(1187,8389361717),(1188,68723033800733),(1189,8389484636),(1190,463922444504809545),(1191,563008783870763081),(1192,414377900465627161),(1193,414379000178581529),(1194,14315015698961427202052),(1195,1040432131183288470),(1196,62129588314185),(1197,8781690634857772146851),(1198,91816603738210),(1201,7181492262),(1203,53881908928562),(1204,817073675336435017756311044138),(1207,29139004497942),(1208,62129588420676),(1209,7584178244),(1210,115462345613490),(1213,8389484604),(1215,50583374045204),(1216,1153058409375244457),(1217,1724210337328127398455371941068804),(1218,7181344845),(1220,990912328639266911),(1221,117571246064808974679588868),(1222,47833655304200),(1223,59380205199433),(1225,8080624266071344644251),(1226,7584178270),(1227,127005875265686),(1229,115460667646115),(1230,50583374045252),(1231,50583239802953),(1232,62129789829161),(1234,51682885672982),(1235,29140413915156),(1236,32988905938964),(1237,12684599388),(1239,463922444504834121),(1240,128658297348243),(1241,1071986469458731210),(1242,382835108740366361),(1243,15905603652),(1244,59380540547113),(1245,101167352037399),(1246,7584145502),(1247,60480052453449),(1249,68727060881476),(1250,68727060914268),(1252,124258908299445),(1253,155032951627794),(1254,50583642480713),(1255,2988701340650118127652),(1256,1062978719843958895),(1257,8781695141208057520291),(1260,46734613487686),(1263,50583374045257),(1266,837767947586076827),(1268,8670992143371883397274),(1269,68727060938832),(1271,68726725238861),(1272,62129655382057),(1273,2877800174535338754054),(1274,100617260679191),(1275,9335137999112042094736),(1276,128656686538949),(1277,77380587629354282248519824),(1278,15705358435),(1279,999920078253908122),(1280,1153058409979224233),(1281,59380540809289),(1282,51682885541955),(1283,112712626946228),(1284,423386199232225359),(1285,279798025736104218375938424836),(1286,64080853794336300875415704),(1287,596758434119163686108693807280),(1288,103366643867818),(1289,463922444504735766),(1290,851279295821291666),(1291,128657827389637),(1292,131957302050973),(1293,508965588677877833),(1294,1040432681274720425),(1295,17946281866072934246460477604347641860),(1296,7382818854),(1297,981901272838471763),(1298,1080980467190964308),(1299,68727060938800),(1300,124259512541362),(1301,103366643851434),(1302,1826926),(1303,1058449279075893411),(1304,7181492318),(1306,846779546229645477),(1307,103366643736739),(1308,1053958868621434964),(1309,9445818464106941358256),(1310,116011094728858),(1311,7248437316),(1312,51683154124870),(1313,6107619398),(1314,562979093835128857),(1315,1071985919434211494),(1316,68725651185693),(1317,1067481766225600674),(1319,1058449279075893421),(1320,116010826260646),(1321,963886874597425235),(1322,1004406083547447455),(1323,981901273375367252),(1324,1062978720179642575),(1325,1135019818724262044),(1326,1040434330609311913),(1327,7248633924),(1328,8633950013894020661316),(1329,68726658187332),(1330,1053968765031374916),(1331,1004404981955256466),(1332,4169450608248899780682),(1333,8338932739496235008195),(1334,8892402627248079315142),(1335,990912328840634522),(1336,8043739782374401204373),(1337,8781690634857772081315),(1338,8818561578617231671459),(1339,328789163828871193),(1340,59930027982901),(1341,128655075287149),(1342,14942547288632491999256),(1343,51683154124822),(1345,126458199302230),(1346,126458065084500),(1347,50583239802957),(1348,58830784667689),(1349,1153058409375260825),(1350,510089935508051612032952303656),(1351,101167352135703),(1352,124806919282838),(1353,1076477972109123778),(1354,58830784970802),(1355,62129789599785),(1356,1324114368761503752),(1357,968375087236792473),(1358,2089281327771039405295158857613316),(1359,69516998114954769623908356),(1360,14351949740946371952644),(1361,382851601616224292),(1362,1085496718383702214),(1363,50033483989069),(1364,12175328524639866028107),(1365,884741),(1366,59378191736873),(1367,60480320806954),(1368,360328106927792153),(1369,113261912899742),(1370,46732801359901),(1371,128657222557782),(1372,59379332751396),(1373,14160773170),(1374,50583239565331),(1375,8389492781),(1376,2751758353),(1377,46734747705364),(1379,68726054035529),(1381,837765199746654375),(1382,14499523693536048365572),(1383,3557138452),(1384,46734143701000),(1385,382823562458898440),(1386,1080992565509873716),(1387,1080990366486618164),(1388,128654940856372),(1389,8892402627248079167657),(1390,6912925775),(1392,77380144862470413154484384),(1393,51682885197843),(1394,204805),(1395,51682885148691),(1396,230284051237417362433687814148),(1397,927840490963058740),(1398,8389042221),(1399,68726389317673),(1400,900763910636969992),(1401,1024045),(1402,98966449619093),(1403,3557105671),(1404,8781690634857772146863),(1405,990912328639266975),(1406,328801260268757017),(1407,423388398255448090),(1408,129206710583459),(1409,129206710624419),(1410,124259512279187),(1411,51682885673030),(1412,563012083210625065),(1413,8781695141208057569449),(1414,990909030104334357),(1415,51682885574723),(1416,50583642480708),(1417,463918595744276548),(1418,66498779337643690846019736),(1419,13624737989),(1420,60480052076579),(1422,495452590168531014),(1423,101553901260615070033190937),(1424,200569863221943472370722406404),(1425,5839142919),(1426,140754468643004),(1427,3557105681),(1428,7584202769),(1429,52232507220041),(1430,77380587575319883282817168),(1431,1747441190875791432),(1432,128658296414302),(1433,62129588052009),(1434,117661368910023),(1435,382846105198862361),(1436,1067457028019355804),(1437,954855485818429480),(1438,382835107062530056),(1439,382838957232504857),(1440,121510330073178),(1441,139104395952316),(1442,423388948615307290),(1443,7382720591),(1444,13422329873),(1445,8892389116999288766630),(1446,6912958543),(1447,9445872508950931792016),(1448,32988905807891),(1449,9187518980837935972488),(1451,1765463285496414214),(1452,1053969321632612458),(1453,28714792440726411429412868),(1454,1121496924677357734),(1455,5503361059),(1456,11953868503369007013954),(1457,54429852540964),(1458,59377654865956),(1459,37782916724511538575179780),(1461,163830185680935),(1462,102816283992218),(1463,382851052867067929),(1464,1153060609002528912),(1465,72846303995931744576028870),(1466,255044061059598023755265261572),(1467,255041944848955745564534816772),(1468,138554371817629),(1469,7859159753297432559769),(1470,59380808982573),(1471,106665178742963),(1472,8855310942778535420013),(1474,1724175665335251888982071854546948),(1475,14124447072712326717601454937149063172),(1476,71636381912510701283606672),(1477,75264229494198190269325506),(1478,616566079173800140566827647142),(1479,391859901724794905),(1480,918838240383246480),(1481,59379332751380),(1482,62129655570480),(1483,62125158744100),(1484,8892402629997261037744),(1485,1751954682080706564),(1486,596757225156504625426975752354),(1487,118478862735219878479077401),(1488,7527113856371033145488),(1489,59380205002793),(1490,563000536661114930),(1491,3431477241615011430436),(1492,445903097857089556),(1494,8781713157805590405295),(1495,106664641708178),(1496,3557179437),(1497,8707921672961711890595),(1498,7584014415),(1499,47834460561437),(1500,47834460725325),(1501,954870333856481429),(1502,50583642480660),(1503,508967238213845066),(1505,7181320242),(1506,12175256455500821782597),(1507,68726725189709),(1508,8389304397),(1509,139100771754154),(1510,1153058409979240617),(1511,8781713157805590503619),(1512,37386952409108),(1513,990912328840544404),(1514,1139531116543770772),(1515,124258908332213),(1517,155033018785813),(1518,68726725124165),(1519,68724644552745),(1520,1751961285123244038),(1521,589329282504743889796995547298),(1522,7584178218),(1523,139104932823228),(1525,235230068332643761912354488324),(1527,47834259382345),(1528,495452590437032015),(1529,1058448728716075162),(1530,130307363242181),(1531,68725584338964),(1532,68725584339004),(1533,124808261599429),(1534,71939794188741749480177819),(1535,8117553796212875288723),(1536,9334894773945100435604),(1537,124808798503109),(1539,12396716462477425541128),(1540,32988905922595),(1541,103907405889556),(1542,69519986937908557700677782),(1543,53881573122067),(1545,963866537726501010),(1546,584378731273521082861757259978),(1548,47834460635158),(1549,139104932954332),(1550,136905372795064),(1551,8892393622247847977167),(1554,828762948696236119),(1558,101167352135719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2422355,get4 s2422355 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2422355 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153416b818f052d 0x1e62dd852b12f6 0x40a03dc26716b9 0x28fc229407d856a) (w 0x25e00d80e6811b 0x153204cc5290a95 0xc12080c52f02ea 0x6e4150411784a6)) (q (w 0xa2e10585aa84cb 0x69a199c2ed0ce9 0x61c0e8446b8302 0x61e0c381ca83a3) (w 0xa8a2c0c01b0261 0x39a2c9c26706e2 0x5444840e78032 0x5c00a87668b33))) (q (q (w 0x163232ac02f0026 0x24bc32a458d816a 0x1ab64cf881e8d4f 0x5400980170e2d) (w 0x14dc5ac46bb805e 0x1b3e1208aca8d8f 0x2eca375c30b16c1 0x14ec53947338a7e)) (q (w 0x1ea601d8b568edb 0xa42227c095089d 0x14ac5df42918a62 0x1ec63ae8a9e8f5b) (w 0x2dda3dac0391539 0x9c0ca47b98076 0xb6013802c832b 0x18423dec095143d)))) (q (q (q (w 0x1d2307c60f0112 0x1e22308c02f029a 0x16fc5be478984e6 0x1f162c58a648f83) (w 0x9142ccc02f0b31 0x5c00987308f8f 0x7323e5c02f002a 0x1f3e15982d5030a)) (q (w 0x23b23e9c1bd0541 0x4c23eac02f0026 0x171441d47d9816a 0x227e0cc87f69123) (w 0x298a459c3d10769 0xe5445848cf8a56 0x24060e4856691db 0x1642486c1bb03e5))) (q (q (w 0x2b408f491b83f2 0x24be1128170815b 0x18da49ac37b1031 0x12ba4afc5b30816) (w 0x17e440b496197b6 0x52410f86dc92cb 0x16ec4a5854d158e 0x13a4b5c52b12f6)) (q (w 0x105c5b9415182a2 0x57c3ec496d86da 0x741d6820e8fb3 0xff418d83b292ef) (w 0xbc596866c92f3 0x4c00b870092fb 0x1de2380c02f002a 0x6446182af015e))))) (q (q (q (q (w 0x12441a048c384e6 0x5c546498788c6 0x18945704991805e 0xbc39a85aa8c4b) (w 0x8dc11a829e9333 0x26b60178b909347 0x19bc4e0c2350539 0x2a6a4e3c02f1272)) (q (w 0x8cc0d549d58562 0x1a36295868c93af 0xbc27484e500e9 0x54021856a89d3) (w 0xbc2cc8013002e 0x181c1b2856a93b7 0x88c14149dd8ae2 0x1cba4f0c19b117e))) (q (q (w 0xbc39a472f805e 0x1cee017873a8e6b 0x14203ac02f00e9 0xbc01e4051805e) (w 0x1d0e0178742807b 0x1d2a3a3c02f0e8d 0xbc3a7474b805e 0x278e01789f68e9f)) (q (w 0x17923abc02f0ead 0xbc3af45e5805e 0x1d8e01787628ebf 0x4a00bc02f002d) (w 0xbc00a4013805e 0x1e060178780802b 0x2222443c02f110d 0xbc44b4889805e)))) (q (q (q (w 0x279e01789fa912f 0x22aa44dc02f1135 0xbc49548ab805e 0x24e601789389257) (w 0x3249fc02f127d 0xbc5a7400d805e 0x27de0178b7093db 0x2e224fdc02f1741)) (q (w 0xbc21a4a1f805e 0x90c3018990805f 0x1c4221ac5a90b5e 0x10d621a853d0a7e) (w 0x28ce30186050025 0x27da51fc1ff0599 0x293643089f78d02 0x22d42c8885f0b76))) (q (q (w 0x82c42e852b03f2 0x10dc21e843b0ed6 0x23ac538829c94c7 0x25ec0cc82d71022) (w 0x10e40c0864f0d1a 0xdbc04385730ffa 0x17c442f85670ae2 0x21742fc885b0ada)) (q (w 0x10ec3b581850416 0x192c2f68437087a 0x298c2f8885f149a 0x10ec3b5820b10ba) (w 0x1aa2526c437087a 0x25542f6867b09fa 0x17442e784d10b56 0x198c332885d0b66)))))) (q (q (q (q (q (w 0x1f0c3c7875512f6 0x298c16b82cc94c7 0x193c32589f710c2 0x10dc21c8859149a) (w 0x299632782cc94c7 0x1cbc11b83d30bd5 0x29c632588b70b56 0x187c43e86d90429)) (q (w 0x26542f8859109fa 0x208a539c52b0b6a 0x2140af8615132e 0xb540a78133010e) (w 0x2994539885d14e2 0x193c5268a6310be 0x10e442c87c30f1e 0x10f421d876b02e6))) (q (q (w 0xbbc03a4a4d886e 0x20ca532c2f114c7 0x52526c437149a 0x2a4c2b44207840e) (w 0x177c49c4a718ace 0xa5a539c6710cda 0x16d442e4a818342 0x19b427a8938951b)) (q (w 0x6e40204a938cde 0x99c50f4a9d94a2 0xbbc5274a1f8556 0x49c1d48074949f) (w 0x10e44a08a9f897a 0x2a7e54f84be958b 0xa92564c4cb095d 0x69c14f4acb8382)))) (q (q (q (w 0xfde1fb836e95bf 0x2b862b381c90d4d 0x43a58dc04503c1 0x1bc0d34b2d808a) (w 0x1d4e3a980e9169f 0x2d5629d8539007d 0x7d40f9822d04b9 0x976183839c83e7)) (q (w 0x2d5e0e4889708f5 0x5c00980150ed5 0x2d760a9804e96b3 0x2d8613382ab1439) (w 0x1a8248dc91b0599 0x8c40b846cd8d9a 0x1f525b4c63f0c6e 0x2b4a5b8c60d0c16))) (q (q (w 0xd8c43c4ad382d2 0x1b8c08b48798af2 0x9cc1388bae96e7 0x2dde07982c284e7) (w 0x2df629d85390e6d 0x2162486c1a11219 0x2e0e4ce8453084e 0x2e2623180bf0509)) (q (w 0x10e453789f90985 0x2e461348c0094df 0xbce17985e10cdd 0xb521bbc44506ed) (w 0xea43c04ba184ee 0x554169478180ea 0xf0c5744bab824e 0x17c43638716975f))))) (q (q (q (q (w 0x1d214ac2950be6 0x299433a4bb385e2 0x217c4b9885c977f 0x21dc4b988749783) (w 0x2f6e295854e97b3 0xa5c14e82b701d1 0x2fb628284bc97d3 0x1942600c8bd10e9)) (q (w 0xdf440c4c058a76 0x21221bec873100a 0x153a608c86f06a6 0x6644014c178332) (w 0x30862a787c5102e 0x10944184c2393fa 0x109442f4c279066 0x5340984c2990aa))) (q (q (w 0x30be1bd883a9857 0x1e9443a85b510ed 0x30ce102818c9863 0xbe261ac2751809) (w 0xd1a17cc07100e6 0x1e121c6c38d07aa 0x1e161a183470036 0x21da61bc7a50cc5)) (q (w 0x2024b8c87512e2 0x30aa61cc445088e 0x1bbc33a4c3b8162 0x111422380828ddf) (w 0x1cb44b9801e987b 0x2f8e2bb8be2987f 0x21c2620c2b70531 0x40a621c8750bf2)))) (q (q (q (w 0xc541b74c45816a 0x195e28a8656988f 0x20521c4c389188d 0x227c405496592ca) (w 0x311e133829a913f 0x31264fc83170105 0x2bf239ccae50e71 0x17cc41d4ae586a6)) (q (w 0x184c32a4c4b906e 0x217457287ec989b 0x2b96423880310da 0xffc5ffc44717fd) (w 0x312425e4c4f8026 0xe3c58b4c498622 0x314e21c8c51897a 0x31562bd85750c29))) (q (q (w 0x25c262bc9ad0539 0x267443049718cc2 0x30c44b84c5990ae 0x316e0e0856c92e3) (w 0x20262ec2ad188d 0xaac6234c5f831a 0x55c0ac829c98c3 0xa5c15680e898c7)) (q (w 0x10944304c65853a 0x138c03a4c6790ae 0x315e1348c5698d3 0x6a24b8c9fd12e1) (w 0x15fc1a04c6b84ea 0x31be4ce8bc098db 0x31bc42a897310a5 0x31c62bd834098df))))))) (q (q (q (q (q (q (w 0xd12635c26918d5 0x1022639c3d909ba 0x17e44394c758a0a 0x17c44364c7790de) (w 0x20e263bcc770be6 0x6645ed4c799296 0x4c6009813098f7 0x206a210c4e70841)) (q (w 0xf6425e4c7d8332 0x314263fcb170682 0x29ec52f4c8198e6 0x1f144384c839052) (w 0x321633d88390bf2 0x4c4643c1c90551 0x322626187d913ca 0x844645c927048d))) (q (q (w 0x4c400c8257037a 0x32242c384c314ce 0x14144fc850709f2 0x846641883c8263) (w 0xd0403880730262 0x4c66408c73064e 0x321619384f91909 0x4c664081310ae2)) (q (w 0x3226328855d0551 0xaac63081e7054d 0x20740f3cc890b0e 0x1f6450380b10172) (w 0x130c038867514ce 0x10846288b170682 0x2ec53341318262 0x58461d40bb8986)))) (q (q (q (w 0x4c61c7813098c3 0xa8401f81c30fa9 0xe3c1a14c8d8546 0x4c4648c439191f) (w 0x21c44a6884a8263 0x80403f4c9390c2 0x161c30089b2992b 0x318426149b3962e)) (q (w 0xe3c4d94c97897a 0x2ddc01f4c998262 0x1d25bbc2a90542 0x48e091812b192a) (w 0xea409185071281 0x95c32b412b95f6 0x6451985ad041a 0x31fc2618afb14ce))) (q (q (w 0x15fc0388073079e 0x31cc0988c9918da 0x9ac60241319922 0x4c41c785889467) (w 0xd042bc897094cf 0x19ea4b8c4c707b2 0x2ec25e4c7398ee 0xd0c4a180710af2)) (q (w 0x320c5ec40bb868a 0x32661bd882a992b 0x1a14292815d009d 0x27946448c949937) (w 0xd042c180710fb2 0x314c5378161071e 0x299c4b883270176 0x311205dc131064e))))) (q (q (q (q (w 0x6f415082a90562 0x2ee64880ba8fb3 0x1fc24b8c19f0319 0x218442b881b11ba) (w 0x544e1801e94cf 0x270e00987cb0d76 0x2482622c1b70319 0x4c3e586bb002a)) (q (w 0x16ac120856c9243 0xe2438085370c1a 0x2ec64085030a0a 0x16a412185ae8177) (w 0x314e1c785828713 0x320205dc1310176 0x2ee64880bb0a0e 0x3142098c2c10ef1))) (q (q (w 0x2ee05d84211116 0x1d9a210c0af007d 0x114a3b6c6550eda 0x672445c457028e) (w 0x324405d46cd8d9a 0x193c0e182a88177 0x2326464874098a3 0x1021c0c3811001)) (q (w 0x193c154859918a2 0x1f1c62f861498a3 0xebc5f64c5f8b56 0x32260a789e497db) (w 0x325613382ab052d 0x3052103c20718bd 0x5742924c15875e 0x18a43158524993b)))) (q (q (q (w 0x141c4a0812302ba 0x141c64e84c08c53 0x58c0af84c0993b 0x2d605a803e993f) (w 0xa72650c44718a1 0x17e441b4ca3817e 0x50c1824ca59072 0x32a62fc8914994f)) (q (w 0x202a655c2730ca1 0x2bec4f24cad85ba 0x3a24f2c64f0986 0xaee14e82970576) (w 0x311c32881830ef1 0xa82657c267055e 0x124c6474cb18392 0x1fc49040bb8176))) (q (q (w 0x40a490c0810106 0xe2430a4cb3993e 0x1ccc0418cb58b52 0x30ce6198014996f) (w 0x130261ccc39041d 0x20b265cc12d0a0e 0x1fc4e14cbb9906 0x18f265ec0810106)) (q (w 0x546198a75047a 0x33065188870997f 0x32fa661c1850ad9 0x32a265fc5050a2e) (w 0x218443a884b0a62 0x6ec6194ca990e2 0x3316134853b0342 0x6240c582571915)))))) (q (q (q (q (q (w 0x161c3288737002a 0x141427c8afb0b06 0x2ffc65981e718fe 0x9a423e8495162e) (w 0x10e405d838f08be 0x1b1c4e84c8b991e 0x7c4b9867b0e5a 0x21d24e8c589198a)) (q (w 0x32fc0c78c8317b6 0x15cc4d981310a76 0x14140f38c8b13a2 0xc9c24a847d1966) (w 0x2bec5ff833304d2 0x13e41a083d5162e 0xe3c05d845f18fe 0x323c2498c8f0872))) (q (q (w 0x26b451a8c5683cf 0x79c1ec846109d2 0x79e05d8269191e 0x21da1a0c20b05a9) (w 0x1fc62643d58be2 0x2ab2230c0810106 0x1cc400f87110b8a 0x31f440349d18e52)) (q (w 0x1c4463d872c946b 0x15d41a14c7b8e52 0x320e13a846098fb 0x14ec61981c50029) (w 0x1414645c2751867 0x2bec25e81ad187e 0x250c039857917fe 0x79c19383450686)))) (q (q (q (w 0x30fa1a1cc910176 0x101c2b64345864e 0x30d41a24c3f8806 0x2ec1a18a6f025e) (w 0xc9c63d43439922 0x15cc58b8bff186a 0x2ec0f383430ae2 0xc444e843439922)) (q (w 0x7c14a867a868b 0x274613b8650852b 0xd1414ac4f9052a 0x14dc64881e7064e) (w 0x249a1a2c3430176 0x2c5c63f85a909f2 0x14dc64883450af2 0xbbc33a43458686))) (q (q (w 0x324405d8a9f18f7 0x2ec1a28295191f 0xa561a185371922 0xd162b885731365) (w 0x544d9c12d05a9 0xd1414a82750416 0x2ec1a18a5900da 0xf3c0938074852b)) (q (w 0x1cb21a1c4bd097e 0x285c5ff87171462 0x324405d8c4909f2 0x141400a4345852a) (w 0x63252cc2cd040a 0x7b60dc82a103da 0x153a629c29518a5 0x32fe4fe8c21146a))))) (q (q (q (q (w 0x15fc0ff82cd05de 0x79c1938c7f0686 0x2ec1a282751922 0x32fa63fcc53052a) (w 0x32fe0f38295064e 0x285c261812705f5 0x79c05d8c9118fe 0x314c65f8c6d00e6)) (q (w 0x2bec1a2827514b2 0x324405d8c7f142e 0xd1662980bb13ee 0x1c44629c19911a5) (w 0x5263fc7290e2e 0x31fc29f888714ea 0x29d618888a30466 0x2444635862d0471))) (q (q (w 0xc9c2c28a75059a 0x4b425e83af052a 0x324454f8203097e 0x18b60f383450176) (w 0x8cc62f853f1241 0x80c09683111146 0x9d404089c294eb 0x18b46368a75059a)) (q (w 0xf3c1d7812d0406 0x12f425f8a9f191e 0x324405d83270622 0x2f2316c345052a) (w 0x9d41a0416382c6 0x130c16485ae8683 0xb1449385aa9387 0x317e49385a894eb)))) (q (q (q (w 0x9dc16280810439 0x1c5c4de801e843b 0xb140b18c4e858b 0x80c104807502aa) (w 0x305427c821d05aa 0x58e4e184b90682 0x12e4167827718fd 0x79c27c832718be)) (q (w 0xa5431683450176 0x10d460b8728858b 0xb3c52a85a7025e 0xb14293864d059a) (w 0xd1405d81e7064e 0x9d451742c58c5a 0x169e4938780886b 0x19343c0c2a90e6d))) (q (q (w 0x2ffc020803f0b4e 0x31b40388073079e 0xd1405d8435058a 0x313a162c62d09f2) (w 0x8242d28c7f0256 0x12e427c8a7505aa 0xc9c4e189431386 0x193425c89e88257)) (q (w 0x10401f87808b4b 0x4ac32685a517fe 0x1ccc25c83408257 0x32440f3812a8b4f) (w 0xd1431685a7052a 0x16b2095c2c50176 0xf3c26182c9124e 0x3244162812b18da)))))))) (q (q (q (q (q (q (q (w 0x2ec1a2862d09f2 0xb3c13b8cbc8257 0x169c19384b90cea 0xa5409580bb0c5a) (w 0x324460a8cb5068a 0xb1614a812b068a 0x169433a8bff1979 0x18b42d38327058a)) (q (w 0xa5409580bb068a 0x270c1e78162858b 0xb2430a85ac82c7 0x2ffc26180810106) (w 0x4ac16281630b4a 0x324405d862d0b4e 0x1ca2095c345052a 0x1c5c19381e718a6))) (q (q (w 0x2ffc2be87110ade 0x4ac05d857b162e 0xa5605d843502c7 0xb3c2ba82771241) (w 0x16ba162c4b9162e 0x130c490853700ca 0x4ac64882c517fe 0x19614a80bb086a)) (q (w 0x244414acc55162d 0x2a7c04080830406 0x19d40328311097a 0x4ac64880bb086a) (w 0x15d410e865080cb 0x32441ff85a5162e 0x87605d85a70256 0x270c162c5371241)))) (q (q (q (w 0x169c648821d17fe 0x169c0b180650176 0x58e0958c1b0176 0x20414a82c50b55) (w 0x8761e78c71075e 0x87429f8c33040d 0xf3c63883af0176 0x228c09682c90466)) (q (w 0x12f425f8a9f191e 0x2ec03281630622 0x1cda032c12b1922 0x15bc5ff85410b46) (w 0xb340c5865082c7 0x81e50b816304ea 0x1cc400f85b714c1 0x285c5ff83270e5a))) (q (q (w 0x87413a8a58843b 0x81e50b8afb040e 0x31241a18275147d 0x324405d8675040e) (w 0x872103c0650256 0x31c20b1ca1702c6 0x285c261812714b6 0x79c648812b040e)) (q (w 0x13e463980650176 0x130c1638163180a 0x4ac1038065142e 0x4ac60d80bb1922) (w 0x5a032cc911902 0x111457d8c150712 0x209c2fc88288177 0x101c31e412b8cf6))))) (q (q (q (q (w 0x8f42b6416387f2 0x81e304863d03cf 0x81c00b817102c5 0x21b44d7885c82c7) (w 0x168c65d420790a6 0x2ec18c8445064e 0x87603283170632 0xa5641489951055)) (q (w 0x1d2162c9ad0599 0x130c093821d18f6 0xd0e0328317088a 0xd1633d85f9104d) (w 0x211a1fcc6750439 0x140c3ec8345040e 0xb1c282801709f2 0xcf419f858707f2))) (q (q (w 0xc6405d8afb0686 0x19418b84450986 0x19d419f8a62840f 0x58e3408162868b) (w 0xfe640781990ff5 0xc54103857302c5 0xd141c6831915f6 0x11142618127043a)) (q (w 0x1941a18073062e 0x6fc493856c82c7 0x162457d8505002e 0xcf40b1858309f2) (w 0xc6418b8343088a 0x19ea0b1c065062a 0x2be410841bf994a 0x321428280170c12)))) (q (q (q (w 0x2bec18c80bb062a 0x1940b18445062e 0x297c41c4207864e 0x2ec10383271862) (w 0x19418b81630632 0x130c57d86ee840f 0x111400d8163040e 0x20f20b1c065062e)) (q (w 0x14ac43a4207919e 0x11140b184bc8423 0x4aa0b1c065062e 0x15bc27c83190b46) (w 0xc5c18c8389088a 0x141c282801702c6 0x1e14261421d80ca 0x141c2bd84930687))) (q (q (w 0x58c10e8317088a 0x443f6421d80ca 0x211c401881710a6 0x79e11f81e687ff) (w 0xa522d3cc991059 0x111418c84f90b46 0xc5c18c80bb043a 0x141c00b461580ca)) (q (w 0x101c309462d8a0a 0xd0e04283428ddf 0xd0c2ba84f918e5 0x124c3168317088a) (w 0xc5c18c80bb02c6 0x2ee30a821d00ca 0x32720b1c9a1100d 0x2ec25e421d8d06)))))) (q (q (q (q (q (w 0x1960328445062e 0x2ccc40740bb89ba 0xd1a18bc7fb10a6 0x89c16243198af6) (w 0x214a1a1cc5704d2 0x251c40b4615933a 0x26b413482ba8e5b 0x193c25a8b6c8e6f)) (q (w 0x1f663328c588f0b 0xf6405d838f068d 0x267442d406580ca 0x4b426240bb90a2) (w 0xbea1c7c445002e 0x137c63443d98466 0x249e3028bac919f 0xb524e1c26f16fd))) (q (q (w 0xe4429249e98c9e 0xc445b688ce947f 0xe5425e4a59825e 0x49c1d2807494c3) (w 0x298e22284bf097a 0x2182369c2770da5 0x20253ac84b06a6 0x13a44a04afb864a)) (q (w 0x130424f8c9a96ff 0x20ac2f98826975b 0x16841694c158cf6 0x168654f84c10c9e) (w 0xe0c1c283c10821 0x155a208c6b30e1a 0x3cc01f45338a66 0x21c283832081e7)))) (q (q (q (w 0x30ce06f8bd2982f 0x16441f7869503f5 0xf1c10f81751162 0xa444a5897b0612) (w 0x1a3433c85bb12c6 0x20a4413882d1842 0x12f234ac9fd0256 0x23b64a584c711da)) (q (w 0xa22624c8af1029 0xb740cc8c4f88a2 0x200c429872d1842 0xb0a610c9fd102e) (w 0x258c0d782a1093e 0x312425286950b0e 0x11344184c559842 0x9bc54a8c79040e))) (q (q (w 0x129434a8c5504be 0x23b2103cc211892 0x17e433d84f90872 0x217234ac2071892) (w 0x224c23f887d15ba 0xb740cc8289028e 0x200c3968aed17be 0x1e6c3b0886d102e)) (q (w 0x161c10386950f9a 0x2dac1cd88ac840f 0x16f436c86e50612 0xfbc23fc7a90a9e) (w 0xa4451a87c11746 0x3304621881b12c6 0x1f5c4388875100e 0x81e4fe84a5040e))))) (q (q (q (q (w 0x140234ac1990d19 0x19ec2ab8c2187de 0xc24379833a9893 0xc2633d85570f52) (w 0x2c9c5d1819908fd 0x6ca23fc7c107de 0x255436a80cf0042 0x1fec3548077130a)) (q (w 0xe43e0847f0f56 0x16fc5b5447f87de 0x1c1cd858f0b2e 0x2b3432485978d62) (w 0x261462ac6d90dca 0x1fcc40787a91632 0x1294481847f0f5e 0xa441f7803913fa))) (q (q (w 0x11fe4b185f90cf6 0x1945e9849915e9 0x139c44d84bf0c5e 0x19ec27c847f0872) (w 0x11fe2fc82070b0e 0x5760ae814b009d 0x2f4c33a80bf1815 0x27dc41b449989ce)) (q (w 0x303a23fc20708fe 0xfbc3d487b5159a 0x2c642ab85590cf6 0x302e0cc854f0662) (w 0x16c4f082630055 0x17f4354871b0ba6 0xcc45d183c91816 0x214c015c1990a9e)))) (q (q (q (w 0x6642d980650932 0x21b440b88031746 0x11fc3e6879b0ec2 0x27f430c82070cba) (w 0x252c1e38308840f 0x17e442b87bf0f8a 0x1b9436c859688ff 0x165e01c8c548933)) (q (w 0x16ec16b891b0f6d 0x1ecc3eb830504ce 0x165c43e80910126 0x261401c8279094a) (w 0xfbc48181b10bf2 0x119c187835a8b2f 0x7ec557430f87de 0xc3c324849900be))) (q (q (w 0x1ea435586d90df6 0x27861f780390933 0x12944f088ed0fad 0x165c23f843909f2) (w 0x28840d8867b04f2 0x126223fc2910bf2 0xfbc0d880390bf2 0xab40898a7c8933)) (q (w 0x2e4414b86ed017e 0x63c16b82e70f6e 0x1ecc560830504ce 0x24402b808f0126) (w 0x197424c805500a6 0x288433d829108fe 0xde42fc8279094a 0x5245ad405593fa))))))) (q (q (q (q (q (q (w 0x25ec148821f078e 0x15e34687c51296 0xb9e3d5873d100e 0x6cc187817d0c91) (w 0x1dc35586d50df6 0x17e4510829107de 0x11fe4fb87f6861f 0x17e402a867b05ce)) (q (w 0x2f1202ac2070b0e 0x7ec2ca42e787d6 0x18436d870505ce 0x6441e381490d4a) (w 0x1f144a5897b043e 0x16ec3ae87c90d1a 0x13843408a728933 0x1264376c8710b2f))) (q (q (w 0x36a24cc9fd094a 0x65c1e380db8292 0x1a343e2894b12f6 0x1bb43ae87970f92) (w 0x81c02a88010932 0xce4269861480ab 0x19e42ab8c4916b6 0x214c3b0879b0f9a)) (q (w 0xce42e7854a8933 0x12940ef84988c2b 0x199224cc85315de 0x224c376c4d5176e) (w 0x124424c49e190fa 0x161c2cb88751006 0x154436820713fa 0x165e0ef86dc8933)))) (q (q (q (w 0x1e6c3e68aef0c2a 0x214c43a89050ec2 0x11ae113846a94fb 0x238c093812f18ca) (w 0x9a417688291796 0x21b44fe8a7d1072 0x26dc0324a7d9006 0x124453e49b7864e)) (q (w 0x161c10380550932 0x4ee172813a80ab 0x2262103c3a907bd 0x19e4184449989c2) (w 0xfe43df8bdf0a9e 0xc262948379101e 0x1eba44cc9e10a01 0xfbc44c4a7d964e))) (q (q (w 0x19e451085570072 0x226629486151206 0x156a557c4a515de 0xc22593c03b0072) (w 0xac42b4309955e 0x186453e83091036 0x14a459389030b16 0x1f640ea8ca68613)) (q (w 0x2d6c19d82e111a6 0x1f663df8aef1206 0x2f762e78bdd0131 0x1bcc23283570fb1) (w 0x155c1f787a90a02 0x14a459386791442 0x2f741bc84a50f7e 0x233c1bb86e88de7))))) (q (q (q (q (w 0x10d41678203025e 0xc143db82d7059a 0xf7a3ecc0930122 0x302e2eb83a909be) (w 0x1f62607c20300e9 0x1bca3ecc7b304ce 0xf2c2a546f3955e 0x69c308829c955f)) (q (w 0xb3421a82cf0406 0x312641e8269135a 0xc2460587d90de6 0x14a427c8055136e) (w 0x1dd2184c587083e 0x2bcc44c46f38a7a 0x1fec3d584a50eeb 0x2ea184c309100e))) (q (q (w 0x2784428833909a6 0x1e5c3e4885b09fe 0x121457988510eba 0x175c0328c0a8177) (w 0xc2405d887098ab 0x2ee02a84990b0e 0x206a184cbdd0b2d 0xc24015cc490056)) (q (w 0x2c9c481858b120a 0x315430c8c498a52 0x2bbc0154c59883e 0x162c30c8c590057) (w 0x2c9c481841f18aa 0x22343ad4c598a52 0x8045b68203025e 0x224c09b875700ea)))) (q (q (q (w 0x17b4410887d04de 0x2f74577867b120a 0x315462c88571062 0x14a45938903083e) (w 0x1f663ec8a7c98b3 0xb3c1668127181d 0x317e4d68269181f 0x161c05d87d918b1)) (q (w 0xac62447d980aa 0x14a459389030b16 0x80c5fe8b6c8057 0x224c09b875700ea) (w 0x17b4410887d04de 0x2f745778add0cf6 0xac42b884d1062 0x14a459389030c32))) (q (q (w 0x10942aa867a8057 0x24c3df87c303c6 0x1f64281802b011e 0x161c20f8c550176) (w 0x2bcc184402b80aa 0x1ddc39e867b0bfa 0xac40387fb0f56 0x24e433a402b8176)) (q (w 0x303c5278bb28177 0x1f6600989908aab 0xae02a84990055 0x29e40cc8c4f0a9d) (w 0x26b43318665102a 0x209c1378c0f05ae 0x26464388851106e 0x12644c8841b18a9)))))) (q (q (q (q (q (w 0x1542c3802b1002 0x2f4c0918c2a8057 0x1564a083771866 0x792091c4910b0d) (w 0x48c015441b8092 0x48e2748ac48057 0xd662fe83590aad 0x221a4a0c27714b1)) (q (w 0x8e2443c53f04ea 0x1d6a4c8c203034a 0x1dd637487310eea 0x264617482591321) (w 0x317c52cc41d1815 0x23043954ac580ca 0x8e4369818f033e 0x203a5fec9ab1767))) (q (q (w 0x30ae5fe8c0b928e 0x30ce02383c5070d 0x2ad459f869712aa 0xb5c3238aa1011a) (w 0xcdc5d9819308a6 0x212c42b881b1182 0x74c3b487a30fae 0x22342638c2b0426)) (q (w 0x249c00a4bb38406 0x6bc5104c2b8a7e 0x9d4100818d0bda 0xc443ba853f033e) (w 0x80c12c888d1766 0x67e29484f9094a 0x2f74100c8e513c1 0x1cc43ad876b15da)))) (q (q (q (w 0x2c9c1a087290dd2 0x49c211843f1206 0x1d41bb8311153e 0x14a4562819f119e) (w 0x296427c802b0afe 0x190c5fe419f80ca 0x80c44684c708a6 0x25c40dc88268ed7)) (q (w 0xc4438b853f04ea 0x80c12c888d0ed6 0x21444228871066e 0x49c1a087168ed7) (w 0x233c03a83770622 0x15fc52c819f0ed6 0x67e03284f90056 0xec460f8927071d))) (q (q (w 0x2454610476b8a7a 0x1dd629486790aae 0x1c5c019872b0dd2 0x2fb4188812d1856) (w 0x15fc25284dd11ae 0x67c21c84f90ed6 0x54c29240338056 0x49c46785a1033f)) (q (w 0x212c50188568dd3 0xb5c2d0471790e2 0x16cc3308663098e 0x1d5c09181270e2e) (w 0x15fc01985b30bb2 0x2262019c4f90056 0x20c441783371692 0x20f410984a5106e))))) (q (q (q (q (w 0x48e015857f0066 0x30ca2d0c047070d 0x1a5c22d85d3019a 0x1a3c550808d0e3a) (w 0x114c0c9842b0852 0x206c29483371182 0x1e8c438884b10ae 0x30ec4c3408d8ed2)) (q (w 0x137446b83770c52 0x13e4091843900e6 0x88444c41238066 0x14a42a780990853) (w 0x20c43db8837066e 0x18a62bf84a5105e 0xaa38ec88b0d49 0x2f4a314c0330c52))) (q (q (w 0x2dfc25e83a90c22 0x20f23b5c43909d2 0xcc27c876b0c52 0x128a019c12300ca) (w 0x14940b7814b13fe 0x2f4a091c4f9119e 0x2dfc25e814d162e 0x15fc091843909d2)) (q (w 0x18c431784f90056 0xce01987570bb2 0x2d6c3d48acd1115 0x16ec41c412382ea) (w 0x1efc3a880568297 0x2512274c85110a6 0x21b442388c10852 0x2112214c4a50f9a)))) (q (q (q (w 0x2aac4a287bb00ae 0x15e27484290b76 0xcdc4c285bf0245 0x1c5c4b182911182) (w 0x21c443a884b10ae 0x15c3b487a30fae 0xcc4fe802b0afe 0x1f34252877480af)) (q (w 0x48e43688470f36 0x1f243cb896b1089 0x23b455585f90bf6 0x48c21c84f90b76) (w 0x9a414b41238afe 0xaa214c2e9034a 0x15e02b80330246 0x23444b4817b0365))) (q (q (w 0x1ea41a686ab0dca 0x48e4b1829107de 0x21c443a884b1886 0x129402b87a30fae) (w 0x27f4015857f03a6 0x17644c840338066 0x114c067898280af 0x174418444e988b6)) (q (w 0x175c0328a588c53 0x20ba3bacc5f0ed7 0x1dd4015888d8afe 0x1e0c3db83089133) (w 0x25142e888310e92 0xcc48288310a52 0x251244cc8990eea 0x226441b46298c52))))))))) (q (q (q (q (q (q (q (q (w 0x22663ba883d0eea 0x1e1c3a68aed0611 0x23b641f880d0f76 0xc22493c27f08ad) (w 0x23044a28b490442 0x25ae4818529066e 0x25c603b814316e5 0x260e16e894715d2)) (q (w 0x1efc407899195da 0x23b44818b2712d6 0x18642528bdd120a 0x23b6294857f03a6) (w 0x1c6c38f8aa10e39 0x64c04683cb0ba6 0x206c19b88c10336 0x1f5c42588570e2e))) (q (q (w 0x14a447687690f46 0x162c2bf81d30c32 0x2b1c321809a811b 0xfc41f389d88e2f) (w 0x255439185ff0e37 0x2bb409d867b0e2e 0x21144288871102a 0x226404687c90eba)) (q (w 0xcc015857f0c32 0x24144c1408d8b16 0x112c0e98619094a 0x212c3dd87870e9a) (w 0x21145ee8aed101a 0x1dd42bf880d1096 0x2234015808d0066 0xb5c08b471d8056)))) (q (q (q (w 0x1b8c0858c0f15e6 0x202403b841104de 0x20443ee83531426 0x14a459381d30f5e) (w 0x186425289828217 0x1c8e593844b03a6 0x23c3e183530709 0x2bb43914775812a)) (q (w 0x2f7448187750216 0x1dac30c8529120a 0x291432388e48217 0x220c1e58ae91306) (w 0x216c3f58aed128e 0x1f243cb875d102a 0x129423e84950216 0x42e22581d30c32))) (q (q (w 0x2c3c08480210d1d 0x11a420880ab0d56 0x21843f883531426 0x1864482847d092a) (w 0x206c3eb87a30ed2 0x1dac62f810b10e2 0x1c7404680330056 0x15412c86568157)) (q (w 0x2f4c072875700ea 0x2644405405589ba 0x26dc02a8bdd120a 0x14a44818b270eea) (w 0x112c0e98619094a 0x20f43b5867b0bda 0x234015847d106e 0x15605580330e3a))))) (q (q (q (q (w 0x214a046c27104c9 0x1e6c3b088470c52 0x19ec48285f90f9a 0x310c33d40ab93fa) (w 0x21b44a788508213 0x4244fe80ab108a 0x42610f86628157 0x2aa085c5d10a9a)) (q (w 0xcc015857f08fa 0x28c442340ab80aa 0x18a6518885c84cb 0xb7432bc143022d) (w 0x1b8c44989650e5a 0xa9c03b887d0556 0xa4447c81af1052 0x2c74481810b0eea))) (q (q (w 0x284c075803717ba 0x994482862906a6 0x25ea132c9fd03a6 0x2b1c085894b01b6) (w 0x1e5c3ae884510da 0x32a44fe82650f92 0x15fc01980550156 0x226a019c6190056)) (q (w 0x126401940558d02 0x36e34c85a08157 0x1efc132c3371691 0x27dc01944998246) (w 0xac2bf882f0b43 0x214c33b89448c53 0x10e402a467793fa 0x2ac01984e10cee)))) (q (q (q (w 0x126451840558c52 0x126625285f9164e 0x24e04880930609 0xb5c5938a310246) (w 0x10e444d862f0cea 0x18a402a85f90932 0x13844fe81d3094a 0x2ac015857f0066)) (q (w 0x6fa015c5a1106e 0xcc01589f709f2 0x26c44e8402b8156 0x15655186488067) (w 0x2f4a055c4251041 0x1d1c4f1814f14de 0x139c3a780630cda 0x12f44c984c08247))) (q (q (w 0x18c40cf87468933 0x15fe13a82d2833f 0x168642f837b10c1 0x18a642a837b10ad) (w 0x25fc4d681a51945 0x9a426384df119e 0x2fa45d5829c8c5f 0xddc49081a10416)) (q (w 0x2fa233bc31104d2 0x15340c788eb024e 0xc4413486771862 0x30dc2c788748cef) (w 0xe541d48c3118ee 0x26b41758419175a 0x1684317867705ae 0x16142c18629090a)))))) (q (q (q (q (q (w 0x20f2317c5290056 0x18bc0158677985e 0x2d9c17e86228c5f 0x216c21288e50cc6) (w 0x1714428875d0f92 0x21bc43884850d33 0xac2c183790c5e 0xac24285828c5f)) (q (w 0x42c3e885968e3b 0x2c9c481837b17ba 0xd5c5f547238a52 0x23f45af82630cf6) (w 0x21dc3eb881b0be6 0x240c21286490e46 0x16842948359164e 0x18bc01586290e3a))) (q (q (w 0x21c444288148e47 0xac317872310de 0x21dc08583088c5f 0x14a433d85f30fa2) (w 0x168459383591206 0x21c2184c5290c52 0x140c184886f0d32 0x160c1bc862f09f2)) (q (w 0xac2c184910056 0x18be29f818c8613 0x1a4234cc20b0319 0x2a72348c64902fa) (w 0x1362391c445088e 0x1d3e03087158e2a 0x28c23e1c27f0a9d 0xc3c33d488d861e)))) (q (q (q (w 0x1f443cf886f10e6 0x1064103430f98ee 0x25f449c866b040f 0x1cd4032867509c2) (w 0x9a42aa489989c2 0x325440e455580e2 0x22fc41b42f585ea 0x16cc2aa82f5031e)) (q (w 0x138444c80710176 0xac2c285830612 0x2fa409788ea85eb 0x63c64a881d04d2) (w 0x19d42d98a190a9a 0x29843d6455593fa 0xaac391883909f2 0x1554176881d037e))) (q (q (w 0xbd44fe8c77061e 0x160c1bc858503a6 0x124418484e10056 0xc2217ac02b0b06) (w 0x1cd433a455589c2 0xac24f85828e47 0x81c532883a9133 0x26541ca898891db)) (q (w 0x2994337496b8f5a 0x80c36944eb89d6 0x309c1ac86909307 0x17cc47b8b291066) (w 0x2c9c33a8a6511da 0x1c7410385290922 0x74c18480650aaa 0x1a4601585830b0a))))) (q (q (q (q (w 0x13841038bbf106d 0xc2401585830d22 0x22343f6420780ca 0x1c7644688528d23) (w 0x23dc39481f91151 0x193c2228447116a 0x15340c7896b0c96 0x1ca640c88170b6a)) (q (w 0xc7c1988beb1661 0x1a446048b510e3a 0x2ca459388fd11ee 0xb5c1878c771206) (w 0xde424887290cea 0xde4187469198ee 0xc2c1318702861f 0x108c3d68649178a))) (q (q (w 0x25ac1e083e50326 0x25cc30e854d0cf6 0x21bc40a886d0b6a 0x155434887970eba) (w 0x129410389fd18ee 0xac2c281d30b06 0x81e44c82f50612 0x86c2aac3e31641)) (q (w 0x187c30e88fd0672 0x1a46294854d0132 0xde43488491101d 0x206456b87410f5e) (w 0x18438a8abc8d23 0x2154381c339032a 0x22fc04c84910336 0x12943e887650f3e)))) (q (q (q (w 0xf042aa47158cba 0x2ca430e88fd0336 0x17cc48188bf0132 0x1a441bc87150aab) (w 0x81c2d98735026e 0xac2c1830905ea 0x1c5629487288d23 0x1c1a187c529061d)) (q (w 0x23f41f1840f0d52 0x14c02e861d164e 0x74c18785290aaa 0x1a4463b87150b66) (w 0x16141bc820709c2 0xac2c1830905ea 0x152c0cd870280a7 0x19141c5430f8a9a))) (q (q (w 0xc3e066830f0c86 0x1294187849110a1 0x1e5c3e485b30cba 0x4dc40a87eb0eba) (w 0x160c17a88990e6a 0xc24029802b040e 0x2f14372844e85eb 0x1eb44ca83c111de)) (q (w 0x31dc436854b0c3a 0x1e5c43782f513fa 0x129410385b300a6 0x1cbc338402b8056) (w 0x1eb2029c73509da 0x191c55a4207872a 0xf4c64b8bd285eb 0x19b4176893907b6))))))) (q (q (q (q (q (q (w 0xc2627384390ce2 0x115a187c0c70329 0x841438aa10a92 0x1bca1c5c5c712aa) (w 0x193416a44ed888a 0xf4426245558b56 0x1c41ee849887a3 0x161660088768933)) (q (w 0x2e02348c8910cc1 0x1dc2379c013002a 0x14c45344703875e 0x20cc50d88388e2b) (w 0x1c7641b883b105e 0x2052394c1a51929 0xf1c557488d8a52 0x22a60a780749133))) (q (q (w 0x10041da48ed8466 0xc3e067830e9207 0x211a4b5c5f910a5 0xcdc61149898bf2) (w 0xa8c29e84209323 0x1e741338caf0ca2 0x2cec3fe4421855e 0x29440bf80409327)) (q (w 0xa5c0c788c0936f 0x26dc2c948cd919a 0x12844dbc447088a 0x1086157842113b3) (w 0x2bbc2298add08e5 0x309c3c1882f066e 0x1edc41987f71062 0x15ec243857d0e92)))) (q (q (q (w 0x20f401584930056 0x2fc6234473906e 0x11cc61749e1831e 0xf3412d4473907a) (w 0xf742f549ff87ea 0x284e2f988769407 0x29164258861137e 0x152c42a83371091)) (q (w 0x11ce239883694a3 0x126252cc5b51341 0x24e41e983d7193a 0x19fc27086890cda) (w 0x2986239802b0933 0x14941d78a3f04b5 0x179c0a781530982 0x67c11b8a0705ee))) (q (q (w 0x19fc27086890cda 0xae015847314c2 0xc8426083f50a49 0x205a0cfc14f02a6) (w 0x53407443218b6a 0x17b44af44738162 0xcdc4df8b130a96 0xbe4476495f8a52)) (q (w 0xa6e23982990536 0x20ba015c02b1839 0x1fdc3f08011093a 0xabc15982b51016) (w 0xae0158831103a 0x1f8417cc011105d 0x18a442848ed8fee 0x28fe157865a8c53))))) (q (q (q (q (w 0x20f40158c2f106d 0xaf615e865a94c3 0xbda4c5c4311315 0x19b411b8a07033e) (w 0x298427084990d12 0x29a61e985e6833f 0x67e530867f033d 0x149424e83af04b5)) (q (w 0x1cd40a781530982 0x1264344866d140e 0xac0cf867f09c2 0x8dc017402b94c2) (w 0x2de23b80b6805f 0x2f120cfc2c71911 0x2244bb42c78776 0xb9e1dd82e688ef))) (q (q (w 0x225a1ddc53f1111 0x14ec4ad44998392 0x225e2228ca09113 0x1bca1a1c0730685) (w 0x1cc4e346f3802e 0x7b613881ec92b7 0x1ba24bbc64d1905 0x2545b346e980de)) (q (w 0x1ef655587bc938f 0x29ca1c5c5c90715 0xbce34082f30ebe 0x25da530c4271591) (w 0x66c45f497784ee 0x33c22a4a6f8b92 0x2a8e2be8638953b 0x207a557c57d0579)))) (q (q (q (w 0x543ad495f92be 0x5c00a872a8eb7 0x5c3ad472b8026 0x95c551475b8026) (w 0x12744d7882e9547 0x20c427c88371066 0x82c03f402b8056 0x14f422e4ac58762)) (q (w 0x19ec2f6888688bb 0xa8c3e782a89593 0xd5c19d47cf84de 0x2c4e1d8838e961f) (w 0x14ca275c4eb0cd9 0x9bc150453386ae 0x2c865b6820e963b 0x229e2f58a03114d))) (q (q (w 0xb320b1c16310ed 0x14c2754a0388d6 0x2cc61ed834680a7 0xbea453c237114d) (w 0x8cc0d64b3b846e 0xc8619088188467 0x2d2633a83df14c9 0x246a3e9c26f0fa5)) (q (w 0xb3a48dc5b30cd6 0x22cc25f4b6788e6 0x16ec39648b3898a 0x2c025b9c6610e5b) (w 0x3fc3ea4b0184ea 0x2e062dd881696ff 0x190431b823f02e1 0x2eb632682a89757)))))) (q (q (q (q (q (w 0x1d843cd87cd0db9 0x25ae4b588509767 0x24d640a89351035 0x1de432889b10ea5) (w 0x32e4250804e9363 0x29941eb88a50a4a 0x138434484eb05e2 0x1c417d44eb8cfe)) (q (w 0x2b140c28c1700f6 0x233c5318cb300fe 0x2db44a082cf01ee 0x21413787cf05aa) (w 0x21c5894bc5825a 0xd0403f4b13810a 0x2f4e589812d1282 0x209a522ca4510e1))) (q (q (w 0x13ac5e285a78b4e 0xd0401f8c5097d3 0x2fb615a858c97d7 0x2ff63278c8d18a2) (w 0x117458089411241 0xabc4ec4c0184de 0x49c25d8cb71676 0x24843258341086a)) (q (w 0x13ac22e8c01088e 0x131c33049d984de 0x30c419184bd1803 0xaa45f68b1c981f) (w 0x62c0c48bed85aa 0x9bc5228c0f1242 0x168c4ec803309d6 0xb3416b8c368317)))) (q (q (q (w 0x31d4209807503fe 0x9bc260812717fa 0xdce2228373088e 0x6143e7807d1639) (w 0x1f613782d5040a 0x1f425d84b506e5 0x11142238921088e 0x2fa44ec860f0316)) (q (w 0x13ac2d384eb148a 0x62e4678a9e80fb 0xdce3f5837b0fdd 0x208a25ac5a110b5) (w 0x12dc5f540ab8156 0x9bc2d18b0508ba 0x168603e85070a0a 0x14a05bc0b7112d))) (q (q (w 0x2ffc49040538cfe 0x14c2d085a50a7e 0x31cc137807d08ba 0x169a22ec07d09f2) (w 0x4aa2d0c45d00a6 0x1f427c85a108ba 0x169c1378b6c88bb 0x117425984e1119e)) (q (w 0x19dc41b407d80fa 0x1f603e802a88bb 0x8140fe8a630101 0x54c51e44b38622) (w 0x14940ae804f097e 0x305c1e98636809f 0x59428e8521043a 0x25045e981050c2e))))) (q (q (q (q (w 0x1a0c2be82bd179a 0x168603e812d010e 0x2cec0f881d10599 0x9641fd822b046a) (w 0x105c02784e3119e 0x2f344fb85a11566 0x1a0c2be82bd00a2 0x1f43418a0100fa)) (q (w 0x7c409383d883a3 0x90c3e382d5059a 0xb4212cc0850112 0x90c12c85191146) (w 0x15f43418aa30c82 0x27a425f43d984ae 0xbc45045a18966 0xf661ec85a1119e))) (q (q (w 0x1696411895f104d 0x22bc407460f8d06 0x183c33bc85310ae 0x1a0c2be8aa30c0a) (w 0x1d5c2d286768c1f 0x27dc1ec81270c1e 0x15f415e8051179a 0xf6603e81d10d06)) (q (w 0x2042d2c8cf14c5 0x7dc0db81a51282 0x95c1ec82b903ea 0x15f415e805103a2) (w 0x6aa0dbc07d0d06 0x9640f88275046a 0x145431f86410f8e 0x14142be89f70d06)))) (q (q (q (w 0x18fa0e8c2570a0e 0x1440e841f78a2a 0x6dc28285071566 0x1a0c5e6857d057a) (w 0x91431f41d180fa 0x74415c81f50a2a 0x14142838ab304ae 0x2f3415e8051036e)) (q (w 0x6de03e86830afa 0x7460438bd30c2d 0x5c4112822f0599 0xbec117864083eb) (w 0x49c51b84171676 0xaa43e781cd0b32 0x9bc34189410206 0x445754259978a))) (q (q (w 0x1c943ec872b0eb6 0x201c00887f0857b 0xf6642b884b1036 0x27dc0db84a104b1) (w 0xafc32d425980fa 0x1f434184a104b2 0x8d415d4259836e 0x26b462f85e916f2)) (q (w 0xafe1348a3b0c72 0x2de446780e90685 0x105c1fd8603009e 0x7d415f81d11566) (w 0x9a40db89f71282 0x1a0c12c8923147e 0x26bc35d40e980fa 0x141c5ac872b0eb6)))))))) (q (q (q (q (q (q (q (w 0x28da12cc4f90a0a 0x13c31e81cd005e 0xaf408184170552 0x9bc2508bc503ea) (w 0xafe4fb89410d06 0x87431e83d3182d 0x4140b285210a3a 0x1a0c0968bd30942)) (q (w 0x1f412c82bf1282 0x1ba43ab421d836e 0x14864fe894487f7 0x2082027c4a1009d) (w 0x16cc1fd881f0a42 0xfee12c86830c7a 0xfee1fd84171565 0x5c4117822505a1))) (q (q (w 0x8760db812d043a 0x13c263872d0a41 0x894488881f1042 0x5c41188635045e) (w 0xafc416821d07f6 0x6dc12c80e90d06 0x73210ec07d13ee 0x168c08182a90312)) (q (w 0x20820c4c26f0942 0x2acc301881f1322 0x233c3c28189105a 0x87431581d1009e) (w 0x96407486831282 0x62603e89f7036e 0x12fc562864b0b55 0x4b41888cb9182e)))) (q (q (q (w 0x168c0c189b0843b 0x108415789b70b26 0x32e20c1c2690942 0x18f417588cf0e86) (w 0x7d44758b6d05aa 0xafe341812d04d2 0x138c46782350e6d 0x7d4027863d09be)) (q (w 0x9a434182bf1282 0x80c34382ba857f 0xb4c27188cf08d6 0x26b4134812d043a) (w 0x107420b86311566 0x60c12c80e9057e 0x87603e81b70312 0x138c4d68a030e6d))) (q (q (w 0x7444a0804f09be 0x624134821d0c56 0x1f4341825901d2 0x49c59d40e9836e) (w 0xb3416a86390313 0x40c1548241047a 0x1a0c13784a11282 0x13a0e8c08513ee)) (q (w 0x1a0c31f8255119e 0x13b4040421d810a 0x28dc0e74259910e 0x95431c82471676) (w 0x12cc2d0812700ea 0x7444fb86830a32 0x6dc03e821d083a 0x9bc0e741d181d2))))) (q (q (q (q (w 0x91c0178a37059a 0x233c0fe82550c7a 0x8760428683009e 0x12f416b84c70cc9) (w 0x70c2a08323059a 0x225c15485a30482 0x9bc25083d90206 0x3a40428089036e)) (q (w 0x70e03e89f71282 0x28dc16b8a7b0cc5 0x73e2598247039e 0x20b40e784c716e5) (w 0x18d41c682590386 0x1f44fb8941043a 0x3a40448375036e 0x9bc5f641c383a2))) (q (q (w 0x49c5d08258839f 0x7462eb8757068e 0x1934327827515f5 0xf4c1ed82cd0da6) (w 0x7445bc85e91676 0x18fc31b823b04aa 0x15540978258848f 0x8243b581d10632)) (q (w 0xb540c4863c84b3 0xaa4120823d059a 0x128405b80330f2a 0x2244fb868304de) (w 0x91c12c812b010a 0xdd403e89f70d06 0x70c27c80e90112 0x7da019c1c30a2a)))) (q (q (q (w 0x26fc41340b78d06 0x9140e7881f1046 0x3a401985ed0486 0xcdc3e28ae48067) (w 0x744654881f1042 0x1a0c31f86370476 0xaea0c4c08906ea 0xb34093812f08d6)) (q (w 0x6220e1c26911d6 0x26b420e86831246 0x96409541898386 0x107410e84f90312) (w 0x2241ba81c3135a 0x73e250815c8313 0x60c07489f70311 0x62603e81b70066))) (q (q (w 0x137c02784f90255 0x90c16689ad083a 0x9a40c181890c0a 0x6dc07480850066) (w 0xaf2019c07d0d06 0x130a027c5050a0e 0x1f610282c91872 0x241a015c0330055)) (q (w 0xed403e403384ee 0x9d4040407d919e 0x1642074c2cf0da6 0x1274015412b8a62) (w 0x60e1b987f08057 0x2a7a015c4870055 0x1f4a0c4c07309be 0x1a0c55741b78566)))))) (q (q (q (q (q (w 0x7de3ea88d883a3 0x7da10ec9891089 0x10142b441f7836e 0xff42b242478ace) (w 0x1f1c2b242598802 0xacc52e42bd8ad2 0x184c15a8c12857f 0x71c44489970542)) (q (w 0x1db40c289b2856b 0x26cc4ed42eb8ada 0x7162b381c5030a 0x2f8a18cc5f110a5) (w 0x183400a43738c26 0x914309438d910e 0x211a122c5690aca 0xda444043fb9572))) (q (q (w 0xaf418d8042880b 0x108625e84bf025a 0x12ce02080430ad1 0x12ca276c44713a1) (w 0x1182290c445088e 0x1a1a2a0c445088e 0x182c45b43d187a2 0x1c452d4555875e)) (q (w 0x17a62b1863a8b43 0xf4609783d10621 0x183e58989d100fd 0x1df230bc02b0a42) (w 0x12cc1d880170c1a 0x14840c486171282 0x1df230bc4eb0056 0x7a315c7670762)))) (q (q (q (w 0x5c3ec86f31342 0x18ac2f6860d0f96 0x4c017806c8c57 0x183c31583111306) (w 0x15dc27581890316 0x289a0c4c02b0c2e 0x1114223871104a2 0x7c39883118bda)) (q (w 0x62422284470ece 0x13ac01586170aee 0x9d4602802a8313 0x6245e9838c8c1f) (w 0x19e414a41898056 0x21242f88846871b 0x2140cf86508c2f 0x18c6332882c8c57))) (q (q (w 0x203c40b89591019 0x198441646359032 0x148431582cd04de 0xac46781fd098e) (w 0xe3c26284eb1862 0xf4402184210636 0x6240158521048a 0x228c263863083fb)) (q (w 0x13ac16b865104de 0x233c45083728c57 0x118426284bf0636 0xc6c0f3437387a2) (w 0x79e53184bd0472 0x79a1c6c38d0c3d 0x4b41658c4d1802 0x1944137882d06e6))))) (q (q (q (q (w 0x6a42f18c310c56 0x11840fe857717ae 0x13ac015818907a2 0x79e0c4802b0a82) (w 0x79a0fec68d07f5 0x12741b742cb8c1e 0x740c4824506e7 0xb2c015843f03ce)) (q (w 0x9d40c082cc848b 0x1506331882c87f7 0x30c413a8019056a 0x15d41b784eb0312) (w 0x79c00e802b048a 0xad616b82cb087e 0x4b43098cc305a5 0xad41fd8c8b010a))) (q (q (w 0xac122857506de 0x79c13a801d0312 0x16aa0c4c2cb087e 0xdca0f3c2030bb2) (w 0x79c0c585a5087e 0x62e2b78601154a 0x74428e810502c9 0x4b4328826f030e)) (q (w 0x159415e85690c12 0x62c1e88421090e 0xac0c4856f0a42 0x95428c8932820b) (w 0x412122c6830ade 0x1084122838f0636 0x14841e884b30b4a 0xac0c4856f0316)))) (q (q (q (w 0x12741b78512820b 0x5409688b3087e 0x41400e82751276 0xac0c4856f0316) (w 0x30f446784bc820b 0x15541d7860b0e06 0xc9424e83468313 0x137c097808306d2)) (q (w 0x30f412c84bd098a 0x19420c5c02b020a 0x178c032840512ee 0x30f40c484eb0316) (w 0x183c032c02b020a 0x91618c88548317 0x1fbc40280111091 0x30c42a0425590aa))) (q (q (w 0xb2e51b82d7056b 0x6242758247038e 0x91e032802b020a 0x1d218cc785119d) (w 0x7fc09384bb1232 0x7fe13a82cd059e 0x13041fe84010ad9 0x7fc119818d0592)) (q (w 0x31f42bb82750596 0x62412385e3003a 0x1940c5831909d6 0x2c720c6c02b020a) (w 0x91c0c681c70cb2 0x24620c6c02b00ca 0x26b40e141ff8742 0x178c18c818d03fe))))))) (q (q (q (q (w 0x13ac123857718fa 0x7401581050312 0x2062032c18b00ca 0x73c260418984aa) (w 0x18dc11888cf0a4a 0x181c20b82590c7e 0x414032856f0d06 0x250404140658056)) (q (w 0x2d540208780820b 0x1934325810507a2 0x19429b853b0a72 0x12dc24b40418056) (w 0x61a032c64f187a 0x15dc03286510b46 0x30fc20184070aca 0x196020802b0112))) (q (q (w 0x104082c4f90529 0x9041218566830f 0x8fc11e85668317 0x31340db8186831b) (w 0xac020850700ca 0x1d428a83de830f 0xb5c2618239024e 0x20b43308c37098e)) (q (w 0x168c2f18c310082 0xc6c0c681870352 0x62c0198043062a 0x141c15e8bd7189a) (w 0x61e01580650082 0x141c31680130965 0xcc1d880428353 0x61c30682090b62)))) (q (w 0x10428382bd0352 0xb52021c02b00ca 0x30c444141879642 0x2f5c2d18809105a) (w 0x353 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,19949194714727321077596164),(6,9445872513348911407301),(7,968375087236792479),(8,382846104058011673),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,3557056532),(21,136904634491092),(22,188186834760201105790816354310),(23,15906611389),(24,62129588363351),(25,120409073991827),(30,11275534473),(31,106663500767378),(32,1121518367704514747),(33,41875732781497504155840391905552064674),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,552187454032223809698373370008),(40,13423018121),(41,1139547610694770875),(42,441399496283668516),(43,8892389092256921264297),(48,15089778950057228369924),(49,1153060609002922204),(50,9187496482633894453435),(51,117269973957713831009583108),(52,414377900465823817),(53,47834259382294),(54,1062978720179380399),(58,13691617436),(59,222656339247110),(60,828761849184886891),(61,136901480063142),(62,38884361234504947558824204052542619819),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,8892371085556134215816),(70,101167352062115),(73,491537),(75,878300893853974677),(76,7248601156),(77,562996688169050185),(78,837759151493054619),(85,117661972742227),(86,155034562297883),(90,106663500800151),(91,9187564047075007783088),(93,1139540462862434485),(98,46732801187859),(100,562979092895604761),(104,10182836931263069331474),(105,1703910586891928834940339568640004),(106,10182981059645553156114),(109,14462607681895216250904),(115,810737553594581141),(116,66195846807381092649484442),(119,152833727062034),(120,152837887811602),(121,873798943896707223),(122,62129655504975),(128,7248076835),(129,963857191877664914),(130,131957100634294),(132,68726724861989),(133,8389410861),(139,11216124832961974829088),(145,1153060609002791125),(149,495455339820146730),(152,614073272288864169763793993876),(157,68725181423645),(158,232760233473665074037199601670),(165,128655343722605),(168,88521290481813),(174,10805797016),(177,9298239969427482067052),(181,158331889221656),(184,97318457409704),(193,1135039062928982040),(195,8633918497494601580698),(196,72543371497183896128389232),(197,1044962122311000235),(198,1044962122311016623),(202,210470662604424519479910858758),(206,10773132750418941878306),(207,103915862605979),(211,94569275629730),(212,9298240005718211707067),(213,98967590576290),(214,98967590600869),(217,161630893957154),(218,161635054706722),(219,1121499123834806441),(223,128658297012318),(226,4827787959671130974814731198939299),(229,819750800968704162),(230,1035923583082487970),(232,136905372278937),(235,75262569062031781549850772),(238,1677910021),(239,8389304349),(243,8892402629447102455981),(245,614090803816416128958354473145),(246,8597200652481160618147),(247,508946892819038233),(249,72544109294885952004866184),(250,842270998732849320),(251,9187406393047214530718),(254,8633977015148269445156),(256,2535516627715993734297959197097988),(259,111608014422123),(264,138554169589859),(266,163830521225250),(270,1053968770064572488),(290,1080992567657357396),(293,3020234790),(297,1369155862660481064),(298,72543371497177297984553013),(300,1044962122311262411),(301,1080978823360118984),(302,12175729348854992699467),(306,109956867629073),(313,13020618931),(325,8781713157805590405283),(328,7181492294),(330,131957100298334),(333,623985859731288791164556370072),(346,1135039063197663292),(349,616558219569349973360910762130),(350,8560329705973794521246),(351,1121523313359118505),(354,918837140468940970),(355,1486237360290619461),(371,1486240109874995269),(373,323987199351478557092432730684129012899986),(377,16980517045),(378,46734814650397),(380,7379535345747312844825),(388,1153060607526346933),(391,25692219556204164505796614),(392,72241398346230269196869745),(395,8634031088584394416212),(399,382843355748802585),(400,1080992565509857332),(404,61028734484559),(406,11207548969),(409,1139540462862295221),(413,11953868503918762827842),(416,129205166956698),(417,102816485318804),(418,626468994619286449688080244892),(428,56631426211919),(429,12027664488512367419458),(430,12027736546106405347394),(431,12027736550504854519879),(432,12027736550504854511682),(435,4899495972),(439,963883583378350274),(440,64079857656643871470452887),(442,1035945575865450695),(443,1058467972988494019),(445,8389533799),(446,8855491096660711178348),(448,8486258940773044551712),(452,1062978719843958959),(453,18777556433574561527267544702977622020),(454,8855491097756531785776),(455,67103463590368790980288686),(477,8892402629444485013660),(490,1135039055815106667),(492,76170148956027783652507772),(505,8389533741),(507,963885232645791938),(508,954862088324022309),(511,70729982767761952366329962),(519,1513254010252525640),(520,33852800970086372360650758),(525,9740205156482844753944),(532,842274297536159913),(537,14647124667723489001476),(538,129205234262179),(551,215510655049734),(558,138554573111482),(560,72544183293560018309496978),(565,11476992165),(569,116558635663509),(570,58829576937508),(571,932356736383549611),(572,7382720599),(575,139104395526184),(581,68726725238869),(588,8523364145387386757278),(601,8560329705972988919954),(602,1135039062929490006),(628,15287846144530282596244116079808397316),(630,124259512311955),(640,3505286745255512768518),(656,8560329705974667042978),(665,60480052453443),(687,139104396083420),(703,846779545692692634),(704,878304192523108507),(706,1135039063197188132),(710,117658147291287),(713,7822248250201748045976),(715,309510702373046252855443374084),(716,113261375971486),(720,138552223965364),(721,124258908332215),(723,138554573111478),(754,8781708649255543390378),(756,596758434119240251700405469351),(759,508966138702258217),(776,112161730027669),(778,68726054101069),(779,1080992566852051016),(786,8892407134145973289120),(788,1135039062929473620),(790,122610244935854),(791,8670771448846790983843),(794,8855491114255045263412),(810,8781690634858308944030),(811,91882494780252081864638493),(819,68727060791356),(836,140754468692156),(837,14499438098204019703812),(838,8389484580),(839,14647012050793696116740),(840,131953878605916),(841,14794631044877875544068),(842,68726657818665),(844,71032730672951778725888163),(845,3252489),(846,1044962120432017571),(847,463918595878494230),(848,14610163604140780027908),(849,220457315991558),(850,14942204997467551956996),(851,71939646596776409353797790),(852,213860246224902),(853,217708536922118),(854,900819987206938706),(855,1787957642791239698),(856,1769943244281757714),(857,224855362502662),(858,3252501),(863,3186971),(864,981902380739748003),(867,127008827916394),(869,3219749),(870,1541591888941272553707278082113540),(871,102266125508775),(872,139104396083413),(875,3186987),(876,3219755),(878,23576857585758250599497732),(882,3219787),(883,3219805),(885,1459212463790161989),(886,68725315903517),(887,1080995317913739438),(888,463920795237367881),(889,8855364992571938938989),(890,3252549),(892,3187015),(893,3252551),(895,3187019),(896,113262181335198),(901,130305551278274),(906,508966138702258250),(907,68725181620297),(908,382851053202612249),(909,61028600242249),(910,8855491124151589601466),(912,2515296122368746694291070814126084),(913,1139539913106489500),(916,846777347407716521),(919,1139541013624758459),(920,1135013769598091388),(921,1062978718233223331),(922,139104127639708),(924,1245189),(925,8781708649255677542556),(927,8892402629997260054577),(929,130305752391836),(931,139104396091548),(933,130307833176236),(935,307037240588836579333829165060),(937,4300326452619072284963998948040850),(939,132507057873052),(943,16980353196),(945,139103053717676),(947,8781690634857503539346),(951,59380540481577),(952,1071985919098699949),(954,117654656983057),(956,6789217068525479542932),(964,118209849516179),(966,124259109609619),(968,1071984270166769859),(972,129206912049330),(974,129206710608035),(976,382846104058011668),(978,131957099831405),(980,215510654967824),(982,62129789821002),(984,8485961683954439651356),(986,255039224581425708654194196484),(988,31133049908319793159733252),(990,267420438916577909089035952156),(992,7181082669),(993,441390150434840597),(995,131405465313438),(997,1135020367473262716),(1001,842274297670394025),(1002,113261375897751),(1004,927837192025522216),(1084,8523301092793580413097),(1085,1071986469458452675),(1086,215509513666566),(1087,23576488605835282576621572),(1089,8389492789),(1090,8389533749),(1091,130857655820451),(1092,1071983718196240547),(1093,46734747664413),(1094,126455917600820),(1095,14351864145614343290884),(1096,131953878605933),(1097,14499483139698522718212),(1098,100616455241779),(1100,6577430605),(1101,9445872498505571590354),(1102,129208120131762),(1103,102266662354981),(1106,140754468577483),(1107,76171182140350540895723674),(1108,112162871017627),(1109,1153060608599883932),(1110,60480320782378),(1112,68726859587658),(1113,70730351788228314702299290),(1114,62129789820970),(1115,1071985917487964323),(1116,2711877),(1117,1769969080590188548),(1118,7584178212),(1119,7248601124),(1120,53881774612516),(1121,9187302806956243468435),(1122,6107602949),(1123,463924643528065103),(1124,12080005125),(1125,216055914127378),(1126,56826302738912110654931017),(1128,3252519),(1129,6912770084),(1130,495452590436900937),(1131,122060489269402),(1133,136901480063126),(1134,391859901389250585),(1135,9445818464107209810096),(1136,5839167493),(1137,139100771754138),(1138,5839142991),(1139,68727060881444),(1140,3219739),(1141,103366643851418),(1142,7379535391383689535541),(1143,663631),(1144,77380144830929271837483184),(1145,8892389116449197318345),(1146,8781695141208057634985),(1147,7584145446),(1148,6912786470),(1149,7382818886),(1150,7584145478),(1151,62129319895113),(1152,8781695141208057634991),(1153,1076488967493869762),(1154,6912983119),(1156,8389533788),(1157,56630956449865),(1158,70126220762172394527023240),(1159,1884165),(1161,14227791877),(1162,495452590436966473),(1163,495454789795766345),(1165,636377653495375048526013489250),(1166,6107619350),(1167,14361993221),(1169,1153058409375244441),(1170,128651249950725),(1171,3136315825087020687397),(1172,77380144857964063808151721),(1173,1004420926081917090),(1174,50583239729188),(1175,97318457401512),(1176,328785314934104084),(1177,77380144830941916288123055),(1178,1135039062929211444),(1179,16710811720),(1180,139101912670389),(1181,1085495069048692899),(1182,70126220762173494508462216),(1183,9445872493556225515707),(1185,14228742341),(1186,59380205264969),(1187,8389361717),(1188,68723033800733),(1189,8389484636),(1190,463922444504809545),(1191,563008783870763081),(1192,414377900465627161),(1193,414379000178581529),(1194,14315015698961427202052),(1195,1040432131183288470),(1196,62129588314185),(1197,9445872475962764271764),(1198,91816603738210),(1200,85232664893613570408022037),(1201,7181492262),(1202,1053968768722395188),(1203,53881908928562),(1204,817073675336435017756311044138),(1205,1053968770869878868),(1206,1085494518219399370),(1207,29139004497942),(1208,2271860156032561458167713217249286),(1209,7584178244),(1210,115462345613490),(1212,119860459299015),(1213,8389484604),(1214,1153060608600146101),(1215,50583374045204),(1216,1153058409375244457),(1218,7181344845),(1219,8117526774615245340820),(1221,14351958748145626693636),(1222,47833655304200),(1223,59380205199433),(1225,963886879764799528),(1226,7584178270),(1227,127005875265686),(1228,9335124487216131555484),(1229,115460667646115),(1230,50583374045252),(1231,50583239802953),(1232,62129789829161),(1233,1067454278904684692),(1234,51682885672982),(1235,29140413915156),(1236,32988905938964),(1237,12684599388),(1238,112162871140533),(1239,463922444504834121),(1242,382835108740366361),(1244,59380540547113),(1245,101167352037399),(1246,7584145502),(1247,60480052453449),(1248,8744603467186022228116),(1249,13020651699),(1250,68727060914268),(1251,4612172451722599923716),(1252,124258908299445),(1253,155032951627794),(1254,50583642480713),(1255,2988701340650118127652),(1257,8781695141208057520291),(1258,968374537145360537),(1259,103915929772194),(1261,8781695141206715383966),(1262,1085494517682479270),(1263,50583374045257),(1264,828762948897120277),(1265,1139543212782231701),(1266,8117553791813754970268),(1267,9445872513348911407290),(1269,68727060938832),(1270,1153060609002799291),(1271,68726725238861),(1272,62129655382057),(1273,2877800174535338754054),(1274,100617260679191),(1275,16980517051),(1276,128656686538949),(1277,918837140670292132),(1278,15705358435),(1279,131955422748872),(1280,1153058409979224233),(1281,846779546229604517),(1282,51682885541955),(1283,112712626946228),(1284,423386199232225359),(1285,279798025736104218375938424836),(1286,64080853794336300875415704),(1287,596758434119163686108693807280),(1288,103366643867818),(1289,1135039055815106663),(1290,851279295821291666),(1291,128657827389637),(1292,131957302050973),(1293,508965588677877833),(1294,1040432681274720425),(1295,8744675525879773077668),(1296,7382818854),(1297,981901272838471763),(1298,1080980467190964308),(1300,124259512541362),(1301,103366643851434),(1302,1826926),(1303,1058449279075893411),(1304,7181492318),(1305,127007687352483),(1306,1135006073419169829),(1308,1053958868621434964),(1309,9445818464106941358256),(1311,1153058409375260853),(1312,51683154124870),(1313,6107619398),(1315,1071985919434211494),(1316,68725651185693),(1317,1067481766225600674),(1318,14295916630),(1319,1139539910891815085),(1320,8855392028460267176034),(1321,963886874597425235),(1322,1004406083547447455),(1323,981901273375367252),(1324,62129789820969),(1326,1040434330609311913),(1327,7248633924),(1328,562999986905235482),(1330,139101912670395),(1331,76170222797047272945188932),(1332,1080994218401947820),(1333,8338932739496235008195),(1334,8892402627248079315142),(1335,62129319616557),(1336,70126220951341722899071142),(1337,1153060609002799285),(1338,9298122893429356421191),(1339,328789163828871193),(1340,59930027982901),(1341,128655075287149),(1342,12079931409),(1343,51683154124822),(1344,6936804533563976655011),(1345,126458199302230),(1346,126458065084500),(1347,50583239802957),(1348,58830784667689),(1349,1153058409375260825),(1350,1053959968133062742),(1351,101167352135703),(1352,124806919282838),(1353,1153060608667197621),(1354,58830784970802),(1355,62129789599785),(1356,1324114368761503752),(1357,968375087236792473),(1358,414377900465627165),(1360,14351949740946371952644),(1362,1085496718383702214),(1363,50033483989069),(1364,12175328524639866028107),(1365,884741),(1366,59378191736873),(1368,360328106927792153),(1369,113261912899742),(1370,46732801359901),(1371,128657222557782),(1372,59379332751396),(1373,14160773170),(1374,50583239565331),(1375,8389492781),(1376,2751758353),(1377,46734747705364),(1379,68726054035529),(1380,129205166956638),(1381,8523224525002509721750),(1382,14499523693536048365572),(1383,3557138452),(1384,46734143701000),(1385,46731190542344),(1386,1080992565509873716),(1387,1080990366486618164),(1388,128654940856372),(1389,8892402627248079167657),(1390,6912925775),(1391,56826302738952798155849876),(1392,71939646596776409353871518),(1393,51682885197843),(1395,51682885148691),(1396,230284051237417362433687814148),(1398,8389042221),(1399,68726389317673),(1400,900763910636969992),(1401,1024045),(1402,98966449619093),(1403,3557105671),(1404,8781690634857772146863),(1406,328801260268757017),(1407,423388398255448090),(1408,129206710657187),(1409,129206710624419),(1411,51682885673030),(1412,563012083210625065),(1413,8781695141208057569449),(1414,990909030104334357),(1415,802216278506893307816316559429),(1416,50583642480708),(1418,66498779337643690846019736),(1419,13624737989),(1420,60480052076579),(1421,328785315336847385),(1423,101553901260615070033190937),(1425,5839142919),(1426,140754468643004),(1427,6913015815),(1428,7584202769),(1429,52232507220041),(1430,328785314464317460),(1431,1747441190875791432),(1432,130306356609221),(1433,62129588052009),(1434,117661368910023),(1435,382846105198862361),(1436,1067457028019355804),(1438,382835107062530056),(1439,382838957232504857),(1440,121510330073178),(1441,139104395952316),(1442,423388948615307290),(1443,7382720591),(1444,76473265944734366996922555),(1445,8892389116999288766630),(1446,6912958543),(1447,92370051023005),(1448,32988905807891),(1449,9187518980837935972488),(1451,571995401465880107155968999574),(1453,28714792440726411429412868),(1454,103914654646424),(1455,5503361059),(1456,127005875413161),(1457,54429852540964),(1458,59377654865956),(1459,7822266266799079358613),(1460,77380144857964063808143528),(1461,163830185680935),(1462,102816283992218),(1463,382851052867067929),(1464,1076489519061254295),(1466,255044061059598023755265261572),(1467,614076899140119002643371966626),(1469,7859159753297432559769),(1470,127008828211346),(1471,968387181864665239),(1472,1053941277240696884),(1473,981902372685652036),(1474,1724175665335251888982071854546948),(1475,14124447072712326717601454937149063172),(1476,66498779337643682792120370),(1477,75264229494198190269325506),(1478,616566079173800140566827647142),(1479,391859901724794905),(1480,1139513522209980564),(1481,59379332751380),(1482,62129655570480),(1483,62125158744100),(1484,8892402629997261037744),(1485,1751954682080706564),(1486,596757225156504625426975752354),(1487,118478862735219878479077401),(1489,59380205002793),(1490,563000536661114930),(1491,3431477241615011430436),(1492,445903097857089556),(1493,77380144848956864553386152),(1494,124806852034710),(1495,230284051237439880431824666628),(1496,3557179437),(1497,8633553650942625546268),(1498,7584014415),(1499,47834460561437),(1500,47834460725325),(1501,954870333856481429),(1502,50583642480660),(1503,1139540462862434491),(1504,1080992567791370308),(1505,7181320242),(1507,68726725189709),(1508,8389304397),(1509,139100771754154),(1510,1153058409979240617),(1511,8781713157805590503619),(1512,37386952409108),(1514,1139531116543770772),(1515,124258908332213),(1516,1135039063197188164),(1517,7181205540),(1518,8389451853),(1519,68724644552745),(1520,1751961285123244038),(1522,7584178218),(1523,139104932823228),(1527,47834259382345),(1528,495452590437032015),(1529,1058448728716075162),(1530,130307363242181),(1531,68725584338964),(1532,68725584339004),(1533,124808261599429),(1535,990912328102273171),(1537,124808798503109),(1538,127007687327907),(1539,12396716462477425541128),(1540,32988905922595),(1541,954862085438406740),(1542,69519986937908557700677782),(1544,8855473093253559672903),(1546,131956831862878),(1548,47834460635158),(1549,139104932954332),(1554,828762948696236119),(1555,117661972774995),(1556,1080981572541087827),(1558,101167352135719),(1560,138554573144173),(1562,127007687401635),(1563,131957099831356),(1568,6936791021115222990996),(1569,1135035764393869423),(1570,68310876637340193592213667),(1573,131956831895663),(1577,56629412667433),(1579,918837140468826260),(1581,8781690634857772146857),(1582,824258248618221716),(1584,122608030015637),(1585,995395035397914781),(1587,1135024768069632083),(1591,8855491115355361476676),(1593,131957100691550),(1595,131957100691567),(1603,1040432131183337622),(1609,76170813101875824142565458),(1610,846777347407683748),(1611,8117553796212875280533),(1615,990912328102043799),(1619,51131317616669),(1621,124258908389559),(1622,102266662002749),(1623,9187424405246566531220),(1624,1040432681274720431),(1625,66499000716590270525923474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2422355 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c2f686f31341 0x4c32a87cb0fb2 0x3a20e1c5070c5a 0x16c425c83b1114e) (w 0x70c036860d0412 0x15dc03280410352 0xac61a802b0086 0x7c2bb83108087)) (q (w 0xac29087670e62 0x3a60218447088a 0x6a600a820505a9 0xd040c286131719) (w 0x3a40d4808505aa 0x193c222843f096e 0x194020802b0086 0x67c1d284c28087))) (q (q (w 0x19fc270868914ca 0xac276865108c2 0x10c020850700a6 0x1114029846081d3) (w 0xac02184ed01d2 0x7145c582ea8087 0x6a404283410c26 0x9d46028a29096e)) (q (w 0x1942768043003a 0x1592021c0410056 0x2da029c403080e 0x14c00b8609031a) (w 0x62c01940658ade 0x14c03284b30026 0x10c02085070ade 0x141c00a40658056)))) (q (q (q (w 0x15bc02980651276 0x10e020802b0086 0x61a00ac93b0029 0x14e042807f04ee) (w 0x1bbc12180330101 0x204120803280cb 0xdbc03289db0ad6 0x1042818505093a)) (q (w 0x10c29b853b0a72 0x265400f40658056 0x7e29d85390d8e 0x299405bc8a517fd) (w 0xad4074c67f09c2 0xac021853705ae 0x13e400f812f059e 0x10401580430c9a))) (q (q (w 0xcc5b6807c831b 0x4c46180e90b42 0x7c09782cf025e 0x10427c8505031a) (w 0x15dc29b85390c9a 0xac02180650aba 0xac5be8042803f 0xcc11d893280cb)) (q (w 0x1a0c28280650026 0x10400f856f0a2a 0x7242b540138056 0x13c1b786090067) (w 0x12840fb8a3f093a 0x10428185050d06 0x7c2b780430a72 0x14a009c0130056))))) (q (q (q (q (w 0x14ec29b8013025a 0x4e01580430a72 0x1de200fc60d0b61 0xc6c15e40438ea6) (w 0x277c423404f84b2 0x2872032c5f110ba 0x1834585407d8566 0x3450a846281d3)) (q (w 0x10e427383090ce2 0x2c5c5fa85b0801b 0x7ca0c6cb170b5a 0x14e4328419f8382) (w 0x70e18d87908353 0x1fa0e2c97b1071 0x201a0e7c5390a76 0x19c20f9c81b1746))) (q (q (w 0x286459c41f7927e 0xb243a1867483ff 0x8c615682a2840b 0x8ce29c853b0101) (w 0xc9211cc59510b9 0x24e44e0423f86c6 0x22e416342438176 0xc6c45942478dd6)) (q (w 0x23ec438427787fa 0x9de13b84c4856b 0x21420f8c95d03e1 0x213442a883f1436) (w 0x19c40ff866c857b 0x20bc44f847483ff 0x25ec42b42c79072 0xdc4f942cb90a6)))) (q (q (q (w 0x63c05f8b9085d7 0xcdc46084570613 0x1e3a188c8490a56 0xc6601d80371832) (w 0x8c2035c0ef00d5 0x282a118c26701ee 0x238430f861d1772 0x16e430f43479652)) (q (w 0x89c1074373849e 0x89e29d8778841f 0xdba0c2c1850395 0x318c15d43a18636) (w 0xf462bb89808577 0x2f1a1fdc9c713e1 0x17c43d643fd8b96 0x101e3268c5a880b))) (q (q (w 0x1d2210c19508ad 0xa644fd80e5046a 0x13c449c446184d2 0x5c411d82cc88eb) (w 0x1a842198ae88477 0x226413d82e50c92 0x1f04295894b12f6 0xa1a24bc68d0326)) (q (w 0x216225bc2630182 0xd7225dc427084a 0x269423489f3000e 0x13ae35986fd084a) (w 0x115a276c2590769 0x15dc32d451393c2 0x223c16d89548a2b 0x19245af828904c6)))))) (q (q (q (q (q (w 0x19b4177875e8a3b 0x150633f85218cde 0x40410d81d50d99 0x21fa0eac8bf0c3e) (w 0x1d7a10dc34d06a2 0x19a1a6c6710bba 0x12ec51140678b8e 0x15563038b6886a3)) (q (w 0x2eaa224c4491809 0xa7462b82e9083a 0x169619b884a8abb 0x21922dccbf708ae) (w 0x11222ecc86b0b76 0x124c00c826b090e 0x177653d882c8893 0x20720e2c1c51079))) (q (q (w 0x1f1c22485070082 0x14ec2b285690c0e 0x15bc3418493147e 0x112619b8a5e8083) (w 0x2084414881f0bba 0xd4425d884c8bbb 0x20f44a7883886a3 0x124c24e882f1062)) (q (w 0x1045ce8527154a 0x15bc3418a3f1302 0x28ec16245e385e6 0x15ac0e5823d0482) (w 0x18940b08510847b 0x57414e855d005e 0x181c304818708e6 0x19342f18013047a)))) (q (q (q (w 0x248c5528041173a 0x124c4c08a3f090e 0x1552017c56f0d06 0x1061b783f70112) (w 0x11ac11ec2cd1039 0xbc32d828d051e 0x2604243849d0082 0xbe2b78683147e)) (q (w 0x1772020c52b1051 0x15bc51f849d0926 0x62c2d8428d8d06 0xa3430085670396) (w 0x7429c8b9d0636 0x1a0c51f8981005e 0x29c2017c2f30ade 0x111422384b30376))) (q (q (w 0x2bc02141cb8c96 0x20c4ed40af8ef2 0x73e29d81cf0466 0x2d14146c3eb0739) (w 0xb1600380a314c2 0x192218dc0a51749 0xc6c068827d1736 0xf244aa86930d6e)) (q (w 0x19842298223028a 0x266213ec42717f2 0x18a18dc06f0406 0x270c15444b389de) (w 0x1f542cc80170e02 0x13ec4de40179566 0xd36397834c8aab 0xe722aec169022d))))) (q (q (q (q (w 0x13ec09e8469061a 0xd342904567885a 0x984131887e869b 0x104602284108b33) (w 0x177626985c10cc1 0x15a22f1c5b5108d 0x5a18eca71063a 0x1fe041808100fe)) (q (w 0xaec0ab818103ad 0xb34115876300ea 0x19bc33883dd04d2 0x55c0eb408185da) (w 0x2c44ad408380de 0x64041807511d6 0x19bc33883dd04d2 0x139c009408385da))) (q (q (w 0x19fc04180808163 0xc8c20b83b28103 0x20e2d6873b0c7a 0x200c0ebc2b31051) (w 0xc8e23c88228577 0x34a1eec4270de1 0x140108283028a 0xab454d40058326)) (q (w 0x2104008884c81a7 0x2d2a2b4c7e70ffa 0xf0c4f845ad8a6e 0x2f742ff86610c1f) (w 0x1acc44987270b9e 0xd94536462590fa 0x18ae495847a86cb 0x18b63048607002d)))) (q (q (q (w 0x18c60e085730b59 0x16a21c5c1490715 0x14dc2eb863b079a 0x22f443346378c02) (w 0x111403f463d90ca 0x183400b463f888e 0x193c50646558c16 0x19de11a81a68c9f)) (q (w 0x15fa343c5f10fd9 0x37403f457f8416 0x1a2613f845881bb 0x2124425837b1089) (w 0x1b1e0be81b28d77 0x75653785c903a9 0x1106221844100fd 0x1102221ca03052d))) (q (q (w 0x9a416946d3945e 0x1a2c19788928dd3 0xa240a48b84865f 0x3340108549096e) (w 0xc7c323838a8dd7 0x3342e486eb08ae 0xcc4323851c863f 0x153c56782870792)) (q (w 0xe2e0cc85291372 0xa2413182db1709 0x147656782870042 0x180e3018605002d) (w 0x44408980a101a9 0x3563418bcc8143 0x1bae00e853b14e1 0xfde1b783f711e1))))))) (q (q (q (q (q (q (w 0xa622aac5551099 0x1fa070c0e1055a 0x156a135c26b04da 0x14d629a864902fa) (w 0x1b6a377c5bb1005 0x1b6e1f581fb00ee 0x1d411785190c81 0x19b4337815909e2)) (q (w 0x3ec01f41598cfa 0x20c400887e0807f 0x17842ea874a81f7 0x2f3440e415982b2) (w 0x13c633e815913da 0x14663168929002d 0x13a05ec0bd00fd 0x3ec40545e18a72))) (q (q (w 0x20744178a8b0fee 0x13c40ac8a7313da 0x3ee24e84930cfa 0x202c41882f90fed) (w 0xbe62b4881082b3 0x13c64098427101d 0x15bc33e81230055 0x27dc40e412381f6)) (q (w 0x1ffc21387fa8ad3 0x210c213883e8c83 0x19f64fb88308cdf 0x66446086f18926) (w 0x19bc2be86410c86 0x48c24980fb0af6 0x1e244cd80428c83 0x13c415782670b26)))) (q (q (q (w 0xd44211848f0c82 0x3ec09184930afa 0x1bc421388248087 0x20da021c1230086) (w 0x13c641984fb129a 0x27dc07d856f0086 0x4425087e88c83 0x15f432087ff1026)) (q (w 0x314a320c12301f6 0x27dc405466f866e 0x3ec2be847f0cde 0x200400887ea88ff) (w 0x15bc2be847f102a 0xbcc320848f01f6 0x11fc4fb882e88ff 0x20ba23fc0fb0af6))) (q (q (w 0xa9a247c0fb0af6 0x13c441a4115822a 0x48c07d856f091e 0x20c2021c9f70086) (w 0x27dc021847f0902 0x3ee2e68b948087 0x2162091c8ed1061 0x2dc006447f890e)) (q (w 0x4c338849b14ca 0x2c633f800d8162 0x2c6058867f13cd 0x240c0428233009d) (w 0x13b2027c4010c26 0x13e02781c3039e 0xf4c2f3823717cd 0x207205bcc1b0086))))) (q (q (q (q (w 0x14ec5148cb311b6 0xac05b801313ca 0x11140d441c38162 0x4c4f281c300fe) (w 0x2de05b80b10056 0x2ee0388a190175 0x7fa05bc043016e 0x2c400980b70cfe)) (q (w 0x41444d40b78086 0x8dc5348c97195e 0xf44223866d0ce2 0xac05b801303fe) (w 0x128433f80430162 0x127402840b189c2 0x146c14d84be816f 0x2c4223826d0a2e))) (q (q (w 0xac2bb89810026 0xe9402740b18572 0x72c486807f097a 0x127428d848700a2) (w 0x15dc4c0802f0a2e 0x13e05882b90056 0x6aa058c52b1071 0x2d4c49e86eb045a)) (q (w 0x14440e82b30382 0xac2bb8013093a 0x124c2508487009e 0x4160e382a0809f) (w 0x6a633884f71155 0xbbc39787630cd9 0x9bc06941ab8352 0x72e0718c5c8387)))) (q (q (q (w 0x190c330844d0a95 0x5c30586a6839f 0x8ce21288e4845b 0x1fa074c0e90459) (w 0x19ea136c78d0f32 0xf04229429b9896 0x1a2177c4270992 0x212a034c4270992)) (q (w 0xf0643b880703de 0x11164038b1b1095 0x1fac42281ef10dd 0x6408144479002) (w 0x6600c81328207 0x4ca09ac01b0269 0x27c03f401b8036 0x4ce21e807e813f))) (q (q (w 0x1fa059c0b300fd 0x4bc03f40b98172 0x36606c807e825f 0x1fa06bc0d700fd) (w 0x4a403f40fd81fa 0x496092807e8253 0x4ca03fc0df00fd 0x21e413940df8876)) (q (w 0x34e13380d28267 0x38221dc26f17e5 0x4a402940e184ce 0x10f6220862a80a7) (w 0x7c2226c27316ed 0x17c0ea41f18a52 0x120659386dc83ab 0x15342a58193065d)))))) (q (q (q (q (q (w 0x191c02a432f9176 0x31c14340558c86 0x9f45fb448f84c6 0xb640cd8b6484fb) (w 0x2f7436e42d98b92 0x165a276c9710937 0xf2433044f18bba 0x115227bc4d3133a)) (q (w 0x184e26a857b8196 0x109c25682c5023d 0x18ae1d3809e858b 0x19060e081330551) (w 0x2d7a337c899150d 0x20ca353c19300aa 0x20bc1ee86eb890e 0x20dc41a8831093a))) (q (q (w 0x11c21eec4930056 0x2bcc100447181d6 0x1d243db878309a6 0xacc40e4201884a) (w 0x20f433f865b02b2 0x1f8424e844b0402 0x48a0acc6eb0942 0x5642bb85750942)) (q (w 0x48e22583dd1016 0xb20acc0c308ad 0x7bc4c68ab1081a 0x1e0c22b8147008a) (w 0x564017883b0f6e 0xcdc1ee84a10fc2 0x48c419844b184e 0x19420acc82f0fee)))) (q (q (q (w 0x14dc1bb81ef84d6 0x132c41a804f0c7e 0x19fc028883d121a 0x15dc1e884a10a2e) (w 0x48c26381590572 0x48e24e848707ba 0x22720acc79d00fd 0x124c4184201886e)) (q (w 0x99c08241238246 0x48c4cf42b9855e 0x124c418882f184e 0x2422091c49d090e) (w 0x2af45c343778996 0x2e9a1e8c97f08a6 0xb745fc43dd8a8e 0x239c13d86628dd7))) (q (q (w 0x2352378c5290c92 0x33402346f38bfa 0xf2c1e2845b070e 0x64c550869712aa) (w 0x153c4a281990336 0x36a1c3c3370c86 0xf2c1e1832f155a 0x1a0425940db80be)) (q (w 0x24142fe8bf08967 0x2d40af801a8bfb 0x1c040af80188e03 0x1c062dd87ec8033) (w 0x214a381c5bb108d 0x16ec42e47118b76 0x1f3424d886c8e4b 0x2eca395c5bb0ba2))))) (q (q (q (q (w 0x3f2396c5bb0ba2 0xdac1b680ff002a 0x9f6265827c802b 0x27321b6c5bb10d9) (w 0x3dc25147318996 0x4b40c388d7132e 0x4cc50e473784de 0x18b412b8b988e97)) (q (w 0x7044ee8571002e 0x14e401f82a884af 0x4cc0e08adb0a76 0x1d4e2d987a504ae) (w 0x190439680eb12dd 0x251c1e5867b09fe 0xaac5c082b10e02 0x19063a985ed0e96))) (q (q (w 0x190439280ff0551 0x16cc0e0813304ae 0x124460141338f4a 0xe4c31d817100e6) (w 0x3cc00b803d082a 0x29b42b587910392 0x1a7409985b30c5a 0x176212bc7a50ae2)) (q (w 0x267448e84c7193e 0x22c3888943064e 0x3ac39287a50922 0x95c07b803d0cba) (w 0x1c4212bc4850266 0x11b421286418922 0x1c9412b834901d6 0x158c1544257890a)))) (q (q (q (w 0x52c09482d08ea7 0x18ec0b88225045e 0xaa40e48563002e 0x15c42d9841f132e) (w 0x1c0c12b81330f4a 0x1a74029422584e6 0x95e0a587a50ae2 0x95c3168033002d)) (q (w 0x1e943818571044a 0x27e41c7814a8067 0x176433d84f90116 0x4cc0838479007a) (w 0x121439286090bda 0x1e941b185710f22 0x127c38042258cba 0xce3818033044a))) (q (q (w 0x1934112c1f50295 0x181c1b284150c76 0x15c409980330112 0xce3d285b30e06) (w 0x2d448e82770bb1 0x15ac201895701d6 0x1e94303865d0382 0x14e429d864d0c96)) (q (w 0x2d6044864d044a 0xda40a5827303e9 0x22405a8adb0aca 0x1c0205ac7a50c0e) (w 0x4ce38886ef0022 0x176427c87371071 0xde42dd84790cf6 0x18b430485ed0066)))))))) (q (q (q (q (q (q (q (w 0x52e32e87a508ca 0x1452099c4a10265 0x1a0c24981330566 0x52c0178b810066) (w 0x3fc3a941338f4a 0x1e9431681330e4a 0x11ec4cb84408297 0x4cc392850b01fe)) (q (w 0x52a112c7a50c5a 0x4cc392836b04e6 0x2eb457c4133844a 0x7042b5414b8392) (w 0x2fe42ec41c98ae6 0x25b418187110756 0x6bc00b81e308fa 0x44429c856d15f2))) (q (q (w 0x11407580ff01fa 0x197444484890e02 0x4cc0e486ef0066 0x142c00b42258f4a) (w 0x11ec0a582578a12 0x4cc4448441044a 0x23bc09f872c8297 0x2cb41c28111078a)) (q (w 0x15cc38086ef008a 0xaa4075801501f2 0xd2401987a50932 0x560a5836b04e6) (w 0x1140f1873f0709 0xb7402981c4844b 0x89438080d31702 0x6bc3d285b30cba)))) (q (q (q (w 0xcc13980ff0552 0x15844cb83490266 0x3fc15481c10dde 0x52c1b58273002a) (w 0x283c05a836e802b 0x15cc56d81c90a72 0xcc1bc87a50b66 0x2d600a87250266)) (q (w 0x1c4402284950e01 0xd3c11988ef070a 0x125449887008267 0x77c0a181470e22) (w 0x52e1e581330e5a 0x1cb40e2c2e10cc9 0x4cc2e7814b044b 0x1c9401980b50dde))) (q (q (w 0xdb400aca7b002a 0x4ce2688a488067 0xcc59389250e55 0x126a0a5c01513fa) (w 0x1bcc59389250f9a 0x9de019801513fa 0x24c2168c2ad16f5 0x13b4181c169028e)) (q (w 0x19ec2fc85d104ee 0x24943d286190de6 0x24c4fe8033164e 0x1cb213bc65f002a) (w 0x19921a7c5cf09a2 0x1ed424d82e109da 0x2c9c2ad86f30ba2 0xd4c21784310eea))))) (q (q (q (q (w 0x24943d286190e4a 0xd9600a803313fa 0x1c0413b80930a01 0x197c59384650912) (w 0x27f41b286f3069e 0x1bcc1128033002a 0x544fe80330b9e 0xe7c1958312844b)) (q (w 0x21f405486e50d16 0x14d4148869f1486 0x2c8c3248add0eea 0x24942e7872506a6) (w 0x89400a803313fa 0x77c23e8710844b 0x1bcc11285cf0e5a 0x896019801513fa))) (q (q (w 0x190213bc65f08a5 0x896112870303be 0x27f411285fd0295 0x1992019c033002a) (w 0x99c03c414b89a2 0x1fa4066884e80f3 0xd3e19b8b82844b 0x2eea15ec2bd10a5)) (q (w 0x1de432780b3169e 0x221c22043658ca2 0x2f9443a436d97ae 0x24bc31d438f90ee) (w 0x17dc5a3418b8316 0xf162bc88f48757 0x100e3548be1168d 0xd3220ac3310a9d)))) (q (q (q (w 0x284c438442f8cfe 0x1e615780788933 0x2eca276c13f0f61 0x198457984d1099e) (w 0x21cc43a88650bee 0x142e2f885099862 0x2bcc26884cf0db9 0x1f443b2879f0cc2)) (q (w 0x30c428588670bf6 0x142628483d50a12 0x124c285c0130245 0xffa284c5090ac3) (w 0x15d42bb85f10942 0x6222b1c27918ee 0x15d42bb85630942 0x48a0c4c27918ee))) (q (q (w 0x153a2b1cad50102 0x6242b145138a26 0x17c443241898a12 0x124c0c4450990ce) (w 0xffc15788288313 0x62432d849d03ae 0x290a0ebc67f0be2 0x12840eb43ff8692)) (q (w 0x14ec03f41d78926 0x1b5454c45638a72 0x127430b804500ee 0x1e6c2fb855304a2) (w 0x31dc2f886870f9a 0x19426585088aeb 0x200c24e8487009e 0x21d424982450aea)))))) (q (q (q (q (q (w 0x13e25085f103ae 0x91424e89450c2d 0x197461888730a56 0x952032c04f0926) (w 0x127433f865b0566 0x19443b81890942 0x28fa0ebcad5009e 0x19443b81d70cfe)) (q (w 0x20ac2498189009e 0x1fc14c404f809e 0x626076887e80cb 0xeca0ebc70d081d) (w 0x9562d585af0802 0xabc13382b906c9 0x62e0c585aa8573 0x214a1b2ca571099))) (q (q (w 0x9521d9c855132a 0x44a12ac01d0a7e 0x25820a0c141028a 0x1a84362868f0616) (w 0x2aec5c444018d26 0xfa41f784aa8aeb 0x1b400b43e986b6 0x181e158858c8bf3)) (q (w 0x23ca304c96108b1 0xfc41ad46418a6e 0xd6e58c81b111f2 0x217a15acc430569) (w 0x2dc4152464f9486 0x24a32dc5370ada 0x1a1e14e865f85ae 0x23aa132c2650f75)))) (q (q (q (w 0xcc331469d88e6 0xa5c15687b28d3f 0x24408987a70cbe 0x1a1e34380bf011e) (w 0x29f2049c2dd0125 0x63c56046878d0e 0x9a43db46878d0e 0x1efa343ca7d0d0e)) (q (w 0x99624a849f04ca 0x23d41a4857915e1 0x1f240e085370ada 0x2542f885f30f9a) (w 0x17b434387ab011e 0x197c14c40959652 0x23c0488113017e 0x99c34387ab0556))) (q (q (w 0xaa2047c2650f4e 0x1f5a048c2a10c0e 0x1ebc3db809313ee 0x2543e8408f811e) (w 0x49403a408f811e 0x23e04787b28127 0x315a04ac64b0639 0x134c543426581ca)) (q (w 0x219c0218868863b 0x4841d380748c0f 0x197e10582030252 0x2b42343c529164d) (w 0x1e2c36ec0350076 0x12743c346ef8926 0xc0408846ef8dde 0x78c01b80d30ee6))))) (q (q (q (q (w 0x78e3bf80350072 0x1c0601a80371679 0xc640f18af70ef5 0x18b457041e38f16) (w 0x123436e87868e07 0x1dfa18cc78b0632 0x1dcc380877b16c2 0x1e2c0f187770632)) (q (w 0x12440f1c6870f2e 0x123623e81e28633 0x2d644186310169 0x2f5429287a30d0a) (w 0x290c27c879309ba 0x59c246878f08de 0x444193840b017e 0xec1c18385021e))) (q (q (w 0x1a1c3cb8035006e 0x1bbc18c878703c6 0xc9c586810e8223 0x11b421180350706) (w 0x1e4c0f184dd006e 0xec18c87871486 0x59c24a877282cf 0x2d843bd416783c6)) (q (w 0x1e3c24187730222 0x1a1c3cb81e302ce 0x1dec0c781ca8223 0xe401a8af703c2) (w 0xe0c3c3403983c6 0x13742318491064e 0x10b40878793017e 0xe43b98b230846)))) (q (q (q (w 0x78c01a80370076 0x1e3a01ac1110eee 0x1dfc0f1803508fa 0x21844bf8856806b) (w 0x15e429b80e8806f 0x5600a86608073 0x12aa005c0350015 0x132c1ab8615073a)) (q (w 0x1c14583852909f6 0x2b7427d8a310d66 0x1ed201dc08f006a 0x23c4aa40e9811e) (w 0x4460478892821f 0x1820b3c08f0d41 0x23c3524061811e 0x78e04786928397))) (q (q (w 0x1de01a808f00ed 0xc6601a808f0d45 0xe0e01a808f0d65 0xe1604780350d51) (w 0x102e01a808f0d55 0x11be01a808f10f9 0x1a3a241c035111d 0xd4345448d806a)) (q (w 0x1a2e0478ae88d0f 0x2a82347c0351175 0xd45664693806a 0x1a8e0478b5a8d43) (w 0x1ea2352c08f0f71 0xd422746a9811e 0xd40478194889f 0xd4047802c832b))))))) (q (q (q (q (q (q (w 0x23c01a8b74805b 0x10ce01a84328d57 0x4f601a808f0279 0x1ace01a808f17c1) (w 0x13a236ec0351735 0x165a274c08f006a 0x14022cbc035011e 0x1d3a280c08f006a)) (q (w 0xd418746ef811e 0x23c505430f811e 0x23c3904701806a 0x120604784808e23) (w 0xbaa390c0351315 0xd41a342eb811e 0x1b3604786cc868f 0x104601a808f0821))) (q (q (w 0x125e0478035092d 0x108604780350841 0x1c9601a808f1709 0x13ae01a808f09d5) (w 0x159e04780350acd 0x166604780350b31 0x189601a808f0c49 0x147604780350a39)) (q (w 0x86e01a808f0435 0xe2e01a808f0715 0x19a002c08f0009 0x23c18f4067811e) (w 0x23c0ea431f806a 0xd404786da83ab 0xd404784f08db7 0x23c01a849a89e3)))) (q (q (q (w 0x23c01a832e8937 0x23c01a83d0865f 0xd4047840287a3 0xd404781888807) (w 0xd4047827c8313 0x1cae0478bae84fb 0x36e01a808f01b5 0xe1e01a808f070d)) (q (w 0xd601a808f0801 0x43a047c385021d 0x123420544018906 0x2bcc0ef810e8e5b) (w 0x170c2e0810e8e6f 0x170e105862e8b83 0x1a2a317c0330cc1 0x1d3e10f873f8292))) (q (q (w 0xb3a3a9c3c70e7d 0x9bc0c3475b935a 0x444001839a8ec7 0x52410c83bd094e) (w 0x1c5409586630cc2 0xe0c382846f0be6 0x3d433d4003932a 0xe00182198be6)) (q (w 0x2cba1dec47d10c1 0x71c04a4715870a 0x11ba04ac0df086e 0x14e411f47678dca) (w 0x1dae04a8caa847f 0xe723b6c26705a1 0x9c415047738ece 0xa861e087f084e3))))) (q (q (q (q (w 0x6ca1e0c5df0ce5 0x22aa2efc40b11a2 0xb223ac97d08ea 0x1acc33d402d8186) (w 0x127442146738b82 0x26045c788128eeb 0x7443f486830afa 0x213c435837b10ce)) (q (w 0x74623f87750926 0xafe41a82bf1049 0x21620e8c1d110c6 0x121c421847f91fe) (w 0x7443038863093a 0x29620e8c2bf0ca6 0x7443ff8865009e 0x17dc23742bf8c32))) (q (q (w 0x1e603c88248afb 0x194c303842f057d 0x74434a87fe857f 0x181e15f886510d6) (w 0x21aa329c2af1049 0x204c43282bf00f2 0x9a422140798c0e 0x12842c988248887)) (q (w 0xa4e0e884430526 0x1de43ce84870d81 0x74403c82690526 0x219a149c6530926) (w 0x204c15f886b110a 0x180431c44438526 0x237c00b46078ade 0x734154815f0c06)))) (q (q (q (w 0x80c104823b0c0e 0x1a0c21a82cd059e 0x21ac44185b304de 0xa4c4098079057e) (w 0x57e412844303a2 0x7d417d814f0875 0x234a0fac26f045e 0x4dc4a3868b066e)) (q (w 0x127442181990eb2 0x181c43185cf0ba2 0x16cc0af882503ea 0x221443386831106) (w 0x7443ff82931026 0x8be15f886b00f2 0x95400c86051819 0x1d41018b6d0106))) (q (q (w 0x1e40fa8607045e 0x2094137815f0b42 0x219c44185b30d06 0xa4c40981d1110a) (w 0x164a03cc2bf10d6 0x20e15784930942 0x1cda03cc0790245 0x1774312415f8eb2)) (q (w 0x19ec1c2815f00be 0x17e28081df0eb2 0x57e15880f30549 0x10020e8cad708f1) (w 0x620fac0c7019e 0x1b642374019829e 0x5fe0bf81cc845f 0x6120e6c0df1139)))))) (q (q (q (q (q (w 0x14a428941858482 0x20b415785a5084e 0x1e4249885710e2 0xdc446d423b8ac2) (w 0x20b41338493055e 0x9040c782a08483 0x99c11d802f00fa 0x6e42e1407d905a)) (q (w 0x1f45b7881a8373 0x1e421385a50fe2 0x128424988570ac2 0xce4264899c80fb) (w 0x1f624e807c8477 0x20a440f84491041 0x200c15d85148483 0x444a2852b13fa))) (q (q (w 0x4452f87ec8023 0x15042d9842f066e 0x4603e84a10cfe 0x1fe41598c25126d) (w 0x13c424884714b2 0x121c2aa404f8086 0xc5c159851510a2 0x10bc249808110aa)) (q (w 0x19fc00680790086 0x954008863484ab 0x1274021826f009e 0x1e4249842f0102) (w 0x90403e867f001a 0x10bc2a084930b66 0x36091807d093a 0x15fa008c0a31395)))) (q (q (q (w 0x9422c404388e6 0x232c256404f8052 0x20627d88e508de 0x142a120c4cb0d59) (w 0x267c40642558896 0x1e42658427093a 0x1bac03c429384aa 0x207a149c29304aa)) (q (w 0x127451f82a5869e 0xac03c84cb0d06 0xaee2258293005e 0x210215fc337103d) (w 0xee21388450076 0xec4668529104d 0x19645fc82d7084e 0x1274225802b00f2))) (q (q (w 0x2ba01dc293005e 0x99c15788db0206 0x280422582bb0076 0x21414986830942) (w 0x2be5eb881c8077 0xa9201dc4870075 0xac03c84cb093a 0xa4c01784870896)) (q (w 0x20c0bf807a8207 0x1a0c500802f0206 0x90201dc03b0526 0x112c12a807906a2) (w 0x95403c407b893a 0x99c15180eb123a 0x1ee149807b055e 0x9542e2848b00f1))))) (q (q (q (q (w 0xee01d807b10be 0xea03dc3390e29 0x93c07d403b890e 0x14e406c82268107) (w 0x9641d040fb8a76 0x12ac1ab87728207 0x13ec29486ab06b2 0x205c06687ec82ff)) (q (w 0x9065a68384844f 0x1d443fd8aef021e 0x95626784d110a2 0x21341a883651299) (w 0xac24e8487107e 0xae249803b10a2 0x13b212cc2330709 0xb5c1c082890bee))) (q (q (w 0x59a149c5b30cea 0x302409f81b511a2 0x4fe3ae83810512 0xa4a152c2d70ce9) (w 0x18844f883cb0b92 0x9440cc81d3098e 0x94431185c510e2 0x131c152429390de)) (q (w 0x4fc44285b310e2 0x6641e182d9172e 0xf7419d42a583a6 0x2ab4322852d06fe) (w 0x18437b82a51746 0x2e5c0f2813f0292 0x94414983c305b2 0x6640e9875d10de)))) (q (q (q (w 0x27f42ea8674827f 0xb5c16e88711746 0x6645b18ba28527 0xa4e09f84c70526) (w 0x123419584911089 0x51c392816710a2 0xa2413082630a9e 0xb742e8828316c6)) (q (w 0xa961e581990eba 0x20dc15289f710e1 0x43a09fc293027e 0xf9c331838505be) (w 0xfcc08742938c36 0x792152c5f7070a 0x183a011c023004e 0x8c15242af8b96))) (q (q (w 0x329a152c2af04a2 0x113c33d42bb85c2 0x2c2417dca970222 0xaec1578023054a) (w 0x14dc5eb402384a2 0xabe133889c854b 0xcc41c58a6f03e9 0xec00643178672)) (q (w 0x23e2195c4931042 0x9d434c433b8bbe 0x239427b808e869f 0x115c44580d086a3) (w 0x3d4504861c81a3 0x2edc33343578652 0x964087437189aa 0xc743ac8abf04b3))))))))) (q (q (q (q (q (q (q (q (w 0x171442c83710976 0x14bc01186cc86e3 0x87c229888b0502 0x198c19b8b93128a) (w 0x17140e787590136 0x9de2a482768137 0x198c110875904b1 0x23ec1f6839e84b3)) (q (w 0xd5402f42818626 0x210c32088630502 0x3442418859163e 0x115c32480a504b2) (w 0x219c366869304ee 0x19742ec85450b76 0x1c2408786ff0a92 0x8840f186b70222))) (q (q (w 0xcc441405f8eb2 0x96636f825281a3 0x15641ac81750bbd 0x216443185f30a52) (w 0x89415889d514ba 0x126a112c26f0ffe 0x2ae213bc5290bfa 0x1d3a04dc5c50136)) (q (w 0x173c0884281928a 0xe061a9841086ab 0x18bc4bd82810d19 0x2b1c3ac88650066) (w 0xe8c23b80928503 0x824101865f002e 0xc3c2ba884e8127 0x25cc142854d064e)))) (q (q (q (w 0xc3e432852b0b6a 0x20d21c5c4310c91 0x6416a43a193ee 0x168a00cc26f059a) (w 0x11cc5c842d58a6e 0x1fa21d1c2ad11c6 0x94c15d43c3892a 0x19945ee8af309ae)) (q (w 0xf9e248884e84a7 0x297a200c1df06a1 0xcc317897b0ea6 0x1046579875910ca) (w 0x18f2217c2610bbd 0x3254230818f0bb6 0x992218c2ed0556 0x14240c787230bb6))) (q (q (w 0x1ffc12889a114ee 0xb442d987e90862 0xf9c42182ed0666 0x219c5a0882504de) (w 0x20d4427886b13ee 0x6644e789f084cb 0xf0a168c251155a 0x59c143848d0182)) (q (w 0xb6c322852f066a 0x2d941b3854d0aa2 0xf9c42182d90eb2 0x19d42d989f710ce) (w 0x142448d43c3909e 0x11fc431443190ca 0x6e406f889d08fa 0x209413785470862))))) (q (q (q (q (w 0x16cc16887ff164a 0x210c4fb88670cea 0x204c1e1818f07ce 0x21ac4278b4104ca) (w 0x6e40e64431906a 0x25cc04c886510c6 0x1ffc1e1818f0862 0x9bc33a85b305a2)) (q (w 0x27dc4338b41104a 0x204c41a884f10d6 0x7361f3884304ca 0x17cc48a847d10b1) (w 0x213c4fb88670a52 0x21ac41a83e71086 0x82c0f685888787 0x14dc44e80df012a))) (q (q (w 0x98436d41ed84de 0x19ec202852b0b22 0x2194284830f0b6a 0xb5c1e1886303da) (w 0x99440982d9039a 0x21ac5a089f710ce 0xf9c03c8825109e 0x6415441cd906a)) (q (w 0x37c105882504de 0x20d40e68411109e 0x213c44e80df038e 0x734208882504de) (w 0xb8424d4019906a 0x14a43798af30eb2 0x18ec094860283db 0x74c1ef8587067e)))) (q (q (q (w 0x1b7c03a8253083a 0x92410180930dce 0xb3c166846f070a 0x16cc09b82bb086a) (w 0x199433184c70d16 0x9bc427875903da 0x2bcc41a8411104a 0x210c29486f317ba)) (q (w 0xdec433807907ce 0x216203cc1cd10c6 0x125423e87e90702 0x1b7c23786e704a6) (w 0x1bcc03c82d7070a 0xdec1f388430a52 0x6442781cd10c6 0x1e61d088668033))) (q (q (w 0xcc408780c50919 0x25fc5678457078e 0x1e603c886a818b 0x1c94094c7c308ad) (w 0x736349864904c6 0x17440878a790d4e 0x251c33184d509a6 0x1e416e80190eb2)) (q (w 0x94e2fe859683db 0x645e4875915e6 0x1ffa132c52900f2 0xa0402f86310322) (w 0x77c0f688c1128a 0x210c03c80191792 0x21641328863090a 0x1ffa02fc82510ce)))))) (q (q (q (q (q (w 0x30c318868f173e 0x190c295845710ca 0x1214421833700be 0x12243f4826510c6) (w 0x643ac88591792 0x17e433882500f2 0x2bcc0f6c2330b2d 0xa062128265863a)) (q (w 0x1e400c875900be 0x66411280c480bf 0x2d941c2840b0326 0x12ec225875906ae) (w 0x1e600c805f10b2 0x222c06785490a39 0xc3e05f8342844b 0xd0e263875f12fe))) (q (q (w 0x2ee438389bf081d 0x17cc1ab861d070a 0x6402f88590976 0x5345c843818b66) (w 0x142444387230cee 0x2d843ff89a10bda 0x19d42d9838110c6 0x186417688e30686)) (q (w 0x209400c805f10b2 0x2ee43114343906a 0x11bc5db82fd0222 0x1d6416c835700f2) (w 0x6402f88590976 0xd0c4098835104a 0x254c55e806a80f3 0x44437786b908de)))) (q (q (q (w 0x1e416c85c7044a 0x17c42c84bb0eb2 0xd0c409865d0032 0x1ac1b8886a80d7) (w 0x2092035c05f0032 0x176c55c818f143e 0x17c4ac88650b66 0xccc41a40798032)) (q (w 0x146c23a407980f2 0x2564432807909e6 0x6403584851086 0x26c00c407980be) (w 0x210c03c886b00be 0x1d7a03cc06b090a 0xccc432809b8406 0xb3402f85b30b6a))) (q (q (w 0x99c02f85f31342 0x1e43ff883505da 0x99c36982a48687 0x21942848a58854b) (w 0x18641a18863054a 0x20d4176805f00d6 0xbea1a1c0790ffe 0x20c2f983fd03be)) (q (w 0x17c3ff875910c6 0x26ac15240838032 0x20d44e288650106 0x1ac1a1886b0046) (w 0x209403c87ff00be 0x31c06d86ee8047 0xe1c5b7845708a6 0x20e16c8079866e))))) (q (q (q (q (w 0x984131821b0aad 0x20a06dc5f30c8a 0x17c01188130eb2 0x2b0a10dc0191086) (w 0xbee55a80cf0c8e 0x17c01188851025 0x210c17d821a80bf 0x17c01188130032)) (q (w 0x265a00cc06b090a 0x98c246402381d6 0x1ae3218ba880bf 0x14c07e8b570551) (w 0x168c44e853b0a72 0x2d44078405384de 0x3ba078c2db12de 0x244b440ef819a))) (q (q (w 0x1c420bdc1b302f6 0x98c1c5421b8792 0x14fc14543438d4a 0xa0c0a280668517) (w 0xdc60cc8ba3134e 0x15dc0cf84a1016d 0xec0db82b30c52 0x3205bc0d500fa)) (q (w 0x2de05b800d8cba 0x14f42cf812505a5 0x67e042876281ab 0xbc428896b122d) (w 0x6de24e883f10a6 0xec42683b31816 0x1d4433988828567 0x6403e84d10076)))) (q (q (q (w 0xacc429800d0026 0x3403e803b06ca 0x265442a42b38026 0x214c159880f036e) (w 0x1f401d884d06ca 0x6de2438013001a 0xae401d8885101d 0xace03e803b10aa)) (q (w 0x25e42d485b31105 0x24042b281710c6e 0x18040f3856f101e 0x2dc29b82b3005e) (w 0x1f400981b70076 0x1f2009c4a1001a 0x124c00680130056 0x4e4d68460801b))) (q (q (w 0x3f2015c409002d 0x10dc13787991602 0xee5648c72805f 0xcaa03ec53f069d) (w 0x193406a400d801a 0x35611781fa816f 0x48a0b8c181041d 0x193407d400d801a)) (q (w 0x48e2f1884881f7 0x114c22a80cb0e49 0x6de1c187268303 0x24e2d580930b51) (w 0x205a107c4190725 0x27f42c888031746 0x2de05b8650845f 0x12b2081c1030ac9))))))) (q (q (q (q (q (q (w 0x12ba159c42d15c6 0x26743aa40ad815a 0x311215cc0290ea2 0x23e441b432b8342) (w 0xd960068588869f 0x128a1c0c00d0b05 0x34342438b801a 0xb0e00682c28727)) (q (w 0x7aa160c00d0581 0x3422641eb801a 0x3600681308743 0xa9a098c4c50031) (w 0x130400c42a78382 0xf0e25e80188767 0x3e615880f9054d 0x6e200fc537003d))) (q (q (w 0x9c36641b984ea 0xa9e014872484eb 0x622116c5370459 0x9cc0af418983ba) (w 0x77601281f482bf 0xcba0fac0290a39 0x4002432f9556 0x16004835a8003)) (q (w 0xb1202cc05903a9 0x9401a41d58996 0xb1621c8018806b 0x621adc43f0031) (w 0xea400c43df8c7e 0xec61d880188753 0x621f3c50d0031 0x137400c43af875e)))) (q (q (q (w 0x104626f801887fb 0x6220cc4e10031 0x140c00c441d89c6 0x10de28280188863) (w 0x6221cc5070031 0xe9400c443f8a1e 0x110e2738018874b 0x62096c12d0031)) (q (w 0x12e400c4127824e 0x113e2728018889b 0x62097c12f0031 0x130c00c4461897e) (w 0xede25283b68033 0x4d223ac4a50d81 0x129400d4135894a 0x11de25285108037))) (q (q (w 0x24a001c5b70005 0x1cc12140938516 0x90e21385b880e7 0x2b21eec64507b9) (w 0x98400040ad8c8e 0x16602d80588003 0x140202dc029062d 0xbbe1f28bb905de)) (q (w 0x3ea18bc4450fe1 0x99c15680f31596 0x2152079c53b0a72 0x10cc0b340fb9472) (w 0xf0c630801887cb 0x10fc1f380168867 0x1524349845687cf 0x2ad44da8021021e))))) (q (q (q (q (w 0xc34148443f819a 0x1b9429588ad12d2 0xaac235429188de 0x238c2398299053a) (w 0xb32222c2ed1796 0xf0a0b8c08502e2 0x2d9c14c447f872a 0x121e09780188907)) (q (w 0x14c44b1835902f5 0x12761ef83c28927 0x1492250c4190665 0x1d2251c417086e) (w 0xc92208c411083a 0x7429c836b0882 0x2d7408d811486d7 0x16cc36841158a4a))) (q (q (w 0x129609784608237 0x12ae6588b7f0545 0x12e62638bbd0831 0x6224ec4190939) (w 0xea41e144bb824e 0xebc21b83c2897b 0x130620883df097f 0x130e03a812708c1)) (q (w 0x62262c3af0b51 0x56c1ef80d70762 0x9d206bc1270afe 0x152c2a8852f043e) (w 0x13761d4807489af 0x16a226fc5a903ce 0x182c26244e189ba 0x10e41e144c58a6e)))) (q (q (q (w 0xe24399801707be 0x14f409782d28713 0x14ec4e942d38c9a 0xec429e85a889c7) (w 0x13941dd812e89cb 0xea42d743bb824e 0x14fc29e806489cf 0x2a0403f40658c9a)) (q (w 0x17ec1cd44ed84d6 0xf0a1cdc5950b22 0x2c5c23143af875e 0x118445288a889e7) (w 0x19b433882370786 0x140e0f18712846f 0xb14391814d09e5 0x25cc3f6414d8886))) (q (q (w 0xf3c1e145058fde 0xf3e16284630a2e 0x2bd4283c51708c1 0x142e16283cf0a13) (w 0x2352138c1c704e1 0xf0a286c5290bea 0x1d41e9850f8a2e 0xbb421484a10ce2)) (q (w 0x10a607282c50886 0xa72046c08d01bd 0xf0a0acc79902b2 0xb02221c517162e) (w 0x39414e82990342 0x9ae00e826b0e46 0x23ac0b8801b0851 0xaac64a829909da)))))) (q (q (q (q (q (w 0x13ec14a417184ce 0x1d0c515881c8853 0xa5427c84290786 0x208c21482c51046) (w 0x11f433a82f30176 0x14462148822852b 0x23ac50882050a1d 0xb1417980bb0ce2)) (q (w 0x640b08580840b 0xed20b0c9750786 0x11841e9809d010e 0x118c28b843300fe) (w 0xb1410281610e16 0xbcc05d867104ce 0x292c166409d8cea 0x74475801b010a))) (q (q (w 0x216c2f787fc8037 0x31dc23c885d10be 0x1c2c231807f1466 0x16cc13381710036) (w 0x58633a82f30176 0x20cc41c80311075 0x25463b8478840b 0x5c40b08365149a)) (q (w 0x27417980bb040a 0x2ba04ac47d052a 0x9ac06f846317ea 0x19d424a872301ca) (w 0x22fc223409d812a 0x19dc00e853f0ed6 0xa640c782ab06ca 0x125404e8267053a)))) (q (q (q (w 0x17542d9872301ca 0x3204ac0950cea 0xa740d1829d034a 0x2be32384ae813b) (w 0x25624884ef0129 0x58600c8a1708c1 0x2a4a0b8c58d132d 0x13d423183cf07b6)) (q (w 0xea421981a3858a 0x24e427a82ed058a 0x1fc519871c834b 0x68c0d28433074a) (w 0x24e427a82ed058a 0x3b42b341a3812a 0x20cc372891d034b 0x20ec3f083ab08de))) (q (q (w 0x11f40d182050b16 0x25449c83b905da 0x25624a849105e6 0x68e41582fd0719) (w 0x8f412f84431711 0x16cc16281a31012 0x68e28585e70456 0x19d211ec0d51169)) (q (w 0x25427786710346 0x24fc58a80188347 0x13bc532850b114a 0x9ae40e8267858a) (w 0x141a0d1c0950346 0x5842314295858a 0xb14093850682c3 0x19c4391881d053b))))) (q (q (q (q (w 0x13ca0d1c1a309de 0x68a17ec3c315ea 0x14420d1c09504d6 0x2bfa135c1a308fa) (w 0x14bc3438111014e 0x13ec48e86490afa 0x87c411842d08f2 0xb3c12f8285050e)) (q (w 0x37418388091056 0x4dc05f8af50afe 0x2bfc37384da814f 0x11e427d84ad0afa) (w 0x56c08e8823085a 0x112c053882b0a46 0x1c8c0d4881d026e 0x9ac0d184ef0cba))) (q (q (w 0x16a2053c0950e72 0x1b9429b85670c56 0x17b42be8ac9182a 0xee42c5847909f6) (w 0x1cbc41583ab1046 0x68c053881d14ca 0x12442b4847d04d6 0x2c5c5fd85ae814f)) (q (w 0x29e24a80a681bb 0x68e03a822b1421 0xf6c2318af5059d 0x61a0d1c26f0346) (w 0x149423b81878112 0x2bd4073819f02a2 0x29940fb83d708c6 0x2540d182670cd6)))) (q (q (q (w 0x2864053826f09de 0x205c0188818833f 0x2474011803a8347 0xb1406f8a4d09f6) (w 0xee0d188108047 0x39c5a48187076d 0x25457a845f012e 0x14120c3c67505e2)) (q (w 0xca41a58b5f0312 0x2474521842d0c2e 0x118a0d1cbc108f2 0xec0d18327030e) (w 0x148433a851f04ce 0x13bc1378023033e 0xa52011c095014e 0x2540ff851705fa))) (q (q (w 0x8c10282c509de 0x99c14e87228047 0x204201dc1ab09de 0x15fc05b418783a2) (w 0x145c01540b784de 0xb342ce82090a3e 0x118c4c38b17062a 0x176c05b8af50242)) (q (w 0x9bc27787350e5e 0x8c05380950356 0x216c0f481f08057 0x2a4423c82a90586) (w 0xb240c685af0bda 0x275c13780510b1a 0x1202028cb170e66 0x2a0c1f082d912de)))))))) (q (q (q (q (q (q (q (w 0x5c42f87e710b6 0x2f4075803f123a 0xe0413780510876 0x2c5c3998187121e) (w 0xee41788463068a 0x13bc015867514ca 0x29c011803b05aa 0x1b942b34051812a)) (q (w 0x11e44728c110afa 0x36c42d40b79486 0x191c05b884110be 0x39c04f858b050a) (w 0xee402880bf012e 0x19d416b8a6505e2 0xb5448781870056 0x8c01d80a709de))) (q (q (w 0x17b423c402b812a 0x82c21a82f10e76 0xac32580df149a 0xae01180950076) (w 0x6a4287814d0a0d 0x2c5c00c403b89de 0x1460aa814f08c6 0x19b406e850908c5)) (q (w 0x281c17b87350452 0x13bc04a803b00a2 0x62420387da8077 0x202c2f6852f134e) (w 0x247447286490692 0x20cc2168a4308f2 0x14dc655825f060e 0x14604a80a7113a)))) (q (q (q (w 0x1444178353106d 0x20cc011803b1486 0x11e441940518056 0x63404fc5ed012f) (w 0x56c09a8085041a 0x118c4c38523003a 0x1c40378051017e 0xec27781a90e46)) (q (w 0x142037c0230056 0x11dc08a4051817e 0x19ac044808504b6 0x21ec3b886cf041a) (w 0x745fd8b17031a 0x1442318987013e 0x13bc01d806f140e 0xac0118095014e))) (q (q (w 0xd24444829a8047 0x25c52184fb0bda 0x8c16280df149a 0x124424a80a70056) (w 0xae158874a8047 0x1b42011c47d0045 0x118c2778b4313c6 0x297a01dc02309de)) (q (w 0x27dc25988390236 0xec19380518046 0x247450281888077 0x1f84472805109f6) (w 0x5cc21189f7149a 0x8c01d82c501be 0x4b43014023892a 0xea400c803b8776))))) (q (q (q (q (w 0x1be1cc868680a3 0x4f2038c127059d 0xd0a003c007061a 0x1bc09e408596be) (w 0x171c4c7406f96be 0x25616d80668113 0x192204bcb35116d 0x98402f409f93fa)) (q (w 0x29e08c838a80bf 0x2e4205bc3df0949 0x15340c78297014e 0xbb433a85b304d2) (w 0xf7a020c0410046 0xab407985a3020a 0x9a422240a784d2 0x6c23a80b2817b))) (q (q (w 0x3cc05382990b46 0x2ec02080bd055a 0x9a417680230cea 0x2154018884c8037) (w 0xc3c25c403190a6 0x6c3af84190062 0x3d411e401b8046 0x214a053c9950be2)) (q (w 0x29440538847128a 0x2ce2a6819b0326 0xf2c05dc2250ddd 0x8845e08c6f084a) (w 0x3ec4608337004e 0x23a05ec0b30246 0x20a06ec2fb06e6 0x211c439885305f6)))) (q (q (q (w 0x2f4322852b1192 0x9fc56140bd8c6a 0x2cc32481231182 0x2ec455a81108167) (w 0x2adc11d823308de 0x231421380b30c8a 0xc631a80bd0062 0x2f62a688c10245)) (q (w 0x12e402082ad0d39 0x63c14b8b91017e 0x6c4fe82bd017a 0x197401882ed04d2) (w 0x17c406e401b8046 0x12842d984488063 0xbd437740419092 0x1a9c4c284e90166))) (q (q (w 0x1d9419b852b0f82 0x2064424885510e6 0x2154439865d0082 0xc4443940418046) (w 0x8c42a8041084e 0x2ce29580b2817b 0x2f440c885510e6 0x8c42a8041084e)) (q (w 0x1cc24484728083 0xf0c23083d30bce 0x10c420c835b0942 0x1ce134801b0046) (w 0x2f60c783a3052d 0x14ac13482ed0a9a 0x8c51c882101bb 0x48c06e881e81bf)))))) (q (q (q (q (q (w 0x10401180df12b2 0x66c0c980a681bf 0x203c29580e78a9a 0x81c1e140f59472) (w 0x6c218841906b6 0xc200dc0410be2 0x18d4462899509fa 0x2cc406403180d2)) (q (w 0x3d400d84270062 0x6e06f80410046 0x2ae2018c40f152d 0xccc5c885b3031e) (w 0x267c56184c7017e 0x214c4238073084e 0x23a039c0230036 0xb6404180690756))) (q (q (w 0x1974039881705f6 0x214c02088470ec2 0xf0a00dc0230036 0x10c420c804186b6) (w 0x2ce00d883a80e7 0x2cc41789591061 0x15ea059c01b0046 0x2cc41c40df899a)) (q (w 0x6dc2ff401b8036 0x41645b849c8167 0x1a421884e5016d 0x16cc110885f0ba6) (w 0x14a404c89af1182 0x1c6c03b80b30e3e 0x17b4424858b066e 0x19742f68679110e)))) (q (q (q (w 0x9bc527875f10aa 0x29940388074822b 0xc6438984d90772 0x2fbc4ce84791116) (w 0x215432e885f1852 0x11145b788188233 0x122413788550fde 0x46e42a8337084e)) (q (w 0x46c090c5010cf5 0x2cac33d411b88ca 0xcdc08c811b0247 0x454137884910aa) (w 0x6c415826f149e 0x15fa08ac83b0046 0x299403a80b7024e 0x106408283a90762))) (q (q (w 0x179208cc431020b 0x10e421b80170412 0x46e18d826f020a 0x138209ac1c1148d) (w 0x1a3c4a2414d8e6a 0x103c380862282ab 0x5ce2138aa682b7 0x2efa0c3c06702b5)) (q (w 0x4b41d983a90b36 0x626306860b002e 0x14dc0c4831b0209 0x7ac151418d8832) (w 0x290c48e834901d6 0x214413785370236 0x67e42688311042 0x222c573806702a9))))) (q (q (q (q (w 0x2ac0aac3371586 0x68e411881f0e8a 0x474092825d0961 0x162c39a872f059e) (w 0x12c40088ac2823b 0x1a408e85a9072a 0x1a6213826f110e 0x5cc27581a51349)) (q (w 0x46c0348841023b 0x222c03340698b16 0x211419b8945084a 0x149c29b890f10b6) (w 0x20bc6138154824b 0x49403488330e92 0x23a4372819f0346 0x17dc33c857d070a))) (q (q (w 0x5a034c5ed0be6 0x183430581258872 0x11e40cf8851031a 0x20fc4268831137e) (w 0x19c1a341558046 0x2ed44458385033f 0x1d1405583370347 0x19c30f41a59046)) (q (w 0x222c27e83850e02 0x109c46281730cf6 0x6a451681048353 0x6ae1378a4f066e) (w 0x10ec00b41a5834a 0x13040978439036f 0x46c527853d020a 0x210440f847904de)))) (q (q (q (w 0x68a082c887034a 0x216a08dc337084a 0x243c08d85010a1a 0x6a433d84f9031a) (w 0x4940c441a3866e 0x1c8a0c4c60d0c16 0x9bc176844501c2 0x203402f8966834b)) (q (w 0x231c299840b034a 0x10640c488450a52 0x210440f842508f2 0x8c08281a30e9a) (w 0x1d2408d882e820b 0x1a40aa81051066 0x11042d140698046 0x208442888870a6e))) (q (q (w 0xb6408841059062 0x464404817305f6 0x209c29b831b06da 0x2aa44a241558e8a) (w 0x222c00880670962 0x23140d1c1731586 0x9bc5278119084e 0xe142c5833702aa)) (q (w 0x21120aac6e511d2 0x11040aa881f05aa 0x15f40828679110e 0x1a42f685f30bee) (w 0x556011801b022a 0x2c0c44e83b10171 0x10641ad807308c2 0x109c0d140b98862))))))) (q (q (q (q (w 0x20dc40e83370172 0x4140aa8749105e 0x15f41c288e90dca 0x17b42f985f70cf2) (w 0x454034858b0046 0x22408741558036 0x4143f2852901e2 0xc641c286bd0912)) (q (w 0x1d4423281190756 0x69440782d9107e 0x20841378a4f0ebe 0xb0c07f895681e3) (w 0x182c25580170912 0xb6c60441058c1a 0xe141b881110bbe 0x288406d808908de))) (q (q (w 0x1d444288a850de6 0x3c2044c2d9107e 0x6944078089020a 0x20841378a4f0ebe) (w 0x14a437940898046 0x63433d88270a02 0x207c19b81a90862 0x6a404140db88ca)) (q (w 0x20e40a833705f6 0xcdc28681a90241 0xea4093807481e3 0x10c41ad807308c2) (w 0x3c404140738ebe 0x19740d58105121e 0x8c3af81a508ca 0x2ad2041c26f149e)))) (q (q (w 0x1c34198818700be 0xe0c1c281a902e6 0x231427e880d0816 0x694039867b0106) (w 0x36c1378a4f0ebe 0x1ce03480890046 0x3c40d480b9106d 0x20c4417881d066e)) (q (w 0x1a4232815500e6 0x6e08a801b0046 0xb3c2d883b11385 0x5c17881270412) (w 0x10e421b831b029a 0x14dc20c818d0312 0xd3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3099395307094896042008),(1,68727060914279),(2,12027741054104078983203),(3,3468397758508698230851),(5,2435204432950112436228),(6,55012803315553413828378772),(7,968375087236792479),(8,18924920853),(9,8744716069821694279861),(10,128658363621468),(11,13825851550),(12,990907380299677786),(13,16980508872),(15,1058472919582498986),(16,3557056532),(17,2072789),(21,1040442027123482777),(22,210472778704242210344397905941),(23,8670938105673913131159),(24,101553938307228354099085353),(25,15704498285),(26,15287967853845603419626262679966097426),(27,9298122900026426097684),(28,1058472919515340958),(29,8892393622245230207066),(30,11275534473),(31,873798943896756375),(32,999920077985366106),(33,71032214168626262086713493),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,50583239802885),(40,596758434229871177646676074586),(41,8523395679382683476151),(42,46734814650404),(43,8892389092256921264297),(44,508967237944975399),(45,34155954816236363387838498),(47,1787965339506991108),(48,1842014031989407748),(49,1153060609002922204),(50,8670992148869508694197),(51,1747458785141817348),(52,1139539913844678746),(53,54431530131476),(54,1062978720179380399),(55,7971251921816627985693352866758660),(56,846779546229514330),(58,13691617436),(59,3317838),(60,307036333709990921774846672900),(61,382850503782498373),(62,1058448727910678691),(63,959373385405841557),(64,3394610784962907176978),(66,31133455808773400643936260),(69,8892371085556134215816),(70,959382731456176297),(71,351322555329773572),(72,7896030720147374522523),(73,8781713157805590405275),(74,14315182367883982708740),(75,71939757200665364160536739),(76,7248601156),(77,1139539913173590187),(78,56826228951979802187989140),(79,128658296160306),(80,83418980840618570947960840),(83,508966138701774882),(85,117661972742227),(86,10404378038770650734620),(87,414381198463623194),(88,15704997987),(89,504464188275212366),(90,8892371075658582827061),(91,8191345267310241005658),(93,20605244947597045336423109457470652420),(94,626461739883660039907788079141),(98,8053077280417471505835404438962180),(100,562979092895604761),(104,15704498229),(105,118209782390937),(106,42883906625570),(107,581898316321025566623774482522),(108,873797844385079445),(110,76472380352386295929864299),(111,409874300838060057),(112,846777347407585433),(115,508966138702217269),(116,31132717844412317950951428),(119,10256772540089439002642),(121,1040456320774742169),(122,8634031088580703379540),(124,1040449723704877209),(125,1080992567657341012),(126,968380584794800279),(128,7248076835),(129,71939646596776410226450632),(132,68726724861989),(133,8389410861),(135,1747438439814627332),(136,1769956437951479812),(139,11216124832961974829088),(141,4169459604451830079492),(142,6693457643324456538455173440847944),(145,60478844428361),(146,122609372348506),(147,102814874558554),(148,3615944689499939184691),(149,495455339820146730),(150,102815008776282),(151,873801142919979098),(152,999914579554418778),(153,68725584076829),(154,8781708652005060698281),(157,68725181423645),(158,3468397758508698255378),(159,1035883995629789225),(160,33537051009032),(165,68725584134173),(168,88521290481813),(172,71032251161194152271954084),(173,831929862539027700484868898820),(174,10805797016),(175,7158160952250988773529),(176,70730277974230418609832026),(177,9298239969427482067052),(179,1783467236833591300),(181,158331889221656),(184,8523359632990324088984),(185,6107603021),(189,6693923111197559127540556498272295),(191,2150190461443821403691176671125508),(192,227806659927640986616747671556),(193,1135039062928982040),(194,100067035119783),(195,960743024423618205387963203588),(197,4888650045274046785122026651254952),(202,3136257270044453732370),(206,10773132750418941878306),(207,960675626698534762714067337220),(210,76473229051248417594335413),(211,94569275629730),(214,98967590600869),(217,161630893957154),(218,161635054706722),(219,8670897558983346995354),(220,8670811988390464225443),(223,128658297012318),(225,968376736504258713),(226,8389361693),(228,8892402627246200119465),(229,1823999633479925764),(230,963146972382791619788711100420),(231,68726725189715),(234,54836374775153059352304210917168742421),(235,1837513183423201352),(238,25692477869176789232009237),(239,8389304349),(241,1805985234970443780),(243,8892402629447102455981),(246,4612077878329313951748),(247,124258908389557),(249,9297969753449839820898),(250,382843905034715156),(254,8633977015148269445156),(256,1058472920455225522),(263,8560212598639050653832),(264,138554169589859),(266,163830521225250),(268,62129655570511),(269,307042983687591145357162283012),(270,1053968770064572488),(274,4021773059120542490628),(275,8633886957998994792469),(278,8671014676764122529950),(279,70730646760470012400336938),(280,100617461948569),(281,5839167567),(283,9445872498505571516506),(284,70730056140361996006146090),(285,50033618231373),(287,8523341629039725543619),(288,26106191963),(289,1135017063367745556),(290,1080992567657357396),(291,3320792278522405650501),(293,3020234790),(297,37782732333635843704324100),(298,69521056804001893512339540),(299,14967038126),(300,1747458231359602728),(306,562997787882045444),(310,8670987645269411512482),(312,127005942538403),(313,13020618931),(314,22971509232241996432949276),(315,563006581223161860),(318,562999986904825860),(320,68725315903492),(325,1071986469458370723),(326,12175328522440708546626),(328,4058765638007119265834),(329,37783101327061914027786244),(336,76171181973689313243660324),(338,71032915266498804355358901),(339,3136257265096450080786),(343,1058472920119435445),(345,423388948615323667),(346,1135035764393869382),(348,117661972004869),(349,68725718253597),(351,109963377287237),(352,101717040758936),(353,101716906541208),(354,14295916634),(355,8633977048688206610517),(357,1135035763185582140),(360,508966136420147241),(361,71032767570948473843105882),(362,1058472920119468215),(364,7583735853),(371,1486240109874995269),(373,42882564284434),(375,52232507236429),(377,16980517045),(380,64685353669688806492799062),(381,46734143561757),(385,418874900271570969),(388,1139513522208940053),(395,76169706090039430430900260),(396,3285070),(398,68725181661261),(399,34156176213202841014312964),(400,1080992565509857332),(401,117659958886491),(404,61028734484559),(405,68310987331318183577854115),(406,11207548969),(407,14499627259835474739218),(409,1139540462862295221),(413,463913647270592546),(416,129205166956698),(417,31133455808767352121868292),(422,140754468823227),(423,126456320016422),(424,37782141979277038427799556),(426,14499703851815465615364),(427,508966137359908943),(428,56631426211919),(429,14430134362),(430,12027736546106405347394),(431,12027736550504854519879),(432,12027736550504854511682),(435,4899495972),(437,1040449724980166851),(439,963883583378350274),(440,117269973908161592201388036),(441,62129789820973),(442,1035945575865450695),(443,68727060783189),(445,8389533799),(446,8855491096660711178348),(449,3350606),(450,3186766),(451,3136320331435426938884),(452,584378731273521075714394644570),(455,1135039063197188138),(457,17249042672),(461,817073070873525210441589473322),(464,7158160958298436976802),(465,76472380352387395576307876),(468,129206375243866),(469,7584047183),(471,8670969634721139122266),(472,129206240960602),(473,999920077112557658),(478,138552760303702),(480,9445872508950931939516),(481,999920077649821786),(482,8781690634857973473449),(488,227807264501402405606068076548),(490,1135039055815106667),(492,76170148956027783652507772),(494,445907496105189429),(495,14161297498),(498,27506124898046812728033284),(499,122609976328282),(500,807164714265613851773148651586),(505,8389533741),(507,633898146454999612642135916720),(508,954862088324022309),(509,37783101313549465609904132),(510,14832803930),(511,13355409495),(512,4612077878329716604932),(513,26106224731),(514,7584178250),(517,3244110),(519,1513254010252525640),(520,14832468058),(522,53881774563364),(524,16980353114),(525,9740205156482844753944),(526,14832345178),(528,25692699171550081423933458),(532,1080992565643927639),(535,351309911415914535),(536,14967038042),(538,129205234262179),(539,14966972506),(540,14966579290),(541,1058448729051619482),(542,7932991760090046677142),(543,269896621042023528272817758212),(544,14430134434),(548,59380809244745),(550,122609170866266),(551,121510330736730),(558,138554573111482),(560,999920077649428570),(565,11476992165),(567,3211342),(568,680095226618593350),(569,116558635663509),(572,7382720599),(575,999920077648904267),(577,64080005257621358587035800),(579,66498668621149352527937626),(581,68726725238869),(582,1787965338231652356),(583,46732801245203),(585,817129286034858294684882231336),(587,563008782930976772),(588,1135039062928752751),(589,4612149932072913567748),(592,1139540460647653466),(593,9445818454209658617946),(597,8523364149235744694450),(602,1135039062929490006),(603,29139474259987),(604,139103052668948),(605,8117513259417175564378),(606,8670969634721139105882),(607,1058466872805679194),(608,1058459723429593178),(609,67103500501872435883507802),(610,1062978720179544154),(619,32643801340972504824741916),(622,1058457524406288474),(623,596759038729742035897977897050),(625,1071984270166532259),(626,1071986469458436186),(627,8707921672961913077850),(628,227806659706388154569925607428),(630,64382458077957500022628501),(632,4612167950321995579396),(635,68725315903565),(640,52232842821710),(641,1571798054347177988),(652,633898146455076178234317283486),(656,140754468831419),(666,56630352330787),(686,91882494631624497799864345),(687,139104396083420),(689,1040456322788008085),(691,99740291237825933419839506),(702,26307600495),(703,1058449279075770522),(706,1135039063197188132),(710,117658147291287),(715,4612068867281768513540),(716,351317058375802884),(721,124258908332215),(722,1135017065582338117),(723,138554573111478),(726,1085496718383702182),(736,14315236411082597957636),(750,68726658080845),(751,42883638157346),(752,1044962120767660190),(756,596758434119240251700405469351),(764,8707921675710759395486),(766,6913015887),(769,132507192090782),(772,698225990808495883982532542492),(776,112161730027669),(777,562996688168656921),(778,68726054101069),(788,1135039062929473620),(790,132507192058014),(791,15704498268),(792,1085496718316200105),(800,1085496718316462281),(807,1080981565830029382),(810,131407411994782),(811,91882494780252081864638493),(813,581901641235950890175106957470),(823,53881774686285),(830,139104395886676),(835,1769950939722170372),(836,27808430166961558038929445),(837,28110846098317549125206020),(838,8389484580),(839,216060678782980),(840,131953878605916),(841,1751946989861617668),(844,71032730672951778725888163),(845,3252489),(846,7822266266799280685205),(847,15704498236),(848,1769961388371099652),(849,3505223686612110770180),(850,3800421131386693500932),(851,5704687651),(852,26307452999),(855,1787957642791239698),(856,1769943244281757714),(857,26106257515),(858,3252501),(861,1135039062929375304),(863,3186971),(867,161631632162855),(869,3219749),(875,3186987),(876,3219755),(877,427883199239381026),(878,213861655527428),(882,3219787),(883,3219805),(884,846779546430947482),(885,68725584338997),(886,68725315903517),(887,37480131907816965250711556),(888,4612194984565821554741),(889,56631426146377),(890,3252549),(892,3187015),(893,3252551),(895,3187019),(897,72846340961487381234901150),(904,307042983687591149205452980228),(906,44535456038984),(907,68725181620297),(908,382851053202612249),(912,1751948089373245444),(913,1139539913106489500),(916,846777347407716521),(917,28110846098320297904275460),(918,351317057100464132),(920,68725584339017),(922,139104127639708),(924,1245189),(927,28110846098317550266187780),(931,139104396091548),(939,132507057873052),(941,918837140468940954),(943,16980353196),(947,2711630),(950,959370087005331609),(951,59380540481577),(956,6789217068525479542932),(976,382846104058011668),(990,267420438916577909089035952156),(992,7181082669),(1001,842274297670394025),(1089,8389492789),(1090,8389533749),(1092,1071983718196240547),(1093,46734747664413),(1094,126455917600820),(1096,131953878605933),(1098,100616455241779),(1100,6577430605),(1102,129208120131762),(1103,102266662354981),(1110,60480320782378),(1112,68726859587658),(1114,62129789820970),(1118,7584178212),(1119,7248601124),(1120,53881774612516),(1128,3252519),(1129,6912770084),(1134,391859901389250585),(1136,5839167493),(1138,5839142991),(1139,68727060881444),(1140,3219739),(1141,103366643851418),(1142,7379535391383689535541),(1143,663631),(1147,7584145446),(1148,6912786470),(1150,7584145478),(1152,8781695141208057634991),(1156,8389533788),(1157,56630956449865),(1158,70126220762172394527023240),(1159,1884165),(1161,14227791877),(1163,495454789795766345),(1166,6107619350),(1167,14361993221),(1171,3136315825087020687397),(1174,50583239729188),(1176,328785314934104084),(1178,1135039062929211444),(1186,59380205264969),(1187,8389361717),(1188,68723033800733),(1189,8389484636),(1192,414377900465627161),(1200,85232664893613570408022037),(1201,7181492262),(1202,1053968768722395188),(1203,53881908928562),(1209,7584178244),(1213,8389484604),(1218,7181344845),(1225,963886879764799528),(1226,7584178270),(1230,50583374045252),(1231,50583239802953),(1232,62129789829161),(1233,1067454278904684692),(1234,51682885672982),(1235,29140413915156),(1236,32988905938964),(1238,112162871140533),(1242,382835108740366361),(1245,101167352037399),(1252,124258908299445),(1269,68727060938832),(1271,68726725238861),(1272,62129655382057),(1274,100617260679191),(1275,16980517051),(1277,918837140670292132),(1278,15705358435),(1279,131955422748872),(1283,112712626946228),(1288,103366643867818),(1289,1135039055815106663),(1292,131957302050973),(1296,7382818854),(1298,1080980467190964308),(1304,7181492318),(1305,127007687352483),(1306,1135006073419169829),(1312,51683154124870),(1313,6107619398),(1315,1071985919434211494),(1319,1139539910891815085),(1321,963886874597425235),(1322,1004406083547447455),(1326,1040434330609311913),(1327,7248633924),(1331,76170222797047272945188932),(1332,1080994218401947820),(1333,8338932739496235008195),(1334,8892402627248079315142),(1338,9298122893429356421191),(1339,328789163828871193),(1340,59930027982901),(1343,51683154124822),(1345,126458199302230),(1346,126458065084500),(1348,58830784667689),(1350,1053959968133062742),(1351,101167352135703),(1354,58830784970802),(1355,62129789599785),(1356,1324114368761503752),(1358,414377900465627165),(1365,884741),(1366,59378191736873),(1368,360328106927792153),(1370,46732801359901),(1371,128657222557782),(1372,59379332751396),(1377,46734747705364),(1383,3557138452),(1385,46731190542344),(1386,1080992565509873716),(1387,1080990366486618164),(1388,128654940856372),(1389,8892402627248079167657),(1390,6912925775),(1391,56826302738952798155849876),(1395,51682885148691),(1398,8389042221),(1399,68726389317673),(1401,1024045),(1404,8781690634857772146863),(1406,328801260268757017),(1411,51682885673030),(1415,802216278506893307816316559429),(1416,50583642480708),(1420,60480052076579),(1423,101553901260615070033190937),(1432,130306356609221),(1433,62129588052009),(1434,117661368910023),(1435,382846105198862361),(1439,382838957232504857),(1441,139104395952316),(1446,6912958543),(1448,32988905807891),(1455,5503361059),(1456,127005875413161),(1457,54429852540964),(1458,59377654865956),(1461,163830185680935),(1462,102816283992218),(1480,1139513522209980564),(1481,59379332751380),(1483,62125158744100),(1489,59380205002793),(1490,563000536661114930),(1496,3557179437),(1497,8633553650942625546268),(1498,7584014415),(1499,47834460561437),(1500,47834460725325),(1505,7181320242),(1509,139100771754154),(1511,8781713157805590503619),(1512,37386952409108),(1516,1135039063197188164),(1517,7181205540),(1518,8389451853),(1519,68724644552745),(1527,47834259382345),(1531,68725584338964),(1532,68725584339004),(1539,12396716462477425541128),(1540,32988905922595),(1548,47834460635158),(1555,117661972774995),(1556,1080981572541087827),(1558,101167352135719),(1560,138554573144173),(1563,131957099831356),(1568,6936791021115222990996),(1569,1135035764393869423),(1573,131956831895663),(1587,1135024768069632083),(1593,131957100691550),(1595,131957100691567),(1603,1040432131183337622),(1609,76170813101875824142565458),(1610,846777347407683748),(1621,124258908389559),(1622,102266662002749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2422355 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce32489271181 0xbb4199809b0599 0xcf4107408384d2 0x8d406c861106c6) (w 0x13414b890d059e 0x15e413482b71882 0xf6c1ef823e809b 0x29a44118429025e)) (q (w 0x27416781a100ea 0x2d84026869d1722 0x286417682690046 0x2263838186809b) (w 0x20a43fa85f11341 0x11ac14b83a31056 0x9a400d804d1796 0x13601185b305da))) (q (q (w 0x134199851b0a41 0x20ac05e88be809b 0x16cc176826910de 0x27645a88528137) (w 0x187405cc3570e29 0x1d41dc809d084a 0x16cc5e581f90456 0x208a04ecc771432)) (q (w 0x27442e80bd81ba 0x8c2d983790136 0x217a04dc04d0036 0x2a3405e409d88f2) (w 0x31dc04e847910ba 0x13404d84a10046 0x654370855c809b 0x7d4567805f04f6)))) (q (q (q (w 0x1fbc46e80cd0662 0x259c41582630056 0xdf440c852b03a6 0x26e3b2887310aa) (w 0x31406780c7065d 0x1a9c2be840b070a 0x2f616c84250bee 0x366489824515aa)) (q (w 0x29a06dc0f510a5 0x37645e8bc302f2 0x109430e8bb90171 0xde405cc0d901b6) (w 0x39c408409b8136 0x26c42e885f156e 0x36619885988137 0x36e5af87c1014d))) (q (q (w 0x9840cd80d50255 0x206456e8967117e 0x27f4439885510de 0x140205cc0b918ee) (w 0x86406d867b084e 0x217c426885b1022 0x26c63b80b910ba 0x100c377409b86f2)) (q (w 0xf4411280b9821e 0x21cc2df85bd16be 0x2eca06ac8e1084a 0x17242e382250466) (w 0x35447084250b6a 0x6c04d832101f6 0x356026865d0046 0x26c06a8a8d10bd))))) (q (q (q (q (w 0x13600d8023009a 0x1ea04dc6a7014d 0x1ee30e897311de 0xc7c21f864712a1) (w 0x132053c5c70b92 0x1f82026c01b090a 0x67206ac81d0056 0x36e31189f1049e)) (q (w 0x20e42da85f100f5 0x1341bc88311076 0x2ca026c01b0046 0x20aa03dc58b0aa6) (w 0x39e2a6818f192a 0x13ec11d82b30acd 0x217c19984a1098e 0x20143b7811081e3))) (q (q (w 0x152c07381370672 0x1b9407885b30e6a 0x1ec437852908de 0xca417687650b16) (w 0x1c439140e790be 0x1c617682690832 0x30a442a80e70099 0x27403840e78046)) (q (w 0x3ba04ec04d01ce 0x306435e80c504c6 0xe1418c840b0c92 0x1ec43785290686) (w 0x217c194876516be 0x14a4042855680f7 0x1ec23c806910de 0x217c614809d1032)))) (q (q (q (w 0x134011876510aa 0x19a40d2882080f7 0x1341a680230106 0x15441848458813b) (w 0x2aac04483390992 0x4dc2fb8385084e 0xde404185b30e6a 0x27402680710036)) (q (w 0xfe45cb408380f6 0x1b540da83c50ff6 0x10b45af80771042 0x203c428853700d2) (w 0x47204ec023109a 0xf1441140c589f6 0x1a3c20a868681cf 0x39c3fe8199091e))) (q (q (w 0x3143aa881116be 0x1a4213857d0dca 0x17b42c583790a6e 0x19a073c5f70be6) (w 0x2f41c280ef844a 0x216c3ae8ad7084a 0x2742fb85f301ce 0x17b42f985f70106)) (q (w 0x20e03d804d0036 0x20c026847900e1 0x21204ec023109a 0x3022042c67b08ce) (w 0xdc42ef8101012a 0x2142ab4095870a 0x11e40348a8510a2 0x1d44426809d101e)))))) (q (q (q (q (q (w 0x216041804d0046 0x293c191875f0349 0x134011807104d2 0x23dc40a40718106) (w 0x150c32486c700be 0x103c198861d152e 0x1c1c0cf805d1116 0x1dc1c2840b0daa)) (q (w 0x11e403484250466 0x6c1bc80231226 0x153c2538688813b 0x192402f83310626) (w 0x132422c40e7884e 0x123c06381110a8e 0x39c322868f156a 0xe0c20586fd06be))) (q (q (w 0x1a421383ab08de 0x234a034c2d90aa6 0x17f42ef819900b6 0x1a442d8a831442) (w 0x20443aa867b0d4e 0x13400d8379013a 0x1c4042808300f6 0xf241e5899c80b7)) (q (w 0x152c1df839e80d3 0xd0c02f83310626 0x14a42128b5f0c92 0x1c623786e50816) (w 0x26203dc479176a 0xe1408880670672 0x8c418408388de 0x152c29780da810b)))) (q (q (q (w 0x56c19c82ef0aa2 0xd2433c8b06813b 0x207415783df1112 0x214405804d0bda) (w 0x1c1c033809c818f 0x3bc05e409d870a 0xe140638831084a 0x8c489883b0bee)) (q (w 0x15f437280c4818f 0x31c41d88310bee 0x162c00d83790046 0x16c4198553009a) (w 0x352062c05b1896 0x2a5c3fb804b15a6 0x1c1c0cf805d081e 0x1d2427f83850d2e))) (q (q (w 0xde4418867b1076 0x174018404b9066 0x1564324809d0d8e 0x1c436586d50e0e) (w 0x11bc03b83850a52 0x19ec5da8425106e 0x8c489883108f2 0x12c41d883306f2)) (q (w 0x6c062858b0046 0x6a018c05b009a 0x177a00dc031090a 0xbcc00d4031969a) (w 0x1364fb801a8097 0x10e4230405b903a 0x10e428c4071825a 0x1d1c0a984a30a4a))))) (q (q (q (q (w 0x1a0420c86710cda 0x3162958852813b 0x31e340841900c5 0x11ba06aca070781) (w 0x13ec131823300de 0x109c3fe873d12ce 0x7740fa406f8a56 0x16f4353854f0662)) (q (w 0x1bc0cc8ba30b7e 0x2cc33d406f8a56 0x217406dc4fb11ca 0xfda037c42700de) (w 0x18cc56d856b0a72 0x19b404e841f0c4e 0x7042b984190d02 0x2c45d187f6813b))) (q (q (w 0x1a0433685b31016 0x27dc04e82f30832 0xd6c2188236813b 0x2763408419013a) (w 0x2252058c337163d 0x13ec4d2896701d6 0x70441c852b1066 0x39c037880a81cf)) (q (w 0x27dc2a98619010a 0x6c02d804b013a 0x20bc38c87e080df 0xb1c07c84271016) (w 0x1bc02584851062 0x6c01189f7013a 0x128c1da405b80b6 0x1d1c0a781530766)))) (q (q (q (w 0xf7c2af8b43003a 0x3540df84f9046e 0x6c340841905e6 0x77200ec04d00b6) (w 0x12e422982130662 0x2a72037c4c70ebe 0x43a042c427099a 0x2140b9809d8f82)) (q (w 0x243c41c880b0806 0x16c011804b1062 0xa9a00ec04d003a 0x98c3e0854f010a) (w 0x109c2958bc304c2 0xa9c094404b8332 0x8c33e404d84c6 0x2d4421082888047))) (q (q (w 0x2a42b3405b819a 0x2d7c0b9806e81ab 0xbcc340880b00c6 0x27dc01180c7084e) (w 0x166200dc01b003a 0xdcc06e401d882a 0x9c5e887408047 0x5ea012c029004a)) (q (w 0x1b9436a8b6b1512 0x1aa403b82910db2 0x1be4c2809c80c7 0x14ac2df81970a99) (w 0x115c13f8bda813b 0x1a4c3248263054e 0x1bc3e0852b0d4e 0x140c888c080df))))))) (q (q (q (q (q (q (w 0x9a41608482800b 0x7740358286818f 0x2ec45af852d01bb 0x1922073c64502e6) (w 0x2140738b5f009a 0x2162138a52809b 0x3be40784251021 0x265420284f908fd)) (q (w 0x3d636e810e81e3 0x205c56a83210045 0x5dc10b86da8047 0x22f42028995116a) (w 0x2cdc40640fb8be2 0x152a080c7dd0fe6 0x251441741058d1e 0x89c5c941159062))) (q (q (w 0x4b400b4119908e 0x26a08ec3af08c2 0x118204dc5b50f82 0xf9c08e4121898e) (w 0x109c54a412986b6 0x264c0cc80548257 0x98413182a680ab 0x4620a6c6490c26)) (q (w 0x23941c2406f80de 0x2bb418e82f9021e 0xf6409d873900aa 0x8cc27840558036) (w 0x20440a9caf3029f 0x1ce440d8817101e 0x36432441558036 0x8446338a670466)))) (q (q (q (w 0x34400d873910c2 0x215c16e82ca82b7 0x6c0aa815b030f 0x2044077826482ab) (w 0x6c39c881b101e 0x9cc01f82a282b7 0x24041b181c7045a 0x14dc2b88a6d0b5a)) (q (w 0xb0c02a803f8c02 0xb7402d40558c62 0x55402a815a80b7 0x59c1b3848c80ab) (w 0xa0c2e7883f04c2 0x220c01f80c9096e 0x215c1fc82dd15e6 0xb0c0ad80550fca))) (q (q (w 0x6c39c81550c62 0x15600d882c807f 0x1a4c22b83dd0299 0x20220a6c0cd0042) (w 0x2ac02d4155807e 0xfc02a87df0276 0xfe01f882102aa 0x206c0198ad91289)) (q (w 0xc1c07e405b8036 0x222437c843d06c2 0xf8c3838a4715f2 0x4045588b1f0692) (w 0x18c429b86010fe6 0x203419b871700b6 0x186440d880f0fba 0xfc24284650aa6))))) (q (q (q (q (w 0x10c402940ab8036 0x20f422b82430846 0x6c3f885a5019a 0x4060a6810e80a7) (w 0x4642ee862f0e72 0xcc33182e305ca 0x1fb422487e28233 0x121402980330232)) (q (w 0x6b40e3807c80a7 0x18c416a81e70882 0x23b408cc6010a6e 0x14e24280530c62) (w 0x125c42981191061 0x2ac029875110ae 0x2032029c01b007e 0x202202dc05b090a))) (q (q (w 0x121403740ab80a6 0xcc3a2866305ca 0x2ac029803f00aa 0x43c269845a80df) (w 0x19242158693032a 0x194412f89b500d6 0x2bb409d802106b6 0x14dc066874517ee)) (q (w 0x3361d8836a80d7 0x14c02a806b0fbd 0xfe01f806f0156 0x1ae1e183b1016d) (w 0x2082037c01b030d 0x54a01fc053007e 0x6c40d88170e82 0x26a2029c05b1022)))) (q (q (q (w 0x153c37784510292 0x16f42df826107a2 0x28d40258ba31786 0x12e00d8769100e) (w 0x16e00d802b1059 0x16c2d280731095 0x844633801b0096 0x14c01f886110ea)) (q (w 0x344029404b8036 0x12e01f84890096 0x9cc029c3df1139 0x29b42d68363038e) (w 0x16e30085370ae2 0xdbc139888900a5 0x32b2029c4c509ca 0x198c0b782d701ae))) (q (q (w 0x131c02985b30eae 0x180402d880d133e 0x9f4404801b1036 0x6c40d8741020e) (w 0x12c01f848901de 0x16c1ff8a6c8157 0x1c42077c6010a6e 0x33c53c80690446)) (q (w 0x212c3d088c11572 0x18c44038a3501de 0x6c3b4858b0c32 0x2ac0258861105a) (w 0x1bac02d40cf8036 0x208c27b81ec829b 0x5340aac74515da 0x53606780ab0096)))))) (q (q (q (q (q (w 0x35c417889f1571 0x198c0b7841d05ae 0x9f402985b30eae 0x18c448f8601020e) (w 0x33c0a6804b007e 0x33c0aa80aa8097 0x88c0ee404b8096 0x24b41b38b630796)) (q (w 0x28d43d08aad1182 0x1694353801b100e 0x12a055c01b1096 0x2082025c03f0912) (w 0x2fbc1c240cf81de 0x2524000810f0e42 0x1d443fd83f917be 0x6c42b880f15da))) (q (q (w 0x3be318882081af 0x41c06780d7107d 0x46441040cf81de 0x1bc41880cf109a) (w 0xfe025880f007e 0x126c2e88109117d 0x1d044088add0dda 0x2054242801b1036)) (q (w 0x1d042cb404b807e 0xcdc04c85cf0442 0x230400d881b101a 0x2054406888d0de6) (w 0x362025c03f0096 0x14a43248a6706b2 0x1da4633887110c2 0x734087406f8036)))) (q (q (q (w 0x266576813b0c2a 0xc745d281010fd5 0x26432186450a52 0x243c576813b0d4e) (w 0x12c01f848500de 0x1da451a801c80df 0x1ba00ec01b0a52 0x1a9c04c406f893e)) (q (w 0x14a45ee82528133 0x52459f8046819f 0x1a5c38384e9180e 0x191c1c3869300ba) (w 0x6640c9819b00e6 0x21c429480479182 0x18643b4884b0b4a 0x2bb40ee40738036))) (q (q (w 0x14bc2968ac30e2e 0x211419b80470c86 0x243c04c40478eba 0x1bc03980470a52) (w 0x11e30c803f0096 0x12e09387570075 0xcec17581990191 0x98c352849b08da)) (q (w 0x17f4576864916be 0x19940a3828480df 0x1bc323849b05ca 0x482037c5fd15da) (w 0x10c41ad86650076 0x4dc09982e50eae 0x214c2fe8aed0936 0x1bc4268831092e))))) (q (q (q (q (w 0x1d44407885710a2 0xfc0238a850036 0x14b418e80dc807f 0x11e32286430a5e) (w 0x2bb402380250131 0x1be2128350808f 0xf7a011c0231031 0x2024039c2d5086a)) (q (w 0x73c40582d70046 0x171448484cb0cc6 0x6c40d803f1032 0x13405d83d08047) (w 0x1a9c3b4886118ce 0x3e4055404d8036 0x171c3f8804d090a 0x21dc16c8769014e))) (q (q (w 0x75a026c01b007e 0x19ec30e838305de 0x218405e82330236 0x1e204cc01b0ed2) (w 0xbec4a2838701ce 0x13404c84851096 0xfc43b82d90ed2 0x6c011882d0036)) (q (w 0x72011c023008e 0x140404a803103a6 0x26c29485fd00f6 0x21dc438867b1442) (w 0x24d448786a70932 0x33c437401d8036 0x243c00e888515da 0xfc011801b126a)))) (q (q (q (w 0x215c4428854803b 0x6c01f801d101e 0x15f447789ea803b 0x2fbc059402388de) (w 0x1a2a018c42d08f2 0x5242a68899043e 0x107c2b8818a807f 0x1363008537008f)) (q (w 0xc403cc47d1021 0x20642a9804d101a 0x1394139889c809b 0x16ec300804d058a) (w 0x206400e85b30066 0x11ba026c01b1036 0x1214408842d11ca 0xc4359847880f7))) (q (q (w 0x43c03d880d00f2 0x1d042a984cf0222 0x6c0a4881b15e6 0xfc29385a280f3) (w 0x198c6568079058a 0x74225804d0cc2 0x13600d87411036 0x19241cd84a90b29)) (q (w 0x1bfc004817902ee 0x22640a4810f04ea 0xcc317868d12f6 0x74c318881715b2) (w 0x1d0440d8af3009a 0x2842026c01b1032 0xdfc3de407983f2 0x9342a8862303ca)))))))) (q (q (q (q (q (q (q (w 0x133c047807b843e 0x171433181490756 0x1cac4f840999212 0x444011409b95e6) (w 0x1d0440d84cf15e6 0x1cc40b40a78036 0x29c1628cad01e2 0x131c33182d70292)) (q (w 0x7402685c51212 0x26a026c01b1036 0x202204dc6630292 0x140c26d404d809a) (w 0x51c0a48288814f 0x6c3b480a70157 0x2ce201810e814f 0x2ee00d87690e22))) (q (q (w 0x12b418584fd0e59 0x4e43238261015e 0x26a4141854f014a 0x29c05d82db14f2) (w 0xe82053c01b0ed2 0x14dc3008a47179e 0x6b443a81af00fa 0x16cc10985bf0496)) (q (w 0x1232057c01b100e 0x258425786c30146 0x2f44321852f0a5a 0xf241e583bf0a9e) (w 0x2bc41640a380ba 0x20f405180a70036 0x1da443b8807146a 0x6c026801d0896)))) (q (q (q (w 0x4432384b08147 0x460cc89a90506 0x12ac258842d0ff9 0x41c5a882c3023e) (w 0x1fdc08b826f02d6 0x19ec1f680110fea 0xb7423783e109fa 0x43c37186c90d7e)) (q (w 0x4cc01281cb0222 0x13405185cf0ba2 0x212c01883bc8023 0x14ac00d85530922) (w 0x6c008801d03e6 0x4602680111106 0x724154834908e1 0x20f4416826f0382))) (q (q (w 0x10b427d84790bda 0x6c43b83bd0036 0x36a051c011003a 0x2be42f80a7885a) (w 0x2d440f80311045 0x112c01284970922 0x7423e8553003a 0x3fc1f8864e804b)) (q (w 0x13f415480170cf6 0x11bc0e0826f07c2 0x173c415806d0222 0xb744418c370b66) (w 0x2bb409987651076 0x28c008804d004a 0x96055868a8023 0x28d41618c2d062d))))) (q (q (q (q (w 0x9bc00e84950036 0x2da051c01b107a 0x1394036828b024a 0x28a055c601098a) (w 0x6c416801d0922 0x1394655881c8147 0xcc29b86010156 0x741fe82c50b66)) (q (w 0x4402680a31106 0x17442e78024816b 0x66416e88830cca 0x2d443b8765100a) (w 0x44026801d0896 0x2cd424340b58036 0x2b6c0e484e30a72 0x2ee00d882d0ae6))) (q (q (w 0x2ea05ec01b1079 0x1c4316849108fa 0x2f400e82c507fa 0x207205dc011016a) (w 0x32b434f80c98c62 0x35e248801c819f 0x11f43ab81030975 0x35c06885370156)) (q (w 0xff406780710c5a 0x15cc00e82c5009a 0x2ae05a80110176 0x1c405ac4c50bf1) (w 0x198c61b883b0b66 0x7400882c507fa 0x6c43b804d05ba 0x40da40118156)))) (q (q (q (w 0x2e5c20585c711a2 0xa8408382d905a2 0x742258807146a 0x18641d5804d0aa6) (w 0x6c06b884b0022 0x6c07d88748003 0x20b41a481348157 0x13ec23c84690bda)) (q (w 0x2ac1de801b085a 0x6c008801d0002 0x2ae2e589ee8003 0x2ee00888850099) (w 0x1ec07a40018002 0x212c0a280c1066a 0x12444d388e50fe2 0x190c32283bd092a))) (q (q (w 0x16cc0f98aad16ca 0x2ccc0388875016a 0x112c4038a35107a 0x443b482c5009a) (w 0x6c00e800107fa 0x2f641238404809b 0x1ee00d861910ea 0x1ec05e80710071)) (q (w 0x212c2428861176a 0xff400882c50896 0x6c026801d0002 0xfac3b382e68073) (w 0x21d45ec8405132a 0x6203dc01b0c32 0x9bc5238b350122 0x1c432a882d0382)))))) (q (q (q (q (q (w 0x1ec1628465017a 0x24600d837907fa 0x244060c01b0779 0x400e804d0072) (w 0x22c2000c0bb0022 0x8bc0d8876f0db6 0x1fcc4b28a210cf6 0xcc0008815102e)) (q (w 0x1cf424b88028023 0x4401989fd1746 0x28c000801d0896 0x1445b680748023) (w 0x134413782c50076 0x1d5c3328809098e 0x1d0424d813705c2 0x202c2fe87f315de))) (q (q (w 0xee170814a8073 0x2052026c241021e 0x7449a888d0072 0x6c00880a30002) (w 0x200409f89468023 0xe1412c82ba8073 0x24657689470936 0x2440cc894904ed)) (q (w 0x14a42fe861915da 0xe6000890f0072 0x92048c88510dd 0x20140cc8947009a) (w 0xe4048837b17ba 0x2bb4487801d0896 0x4605180110002 0x102c46884790925)))) (q (q (q (w 0x1aa437283bd0bfa 0x310c43a82b50cf6 0xcea012c01b10e2 0x86a01cc5290686) (w 0xa0c45f854f028a 0x9840c980211762 0x8600d85290ed2 0xef429485fd0071)) (q (w 0x206c3b486190042 0x252010c01b0b16 0x8443b88f7085e 0x74c00e85fd004a) (w 0x14a440d87690022 0x8600d800110e2 0x47c23783970961 0x10b4324826300be))) (q (q (w 0x44416e8a7909f6 0x4cc0f186c502ce 0x9657688830b9e 0x74012847d10b5) (w 0x9600088150eba 0x137c03a864d16d9 0x12c02881370c06 0x94162868b00e2)) (q (w 0x21b42d985cf098e 0x2bb44418947106e 0x1d7400e844b12f6 0x84000881505ba) (w 0x1b8c32b8664804b 0x17f413b807705c2 0x14a408580398a52 0x243c30c81d300bf))))) (q (q (q (q (w 0x840088001004a 0x5241f2873e804b 0x239c33188990326 0x2bb42e289090de2) (w 0x243c048805f0a52 0x74c0108025126a 0x400e844b0022 0x175c02840018036)) (q (w 0x17441aa4011889e 0x8600d8806803b 0x2182012c01b0bd5 0x6c42540518036) (w 0x25600d88708123 0x215a051c01b10ed 0x6c3f840bb8036 0x34600d8874819f))) (q (q (w 0x1da206bc01b0725 0x6c61840d98036 0x37600d8c9281b7 0x18a2073c01b1885) (w 0x6c50940ef8036 0x3d600d85a681e3 0x161207cc01b02c5 0x6c10840fb8036)) (q (w 0x40600d84b481ff 0x1692081c01b18cd 0x6c12141098036 0x46600d86ba822f) (w 0x126208dc01b0305 0x6c1ea411f8036 0x49e00d838e8243 0xad201bc01b006d)))) (q (q (q (w 0x6c53a41338036 0x4e600d845c826b 0x6da00dc01b062d 0x4ee038804b097e) (w 0x4fe00b83690cb5 0x5162e089ef021d 0x52e42d896310b9 0x144073891701a1)) (q (w 0x5920a6c0950122 0x5c21c816d01ee 0x131c23f40f78876 0x2420aac6610b1e) (w 0x56e04a80511216 0xf241df88e90c11 0x12f20b1c04d08de 0x12fc00b416586b6))) (q (q (w 0x2ac047416b80e2 0xa340ea40ab8756 0x19841e38ab082db 0x29da0b7c5cb081a) (w 0x17341268663043e 0x2ed40b7808e8307 0x504181866482df 0x5060c1804502de)) (q (w 0x10c420881650985 0x9e4000416586b6 0x1d2430c805e82df 0x209cc139106e) (w 0x165c418418381a6 0x42c4878bdd08fa 0x2f441b85290bfa 0x153c587834e830f))))))) (q (q (q (q (q (q (w 0x44c49881db03b2 0xaec0a184950fc2 0x1bd41708665028e 0x20cc09c840b04ee) (w 0x42c4878bdd030e 0x44e22585290bfa 0x20cc61384011061 0x14a4487810b0226)) (q (w 0x44e05e8837030e 0x149209cc91f0ea1 0x1124417418782ba 0x9f43f241899062) (w 0x4ae09580ba8317 0x6363b2827d10a9 0x20c20c9cb610001 0x16cc02341958996))) (q (q (w 0x180402d81950cc2 0x11e24881930a6e 0x4e441881531065 0x124424280471072) (w 0x2023c81d0226 0x1714057405b855e 0x11c44841538aa6 0x11e023883a832b)) (q (w 0x20cc61383f306a1 0x198433181491062 0x12140ca8aab008e 0x6142b640478922) (w 0x3260648112830b 0x16e162805b1039 0x13940f741958226 0x65e00081130a6e)))) (q (q (q (w 0x65c59880cd03dd 0x654300853706b6 0x3360008113008e 0x1804066804700a5) (w 0x16ac59a81850226 0x11c30085370b52 0x14e06681130192 0x2ae4296802d0fc1)) (q (w 0x1fdc07087171726 0x4dc4178831022a 0x198c40e800105ae 0x65402985b30eae) (w 0x572016c0470192 0xf0c4ff85250912 0x35c1ad843108c2 0x309c1324053898e))) (q (q (w 0x16c09c88311066 0x11c348811300a6 0xc4426402d805a 0x1d2404c4053907e) (w 0x3262e28aaa80b7 0x11f441787311061 0x20ca066c02d008e 0x44c2a9882f0062)) (q (w 0xb406686190b16 0xc442f40cd808e 0x64c40e40319092 0x16c3fb40e18226) (w 0x162c2a9803101c2 0x1a44265883108fa 0x11c066802d0226 0xc6295803e805b))))) (q (q (q (q (w 0x198455586631072 0x16e225802d0066 0x512018c44b0061 0x198c41c840305be) (w 0xcc33084d11556 0x20e202dc05b005a 0x11c02d80330312 0x2724000402d805a)) (q (w 0xb601680bc808f 0x16e4878a85007d 0x20fa05ec4370249 0x9f4428884d1216) (w 0xa413e40cd8272 0x3243b240e188a6 0x44e04c87fa8193 0xb408ac04b11d5))) (q (q (w 0x175c27341258002 0x82c2bf853f135a 0x40d081b8826f 0x40258136828b) (w 0x51426080f6826f 0x3de00080570096 0x211c42281791529 0x42c4a281cf04ea)) (q (w 0x27f402d86150a9a 0xcc331862f0292 0xadc52e415d82de 0x3dc0ae81858002) (w 0xb424a81d3093e 0x106218804081ef 0xf7c00c83a90eb5 0x12c09b84110033)))) (q (q (q (w 0x15e000826900ae 0x57655580c5007d 0x198c0a482bf09ad 0x5740c4c16f09a6) (w 0x74c331862f032b 0xb402b8033092a 0x53207bc0f7093e 0xb402b8489030a)) (q (w 0x3de07b849f00aa 0x332070c42701c1 0x12540838489030a 0x125441040cd805a) (w 0x53426580e0829b 0x3dc24f8107019a 0x14427d80dc819b 0x2ec2138489030a))) (q (q (w 0x33424f8055092a 0x1c0a066c02d01ee 0x3762b880f30462 0x1a7a079c2e104ed) (w 0x1db43bc82d7026e 0x38c0168269055a 0xc441440e38002 0xf7c09d40319556)) (q (w 0x37400040f7826e 0x12c09b801881bb 0x4de129885a8033 0x8cc60c827706b9) (w 0x1bec00580a9026e 0x27c198816702f2 0x15340e7854b0216 0x5bc01989fd121e)))))) (q (q (q (q (q (w 0x198c0a4815d09a6 0xb426380f70066 0x18bc16b81248017 0x2e005809f8cca) (w 0x6600082690031 0x22640858253104d 0x131c00c89fd1042 0x452092c90f005a)) (q (w 0x456332862f05ae 0x496000802d024a 0x4de414814f1045 0x198c019815d15e6) (w 0xb426380190066 0x132c12a413b8272 0x65e0e18000830b 0x199442882df01e5))) (q (q (w 0x41c0c282b904fa 0x66e26588208333 0x27f4331894500b5 0xb426380f70066) (w 0x211a005c09f0016 0x2fc5c98841029e 0x7f40c7821f053e 0x198c0ae800105ae)) (q (w 0x27c26380f70066 0x38c02dc139005a 0xab4066849f0912 0x34c029409f8002) (w 0x154c579810f0806 0x134426781850ea2 0x38e00084950996 0x424a80d30331)))) (q (q (q (w 0x252c152805281a7 0x38433282d7002a 0xb407180d30aa6 0x27c0008495020e) (w 0x5624f80cd0c32 0xb408a84890275 0x3cc42840538002 0x243c08380e1013f)) (q (w 0x180404988ea81a7 0x16cc11180d30a6e 0x1994330862f05ae 0x5401680530336) (w 0xa4200ac001092a 0x39c1828b19042a 0x3dc0a4814301a2 0x1b6401684c709b2))) (q (q (w 0x14e04a846f0dce 0x3a4357817903c1 0xdc4ce80a50662 0x5bc02880bb01b2) (w 0x247405482ea806f 0x1a5c024803700a6 0xe14205866f0c92 0x40c028852911ca)) (q (w 0xb406e8197012a 0xde1bc80bb020e 0x3444c2809d0171 0x36401684c70032) (w 0x8401b805480a7 0xde00a8495019a 0x40c4cf888b00a5 0xbaa029c0bb0912))))) (q (q (q (q (w 0x8cc27d891d15ce 0x14c08b848900a2 0x2ec0488109020e 0x540108495006e) (w 0x104400c4015819a 0x209c5a68162806f 0x88c21384cb009e 0x13e0ef848b17f2)) (q (w 0x2029c2ad0001 0x68400040938556 0x33614780008173 0x2069c2e90001) (w 0xa6400040dd84d2 0x38e072800081c3 0x1ac2072c8eb0001 0x27ec00040e982de))) (q (q (w 0x4564d6800081ef 0x209cc9a30001 0x5bc13a413b8462 0x4e00980008287) (w 0x2820a7c6e90001 0x1fc00040a182de 0x58e56f800080ff 0x20b7c7290001)) (q (w 0x28cc000400d801a 0x65e2b18000831f 0x20ccc26d0001 0x13b4000419d8656) (w 0x1960328000833f 0x20acc1590001 0x14fc1694001818e 0x3741628650818f)))) (q (q (q (w 0x16cc05a80da8343 0x80c06982cc816b 0x37406d81a382ca 0x21bc2e8849a834b) (w 0x6a42e683508353 0x244c212823303be 0x5424a810101de 0x41c0c641a98912)) (q (w 0xb7c1a8418d802a 0x6ae3318bb7084a 0x5e40a141a98352 0x12240d48100835b) (w 0x4040778913002a 0x6a624a8489002a 0xe428800310a5 0x20ac0d8c1930351))) (q (q (w 0x5320dac5c5002a 0x1224411414d8362 0x6e648981aa836f 0x12540da814d036e) (w 0x6ac42f414d8362 0x122400a88550eca 0x26c33041ab892a 0x53424a87510ff6)) (q (w 0xa4c4f8409b8356 0x242426984d51342 0x6e424487550ffa 0x26c0d5814d092a) (w 0x4ec00a80b50137 0x54415802d0352 0x5342e2809a829b 0x26c24a818c8137))))))))) (q (q (q (q (q (q (q (w 0xddc426414d8b8a 0x26c24a818d0912 0x244c0d881128353 0x6340a681a90916) (w 0x122c410809b092a 0x26e04d814d092a 0x47c04a86c71441 0x4242a1802b0c92)) (q (w 0xe1446880671116 0x14408182330816 0x28c06c81d30306 0x26c00a84950176) (w 0xcdc2a4841a8057 0xe1434d80671116 0x14408182330816 0xac01082510306))) (q (q (w 0x2ec05180d9020e 0xae04d8015092a 0x288445f81750365 0x26c00a811f012a) (w 0x4fc0af414d8056 0x5340e0813b0fa6 0xb406e81d3028a 0x51c26c413b80a6)) (q (w 0x2a64024899f1726 0x9444f880f11772 0x1c4c09d802101f2 0x102c18c869b11a2) (w 0x2ec08188e500f6 0x41c0c18051092a 0x26c01580150146 0x2ec54789a4802b)))) (q (q (q (w 0x60c02884fb092a 0x26c01680dd002a 0x5604d805500a6 0x17a015c0570059) (w 0x74c015886f0eca 0x29c42d40498066 0x243c23e805f00a7 0x124019858b03a6)) (q (w 0x243c02f40498b8a 0x74c30c802b00a6 0x149203dc58b08fa 0x21c535841302a2) (w 0xcfc1d3832506ea 0x1244071819f00ea 0x2340b780e100ca 0x5401680dd0126))) (q (q (w 0x198c26382d701ea 0x12403d80d70cc2 0x10b40a5406588fa 0x5d40bc8649007e) (w 0x2264085854d0286 0x198448786630292 0x74c03289fd0896 0x8e2024c47d0092)) (q (w 0x5dc324842d0952 0x1534085814302f2 0x2b2032c4d1099e 0x17c4284075873a) (w 0x2fc16b80e080bf 0x243c02f8bf717f2 0x74c01680dd0126 0x1ee01586190092))))) (q (q (q (q (w 0x1bec1f4855b104d 0x2e942a1833102fa 0xf240c08167133e 0x2fdc58881df0186) (w 0x2fe4330822304fa 0x243c02f84cb084e 0x74c30c802b00f6 0x198203dc4650092)) (q (w 0x1f4c09484c7034a 0xf2404740878126 0x198458886130446 0x21c265842717f2) (w 0x3c3e9801707c2 0x3bc01680dd0126 0x1ec487811b0092 0x6940164087802a))) (q (q (w 0x31c0ce806a811f 0x131c09482090862 0x23c331866105ae 0x23e01680dd06b6) (w 0x3bc043804f00f6 0x1d2027c04900f6 0x1c1436281d507de 0x78c0048535174a)) (q (w 0x30c1e4803500c2 0x77c16f84530cc2 0x2fdc5fc80530316 0x5448780850996) (w 0xb430c805f00ae 0x13c487858b03a6 0x6f44dd40098092 0x1ac27c816b134a)))) (q (q (q (w 0x5141ef8093098e 0x23942cb4035805a 0x198433280690446 0x15e0778425121e) (w 0x15c265803501e9 0x13c004810101de 0x6b432440098092 0x73c18e810b0a9a)) (q (w 0x198c02f80358292 0x1240e98661121e 0x13e00489fd0066 0xc61b80350cc1) (w 0xcc4fe804f0c32 0xe02481d30012 0x1b144b0830b02d9 0xf2403081e30e0a))) (q (q (w 0xb7c0148bf70cc2 0x132c332845305c2 0x1943174009884e 0x11ac0ac40298066) (w 0x440258115029e 0x132008c0dd058a 0x14c48784cf15e6 0xc008858b0c32)) (q (w 0x3ca01ac02d08fa 0xd433086650446 0x162c30c8053121e 0xb423e80030022) (w 0x4e2eb8012806b 0x1260698203029d 0x136016804b02ca 0x19941118009013d)))))) (q (q (q (q (q (w 0x243c02681850cc2 0x13601a858b0006 0x12c00c80490821 0x5fa024c02d0033) (w 0x1fec4268bdd030a 0x214004875110a2 0xc01a804d0092 0x3740d140358b16)) (q (w 0x462025c02d0093 0x5a40a389310922 0x2bcc1bd868b0072 0x112c00a811b17ba) (w 0xe40e2810e8073 0x2b741c28bdd15e6 0xd40258101121e 0x2ed40a083fa8073))) (q (q (w 0xe443788010b8a 0x5408d8101121e 0xe01a80030096 0xc077890f0501) (w 0xe01a804b0202 0xe7402e84cf0101 0x11bc003813d0dca 0x13ec52188e501da)) (q (w 0x11f4080842d123a 0x5401a811b0b16 0x2407740398006 0x162c01a80030072) (w 0x198c487803e8007 0x27f4019844b0cc2 0x8740aa40358006 0x12140ae8945108e)))) (q (q (q (w 0x198433189fd0862 0xc019803506b6 0xd400581248073 0x100c436400b8072) (w 0x9c087803584ee 0x153426784d105be 0x27f401986610cc6 0x21ca005c00b0006)) (q (w 0xd417388b10046 0x43c37f8c7718e6 0x42c2a588990222 0x30dc3308149121e) (w 0xc01989fd0016 0x2e0048a248007 0x46016802b0021 0x154c31880a71045))) (q (q (w 0xc100858b0c32 0x8e008802d01ba 0x14dc0cc80971111 0x3da013c0dd0402) (w 0x340d3807f074e 0xb406e85a90516 0xb0400980150582 0x540118491004e)) (q (w 0xc29b860103ce 0x24410400d805a 0x162c318802b0027 0xda011c003001a) (w 0xb429b860103ce 0xc0453b40278006 0x1ad458f80a10a92 0x11400e81670e12))))) (q (q (q (q (w 0xbfc050401d8b9e 0x198c26781670d6a 0x11401d801d0cc2 0x2bcc4268641107e) (w 0x240c587fb014e 0x340118739004e 0xc2a980150b16 0x29c42e400d8c32)) (q (w 0x7616f810f0806 0x65c29c812f02c1 0x8e1628047031e 0x131c001802d0062) (w 0x9e01986630cc2 0x11f400e402b801a 0x198c0a4802b099e 0xc2a986611556))) (q (q (w 0x7600680330c32 0x198c55582df026d 0x12140c9802b8066 0x18bc019866302ba) (w 0xc60068003003a 0x178431684e3016d 0xd6c218804100e2 0x24c02d40358ae6)) (q (w 0x57401880350312 0x18bc263802d03a6 0xcc001801d0cc6 0x2c44234031801a) (w 0x7ea01ac7ed1006 0xd4295859502ee 0x1041ca801503fa 0x1c242638619090a)))) (q (q (q (w 0xb7c08786d70222 0x57426981490062 0x74555862f0cc6 0x2172018c00d0066) (w 0x1e41cd403580de 0x14ac52f8331026e 0x1bfc01682d7006a 0x2aac33182df021e)) (q (w 0x198c31784d30292 0x18bc331815d0066 0xc40068033003a 0xb7c05988528063) (w 0x52401884cf0996 0x743318aab0c5e 0x682006c00d0066 0x76001802d0a6e))) (q (q (w 0xc600681530005 0xd6049808d05a9 0x20ac01bc2df0155 0x198426880c90cc6) (w 0x162c0068031006a 0xb406e80030402 0x2643fa4031803a 0xd600680c91056)) (q (w 0x9c403e80cd1421 0x14dc0cc820b038e 0xd401cc02d01ba 0x112c001801d0062) (w 0x2ba013c027003b 0xb7c08780ab0806 0x30dc26884cf0192 0x3400185530cc2))))))) (q (q (q (q (q (q (w 0x11f4013801d0066 0x9e0c98002803b 0x742c58013011d 0x652009c027001a) (w 0x3461b8033090a 0x18bc0cd801d0c5e 0x74c00e80270026 0x2e40dd86988027)) (q (w 0x5aa013c53701ba 0x10440354031898e 0xb5c1668a550406 0x2d403680310cca) (w 0xf7c00680dd0b66 0xd60168003004e 0x824167844d0b61 0x1ac52a865502d6))) (q (q (w 0x198c33082d7098e 0x14dc06e83df006a 0x9e0168003004e 0x20ac331803b006d) (w 0x3242c580270016 0xc006801d0326 0xcc015815c8017 0x30dc31780130326)) (q (w 0xc00e800d0016 0xa426580c4804f 0x4c005862f004e 0x1992005c01d03a6) (w 0xd0416b83df0062 0x2d4036812d01ca 0x4e01680030b66 0x4c33182d700e5)))) (q (q (q (w 0x15fa009c02d0006 0xe241ef83a9022a 0x9e2d984c70062 0x58c098815709b9) (w 0x15fc10183df00d6 0x199416b82cd14aa 0x1b4262812d004e 0xb406e85b3016a)) (q (w 0x4c16080030a6e 0x9e0058015001a 0x1b41d481390049 0x118408e83c308e6) (w 0x7a012c02d002a 0x5ac10482cf089a 0x131c01680dd004a 0xf7c02180e0803f))) (q (q (w 0x198c33082d7003e 0x37400982c1004e 0xc00e800d005a 0x2152009c00b002a) (w 0x4c004801f8226 0x3400e80c90b16 0x35c0c340098016 0x1044ff84610027)) (q (w 0x541ad84850862 0x17841da4025898e 0x27fc1e683f50722 0x2f2009c3c30026) (w 0x3942c68013190e 0x131c00a80dd00e2 0x5c40724013805a 0xb400a801307be))))) (q (q (q (q (w 0x2c0168001004a 0x18bc0068c3705ae 0x54001801d0012 0x4265801e8003) (w 0x32400580090c5e 0x56a000c00d003a 0x4008847d0922 0x2601c80548007)) (q (w 0x18a001c0010006 0x19ec51081330bfa 0xc07f80d101ce 0x302005c001012a) (w 0x4073867b09f6 0x152005c0030016 0xc01683fd0046 0x152006c00b0002))) (q (q (w 0xde400d40118326 0x1bf41ae81af0322 0xe0c00382a901d2 0x11bc02a80eb0152) (w 0x29fc5208bc311ca 0x11f4028842d09f6 0xb406e80110042 0x2c2a9800301a2)) (q (w 0xe00a8001001a 0x1e06e802f0551 0x49c00384910269 0x6bc02c86d916d6) (w 0x23dc33d80550d52 0x28c016811f11fa 0x1e0018001012a 0x3e2004c0010012)))) (q (q (q (w 0x34406d81210022 0x1c00080030012 0x30c03381048007 0x36408481171116) (w 0x2ec2138015019e 0x1b6a003c0010006 0xeb407e400982ee 0xd2420b847b0812)) (q (w 0x110447c8603002e 0x514363800f04ae 0xb406e80930fa6 0x35448e400b83a6) (w 0x2e0058054801b 0x3a40528485022d 0x1440058021000a 0x1b5437e8705001a))) (q (q (w 0x1dc1c1846f0c92 0x109c2c585290bfa 0x2ec016801902e6 0x252002c0010006) (w 0x2e00080050022 0x1c242b6832d0221 0x8457e8b1f0692 0x244084888b0016)) (q (w 0x14429b86010c82 0x5cc00280a7012a 0xb430c8019084e 0x2ec00a80cf01b2) (w 0x162c580010006 0x5a406589f50219 0x6bc02c80550106 0x47c29488f70bfa)))))) (q (q (q (q (w 0x2e05180d9012a 0x360b48bb70609 0x2ee426c899f0111 0x1c3c006806713e2) (w 0x1440818233070a 0x4401082510092 0x1400580a301b2 0x5406780030176)) (q (w 0x2e01680dd0002 0x1c1bc80df0111 0xeac0b9838508de 0x14051800b084e) (w 0x2ec00a80cf01b2 0x5ea002c0010006 0x258c07386c70256 0x1b5409986a90dca))) (q (q (w 0x17f40688a3100ee 0xc00280ff012a 0x129c22a40078002 0x1a840658291115a) (w 0x27458c86a316d6 0x28c435486d9000e 0x4cc07389630bfa 0x261407f80d9012a)) (q (w 0x54067800501a2 0x1e00080030176 0x2e00380010021 0x22c2d985e90551) (w 0x76c02a83270a9a 0x40c006888b0492 0x15c4242841f00a2 0x114086809101d6)))) (q (q (q (w 0x37456981690196 0xc05d80cf005a 0x84003800501fe 0x54005803d0002) (w 0x1442428090800f 0xe1433d84ff0246 0x2ec00280d10d66 0x43a006c0010006)) (q (w 0x8404e800d000e 0x3444c280d90016 0x400180bb000a 0x26541b980088007) (w 0x3ec0908127080a 0x1406880030146 0x2 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125 h188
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422355 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1037,(R u71 Z2000 71),Z2833⟩,⟨(R u71 Z309 71),Z1286,(R u108 Z2252 108),(R u112 Z3304 112)⟩,⟨Z521,(R u32 (R u31 Z1595 31) 32),(R (R Z2404 u15 15) u48 48),Z3663⟩,⟨(R u65 Z824 65),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2693,(R Z3950 u27 27)⟩⟩,⟨⟨⟨Z35,(R Z4066 u27 27),Z35,Z35⟩,(R u6 Z1076 6),Z2060,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z370 1),(R (R Z1370 u95 95) u123 123),(R u112 (R u108 Z2268 108) 112),Z3375⟩,⟨Z609,(R u65 Z1684 65),(R u112 (R u108 Z2479 108) 112),Z3817⟩,⟨Z873,Z1880,Z2736,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R u121 Z2104 121),Z2911⟩,⟨Z424,(R Z1426 u96 96),(R Z2326 u125 125),Z3443⟩,⟨(R u6 Z647 6),(R Z1742 u114 114),(R Z2537 u114 114),Z3907⟩,⟨Z933,(R u6 Z1918 6),Z2761,Z3994⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4130,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1225 57),Z2161,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z459,(R u32 Z1497 32),(R u112 Z2358 112),Z3547⟩,⟨(R u71 Z727 71),Z1772,Z2630,Z3929⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z1958,Z2794,(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4048 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,Z2005,Z2839⟩,⟨(R u71 Z313 71),(R (R (R Z1295 u28 28) u58 58) u154 154),(R u112 (R u108 Z2256 108) 112),Z3318⟩,⟨Z529,(R u1 Z1644 1),(R u112 Z2413 112),Z3690⟩,⟨(R u65 Z834 65),Z1828,(R Z2699 u114 114),Z3956⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4072 u27 27),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R u57 Z2072 57),Z2890⟩,⟨(R u1 Z382 1),(R (R Z1374 u95 95) u123 123),Z2281,Z3382⟩,⟨Z618,Z1695,(R u57 (R u50 Z2490 50) 57),Z3854⟩,⟨(R Z895 u114 114),Z1886,(R Z2747 u125 125),Z3980⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,Z1163,Z2112,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z433,Z1462,Z2334,Z3470⟩,⟨(R u6 Z653 6),Z1746,(R u50 Z2560 50),(R Z3911 u29 29)⟩,⟨Z942,(R u6 Z1924 6),(R u50 Z2766 50),Z4003⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4137,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1249 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3198⟩,⟨Z469,Z1512,Z2362,Z3559⟩,⟨(R u32 Z751 32),Z1784,(R Z2644 u123 123),Z3935⟩,⟨Z982,(R u7 Z1971 7),(R Z2804 u114 114),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1055 u69 69),(R Z2035 u48 48),(R Z2854 u127 127)⟩,⟨(R u7 (R u6 Z317 6) 7),Z1307,(R u112 (R u108 Z2260 108) 112),Z3322⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u1 Z1656 1),(R Z2434 u127 127),Z3743⟩,⟨(R u50 Z849 50),(R u108 Z1842 108),(R (R Z2722 u61 61) u181 181),Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4079 u29 29),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),(R u57 Z2080 57),Z2897⟩,⟨(R u65 Z399 65),Z1409,(R (R Z2302 u61 61) u173 173),Z3388⟩,⟨(R Z627 u69 69),(R u50 Z1701 50),(R u57 Z2499 57),Z3898⟩,⟨Z902,Z1895,(R Z2752 u125 125),Z3984⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,(R u32 Z1181 32),Z2135,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z442,(R (R Z1478 u95 95) u125 125),Z2339,Z3500⟩,⟨(R u70 Z670 70),Z1752,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3917⟩,⟨Z950,(R u70 Z1940 70),(R u50 Z2771 50),Z4007⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4156,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1257 121),(R (R Z2196 u59 59) u171 171),(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z500 u15 15) u27 27),Z1517,(R u112 Z2369 112),Z3632⟩,⟨(R Z786 u96 96),Z1795,Z2679,Z3942⟩,⟨Z1000,(R u7 Z1977 7),(R u63 Z2808 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),(R u112 Z2048 112),Z2859⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1318 u122 122),(R u108 Z2264 108),Z3352⟩,⟨(R u108 Z569 108),(R u65 Z1676 65),(R u112 (R u108 Z2472 108) 112),Z3757⟩,⟨(R u50 Z860 50),Z1869,Z2727,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4085 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R u121 Z2096 121),Z2907⟩,⟨(R u65 Z411 65),Z1416,Z2317,Z3424⟩,⟨(R u6 Z638 6),(R u50 Z1710 50),(R u121 Z2528 121),Z3903⟩,⟨Z926,Z1905,Z2757,(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4123,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1202,(R (R Z2142 u58 58) u170 170),(R u108 Z3098 108)⟩,⟨Z450,(R u32 Z1492 32),(R Z2353 u48 48),Z3519⟩,⟨(R u70 Z679 70),Z1763,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3921⟩,⟨Z957,(R u70 Z1949 70),Z2783,Z4012⟩⟩,⟨⟨(R u71 Z301 71),Z1269,Z2211,(R u63 (R u31 Z3231 31) 63)⟩,⟨Z510,(R Z1531 u96 96),Z2382,Z3642⟩,⟨(R u1 Z800 1),Z1799,Z2683,Z3946⟩,⟨Z1004,(R u71 Z1993 71),(R u63 Z2817 63),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4043,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1039,(R u71 Z2002 71),Z2835⟩,⟨(R u71 Z310 71),(R (R (R Z1291 u28 28) u58 58) u154 154),(R u108 Z2253 108),(R u112 Z3307 112)⟩,⟨Z522,(R u32 Z1601 32),(R u112 Z2409 112),Z3665⟩,⟨(R u65 Z828 65),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2694 u114 114),(R Z3951 u29 29)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4067 u27 27),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),Z2064,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z373 1),(R (R Z1371 u95 95) u123 123),(R u108 Z2273 108),Z3376⟩,⟨Z610,(R u65 Z1685 65),(R u112 (R u108 Z2480 108) 112),Z3818⟩,⟨Z876,Z1881,Z2739,Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨Z425,(R Z1427 u96 96),(R Z2327 u125 125),Z3445⟩,⟨(R u6 Z648 6),(R Z1743 u114 114),(R u50 Z2547 50),Z3908⟩,⟨Z935,(R u6 Z1920 6),Z2762,Z3995⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4134,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1226 57),(R Z2168 u122 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z463,Z1499,(R u112 Z2359 112),Z3550⟩,⟨(R u71 Z730 71),Z1775,Z2639,Z3930⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u7 Z1965 7),(R Z2800 u114 114),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u29 29),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z2011,Z2844⟩,⟨(R u71 (R Z314 u69 69) 71),Z1296,(R u108 Z2257 108),Z3319⟩,⟨Z532,(R u1 Z1647 1),(R u112 Z2415 112),Z3691⟩,⟨(R u65 Z837 65),(R u108 Z1833 108),Z2700,Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4073 u27 27),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),(R u57 Z2074 57),Z2891⟩,⟨(R u1 Z383 1),Z1403,(R (R Z2297 u61 61) u173 173),Z3384⟩,⟨Z619,(R u50 Z1696 50),(R u57 (R u50 Z2493 50) 57),Z3866⟩,⟨(R Z896 u114 114),Z1889,(R Z2748 u125 125),Z3981⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,(R u32 Z1174 32),Z2117,(R u121 Z2942 121)⟩,⟨Z434,Z1471,Z2335,Z3489⟩,⟨(R u70 Z661 70),Z1748,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z3912 u29 29)⟩,⟨Z945,(R u6 Z1925 6),Z2767,Z4004⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4138,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1251 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3199⟩,⟨Z474,Z1513,Z2363,Z3560⟩,⟨(R (R Z761 u15 15) u48 48),Z1786,(R Z2645 u123 123),Z3936⟩,⟨Z986,(R u7 Z1973 7),(R Z2805 u114 114),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u112 Z2039 112),(R Z2856 u127 127)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1312,(R u112 (R u108 Z2261 108) 112),Z3323⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z1661 u161 161),(R u112 (R u108 Z2462 108) 112),Z3746⟩,⟨(R u50 Z854 50),Z1848,(R (R Z2724 u61 61) u181 181),Z3961⟩⟩,⟨⟨⟨Z88,(R Z4080 u29 29),Z88,Z88⟩,(R u70 Z1100 70),(R u57 Z2081 57),Z2901⟩,⟨(R u65 Z403 65),Z1410,Z2306,Z3390⟩,⟨(R Z628 u69 69),Z1704,(R u57 Z2502 57),Z3900⟩,⟨(R (R Z919 u23 23) u27 27),(R Z1900 u69 69),Z2753,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4118,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1186 u23 23),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3052⟩,⟨Z443,(R Z1479 u125 125),Z2346,Z3501⟩,⟨(R u70 Z673 70),Z1754,Z2594,Z3918⟩,⟨Z951,(R u70 Z1941 70),Z2777,Z4008⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4158,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1258 121),(R u108 Z2197 108),(R Z3208 u125 125)⟩,⟨Z503,Z1525,(R u112 Z2371 112),Z3633⟩,⟨Z792,Z1796,Z2680,Z3943⟩,⟨Z1001,(R u7 Z1978 7),(R u63 Z2811 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z2049,Z2862⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1319 u122 122),(R u108 Z2265 108),Z3353⟩,⟨(R u108 Z572 108),(R u65 Z1679 65),(R u112 (R u108 Z2473 108) 112),Z3810⟩,⟨(R u50 Z863 50),(R Z1874 u5 5),Z2729,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R u121 Z2098 121),Z2908⟩,⟨(R u65 Z412 65),Z1417,Z2320,Z3425⟩,⟨(R u6 Z641 6),Z1715,(R u121 Z2529 121),Z3904⟩,⟨Z928,(R u6 Z1912 6),(R u50 Z2758 50),Z3991⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4126,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1210 u96 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3100 u122 122) u123 123)⟩,⟨Z451,(R u32 Z1493 32),(R Z2355 u48 48),Z3524⟩,⟨Z682,Z1768,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3922⟩,⟨Z963,(R u70 Z1950 70),Z2787,Z4015⟩⟩,⟨⟨(R u71 Z302 71),Z1274,(R Z2222 u123 123),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z512,(R Z1533 u96 96),(R u63 Z2394 63),Z3645⟩,⟨(R u1 Z804 1),Z1800,Z2690,Z3947⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),(R u71 Z1994 71),(R u63 Z2820 63),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,(R u71 Z2003 71),Z2836⟩,⟨(R u71 Z311 71),(R (R (R Z1292 u28 28) u58 58) u154 154),(R u112 (R u108 Z2254 108) 112),(R (R Z3312 u96 96) u127 127)⟩,⟨Z524,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R u112 Z2410 112),Z3670⟩,⟨(R u65 Z830 65),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2695 u114 114),(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4068 u27 27),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),(R u57 Z2067 57),Z2887⟩,⟨(R u1 Z376 1),(R Z1372 u123 123),Z2276,Z3378⟩,⟨Z612,Z1687,(R u112 Z2485 112),Z3823⟩,⟨Z882,Z1883,Z2742,Z3976⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,(R u71 Z1155 71),(R u121 Z2107 121),(R u57 Z2927 57)⟩,⟨Z428,Z1459,(R Z2328 u125 125),Z3446⟩,⟨(R u6 Z650 6),(R Z1744 u114 114),(R u50 Z2548 50),(R Z3909 u27 27)⟩,⟨Z937,(R u6 Z1921 6),(R u50 Z2764 50),Z3996⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4135,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1237 u27 27) u29 29),Z2170,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z466,Z1500,Z2360,Z3555⟩,⟨(R Z735 u95 95),Z1778,(R Z2641 u123 123),Z3931⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u7 Z1967 7),(R Z2801 u114 114),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),Z2023,Z2845⟩,⟨Z315,Z1297,(R u108 Z2258 108),Z3320⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u1 Z1653 1),Z2419,Z3696⟩,⟨Z840,Z1837,Z2703,Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4075 u27 27),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),(R u57 Z2076 57),Z2892⟩,⟨(R u1 Z385 1),Z1404,(R (R Z2299 u61 61) u173 173),Z3385⟩,⟨Z622,Z1698,(R u57 (R u50 Z2496 50) 57),Z3868⟩,⟨(R Z897 u114 114),Z1890,(R Z2750 u125 125),Z3982⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,Z1176,Z2122,(R u121 Z2943 121)⟩,⟨Z437,(R (R Z1476 u95 95) u125 125),Z2336,Z3491⟩,⟨(R u70 Z664 70),Z1749,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3915⟩,⟨Z947,(R u70 Z1935 70),Z2768,Z4005⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4153,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1252 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3205 u122 122) u125 125)⟩,⟨Z478,Z1514,Z2365,Z3603⟩,⟨(R u112 Z772 112),Z1789,(R Z2646 u123 123),Z3940⟩,⟨Z992,(R u7 Z1974 7),Z2806,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),Z2043,(R Z2857 u127 127)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1316,(R u112 (R u108 Z2262 108) 112),Z3328⟩,⟨(R u108 Z560 108),(R u65 Z1670 65),(R u112 (R u108 Z2466 108) 112),Z3749⟩,⟨Z856,Z1852,(R (R Z2725 u61 61) u181 181),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4081 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),(R u57 Z2083 57),Z2904⟩,⟨(R u65 Z405 65),Z1411,Z2309,Z3415⟩,⟨(R Z632 u69 69),(R u50 Z1705 50),(R u57 Z2503 57),Z3901⟩,⟨(R (R Z924 u23 23) u27 27),(R Z1901 u69 69),(R u50 Z2754 50),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4119,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1193,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u108 Z3095 108)⟩,⟨Z446,(R (R Z1480 u95 95) u125 125),Z2348,Z3505⟩,⟨(R u70 Z676 70),Z1758,Z2613,Z3919⟩,⟨Z952,(R u70 Z1944 70),Z2781,Z4010⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4160,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1260 121),(R u108 Z2203 108),(R (R Z3209 u122 122) u125 125)⟩,⟨Z504,Z1526,Z2372,Z3635⟩,⟨(R u1 Z795 1),Z1797,Z2681,Z3944⟩,⟨Z1002,(R u71 Z1988 71),Z2812,(R Z4033 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4063 u27 27) u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),(R u112 Z2051 112),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1320 u122 122),(R u112 (R u108 Z2266 108) 112),Z3372⟩,⟨Z580,(R u65 Z1681 65),(R u112 (R u108 Z2474 108) 112),Z3813⟩,⟨Z866,(R Z1875 u5 5),Z2730,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4088 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R u121 Z2100 121),Z2909⟩,⟨Z417,Z1421,(R Z2323 u125 125),Z3427⟩,⟨(R u6 Z642 6),Z1720,(R u121 Z2531 121),Z3905⟩,⟨Z929,(R u6 Z1914 6),(R u50 Z2759 50),Z3992⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4127,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u96 96),(R u108 Z2156 108),Z3158⟩,⟨Z454,(R u32 Z1494 32),(R u112 Z2356 112),Z3525⟩,⟨(R u71 Z714 71),Z1769,Z2624,Z3927⟩,⟨(R (R Z972 u28 28) u148 148),(R u70 Z1951 70),Z2788,Z4016⟩⟩,⟨⟨(R u71 Z303 71),Z1275,(R u112 (R u108 Z2250 108) 112),Z3301⟩,⟨Z516,(R u32 (R u31 Z1589 31) 32),(R u63 Z2396 63),Z3651⟩,⟨(R u1 Z806 1),Z1803,Z2691,Z3948⟩,⟨Z1032,(R u71 Z1997 71),(R u63 Z2823 63),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4046,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R u71 Z2004 71),Z2838⟩,⟨(R u71 Z312 71),(R (R (R Z1293 u28 28) u58 58) u154 154),(R u112 (R u108 Z2255 108) 112),Z3317⟩,⟨Z527,Z1640,(R u112 Z2412 112),Z3689⟩,⟨(R u65 Z832 65),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2697 u114 114),Z3955⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4071 u27 27),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R u57 Z2070 57),Z2888⟩,⟨(R u1 Z379 1),(R (R Z1373 u95 95) u123 123),Z2278,Z3380⟩,⟨Z616,Z1693,Z2488,Z3825⟩,⟨(R Z894 u114 114),Z1884,Z2745,Z3979⟩⟩,⟨⟨⟨Z162,Z4108,Z162,Z162⟩,(R Z1158 u95 95),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨Z431,Z1460,Z2329,Z3469⟩,⟨(R u6 Z651 6),(R Z1745 u114 114),(R u50 Z2551 50),(R Z3910 u27 27)⟩,⟨Z939,(R u6 Z1923 6),(R u50 Z2765 50),Z3998⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4136,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1246 121),Z2181,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z468,(R Z1506 u29 29),Z2361,Z3557⟩,⟨Z739,Z1780,(R Z2642 u123 123),Z3932⟩,⟨Z981,(R u7 Z1968 7),(R Z2802 u114 114),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),(R Z2033 u48 48),(R Z2853 u127 127)⟩,⟨(R u7 (R u6 Z316 6) 7),Z1306,(R u108 Z2259 108),Z3321⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R u1 Z1655 1),Z2421,Z3742⟩,⟨Z845,(R u108 Z1839 108),(R (R Z2721 u61 61) u181 181),Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4078 u29 29),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),(R u57 Z2078 57),Z2896⟩,⟨(R u65 Z396 65),Z1405,(R (R Z2301 u61 61) u173 173),Z3386⟩,⟨Z625,(R u50 Z1699 50),(R u57 (R u50 Z2497 50) 57),Z3897⟩,⟨Z898,Z1892,(R Z2751 u125 125),Z3983⟩⟩,⟨⟨⟨Z188,Z4114,Z188,Z188⟩,(R u32 Z1178 32),Z2126,(R u121 Z2944 121)⟩,⟨Z440,(R (R Z1477 u95 95) u125 125),Z2337,Z3495⟩,⟨(R u70 Z667 70),Z1751,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3916⟩,⟨Z948,(R u70 Z1938 70),(R u50 Z2770 50),Z4006⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4154,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z495 u15 15) u27 27),Z1516,(R u112 Z2367 112),Z3613⟩,⟨(R u112 Z778 112),Z1794,Z2678,Z3941⟩,⟨Z998,(R u7 Z1976 7),Z2807,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u112 Z2045 112),(R Z2858 u127 127)⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1317 u122 122),(R u108 Z2263 108),Z3351⟩,⟨(R u108 Z563 108),(R u65 Z1673 65),(R u112 (R u108 Z2467 108) 112),Z3756⟩,⟨(R u50 Z858 50),Z1863,(R (R Z2726 u61 61) u181 181),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4084 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R u121 Z2093 121),Z2906⟩,⟨(R u65 Z409 65),Z1415,Z2315,Z3417⟩,⟨Z633,(R u50 Z1707 50),(R u121 Z2525 121),Z3902⟩,⟨Z925,(R Z1904 u69 69),Z2755,(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4121,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u108 Z3097 108)⟩,⟨Z448,Z1481,(R Z2351 u48 48),Z3517⟩,⟨(R u70 Z677 70),Z1760,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3920⟩,⟨Z954,(R u70 Z1947 70),Z2782,Z4011⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z4163,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,(R u121 Z1261 121),Z2209,(R Z3210 u122 122)⟩,⟨Z506,(R Z1528 u96 96),Z2374,Z3641⟩,⟨(R u1 Z798 1),Z1798,Z2682,Z3945⟩,⟨Z1003,(R u71 Z1991 71),(R u63 Z2814 63),(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4065 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),(R u112 Z2054 112),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z368,(R Z1321 u122 122),(R u112 (R u108 Z2267 108) 112),Z3373⟩,⟨(R (R (R Z601 u5 5) u15 15) u29 29),(R u65 Z1682 65),(R u112 (R u108 Z2478 108) 112),Z3816⟩,⟨Z872,(R Z1876 u5 5),Z2733,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),(R u121 Z2102 121),Z2910⟩,⟨Z421,(R Z1422 u96 96),(R Z2325 u125 125),Z3441⟩,⟨(R u6 Z644 6),Z1724,(R u121 Z2532 121),Z3906⟩,⟨Z931,(R u6 Z1915 6),(R u50 Z2760 50),Z3993⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4128,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1216,(R u108 Z2158 108),Z3178⟩,⟨Z457,(R u32 Z1496 32),(R u112 Z2357 112),Z3545⟩,⟨(R u71 Z723 71),Z1771,Z2627,Z3928⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1952,Z2793,(R Z4017 u27 27)⟩⟩,⟨⟨(R u71 Z308 71),Z1277,(R u108 Z2251 108),(R u112 Z3302 112)⟩,⟨Z519,(R u32 (R u31 Z1590 31) 32),(R u63 Z2399 63),Z3661⟩,⟨(R u65 Z821 65),Z1812,Z2692,(R Z3949 u27 27)⟩,⟨Z1035,(R u71 Z1999 71),(R Z2829 u23 23),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
