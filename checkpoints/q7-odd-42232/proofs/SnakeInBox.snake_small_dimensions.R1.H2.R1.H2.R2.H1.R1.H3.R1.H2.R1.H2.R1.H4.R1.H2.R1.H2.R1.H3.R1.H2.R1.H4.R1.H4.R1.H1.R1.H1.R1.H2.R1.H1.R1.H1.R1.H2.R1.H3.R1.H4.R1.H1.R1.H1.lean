import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 3825541145) (lf 1144036915261587614) (lf 3219847)) (node (lf 10330428900450345598996) (lf 140200551833775) (lf 138554371571884) (lf 1736788)) (node (lf 2214830105) (lf 8560226109437932765320) (lf 140754603065534) (lf 2214830105)) (node (lf 837765199746654370) (lf 1745091) (lf 3277117) (lf 837765199746654370))) (node (node (lf 1433759) (lf 34638576115755) (lf 195720318304292) (lf 100065759117336)) (node (lf 10404368998033204142098) (lf 5033746499) (lf 140203773452463) (lf 1917034)) (node (lf 11342749859) (lf 129207314800843) (lf 3449251) (lf 11342749859)) (node (lf 12684992677) (lf 22951944262) (lf 3391829) (lf 12684992677))) (node (node (lf 46731190542357) (lf 4094124061) (lf 136904835915945) (lf 138549740404776)) (node (lf 4093878299) (lf 116561655931074) (lf 141303956185273) (lf 4093878299)) (node (lf 100617059360931) (lf 15906513101) (lf 3178773) (lf 100617059360931)) (node (lf 3288719401) (lf 136903762026649) (lf 3440993) (lf 3288719401))) (node (node (lf 47832447049751) (lf 4228341807) (lf 130857723322538) (lf 128655343566906)) (node (lf 2080595991) (lf 127008023109831) (lf 141304224653501) (lf 2080595991)) (node (lf 101716168319113) (lf 14966972619) (lf 3309863) (lf 101716168319113)) (node (lf 12617810068) (lf 999920078253801626) (lf 3342703) (lf 12617810068)))) (node (node (node (lf 13020446866) (lf 12416639129) (lf 23622975520) (lf 3441021)) (node (lf 119307280507029) (lf 1144019321196298398) (lf 69826438324303) (lf 126458199326806)) (node (lf 10805821592) (lf 1663051) (lf 17249059068) (lf 10805821592)) (node (lf 3288703019) (lf 1761427) (lf 3440961) (lf 3288703019))) (node (node (lf 1543675923) (lf 11584834534455804051482) (lf 61029808136231) (lf 117657945423896)) (node (lf 120409073885339) (lf 1614019) (lf 1144045712696787118) (lf 2031736)) (node (lf 1368103) (lf 1679437) (lf 3383707) (lf 1368103)) (node (lf 4228259887) (lf 122610110881991) (lf 3359063) (lf 4228259887))) (node (node (lf 10537312403) (lf 8389107741) (lf 128108541313192) (lf 116560447045686)) (node (lf 10805813403) (lf 56629748359235) (lf 140754200363192) (lf 10805813403)) (node (lf 819750800968704162) (lf 8707854109071898132676) (lf 3211543) (lf 819750800968704162)) (node (lf 3959873587) (lf 1117012018962432152) (lf 3391845) (lf 3959873587))) (node (node (lf 100615985504407) (lf 4228309023) (lf 8389501035) (lf 139650460008506)) (node (lf 12819112095) (lf 44535120453701) (lf 140754468700348) (lf 12819112095)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 3457325) (lf 8560118009301034123428)) (node (lf 11437260579666835947558) (lf 139103053717709) (lf 3424627) (lf 11437260579666835947558)))) (node (node (node (lf 13423018121) (lf 12416524441) (lf 811043) (lf 3359103)) (node (lf 7969822190145161576584) (lf 4228259873) (lf 13503584176538449985582) (lf 138552827412566)) (node (lf 11208532131) (lf 12175256455500821782594) (lf 3187075) (lf 11208532131)) (node (lf 7315365933) (lf 1744981) (lf 3342663) (lf 7315365933))) (node (node (lf 3422740499) (lf 105015911211163) (lf 131407277777095) (lf 136349643374616)) (node (lf 120409073868947) (lf 1613893) (lf 2039929) (lf 139654620758136)) (node (lf 56628540137507) (lf 5436448837) (lf 3260685) (lf 56628540137507)) (node (lf 12819243183) (lf 122609976533143) (lf 3490135) (lf 12819243183))) (node (node (lf 14295474325) (lf 16980091067) (lf 13355938164705535475786) (lf 1490998)) (node (lf 10805813397) (lf 56630687948871) (lf 2072701) (lf 10805813397)) (node (lf 26940786663433) (lf 5302214727) (lf 3490073) (lf 26940786663433)) (node (lf 3959840787) (lf 190221619118106) (lf 3359079) (lf 3959840787))) (node (node (lf 118209782210711) (lf 69823216705591) (lf 68726792478765) (lf 128656283091016)) (node (lf 14966579355) (lf 119311039013063) (lf 210015244632126) (lf 14966579355)) (node (lf 58827831861283) (lf 5436465225) (lf 3424567) (lf 58827831861283)) (node (lf 104465954168998) (lf 140202699612375) (lf 3375481) (lf 104465954168998)))) (node (node (node (lf 1679517) (lf 1116994424628641944) (lf 7181459523) (lf 3473791)) (node (lf 50029859659795) (lf 1441184869865881632) (lf 131407411994799) (lf 1884262)) (node (lf 1351717) (lf 120410282221763) (lf 3260675) (lf 1351717)) (node (lf 12684992683) (lf 14564368533) (lf 3178833) (lf 12684992683))) (node (node (lf 1220755) (lf 103366643761306) (lf 127558852591782) (lf 109962437656616)) (node (lf 981886983952621714) (lf 5704884293) (lf 25233924152) (lf 981886983952621714)) (node (lf 127004935774371) (lf 13758980293) (lf 3244303) (lf 127004935774371)) (node (lf 12819226791) (lf 119311441666201) (lf 3440987) (lf 12819226791))) (node (node (lf 47830836387863) (lf 16980091037) (lf 131407546245323) (lf 109963645616186)) (node (lf 14832607389) (lf 127007486189767) (lf 208915598770236) (lf 14832607389)) (node (lf 92919941079177) (lf 14027448519) (lf 3277083) (lf 92919941079177)) (node (lf 12416491669) (lf 121510733373595) (lf 3391851) (lf 12416491669))) (node (node (lf 963870386419851410) (lf 105015911309471) (lf 139104127639725) (lf 117661971955796)) (node (lf 8191210140627843104918) (lf 128107668906181) (lf 141304358887647) (lf 8191210140627843104918)) (node (lf 102816082649251) (lf 14027440332) (lf 3359035) (lf 102816082649251)) (node (lf 1515577) (lf 140202699579551) (lf 3473785) (lf 1515577))))) (node (node (node (node (lf 1335443) (lf 8120639529) (lf 2883664) (lf 3375485)) (node (lf 10330428900450345598984) (lf 140200551833759) (lf 1957999) (lf 136353669906516)) (node (lf 270365) (lf 8560262138234951729288) (lf 140754602934462) (lf 270365)) (node (lf 1053937981860438178) (lf 1745043) (lf 3350935) (lf 1053937981860438178))) (node (node (lf 1695903) (lf 32439015923739) (lf 195719646969892) (lf 102264782405656)) (node (lf 102815008792731) (lf 6644392003) (lf 1144045712696983758) (lf 136355146301546)) (node (lf 11611185315) (lf 129207314768067) (lf 3482023) (lf 11611185315)) (node (lf 15906218149) (lf 22951944214) (lf 3424597) (lf 15906218149))) (node (node (lf 1243008891927830546) (lf 8389107771) (lf 128108608430249) (lf 139649252048936)) (node (lf 2214830101) (lf 116561924366530) (lf 141303956054201) (lf 2214830101)) (node (lf 127005338427555) (lf 14832738501) (lf 3227925) (lf 127005338427555)) (node (lf 3288703017) (lf 136903761928345) (lf 3490145) (lf 3288703017))) (node (node (lf 10256632915856673923090) (lf 4228341791) (lf 129758144315562) (lf 1523770)) (node (lf 4228112411) (lf 963883583378350274) (lf 141304224522429) (lf 4228112411)) (node (lf 128105521160357) (lf 16040714443) (lf 3375401) (lf 128105521160357)) (node (lf 1499191) (lf 139103053766869) (lf 3482023) (lf 1499191)))) (node (node (node (lf 40134926082057) (lf 16711622839) (lf 843875) (lf 3473789)) (node (lf 6789122479188201341064) (lf 1144019321196232862) (lf 69826438324271) (lf 128657222615126)) (node (lf 10805805208) (lf 58829979623499) (lf 17249059064) (lf 10805805208)) (node (lf 3288703013) (lf 1794243) (lf 3522881) (lf 3288703013))) (node (node (lf 1812111379) (lf 11584825526706189451290) (lf 1612349146651181126) (lf 126454038577176)) (node (lf 102815008776339) (lf 13624729795) (lf 1144045712428351662) (lf 2064508)) (node (lf 56627600613411) (lf 5436448843) (lf 3178765) (lf 56627600613411)) (node (lf 7449468971) (lf 14967038151) (lf 3408215) (lf 7449468971))) (node (node (lf 14295408787) (lf 11658900734477227884572) (lf 136355079848104) (lf 117659958689846)) (node (lf 10537361557) (lf 47834058006599) (lf 140754200232120) (lf 10537361557)) (node (lf 1035923583082487970) (lf 1695823) (lf 3227927) (lf 1035923583082487970)) (node (lf 3691405347) (lf 1794139) (lf 3424613) (lf 3691405347))) (node (node (lf 118208171548823) (lf 8523341879) (lf 7315742797) (lf 116561655005256)) (node (lf 14966595743) (lf 1477224663142154248) (lf 139104060407996) (lf 14966595743)) (node (lf 8560118009301034123400) (lf 8781650092566125297862) (lf 3277107) (lf 8560118009301034123400)) (node (lf 11437260579666835947542) (lf 139103053717661) (lf 3506547) (lf 11437260579666835947542)))) (node (node (node (lf 13423149193) (lf 16711622825) (lf 7181492323) (lf 3383707)) (node (lf 7969822190145161560200) (lf 1441185969646010416) (lf 13503584176538181550126) (lf 139652339056726)) (node (lf 11476967587) (lf 12175328513094859710530) (lf 3195139) (lf 11476967587)) (node (lf 90673421238059478307651620) (lf 22817710148) (lf 3424585) (lf 90673421238059478307651620))) (node (node (lf 3422773267) (lf 104466222637226) (lf 131407277777063) (lf 139648178307096)) (node (lf 837756402579759250) (lf 46734412128323) (lf 3080313) (lf 837756402579759250)) (node (lf 56628540203047) (lf 7315529805) (lf 3326221) (lf 56628540203047)) (node (lf 11745452199) (lf 999917878962077846) (lf 3539287) (lf 11745452199))) (node (node (lf 954848893111279762) (lf 139100906021037) (lf 13355938164705535475754) (lf 136351656640566)) (node (lf 12684894365) (lf 12027736546106405347394) (lf 25502392428) (lf 12684894365)) (node (lf 10920724715757726105608) (lf 7449731147) (lf 3522841) (lf 10920724715757726105608)) (node (lf 11289668611578869858322) (lf 190221619118106) (lf 3424615) (lf 11289668611578869858322))) (node (node (lf 819742003801809042) (lf 69823216705583) (lf 8389501005) (lf 1638472)) (node (lf 12819095703) (lf 128107668906183) (lf 25636626494) (lf 12819095703)) (node (lf 102815948431523) (lf 5436448841) (lf 3473719) (lf 102815948431523)) (node (lf 104465954168982) (lf 140202699612367) (lf 3408249) (lf 104465954168982)))) (node (node (node (lf 1679533) (lf 1531963) (lf 7181459491) (lf 3506559)) (node (lf 50031738740763) (lf 1597507) (lf 140203773485263) (lf 136354877866086)) (node (lf 2751766563) (lf 129206375243971) (lf 3326211) (lf 2751766563)) (node (lf 15906218155) (lf 14832803989) (lf 3211601) (lf 15906218155))) (node (node (lf 10403111059) (lf 104466155389082) (lf 1071984270166769830) (lf 117659019165736)) (node (lf 1286173) (lf 11953868503918762827842) (lf 25233924152) (lf 1286173)) (node (lf 100617059377319) (lf 15906480331) (lf 3260687) (lf 100617059377319)) (node (lf 16040452263) (lf 136903762043033) (lf 3318163) (lf 16040452263))) (node (node (lf 47832447000599) (lf 1135011022429847708) (lf 131407546245291) (lf 116560715481146)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 208915598770236) (lf 8117414157133615939732)) (node (lf 128104447402149) (lf 14966989007) (lf 3522847) (lf 128104447402149)) (node (lf 12617973924) (lf 14967070923) (lf 3457387) (lf 12617973924))) (node (node (lf 1253401) (lf 140200551866551) (lf 138554371817676) (lf 119860995244116)) (node (lf 1318945) (lf 128106595131529) (lf 141304358887615) (lf 1318945)) (node (lf 129204361715875) (lf 14027440328) (lf 3391803) (lf 129204361715875)) (node (lf 3825655849) (lf 1144036915530088654) (lf 3506553) (lf 3825655849))))) (node (node (node (node (lf 1597587) (lf 8120639513) (lf 2883616) (lf 3391869)) (node (lf 10330428900450345582600) (lf 860289795624386718) (lf 69826438324327) (lf 138552693194836)) (node (lf 270361) (lf 8560262142083443769480) (lf 140203706269886) (lf 270361)) (node (lf 1053944579064430763) (lf 1794263) (lf 3375425) (lf 1053944579064430763))) (node (node (lf 1695919) (lf 94902964506261946789871642) (lf 195720318058532) (lf 109961363914776)) (node (lf 120407194837147) (lf 13356277955) (lf 1144045712696983726) (lf 138554169589866)) (node (lf 11611218085) (lf 981897982156300482) (lf 3514795) (lf 11611218085)) (node (lf 15906349229) (lf 188022327394326) (lf 3473749) (lf 15906349229))) (node (node (lf 1243039678521843730) (lf 68723570860077) (lf 136904835670185) (lf 102266795671606)) (node (lf 4093911069) (lf 1630279) (lf 136904835801273) (lf 4093911069)) (node (lf 127005875298467) (lf 15906480325) (lf 3277077) (lf 127005875298467)) (node (lf 11879694508) (lf 977398781112287384) (lf 3514795) (lf 11879694508))) (node (node (lf 10256777044239291965458) (lf 8523341883) (lf 130857655943338) (lf 136351925076026)) (node (lf 10551816850933027127318) (lf 1035945575865442498) (lf 140754468831452) (lf 10551816850933027127318)) (node (lf 128104447385737) (lf 14966972615) (lf 3457321) (lf 128104447385737)) (node (lf 34638307680279) (lf 139103053766861) (lf 3359091) (lf 34638307680279)))) (node (node (node (lf 110512261243017) (lf 136901614297257) (lf 876643) (lf 3506557)) (node (lf 7969714099905612644488) (lf 1144019320927797406) (lf 69826438291535) (lf 1753174)) (node (lf 1335331) (lf 58829979639883) (lf 17249042680) (lf 1335331)) (node (lf 7315267629) (lf 1794195) (lf 3547567) (lf 7315267629))) (node (node (lf 3422724115) (lf 105016045559963) (lf 1612349146651181094) (lf 128653061865496)) (node (lf 120407194820755) (lf 1630403) (lf 811059) (lf 2080894)) (node (lf 56628003282983) (lf 5167996997) (lf 3195149) (lf 56628003282983)) (node (lf 7449600047) (lf 14967038103) (lf 3424599) (lf 7449600047))) (node (node (lf 10537345173) (lf 12685107373) (lf 1925227) (lf 126456051843126)) (node (lf 12684861595) (lf 56630687899719) (lf 136904768684216) (lf 12684861595)) (node (lf 1035927981531660455) (lf 5436465223) (lf 3277079) (lf 1035927981531660455)) (node (lf 3691405331) (lf 23220412490) (lf 3457381) (lf 3691405331))) (node (node (lf 118209782161559) (lf 8523341871) (lf 7315742765) (lf 117661166649416)) (node (lf 10671579287) (lf 119310502125765) (lf 2089087) (lf 10671579287)) (node (lf 1400875) (lf 1712209) (lf 3359031) (lf 1400875)) (node (lf 11437260579666835849238) (lf 995415378645057692) (lf 3539315) (lf 11437260579666835849238)))) (node (node (node (lf 147339658756124) (lf 16711622809) (lf 6913024067) (lf 3408255)) (node (lf 1269787) (lf 1441185969646010400) (lf 140203773485287) (lf 1785946)) (node (lf 11476983971) (lf 120410416455883) (lf 3219847) (lf 11476983971)) (node (lf 11879686315) (lf 22817710100) (lf 3195211) (lf 11879686315))) (node (node (lf 10134659219) (lf 104466222637210) (lf 130857454854342) (lf 100066832859176)) (node (lf 981871590655615122) (lf 5704818755) (lf 25233924152) (lf 981871590655615122)) (node (lf 10847144912193109418018) (lf 7315497029) (lf 3162383) (lf 10847144912193109418018)) (node (lf 12819226795) (lf 136903762043093) (lf 3359067) (lf 12819226795))) (node (node (lf 1237015) (lf 139100906021021) (lf 13355929156955920744490) (lf 138550679928886)) (node (lf 12684861589) (lf 127007083520195) (lf 208915598770236) (lf 12684861589)) (node (lf 10920724719606218145800) (lf 7449731143) (lf 3162395) (lf 10920724719606218145800)) (node (lf 12685090981) (lf 14832853195) (lf 3457383) (lf 12685090981))) (node (node (lf 963857191877664914) (lf 69823216705567) (lf 8389500973) (lf 138551887888456)) (node (lf 14966579351) (lf 119310502125705) (lf 210015244632126) (lf 14966579351)) (node (lf 129204227498147) (lf 1513254010252525640) (lf 3506487) (lf 129204227498147)) (node (lf 101167352037526) (lf 140202699612319) (lf 3424633) (lf 101167352037526)))) (node (node (node (lf 13691617436) (lf 34638710399019) (lf 7315677253) (lf 3539327)) (node (lf 50031738707987) (lf 4765294659) (lf 140203773485231) (lf 138553901154406)) (node (lf 3020234789) (lf 129207314784459) (lf 3350935) (lf 3020234789)) (node (lf 11879686309) (lf 990910679573102740) (lf 3342673) (lf 11879686309))) (node (node (lf 1237139) (lf 1548349) (lf 130857387475110) (lf 1376296)) (node (lf 2214830107) (lf 117111747322053) (lf 25233924152) (lf 2214830107)) (node (lf 127005338443943) (lf 14027432133) (lf 3293455) (lf 127005338443943)) (node (lf 16040583343) (lf 136903762026697) (lf 3375457) (lf 16040583343))) (node (node (lf 47830836371475) (lf 1564735) (lf 130307900137643) (lf 117660227125306)) (node (lf 1302559) (lf 127007486173379) (lf 208915598770236) (lf 1302559)) (node (lf 128105521160359) (lf 16040730831) (lf 3178789) (lf 128105521160359)) (node (lf 12617973908) (lf 14967070875) (lf 3244399) (lf 12617973908))) (node (node (lf 18143619768341) (lf 140200551866543) (lf 138554371817644) (lf 126458065109076)) (node (lf 2214846489) (lf 8560262142083443769540) (lf 141304358756543) (lf 2214846489)) (node (lf 129205167055019) (lf 1761493) (lf 3440955) (lf 129205167055019)) (node (lf 3825655833) (lf 1004422578034032798) (lf 3539321) (lf 3825655833))))) (node (node (node (node (lf 1597603) (lf 12416639145) (lf 23622975520) (lf 3416479)) (node (lf 84122774184073) (lf 1144019321196298414) (lf 61030076833839) (lf 139652204838996)) (node (lf 10805821596) (lf 8560262142083443753096) (lf 141304359002361) (lf 10805821596)) (node (lf 1417261) (lf 1761475) (lf 3408193) (lf 1417261))) (node (node (lf 13825851550) (lf 11584834534455804051498) (lf 1892455) (lf 116558433779736)) (node (lf 102814874558611) (lf 13624713411) (lf 1076488969238724782) (lf 139653681234026)) (node (lf 94569275629730) (lf 1053955576194228418) (lf 3547567) (lf 94569275629730)) (node (lf 1433647) (lf 14564384967) (lf 3490133) (lf 1433647))) (node (node (lf 10268876947) (lf 8389107757) (lf 136355080093864) (lf 109963377180726)) (node (lf 4093878293) (lf 47833655337027) (lf 140754200363224) (lf 4093878293)) (node (lf 127005875364007) (lf 15906611405) (lf 3326229) (lf 127005875364007)) (node (lf 11879678120) (lf 1117012018962530456) (lf 3375461) (lf 11879678120))) (node (node (lf 100615582834835) (lf 4228309039) (lf 1941613) (lf 138550948364346)) (node (lf 10805829783) (lf 1646665) (lf 140754468831420) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 3506473) (lf 6789194545579406164104)) (node (lf 30239992635415) (lf 139103053766813) (lf 3391859) (lf 30239992635415)))) (node (node (node (lf 11275534473) (lf 136901614297241) (lf 811075) (lf 3539325)) (node (lf 7969822186296669536392) (lf 4228358177) (lf 69826438291503) (lf 136353804124246)) (node (lf 2617548835) (lf 58829979607107) (lf 3162371) (lf 2617548835)) (node (lf 4094009381) (lf 981902380739608722) (lf 3293509) (lf 4094009381))) (node (node (lf 1812127763) (lf 103916399583387) (lf 1612345298024710182) (lf 1245208)) (node (lf 120409073901723) (lf 1663171) (lf 24831082546) (lf 138555109113976)) (node (lf 56628540153895) (lf 7315497035) (lf 3244301) (lf 56628540153895)) (node (lf 11879702699) (lf 14430036119) (lf 3473751) (lf 11879702699))) (node (node (lf 14295441557) (lf 12685107357) (lf 61030211084363) (lf 128655075131446)) (node (lf 14832345243) (lf 56630687883331) (lf 1153058409375531192) (lf 14832345243)) (node (lf 1384489) (lf 7449747535) (lf 3375385) (lf 1384489)) (node (lf 3959840803) (lf 23220412442) (lf 3506533) (lf 3959840803))) (node (node (lf 118209782145171) (lf 8523341855) (lf 68726792478797) (lf 126457259802696)) (node (lf 12819095707) (lf 128106595147973) (lf 25636626542) (lf 12819095707)) (node (lf 58827831877675) (lf 5436465229) (lf 3408183) (lf 58827831877675)) (node (lf 101717107859607) (lf 1135028616360984732) (lf 3252619) (lf 101717107859607)))) (node (node (node (lf 1417373) (lf 136901614182553) (lf 6913024035) (lf 3441023)) (node (lf 50031738724379) (lf 1441185969377509408) (lf 131407411994831) (lf 128658296356966)) (node (lf 93469629776035) (lf 129206509478091) (lf 3227907) (lf 93469629776035)) (node (lf 11611234469) (lf 186922681532436) (lf 3244363) (lf 11611234469))) (node (node (lf 10403094675) (lf 855787295844155546) (lf 130857454854310) (lf 102265856147496)) (node (lf 981886983818403986) (lf 5704851525) (lf 25233924152) (lf 981886983818403986)) (node (lf 100616656707747) (lf 14027432139) (lf 3211535) (lf 100616656707747)) (node (lf 16040452267) (lf 136903762043081) (lf 3391835) (lf 16040452267))) (node (node (lf 47830433718291) (lf 16980091053) (lf 13355938164155175485482) (lf 139650191573046)) (node (lf 14832345237) (lf 118211393167559) (lf 25502392380) (lf 14832345237)) (node (lf 10920724719606218129416) (lf 14027448523) (lf 3195163) (lf 10920724719606218129416)) (node (lf 12685090965) (lf 14832853147) (lf 3359083) (lf 12685090965))) (node (node (lf 963870386017198226) (lf 105015911309487) (lf 139104127639757) (lf 139651399532616)) (node (lf 14966841503) (lf 128106595147913) (lf 210015244632126) (lf 14966841503)) (node (lf 129205167038635) (lf 114912858317001) (lf 3522871) (lf 129205167038635)) (node (lf 104465886920854) (lf 140202699579599) (lf 3449251) (lf 104465886920854)))) (node (node (node (lf 148439304618014) (lf 33539064487963) (lf 195720318304324) (lf 92369177608216)) (node (lf 10404224882845128286226) (lf 5033730115) (lf 140203773452495) (lf 139653412798566)) (node (lf 1315075283132653602) (lf 129206509461699) (lf 3416479) (lf 1315075283132653602)) (node (lf 12685025453) (lf 1761367) (lf 3375445) (lf 12685025453))) (node (node (lf 1220629) (lf 4094124077) (lf 136904835915977) (lf 136350717116456)) (node (lf 1946378261) (lf 112163609419970) (lf 141303956185305) (lf 1946378261)) (node (lf 127005875314855) (lf 14832771277) (lf 3326223) (lf 127005875314855)) (node (lf 8781505959783715651750) (lf 119311307448473) (lf 3408225) (lf 8781505959783715651750))) (node (node (lf 47832446984211) (lf 4228341815) (lf 130857723322570) (lf 126456320278586)) (node (lf 2214846487) (lf 127008023044291) (lf 141304224653533) (lf 2214846487)) (node (lf 128104447402121) (lf 13893198023) (lf 3309861) (lf 128104447402121)) (node (lf 12349374612) (lf 14698504347) (lf 3285391) (lf 12349374612))) (node (node (lf 31338296188949) (lf 140200551866527) (lf 130307833036972) (lf 128657088397396)) (node (lf 270367) (lf 7969930299079227113608) (lf 140754603065566) (lf 270367)) (node (lf 129205167022243) (lf 1794261) (lf 3522875) (lf 129205167022243)) (node (lf 8120639543) (lf 1144036915530088606) (lf 3187075) (lf 8120639543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea359c2030c69 0x4840ef44bb83fe 0x179430985f08d6b 0x182235bc4af096a) (w 0x1aee26986b98a42 0x14da35ec537003d 0x400f85130c02 0x1b0609881330d7f)) (q (w 0x72361c27109e1 0x12ca362c47908ee 0x15b2363c5290be2 0x17fc29546c98c26) (w 0x1b2e00080150a1e 0x14b2287c50f0001 0x14dc296c0150a2a 0x69419d801c8a6f))) (q (q (w 0x1b12366c46108ca 0xf9400e46cf84aa 0x1b4e294859e8da3 0xe8c1ca86d58b52) (w 0x1b6609781e88daf 0x173236dc05b03d5 0xfc1ca46dd8a46 0x1b862f185d48dbf)) (q (w 0x1b8e0f4842d0ae6 0x1b96030805f0d81 0x1b9e2e486070be5 0x115a374c1790475) (w 0x6f401346eb881a 0x175e30985d68ddb 0x11a422846ef8c06 0x110421c46f1881a)))) (q (q (q (w 0x5fc23246f38272 0x1bb61b386ec8deb 0x1454289840f0001 0x1bde20584208a2b) (w 0x174237cc2b70845 0x82c0fa46fb8c26 0x1bfe16883a08dfb 0x16b4380c5f70c2d)) (q (w 0x14a42f884bc8e07 0x15e629485788e0b 0x17c4383c6130c21 0x1c2e10984cc8e13) (w 0x1692386c6070b41 0xe5c387c5cd0bc6 0x14a42f284ae8e23 0x169e29285a68bcb))) (q (q (w 0x12da389c20703e9 0x17cc25b47098e12 0x54a38ac5a10a3e 0x4fc0fa45638ac6) (w 0x1c661da84cc8e2f 0x1c6e28f860509ad 0x17cc38ec6070c09 0x159629185648e3f)) (q (w 0x7ca390c24309ad 0x94411a47238416 0x155e30085568e4b 0x1622393c4450e15) (w 0x15522c4c5f50bee 0x14842fa45558bfe 0x161630985848e53 0x1c04278472b8ada))))) (q (q (q (q (w 0x15462e285508e03 0x13ba2e4c6070b91 0x17ec25b47098e12 0xd3c27745258a4a) (w 0x1cb609486fc869f 0x1842397c20b0995 0x14842e046d38da6 0x1cce0dc80268e63)) (q (w 0x184239ac13f0e25 0x127c27f46c78d8e 0x8d239cc3f70e6f 0xb341d0473b84f6) (w 0x14a42de84048e7b 0x10ba3a0c6110e7f 0x1ae42d147438816 0x1c4638886f88e8b))) (q (q (w 0x1d1e07b81b90515 0x13ba3a4c7070b8d 0x82c266474b891a 0x168430385be8e9b) (w 0x7c28e853e8e9f 0x14fe30985a88a3b 0x16b23a8c6d50741 0x1c0c1d045ad8bee)) (q (w 0x1d4e166870389e6 0x13323aac26b09e5 0x1c1c30147578776 0xe823adc4d30eb3) (w 0x108a3aec5290b52 0x148e2d285230b9a 0x132a2e6c2150991 0x9ac278475f842a)))) (q (q (q (w 0x1d8e38685f28ec3 0x10f23b2c27109e5 0x3ec2024767858a 0x1dae0a281f48ed3) (w 0x12ca3b6c1290879 0x16843b7c51f0be6 0x1b9c2594771872e 0x1dd616c84348ee7)) (q (w 0xb0a368c3e70da1 0x7bc0ef47778686 0xce416141ef8222 0xc2c36542a7854e) (w 0x25c04e8779861e 0x5bc0b883cf079a 0x1df638783928ef7 0x18123bfc2b7083e))) (q (q (w 0x1aec2e5476f8ede 0x169c1ca46bb883e 0x11a426947818bf6 0x143e288850e8f07) (w 0x10b2288c52b0029 0x1d82295c4830252 0x16c1d24761890a 0x63c0c582928f0b)) (q (w 0x14de29b801e8317 0xf12289c6010a25 0x76a3c3c2c50602 0x7242574789847a) (w 0x14a42d483a28f17 0x13523c6c0830a9e 0xfc0ef478f88d2 0x15b4309854e8f23)))))) (q (q (q (q (q (w 0x11ac15c841e8a9f 0x97c0f5456d881a 0x13c0f0479380b6 0x1e5e242842c8f2b) (w 0x172a3ccc20b03b5 0x7aa35cc4db0d72 0xb1421c479b8392 0xe543a284da8f3b)) (q (w 0x1e7e242842a89b7 0x184429485c70841 0x149e293858a8a53 0x9942c5c1050529) (w 0x1e8613284f28c23 0x10f23d1c1450871 0x1dcc21047a5828a 0x1ea610984c88f4f))) (q (q (w 0x1be23c0c7810965 0x8340fa47738ee6 0x1eb61c680b28f57 0x16c23d7c2b70725) (w 0x1ec61d185258a4a 0xe523d9c05b0745 0x41420247158e2a 0x168428f85bf0f6b)) (q (w 0x1cfe39f85a88f6f 0x1ee602d81050746 0x135a3a8c7510729 0x1cc42fa47bb847a) (w 0x4142fac4b7080a 0xfc38a4731840a 0x1b541c947bd83f2 0x1b5616682b70742)))) (q (q (q (w 0x1efe2d586070bcd 0x15d62d885c50ae9 0x1f0630d85a70725 0x185c3e1c5f70ba5) (w 0x15c62fb85708f8b 0x4bc21647c78c2e 0x147c2d087ae8f93 0x148430b84ee8b43)) (q (w 0x1b1c27745218ba6 0x1f361dd875e8f97 0x2423e7c04f0431 0x142426347d1841e) (w 0x1f5638e85be8fa7 0x1c8a3ebc40509ae 0x13ba3ecc25d00aa 0x1d6426b47db8eb2))) (q (q (w 0x1bee37d86028fbb 0x147e28f860509a5 0x114a302c0550745 0x17142e144538dde) (w 0x178c2ea842a8b87 0x1bbe1d085af0bab 0x7a229cc539003d 0x17ca3efc1eb0dca)) (q (w 0xe3a2d0c4b30b42 0x13c23f0c003000e 0x1d8c1c947e384ca 0xb141d047638966) (w 0x174638285d08fcb 0x13fa382c6e10b5d 0x16342bb47e7892a 0x1fa606284048aef))))) (q (q (q (q (w 0x18622c9c5f70b25 0x17dc2e545d58baa 0x168e2fb85a28b97 0xe4a30cc50709fd) (w 0x177c2a645238a46 0x153600f80630a76 0xe823f5c50d09fd 0x14d23f6c4af0f7e)) (q (w 0x1efc3d945358bfe 0x103434b45ff8f16 0xfe428146978816 0x104c371478b8506) (w 0xba617484028dc7 0x179e30385e7095d 0x97c0f447bf8ade 0x7ec3f8c1c90fdf))) (q (q (w 0x1fd6205877e8fe7 0x14a3fbc2430cc1 0x1fe60ef81db01aa 0xe823fdc0f70515) (w 0xc1a1a6c407069a 0x720b0c16302c2 0x174a0b1c3eb07d2 0x175427845d38e02)) (q (w 0x1fa426b45d5895a 0x16a2380c6090b82 0x4143d982950b0a 0x84143458583fa) (w 0x5c23f42878512 0x5140fb42898032 0x1fa609f81f08b53 0x11ee23d801b08f9)))) (q (q (q (w 0x8ec11980cd0d99 0x1ff6205842c88fb 0x14123ffc17f0465 0x1d6426a4801892a) (w 0x341e180909007 0x201608a8232801b 0x163a403c17d0465 0x144c000458f8b76)) (q (w 0x20260cd81828a27 0x8ca29ac535003d 0x3c411a480b82ee 0x176630385d8901b) (w 0x117a2edc5e30bb5 0x10f2407c321092e 0x185c279481185c2 0x6560ca81c49027))) (q (q (w 0x12b40e5811f0841 0x4840928182902b 0x3610b800c902f 0x228bc5170001) (w 0x146c00045198a32 0x146e29880148003 0x52297c52f0029 0x14ec00f40158a66)) (q (w 0x7e29e801e8a63 0x64a072c55b01c9 0x15ac0e941938ad2 0x14ce2f484ae83a7) (w 0x12ba29dc5eb095d 0x178c0c944af8bda 0x14f62e285b08327 0x15fa2a9c58d0aa5))))))) (q (q (q (q (q (q (w 0x1634072455b8b1a 0x15a630985b481cb 0x16da2b5c6070af5 0x17dc299457b8c0e) (w 0x15fe30085948a67 0x152a2a1c5ef0a85 0x17bc28b454b8bde 0x14662ef85188a2f)) (q (w 0x14c228dc5df0a35 0x16ec00f45318bbe 0x151e2c18546803f 0x52000c5830001) (w 0x6bc0ca40158b06 0x6be08e86f6832b 0x160e22f819b08c9 0x49a2c6c43f0999))) (q (q (w 0x16560ef81dd0342 0xd1c1ce45b18096 0x117c2c18481068a 0x117c2c184808b6b) (w 0x16ee20585e68b6f 0x10dc21e82f30895 0x16c600185b08b8b 0x177e10081fb0c41)) (q (w 0x177c31a81fd0c3d 0xbfe15e82fe8bbf 0xfea2f1c0f500e9 0x10021fdc3ff0046) (w 0xda425583ff8042 0x17ae23486a08bd3 0x19122f6c40d083d 0x17b435345ef8eaa)))) (q (q (q (w 0x17dc23486a68bef 0x17be3d085ee8bef 0xdea300c4130f2d 0x160c0c0460786b6) (w 0x184e012836108ca 0x45a31ac1430879 0x11f2353c1b70376 0xd94182479782fe)) (q (w 0x7240f4481986b6 0x207638387a09037 0xe4a2ddc5bb0be5 0x42c8481f8572) (w 0x1852000c35105a6 0x16463b282d38bce 0x620584110001 0x27a0c9c46d0325))) (q (q (w 0x2f606f802f017a 0x103432f84950cc1 0xf0c26547658816 0x10fc2634821841e) (w 0x209612f86569047 0x1b2a2a1c5430a5d 0x83c265409d813a 0x64a414c3c1104f)) (q (w 0x47411f81c302de 0x64e28c854482df 0x194203ec07d0809 0xd9c171482b8f66) (w 0x20be13881ea905b 0x89a418c1c10a6d 0x16e62be85b90ef6 0x18023bdc5c30805))))) (q (q (q (q (w 0x43c09a4833825e 0x7ca09ac15702aa 0xdcc201415780da 0xe4a41ac51106e7) (w 0x1b1427348378b46 0x20ee08184049073 0xa5241ec05b0c3d 0x1064299483f81fe)) (q (w 0x208e1e188228833 0x1092420c40d0d15 0xd3c2014843856e 0xace1598392869f) (w 0x1442422c1150301 0x14d429c85170566 0x145620885148567 0x133e1e1843f099d))) (q (q (w 0xe8a2aac5550a21 0xa41d14847805e 0x212e1e084ca9093 0xb2e1b882cb05d5) (w 0xbe070802f0141 0x1c82175c2430b15 0xccc29b458b8e3a 0x134c201834f048a)) (q (w 0x13cc139827509ae 0x9ce0e4882e848b 0x8aa13ac475035d 0x5040f8422b8ad6) (w 0x1d9e09487668667 0x14ca417c097079d 0xeec3e8484d8816 0xf0c2c647d180da)))) (q (q (q (w 0xb1e16383a08b1b 0x14b407f81c10d79 0x2146097881a909f 0x214e1008105052d) (w 0xe8a3eac7d509a5 0x170c1ca807d80fa 0x185c30d85a30b5a 0x215e00a859c90ab)) (q (w 0x183a29dc5a70a75 0x3b4039455b8ab6 0xfdc24f850490b3 0x217610581f090b7) (w 0x8ca15dc32d0575 0x9e403a485f84f6 0x82c37e81f1006a 0x8e40da880890c3))) (q (q (w 0x66411d4863846a 0xa941724865846a 0x95c12c801c90cf 0xb3c16886be90d3) (w 0xab41ac82e490d7 0x20c14881ec85cb 0x15942a9857702aa 0x2c3c285af0b66)) (q (w 0x556097805b059a 0xe94148c705085d 0x159602781dc8aa7 0x91c26e45b3842a) (w 0x3ac083470588ea 0x1e1620986ee81d7 0x1b2a436c5e50c05 0x1332437c2b9056a)))))) (q (q (q (q (q (w 0x170c3da4871888a 0x10fc17148738c1a 0x140243ac437087a 0x85c2654877892a) (w 0x41a43dc3bb10f3 0x21f6049808f00d6 0x1c342f3841d0725 0x118220ec71d09a6)) (q (w 0x90c26a487f82fa 0x220e06383949103 0x220c14a80c30729 0x220e2f285f08187) (w 0x135a442c0610745 0xc42443c23d0ede 0x146c2c04311853e 0x222624485348b03))) (q (q (w 0x8ea445c1490879 0x1c7c25d488d836e 0x224615a8516911f 0x1e2449c4410999) (w 0x162414a40e781ce 0x9f411d4589896e 0x6f4146489582fa 0x22660d98460912f)) (q (w 0x161a44dc6170ea9 0xad41c9471b8e36 0x227e12881e0913b 0x179a450c2cd06e9) (w 0x6e40a548a3839a 0x229e13d8504914b 0x14da454c1b10389 0x9ec28048ab84de)))) (q (q (q (w 0x22be24284f0915b 0x22660a581bb1131 0x7da458c5ad0745 0x92426b48b380e2) (w 0x22de44184b2916b 0x21fa45cc0ed00e9 0x16c040487f8932 0x6bc08d86ca8103)) (q (w 0x84c09341af8dee 0x35c365c1dd03c2 0x22f624a843c9177 0x2d245fc12703b5) (w 0x65c0c040cf819e 0x230e06680b29183 0x22da0cfc19f0389 0xd1415f41c5881a))) (q (q (w 0x149629283a0918b 0x1fe214ec29d0741 0x1972463c1df0072 0x18aa428c68910a2) (w 0x7a40f5812f00b6 0xb9418148c990a2 0x3cc03a42e5860e 0x178a465c1f103ea)) (q (w 0x1d3c1ca45e3807a 0x12c02880b48e9f 0x228c0e58516919b 0xdc40628536919f) (w 0x3161b98403080a 0x13a209ec13d086d 0x179a1b8c6c504b2 0x145c28a809f039e))))) (q (q (q (q (w 0x14c429c86bd0ab2 0x38c01580bf035a 0xf341e784f306a6 0x36400e40e38af6) (w 0x8540074353868e 0x110438543738426 0x1c2e0d2801c8a63 0x936126824f0039)) (q (w 0x35438548d183b6 0x118a385c1df03b6 0x1402948d382fe 0x7d445281f291ab) (w 0x19a44198660914b 0x94411948d78c8a 0x236e10684c891b3 0x219e1828867060d))) (q (q (w 0x24c048803500f1 0x74e28c81d291bb 0x1d023c4c1190f11 0x166c1ba4741820a) (w 0x215e42b83748b37 0x108246fc47309a5 0x2c411c48e188d2 0x12cc373842291c7)) (q (w 0x7dc0ae81f291cb 0x23a60c6829291cf 0x1fe207ec0fd0809 0x2222475c1df006a) (w 0x112a136c26d04de 0x222621e843502ba 0x23b614681150475 0x1c9a477c51f0b55)))) (q (q (q (w 0x16b444d48f1877a 0x22c430b489b8f66 0x4bc2e9842c9163 0x12d22e9c26b0816) (w 0x44409348f38406 0x1e3c3c4842091eb 0x13ca3c4c469081a 0x8240f9426f84de)) (q (w 0x6340c8829891ef 0x228645083a0831b 0x23e616288ef0741 0x13c23eac7d50809) (w 0x200c27948fb8fba 0xe741c082be9007 0x10440878420857f 0xc08887f8821f))) (q (q (w 0x1e6e12f879a91fb 0x118247fc13703e1 0x1604125490182fe 0x160612884ea8497) (w 0x77a481c113024d 0x2292482c04f0422 0x241e3fc88eb0006 0x2426036820903e9)) (q (w 0xc92485c27b03e1 0xec45c490d855e 0x1dd63ba80269173 0x230242cc03b10b1) (w 0x6cc42248c18226 0xaee14f82ba908b 0x184a3cfc4130f3d 0xa8c000461386d2)))))))) (q (q (q (q (q (q (q (w 0x5560fd81548003 0x1292151c4ad119d 0x9a251c4a3004a 0x3cc37644a58376) (w 0x243e43583a0919f 0x1402488c1bd094d 0x126c27f4913893a 0xa04489491587ee)) (q (w 0x8ec08a814a9227 0x4ec0f84917841a 0xd5c19b83789233 0x7f412f82ea866f) (w 0x246e01d80b286af 0xa121f7c01707dd 0x21b4269491d81e6 0x247e19182e290db))) (q (q (w 0x1e82490c4850ba5 0x1f6c3c147598eb2 0x179c30a84f68fb7 0x248e20686ba89ef) (w 0x31c168847510ad 0x134c26b84030572 0x170c1c983950742 0x186c2d185ad0e3a)) (q (w 0x249636a86170c2a 0x220a41bc8370c11 0x17ca25cc4b90392 0x16ec259458b8b16) (w 0x7160e481c48b77 0x8e20c9c1930085 0x3b448d48838152 0x249e25085049237)))) (q (q (q (w 0x7da494c00500e9 0x110421b406f80de 0x1c18f81829257 0xd7c1558324925b) (w 0xdc61b884e4925f 0xf9c498c8691071 0x6d40c0493387ca 0x24de0ff87de926b)) (q (w 0x6dc0c0493984be 0x52249dc46308be 0x3dc406493d8376 0x8cc0db8504901b) (w 0x233c21b493f84fa 0xf82467c1f50872 0x8b400e86d1063a 0x11824a0c25504a6))) (q (q (w 0xf0c00749438d8a 0x251621f830105fa 0x1ca4a3c0d904b5 0x162c25a40738712) (w 0x9ac356458b83fe 0xfcc1fa80269293 0x25360d181e09297 0x23824a7c86909ce)) (q (w 0x34c2b248e1881a 0x254e16c843a92a3 0x8cc067c0ef019d 0x64447449558472) (w 0x1e3c234845291d3 0xdf43464453881a 0x76c3e781e092af 0x18d40a2828c8f9f))))) (q (q (q (q (w 0xcec2404959887a 0x1bd423086cf034a 0x14de18585368d9f 0x256e12a82530039) (w 0x8cc11c827f0169 0x257e02881e092bb 0x258611c80ef0169 0x258e091825703c1)) (q (w 0x9a4b2c1630736 0x20b421c417b82f6 0x4840ed482d886e 0x1214290860092cf) (w 0x25a614089268a43 0x76c4b5c1990309 0xfa4434496d822e 0x224b7c4e709ca))) (q (q (w 0x18824b8c8cb026e 0x13324b9c20503fe 0x25d622283bd041a 0x1122129c2531015) (w 0x202e2e6875f0786 0xe2c4bbc38d0011 0x11942c1884492f3 0x25f602681dc92f7)) (q (w 0x25fe24f84a1004d 0x51c4c0c28103e1 0xd661ac82e29307 0x14c4c2c017024d) (w 0x81c48c49878ff2 0x262e24d85049313 0xbae121871b05d5 0x19238dc50d0a05)))) (q (q (q (w 0x81c3f440658052 0xe1c1c48008931b 0x1c414185a9131f 0x126424b80269323) (w 0x265616f843c9327 0x22459c2831165 0x22cc037897f132a 0x254e24f895280df)) (q (w 0xa044cac283004d 0x156e2ad8228932f 0x7dc03783b10c69 0xa9c180406f828e) (w 0x26660dc81488763 0x179204bc0970139 0x121c216409d83a2 0x17443fe499b825a))) (q (q (w 0x26760dc828c8ba3 0x267e07980ed0475 0x72441c24d1105 0xbbc1b5425584aa) (w 0xdfc16182c1067a 0x76c0ae81169343 0x48415383e10462 0x143439b844706fe)) (q (w 0xdfc15349a387e6 0xfcc4d1822d07c2 0xf8411684ea9347 0xc544ad84ea934b) (w 0x102c29149a5934a 0x269e08c86990d02 0x1114118814d022e 0xa9c16083e1087e)))))) (q (q (q (q (q (w 0x268c13d80250562 0xdfc00383f3134a 0x1b7427985f69347 0x17de2cf85a50e0e) (w 0x1a84354840d11c9 0x1a3449284f291cb 0x14a492c6ad0d32 0x26a60ed81e10422)) (q (w 0x1a1a4d5c5eb0849 0x171c3be870709de 0x45c08c86ab1356 0x8c424184a30866) (w 0x234c4d283e11342 0xac44d182a7000e 0x9744ac89248463 0x128e35586810046))) (q (q (w 0x128c2e3c50b09c9 0xbbc1c2823106d2 0x8c64d180070582 0x128e2798749083d) (w 0x1a1a118c37f0461 0x9742fb84a30726 0x1aaa251c6970bd6 0x234c21f84a30b02)) (q (w 0x1c15882a70582 0x19ca118c2311346 0x1a82251c699059a 0x148635686990a42) (w 0x1a8425184850f09 0x17de34686ad0d32 0x259a3a4c21303b5 0xdfc118477d8426)))) (q (q (q (w 0x1ac43b186868463 0x12cc1c986828d63 0x13cc30b85a30e52 0x24961f983e08f0b) (w 0xa9c00c80b30516 0x8c00380030586 0x19f2118c231004a 0x10b233fc67f0826)) (q (w 0xdfc11849598826 0x259e06580b28463 0x268601180250515 0x9c39981b5022d) (w 0x3dc07783e09347 0xb024d1c9a3134b 0x18d44d349ab800e 0x26944d18027037a))) (q (q (w 0x26ac17782b1054e 0x6d423042318462 0x22bc35049a3837a 0x1f1441949a78d32) (w 0x26b64b984b49357 0x9a4d7c5eb0d55 0x26ce13e89b184fe 0x8c24dac179022d)) (q (w 0xea4171423186fe 0xbbc15282c0936f 0x6400d825a854b 0x26e62f584d485df) (w 0xec03a89670125 0x259e01b89669377 0x22118c23112f1 0x110444549bd8716))))) (q (q (q (q (w 0x26fe10881dc9117 0x1ada4e0c0250509 0xb4c45749c38826 0x1ecc31142d38826) (w 0x214431d49c58cba 0x235c31b48518c96 0x20cc32046378cbe 0x190635286550d3a)) (q (w 0x12aa419c7c5115d 0x26bc35d48af887e 0x8c41c587768d77 0x235e21e86968463) (w 0x1cba118c37f0461 0x8240ef49c78a12 0x272e3b1865a9393 0x273632e805b0c45))) (q (q (w 0x7824e7c20703bd 0x14a06cc0d701b2 0x27460f081db0412 0x118423183210955) (w 0x27564d1817713a7 0x1a824ebc17708c5 0x1fda4ecc699090a 0x1dda3fbc4d70f06)) (q (w 0x8242f149db87c6 0x277e132866093bb 0x1a9432a84850d85 0x23a352c6670d3a) (w 0x39e04985b101ce 0x9a4f0c14703ed 0x278e0f880090282 0x27760fb89dd03e1)))) (q (q (q (w 0x224b3c96703c1 0x3b405681f7022a 0x27960ba8462815b 0x76a4f3c26b0c89) (w 0x17b435049e9824a 0x1aa425985f30b92 0x27b615889eb935e 0x22f423081b3004d)) (q (w 0x203c43b83f509f2 0x8425549ef9002 0x117c0db846293e3 0x5ec1b483e093e7) (w 0x9c43c249f58166 0x1ac43e586650ca6 0x277405683e084e3 0xe141bf849504e2))) (q (q (w 0xfd438d42718906 0x27d401182710956 0x118c4f9893b022a 0xa9c00c801b08be) (w 0xdfc1c687770586 0x9c611882b113da 0x26b2358c9c50c89 0x21a427547858be2)) (q (w 0x224d6c31d0f97 0x179a4e2c0270c6a 0x1a5c4f6c6510392 0x15404688e70d62) (w 0x17c429f868d0746 0x1ac622384b30be6 0x14c0eb89e311b9 0x41c4e286a90d62))))))) (q (q (q (q (q (q (w 0xe1411883f309f2 0xbe427584e5054a 0x2cc1f082c105f6 0x276c1c682c30032) (w 0x142c138837f054e 0x2ce13889db09ca 0x117c23189f51275 0xe3413889db0166)) (q (w 0xb0c00d8019054e 0x46447240b386fe 0x14142538433022e 0x8c11882b107ea) (w 0x171c010801b030a 0xdfc16180b30012 0x75e13889db071a 0x19422e3c25f0c91))) (q (q (w 0x8ac2f946b184be 0x1d8c324422b8966 0x23764e5822b0392 0x89436d85710af9) (w 0x18c432981c904be 0x84446e86650d1e 0x254056816703f2 0x27bc1f08447033e)) (q (w 0xe1411882b107ea 0xbec275823d054a 0x4540b689db0582 0x118c460838d0012) (w 0x9c41bf82a703ae 0x139428580b30042 0x25e2059c27113b6 0x1cf433541d78d4e)))) (q (q (q (w 0x7da138c67d0cf2 0x97c42842a58282 0x18aa17dc65d0c96 0x76a2bec6890f66) (w 0x3b41f04851840e 0x99432f40f581ea 0x2096412866891bb 0x237201dc03b0011)) (q (w 0x237627989df090a 0x1a92472c157120d 0x198a320c6410f8a 0x1a401346a58e42) (w 0x1fce09787f28f8b 0x14a3acc7590e41 0x272e0f081db042a 0x1a124efc01905de))) (q (q (w 0x118c34b86bb0a46 0x277c08c81270226 0xa9c222801b071a 0x2cc15882c30582) (w 0x27be12f864c93bf 0x13924efc37f13bd 0x2cc283837f0eee 0x10fc1bf82c093ef)) (q (w 0x277e05989f713be 0x1a324fbc38d1395 0x1aec32049f98946 0x44c23186970d5a) (w 0x142439789f7024e 0xa9c00d801905de 0xbe416189df0562 0x2cc160843f088a))))) (q (q (q (q (w 0x22bc01189f485f3 0x117c49d8463071a 0x51c0f8464193e6 0xffe01283fe915f) (w 0x1d217cc37f05f1 0x25ec29040f581ea 0x23d41f088e50bd2 0x1c8c42e891b0252)) (q (w 0x246e0e4865091cb 0x185c3e185330c6e 0x1ab432086970bde 0x10fc472843f088a) (w 0x277c11882c1088a 0xce412b84e50982 0x2cc275825910d2 0x2ce1bf82f913b6))) (q (q (w 0x192a17cc9b5004d 0x1a2431d868b1242 0x2446989ea8673 0xa9c1c685810562) (w 0x44c4e546378166 0x26e435546418466 0x26bc20f86dd0c16 0x234c320823d0d2e)) (q (w 0x6431b843f0012 0x160415882c30582 0x2cc11882a7071a 0x4e417c40b38eee) (w 0xdfc05942318242 0xa9e0bf823a8167 0xb0217cc9490ca1 0x5543194637887e)))) (q (q (q (w 0x190c33b86930cae 0xda421e46418d3e 0x2bc11d464386ca 0x24864ec84ee91cb) (w 0x190a117c22f08c5 0x7fc359493b8292 0x25ee17c84f28d67 0x259a46ec8dd09dd)) (q (w 0x52c42e48c39186 0x26d610780f492cf 0x2192059c38b0165 0x1d8432249b987ae) (w 0x198633086690cbe 0xfba3b0c2651049 0x1d6c27843ef8036 0x11840dd84aa8eb7))) (q (q (w 0x234c0bf81170642 0x9e413b80268957 0x276e08a889891a7 0x22644ed814113a5) (w 0x105620a842a93a7 0x1982033c0670011 0x1b0c32846618fc6 0x81430f46c38cc6)) (q (w 0x180435049db8406 0x1c743c446018d32 0x9b427949df8b92 0x11cc20f426d89de) (w 0x22d445544738572 0x22d60cb89029157 0x14b4125883f0d79 0x237e38e88de907f)))))) (q (q (q (q (q (w 0x22aa481c1770039 0x240a455c71d11be 0x237e11a82330152 0x95646f825304a9) (w 0x10aa46fc3750805 0x72246c48d05a2 0xc7423148839106 0x1c8432c49039106)) (q (w 0x27ae390865e8cb3 0x13524f9c2b70f81 0x63e23a87a7031e 0x1d8a23ac9ad08bd) (w 0xfc44f49ad856a 0xc02949f58232 0x1eb63d683e093ef 0x8d2059c0b30691))) (q (q (w 0xc7412649fb836a 0x49c089890293fb 0x27604e850e93ff 0x34606880d303b9) (w 0x123c355818f1155 0x1c7420584ef09e6 0x17cc2f887070e96 0x34e35486990966)) (q (w 0x63e1c5838d12e1 0xdc2069c0d30d59 0x814384448f9266 0x1b12384c9d90c5e) (w 0x1d2e27589bf009a 0x241f0845d022d 0x7840ae80490196 0x643e5825903b6)))) (q (q (q (w 0x1c1c330415d8716 0x12cc42888d10be2 0xf943688869024a 0x17c438388dc8cc3) (w 0x198427482510966 0x2764384848f0422 0x34c223850b091e 0x102c3d340d38d52)) (q (w 0x34e06986ac8423 0x198634887210cb9 0x19d2348c3f109fd 0x1e5c00446598cb2) (w 0x202384c27d0ceb 0xa0428048ab820a 0x641a387ac9267 0x2806077850492e3))) (q (q (w 0x1a92501c4a70a09 0x242502c5f30e3a 0x96a503c0e901e6 0x239a504c6cd0332) (w 0x24e2473c02700d2 0xb3c37249398392 0x281425946e585a2 0x16de19085b6940b)) (q (w 0x1ff2502ca050d55 0xc842c146fb8df6 0x8c01084a69417 0xf841b184a6941b) (w 0x1d2507c8c303ae 0x102c35b4a118412 0xf542c14a138cbe 0x4840ae45838da2))))) (q (q (q (q (w 0x160c23a86c50012 0x2856502838b071a 0x118c46081991351 0x1b441f383d508f2) (w 0x63a50bc37f071a 0x63e1c2820711ce 0x43409988a310d5 0x19143fe842b01ba)) (q (w 0x1d94013865d0012 0x27b2215c4830cbe 0x2540b6822b095a 0x8f418e83e108c6) (w 0x57436289a90f96 0x63c21580090242 0x1b8450b848f09f6 0xe3425985f30bf2))) (q (q (w 0x28141c5837f070a 0x34c50a849d0936 0xa04282415d888e 0x8ae01189c0831f) (w 0x191432e88ab0c45 0x49412b89a88857 0x25b2311c6d107ce 0x241038121026e)) (q (w 0x27b43314765831e 0xe2c34b87651157 0x1d961c684b30be6 0x28344bc8121141d) (w 0xe341bf86230eca 0x111c0ae8a0501a6 0x19443f9863c81a7 0xd8c193415d8d32)))) (q (q (q (w 0x220412f855a8c47 0x1aa22adc1c90486 0x11e44f240d381a6 0x19da3b2c6d107aa) (w 0x7c2242c671090a 0x222a9c5530252 0x46438846778222 0xadc0ee81db007e)) (q (w 0x8541e080e68e23 0x19dc46540e7809e 0x202c1c6838b120e 0x1b5433948818416) (w 0x1e4608c879091cf 0x48c17780bb0039 0x2740ef81dd0a22 0xe4c1ca82b5007e))) (q (q (w 0x172c2d1827508e6 0x1a9408686090c06 0xe34205863d0012 0x34c10586810716) (w 0x27b42b787f292db 0x25b44d4c63d0ca2 0x1a924b6c6630816 0x1a0433982b7106e)) (q (w 0x34c4b68445106f 0x270626d868092db 0x278c0888069120d 0x82c4cb872310ba) (w 0x25b64b686aa93c7 0x217407989a30515 0x154a4e9c9d30dfa 0x22922a9c72300aa))))))))) (q (q (q (q (q (q (q (q (w 0x26ac36149e580aa 0x26ae350863d0ca2 0x2442502c3b5138d 0x283e28184ff0456) (w 0x12024b6c37f12d9 0x8c4f84a15868e 0x1a043fa867293e3 0x286615b8672942f)) (q (w 0x6ba4b6c96d0d31 0x20ec4e982cf08ce 0x207c1d183a10062 0x168c2d685330b86) (w 0x26a430b861b0b96 0x18f4346840b0f42 0xe1433186ad0d02 0xe8c34641af81a6))) (q (q (w 0x4a437e838500aa 0x185c2d687c30c02 0x198c35689d90fc6 0x1bda300c0d3035e) (w 0x26aa3f1c6170b96 0x76a4d5c6ad13b2 0x18044d549d38346 0x26943d641af835e)) (q (w 0x180418e85f68c03 0x154c434825907ca 0x19cc34684a30e22 0x102c069896d0d02) (w 0xe140698213088a 0x16ac39e4553835e 0x286e4f6868d1357 0x1a62372c6e50745)))) (q (q (q (w 0x286c33945538aa6 0x6bc2058445070a 0x154c06986630d32 0x14ee29d8392835f) (w 0x1b4443481a309cd 0xa24300455387ca 0x286e283850309ca 0x202c507820b120d)) (q (w 0x24441b18a1b0aa6 0x141c24786190a06 0x28764b680d3035e 0x21a450e8851141d) (w 0xd8c50d83e50aa6 0x140c30c848f1222 0x6bc4b680d30a0e 0x132c04583c481a7))) (q (q (w 0x244650b8698835f 0x34a4b6c2b70a75 0x102c4b640d386fe 0x1b7e36f81dc92db) (w 0x285e1dd82170999 0x286e01b80cb00a5 0xe2c46586770ff1 0x68400e48cb871a)) (q (w 0x287e1e184cc943b 0x2136352884d0c11 0x21340e488cb0ca1 0x213634c8663070a) (w 0x133442683c3106d 0x102c4d4483781a6 0x20dc10582130cc6 0xbf241bc6ab0d32))))) (q (q (q (q (w 0x1e4a17ec2c506da 0x13223c9c1c903fa 0x1cac3c9484d8416 0x288611585048e57) (w 0x1324247820b141d 0x20de41b80d30a0e 0x1942507c33b08fd 0x1616346862f0b0a)) (q (w 0x19e431387930c91 0x1a34415862e9447 0x28964f686149057 0x1a3433982650ea5) (w 0x8543ab4a278cc6 0x20de41b86ac8eaf 0x166a50fc215143d 0x101c1a682cf0a26))) (q (q (w 0x207c1d081cf03a2 0x168c2d685330b86 0x4143d086170c36 0x1a04346862f0816) (w 0xb9c41b86630d32 0x1a62289c0d3143e 0xe1441b8513144e 0x121c09989588a27)) (q (w 0x14f629e83a08b37 0x162241bc0ff0809 0xd4a2c4c26301fe 0xeb42f14353834a) (w 0xc461968310875b 0x26da2f1c0251259 0x86c3b0492d86ca 0x26de1cf89568ec3)))) (q (q (q (w 0x266a384c49d0e11 0x6c4a7499b8826 0x1b3e0bf86ce929f 0x2b2037c4a100dd) (w 0x3b44dd40ad81de 0x287e276897a9377 0x11944d1833b125d 0x1ccc21e8027036a)) (q (w 0x21dc39c84ff07f2 0x1ba348c4950d22 0xe14465406f8502 0x232e1a083788e73) (w 0x1c9a46dc44511b5 0xccc4bc492f8786 0x2172199c20b0502 0x180c39049a38252))) (q (q (w 0x1c82513c1c90bca 0xf0c513862110e6 0x1962310c9a90e4e 0x17943f68603059a) (w 0x1aac310868d1236 0x196641b886a8c43 0x143c08285410085 0x1b7a3f6c83b080a)) (q (w 0x1c3436fc71d0f76 0xccc01347bb8b56 0x144c1f983f50c42 0x1ecc2ba87928667) (w 0x132422288e68aeb 0x1322310c9a90426 0x1a32439c213088a 0x202c39c46218c42)))))) (q (q (q (q (q (w 0xa044c4480b8416 0x188428380271016 0xfcc1fa83330a0e 0x28944bd43338a26) (w 0x188634083330d5a 0x99427980551161 0xffc3fd86ad0e46 0x188434685130666)) (q (w 0x1eec1d142658d02 0x99613286628667 0x144e1ca803f0b29 0x1a6420582650d31) (w 0x153c04042658d52 0x153e08281fd0f26 0x7da2c8c1c90b21 0x2852310c1f3122e))) (q (q (w 0x1bd44bc47bb87de 0x11923fdc3210936 0x12740be87090646 0x2bc15389788647) (w 0xc8c05888948e13 0x40608084048647 0x202e1fa827f0a05 0x60a20ac2cf0829)) (q (w 0xf6411b486590ca 0x272c4ea89fe846f 0x1df411c80a90d8a 0x5fc001825111b2) (w 0x13bc37b869e87b3 0x182430185cb0e0e 0x1ffc11e86ab09aa 0x17a41f080af112e)))) (q (q (q (w 0x285419d86f50906 0x22044ff888308ce 0x5fc08c81210246 0x9944bc83d90a12) (w 0x136c35544d58962 0x84c11e81df007e 0x136e34084670e92 0x5340dc81bb08f9)) (q (w 0x12ac08b84db1102 0x5fc1ec850909aa 0x536258826512f2 0xc8c01389b30e11) (w 0x9940a683d98ff6 0x14a44d3414d8962 0x46408988d904ba 0x160423382891396))) (q (q (w 0x9440a680030d2e 0x11f64bc84b104ca 0xf9c36881231395 0x11f435644ab8006) (w 0x12c413282510956 0x134c355447d92f2 0x13bc30a871d09ab 0x11f435689af13b2)) (q (w 0x238c4e5447d829a 0xa2436885530336 0x94428384e709d2 0xa540d4886a89b7) (w 0x41441b83a50532 0x7340e581fd00b6 0x18bc2d685c30a4e 0x1824306860f10da))))) (q (q (q (q (w 0x244426e87270786 0x8f434c86ab0ca2 0x1a5c23e84db135e 0x6a62588265029a) (w 0x1df40d4827b11fd 0x12c4132821312f2 0x270435541a988fa 0x165401f86d68a53)) (q (w 0x1c8c02a820b0352 0x12c4132847d04f6 0x13341ae80b28aa7 0xc541eb8089114e) (w 0x8ec468890707e6 0x45408881ef13c6 0x1c8c2a98003000e 0x11ec105827b1216))) (q (q (w 0x12c4132847d09b6 0x10ba059c1a9029a 0x7340e5899b0cb2 0x183443687c30b86) (w 0x18f43c1812f0c12 0x1a6435586a10ca2 0x136c05989af0d2e 0x534258826508fa)) (q (w 0x13ca059c6810352 0x18540a6c3a30fb2 0x72c44841a98b56 0x168c2998393039a) (w 0x2ce059868c83df 0x11f627986d30729 0x22d2258c40b0e21 0x22d411944db902e)))) (q (q (q (w 0x8de11b89d68aa7 0x2ca2f4c7dd12f5 0x20cc3cf40b3870a 0x9de13b89188cb3) (w 0x1b4e31381fd0c91 0x198a36bc445142d 0xcf41bc415d82ba 0x191a181c3050606)) (q (w 0x19bc24286390ba6 0xcf64fd8238860b 0x17ba1bcc9eb0d39 0xedc43844858f8e) (w 0x21e422484c68bdf 0xe340bc89bc8c73 0x272a34ec23b0cdf 0x8cc05480b1116a))) (q (q (w 0xcec1f046f7846a 0x1e7e126822d06a6 0x9c13bc20d04ed 0x10dc1b384388fb3) (w 0xd8c1af843486cf 0xb8c37980088ff7 0x10e42528434902f 0x20de4dc86d09067)) (q (w 0xc74275822f07c1 0x5aa117c25508ee 0x8c212ac4cd05ea 0x4e421b84a90042) (w 0xe34117838b0012 0x8da118c0b30882 0x1b441f386c502ee 0x8c211bc3e512b6))))))) (q (q (q (q (q (q (w 0x4544724231906e 0x236217ac43d138a 0xbd4438c4a90cde 0xe341c582e30012) (w 0x9a43cc0b3045e 0x10dc0a1811511ca 0xe2c00488711103 0xe341178879087e)) (q (w 0x256c37b422f8166 0x8be11783e50462 0x2714118c499004d 0x8c43cb487185c6) (w 0x2cc384838b0012 0xd2450e4231871a 0x75c05483df0466 0xbd4254869d0cde))) (q (q (w 0xe2c05980090582 0x8bc118847b071a 0xe2c171487986f6 0x12a243cc8791107) (w 0x224621c84350376 0x75c33781d50465 0xb5400488810952 0x21e421f84c91122)) (q (w 0xe3428480b30462 0x21fc01341d7845e 0x19be05982318e12 0xbd41eb86e90951) (w 0x220c059838b0012 0x75c3dd838d0cde 0x223425442f5845e 0xb54004888107ae)))) (q (q (q (w 0xbd421f82311122 0xe3405981d70f76 0xe2c33a41d7845e 0x26d2117c38d092e) (w 0x1e942d481f106c6 0x1df437b4231828a 0xe34004825105ab 0x19be421867085eb)) (q (w 0x135c3018707143d 0x8c437b823d0ce3 0x1ab435580b30de6 0xd2412682d48ceb) (w 0x11ec33a835906be 0xe2c00482c105ea 0x75c059838d045e 0x203c11b87ba845f))) (q (q (w 0x120c22986a0846f 0x8f40b68115087a 0x241eb82350476 0x8dc355838d0716) (w 0x287a0b6c8370166 0xf5c11d811510ba 0x1c1c0b682dd0012 0x1ab435584d30c06)) (q (w 0x8dc41b838d135e 0x5b60eb80b3045e 0x26bc13588030d55 0xd142c086ad0ca2) (w 0x1bcc11e89450586 0xe2c0048231100a 0x125c1b382d9071a 0x5b421f877506ba))))) (q (q (q (q (w 0x75c05980250046 0x1bcc3bb8944845f 0xd741178979000e 0x5b421f82d90eea) (w 0x75c01280230166 0x42c07c416d870a 0x2a4362407780ee 0x1d940bf84eb0472)) (q (w 0x94411c41d79282 0x8c64bc822f822a 0x8c211bc1bd0951 0x8dc21b8733015e) (w 0x5b4059897903ae 0x10f4057822e8463 0x8c421f82e3138a 0x1c1c281d7046e))) (q (q (w 0x5b4059838d12f2 0x1ccc3768436845f 0xd4c23142319066 0x5fc11c89fd134a) (w 0x9ae0598231015e 0xf0c11c823d0b09 0x224421b82e3022a 0xe14263826b046e)) (q (w 0x2cc11880af0a12 0x234c003822f04ba 0x240a135c16d12f2 0x10cc08b81a10f3e) (w 0x21c405782390d9e 0xc0b6817f070a 0x9ac21f8979000e 0x8f440141a18166)))) (q (q (q (w 0x10f405781150472 0x1aac1c282e3138a 0x68411b89af0d5a 0x25e4003800304ba) (w 0x2cc135843f02da 0x5cc11c41a1845e 0x5ce1f286d112b6 0x8be1b1835f0f49)) (q (w 0x19ca0b9c17307c1 0x1a04350840d0e22 0x8b41eb84e90982 0xd9c21f822f02e6) (w 0x94011828d028a 0x25e405981d70342 0x125c37a417382da 0x9ae50c839283af))) (q (q (w 0xb5630482c38b46 0x26bc34086ab09a6 0x8bc1b3843f03ae 0x5b4059828d028a) (w 0x25e40d080250046 0xc840eb416d82e6 0x686470866e82e7 0x25e41ee814511d9)) (q (w 0x2cc32180250046 0x6dc21b41d782da 0x219411d42f58366 0x10fc171863486b3) (w 0x5e411d8231037a 0x12a443a4179804e 0x3dc11d82a7022a 0xf744bc81790042)))))) (q (q (q (q (q (w 0x5b4059838b070a 0xe84346416d83ae 0xd941b4843482f3 0xd763ee84ee83af) (w 0x10d21acc02106b1 0x9a1ebc49f05ba 0x241eb8231124e 0x272a1ebc16d0166)) (q (w 0x1a02219c0a9045a 0x18242d1845384d6 0x11ee4d786ab09ba 0xfc26ec9af0a51) (w 0x11ea294c21503be 0x5cc2198239047a 0xd9c08a81110c32 0x5b424f87750a0a))) (q (q (w 0xf5e1eb80270166 0x772219c27d124d 0x8b408380911436 0x682116c0130152) (w 0x8e411e86ab0d72 0x5cc3fc81190226 0x344083447b8166 0x24423d868081a3)) (q (w 0xe1403c822d01a2 0x141425f84c1135e 0x127c39b81730c32 0x10fc0098979004e) (w 0x10cc1c683d70882 0x220203cc16d0166 0x5ce01389b30942 0x1632116c21304a9)))) (q (q (q (w 0x5cc4bc4255842a 0x5b403c83f30166 0xb8c250863482e7 0x25e41ebc007004e) (w 0xfc41f98173087e 0x1e60b680b300f2 0x242c21b84c10a01 0x5ce13d814512fe)) (q (w 0x25e223dc20b1305 0x5b4059807902e6 0x2bc13f835880f3 0x2174294807682e7) (w 0x8f40898115049e 0x5cc11a823b070a 0x202c4008507071a 0x1e41fa827f015e))) (q (q (w 0x165203cc0b302da 0xaac4194173930e 0x233c3f443598ff6 0x16da106c13f041a) (w 0x126409e4529892e 0x19440aa863c827b 0x1cac1ab41558c5e 0x18bc328868d0cc6)) (q (w 0x126645c81f686af 0x1aaa2c2c28113c1 0x127c510435786ae 0x176c37886a08b6f) (w 0x10d2321c7f70c16 0x11a435742ab8556 0x69450744698d46 0x19d65068a008cdf))))) (q (q (q (q (w 0x1ae63e588691299 0x20608281fd0101 0xa922a7c54f0c61 0x4fc4a942a58502) (w 0xf761ee869c8d9f 0x1a7633982e902f1 0x7a21eec27d07b9 0x1ac40ff81c90eda)) (q (w 0xb1402a85850ca2 0x1a3433183a10746 0x17c429f86c90942 0x1aa41f883dd0966) (w 0x1ba625183a08b0b 0x21ac10480590c5d 0x7440e7828103e6 0xf7433185e713da))) (q (q (w 0x17cc0d386970d32 0x14fc1d180550742 0x1a342c284b30be2 0xf7413246ed87e2) (w 0x1614376837f07e2 0x1bb63b383a087bb 0x1bde2b885ad03d2 0x11ec32881c90a75)) (q (w 0x18ba384c673056e 0x11ec12a86510bfe 0x1a84331840d0e12 0x2cc1f886810d1a) (w 0xf761ee837f00f2 0x1d7223dc71f0fed 0x4c402f806110d6 0x17c4364881b03d6)))) (q (q (q (w 0x171c0ff81c9097a 0x50400447098c92 0xfc44ee838d0716 0x72c35b471f8502) (w 0x17c030886b082e 0x19141d083a303fe 0x5e2030c65f0cba 0x99425985f10a7e)) (q (w 0xdfc1f883dd0646 0x7fc0e487de882f 0x194435882d1059e 0x184364868d0d32) (w 0x99425985f10a7e 0xfc40d383dd0646 0x161438f841706fe 0x19e4384865a80c3))) (q (q (w 0x105e390865485a3 0xde61bc888f0c99 0x1616330888f0c95 0x22f4232843f123d) (w 0xfc40dc81b50462 0x2cc24e83f507e6 0x110409e41b586fe 0x21dc28386aa8463)) (q (w 0x1841bf80b3036a 0x1bdc30443f387ba 0x1ac439081c903f6 0x8c424e86510c7a) (w 0x184331837f0166 0x1a341f983dd0646 0x13044c1423187e2 0x21dc24e8147086e)))))))) (q (q (q (q (q (q (q (w 0x8c41bf80b3036a 0x150a030c3dd00c2 0x100c0218331048e 0x1c041c9878f1092) (w 0x1c3438e853f0b86 0x17cc2f885fb0e52 0x7fc39884bb0e2a 0x186030894a828f)) (q (w 0xb1445e88d71155 0x17cc2f8853f0742 0x194425081ff096e 0xa040dc84330d52) (w 0x8920dac061124e 0x89611f82930312 0x24e2118c3370761 0x17c437086c9082a))) (q (q (w 0x8fe0ff84bd0bf2 0x9f4191c0610a09 0xcc40db88d88663 0x28440fb433184fa) (w 0x1294140833783e2 0x198c4f6818f071a 0x8401280610d2e 0xcc413284b30be6)) (q (w 0xec61bf839f036a 0x228c0e5886b0a79 0x191420581ff1426 0x1fbc37283a087bb) (w 0x198c32881ff0392 0xec424e818f0d32 0x12cc2f886c90a7e 0xdfc198826500c2)))) (q (q (q (w 0x10ba198c1b5073e 0x9f438d41e783ce 0x19221d8c33100c2 0x26bc26a43f18b16) (w 0xfce25985f30e3a 0x12cc2f9840b1155 0x1a641f9849d031e 0x6d403083b10662)) (q (w 0xbe0178224836b 0x72c2d68885121d 0x1e0c4368609039a 0x1abc351841308d2) (w 0x1a340da86a88663 0x156c32841b5870a 0x10fc1eb43b18d56 0x840128979086e))) (q (q (w 0x6e41bf80b30942 0xdfc0da80b3124e 0x1c920dac38500c2 0x6d4057c027015e) (w 0xf5e0308505093e 0xadc3b989f50ee1 0x1aa43508673081a 0x9a1f9c37f0d02)) (q (w 0x110c3ba43f5893e 0x7041494433836a 0x1e9a125c83f0496 0x30c125846d0316) (w 0x172438685270ada 0x23cc1a585f30bfa 0x18f44d886b3081a 0x134421986a90d42))))) (q (q (q (q (w 0x9fc1f986810436 0xdfc0da83d704ba 0xf5c13f81b507ea 0x9ec24f80ae8497) (w 0x1840da824b114e 0x1a840e28650815f 0x71605786a90cc6 0x92e287805f0745)) (q (w 0x23ac043819f02cd 0x4fc4e78851040e 0x4844bc40878e6a 0x23da043c37f010e) (w 0x37c20343d780d2 0x170c2f8853f0746 0x1c3c2b640df8bf6 0xc443b143f3903e))) (q (q (w 0x88435e86eb0afe 0x20c4429422184c2 0x4141a682210186 0x9c06e83d70c5e) (w 0x1adc4ca85050906 0xfcc3468203081a 0x5bc2f985d90e1a 0x170c2f8853f0bf2)) (q (w 0x23cc2fe85270bf6 0x14444d6850e8443 0x127c282825d0186 0x1c340b785270442) (w 0x17f41f981d1039e 0x23cc35b85f30bf2 0x21c31e840d0406 0x1a0435486630d42)))) (q (q (q (w 0x6d41e580af038a 0xe92043c06106fe 0x7340e5886b03ce 0x17e437084131386) (w 0x12dc2f8853f110a 0x12dc2fc86e10b36 0x19440ff80870d32 0x2be35486a10d1a)) (q (w 0x274408a81970305 0x1c9405480b1066e 0x2834054c25111b2 0x14ac19b40b184f6) (w 0x265450141c58a0a 0x2a20f3c061036a 0x8c1bf81b504f6 0x2a6057808703ce))) (q (q (w 0x17e4370838d0389 0x18405780230966 0x21440cf8168838b 0x81c4bc8121026e) (w 0x14fc45080de82d3 0x266c15940df8be2 0x30c00a859d01be 0x1b84386820302de)) (q (w 0x7442fe85270bf2 0x15b420985e7039e 0x5625985f30b92 0xd2c00a81690c79) (w 0xdfc340866301a6 0x79c05481c504ba 0x1a6403081b50826 0x1a843468087015e)))))) (q (q (q (q (q (w 0x18405888a6802b 0x6d4057808704ca 0x9a00ac01506fe 0x18439b81b51016) (w 0x10a043c0150a1a 0xa8c0f586db00be 0xad428d852f0a8a 0x1c74386881f0e0a)) (q (w 0x51c35540a98186 0x1a0434686a10ca2 0x1c6a057c37f002a 0x5403080b184f6) (w 0x5435540af815e 0x34c057847a81a7 0x11a426940af8966 0x64a069c6af0e3a))) (q (q (w 0x106405f802b02e2 0x1e4c0e48229044e 0x1faa06fc68f0ca6 0x37c1418027093e) (w 0x180c2d18579072a 0x199412187210c12 0x1a0c38d825d010e 0x34c2b786af0d46)) (q (w 0x6d41bf8015015e 0xc44378408780c2 0x7bc2ed83930b2e 0x121c304860b0b46) (w 0x104c35783310f06 0x1a6c37f83cb0d46 0x5434780d30b56 0xdfc04380af0d06)))) (q (q (q (w 0x34c058865281a7 0xdfc057808704ca 0x144200ac01500c2 0xf6400a40878496) (w 0x2c60da8026815f 0x21c2ac80a10449 0x7240f5805f0a32 0x30c2b5881f113a)) (q (w 0x19344f781ff0e1a 0x99c1ee40a18cbe 0x10a41d040d384be 0x17ec069881b047e) (w 0x14fc37f85f30d92 0x37e0ff84b30be2 0x134362858308e9 0xb8c17982f7011a))) (q (q (w 0x1fbc094843d086e 0x12dc2f886c91446 0x192432d81c903fe 0xa14074891d06fe) (w 0x51e2c189a4811b 0x1b243f7813305a1 0x23433e84bd0be2 0x196c32481ff0392)) (q (w 0x6d4057838b06fe 0x1fba046c0150646 0x1b2433181c90dda 0x7fc25b85f10a7e) (w 0x25e20b4c0af0ca2 0x3741e580a1021a 0x198c06f81b5050a 0x17c429f86c901ba))))) (q (q (q (q (w 0x12cc2f985fd0a4e 0x194405781b5050a 0x236191808d02d2 0x34c36081cd126d) (w 0x197c37f84150ffa 0x17e437085fb0be6 0x17c429f88850d92 0x37c34c40a18966)) (q (w 0x2842f8853f110a 0x2bc24186510966 0x23600a808d092a 0x1412050c9951001) (w 0x34e03081b5132a 0x29405686c508c5 0xf843b28978814b 0xf543e540a5814a))) (q (q (w 0xe2c052831d08b2 0x34c03081b5004e 0x2363468015011a 0x1b4446088c31249) (w 0x8c5058465071a 0x234052c3210936 0x2360da8015015e 0x1b2429380a90725)) (q (w 0x17c42fe87150e1a 0x191425d81ff0be6 0x12543f540a98cce 0x2b6046801500c2) (w 0x34e34283f10cb5 0x99c35e883b0a59 0xae438286ff0152 0x1d8c38e853f0b86)))) (q (q (q (w 0x3742f985f10bf6 0x199c32280270976 0x155c01782b28153 0x4cc09886bd00be) (w 0x97c3f780c303d6 0x105c37f88850392 0x15ac364853f0a4e 0x17c42fe870d0e3a)) (q (w 0x105a017c4b70be6 0x2a401781ff0ede 0x7242dd402f81a6 0x161401783788153) (w 0x2bc0da83cb015a 0x1c6a017c37f011a 0x6d4017808d132a 0x126c3f5402f80c2))) (q (q (w 0x54030808d005e 0xfc026854e805f 0x160c23a86c501b6 0x1a3c0a3831d10d2) (w 0x3bc07484950cca 0x2843298801004e 0x125427f81b50a1a 0x1841bf802f04ca)) (q (w 0x1202046c015015e 0x203c5058971014a 0x125404680230642 0x54057802f04ca) (w 0xe140da806106fe 0x13a433789a4802b 0x1cdc058402f89ca 0x5405980610a0e))))))) (q (q (q (q (q (q (w 0x95c255408d86fe 0xe34004802f0da2 0x125428385030716 0x5405980610c32) (w 0x1412017c08d06fe 0x2cc0da806107ea 0x26ea046c01506fe 0x2961f086010192)) (q (w 0x168c30487f70d55 0x77401f8681072a 0x7d405283ef128e 0x24ac25f84c10026) (w 0x240a2822f06ce 0x1841c5838d004e 0xa1427d802f0166 0x5403c81b5011a))) (q (q (w 0x10fc3ba40a586fe 0x2cc0da84fb014a 0x236046801506fe 0x6d40308737004d) (w 0x29600a837f0166 0x23605283850119 0x12fc2608a070ff1 0x4c21e84350cee)) (q (w 0xe2c1c6881705c6 0xdfc05980610a0a 0x29600a808d0046 0xec2056c6430d55) (w 0x90c35540af935e 0x13040ee803f09ba 0x30e06c89ca8163 0x251c05884390cee)))) (q (q (q (w 0x25418483e107de 0x198c05980af015a 0x7c2057c48300f2 0x2bc0a287a30982) (w 0xe2c1c6800905c6 0x2cc03080a509f6 0x54046802306fe 0x9541ab40a5805e)) (q (w 0x1842828283015f 0x294046802f00f2 0x2c600a837f0166 0xbc05980af0149) (w 0x2961bf801500f2 0x294057c14510b9 0x2cc05884fb12f2 0x1ea2052c01506fe))) (q (q (w 0x172c0d040b18882 0x46435587f70c12 0x26941f789470186 0x1a041c680ad0612) (w 0x234281848300f2 0x29427f802f135e 0x2b61bf801500c2 0xa0c056882306ad)) (q (w 0x2cc03080a50a06 0x234017837f00f2 0x2ca046c385002a 0x2961bf80790b6e) (w 0x222c009809111f9 0x10d422084bf0982 0xa1417180e9117a 0xe2c0da80a5123a))))) (q (q (q (q (w 0x125427f80791002 0x5403080b3011a 0x25c429440a586fe 0x2841418321101e) (w 0x211423040ad9002 0x272a064c3ef0f76 0x11842408017034a 0xc741c681150222)) (q (w 0x10dc06489a512ee 0xa141c580a5087e 0x200424a802f015a 0x6d403080b3011a) (w 0xe141bf801500f2 0x11bc238852e802b 0x200414080a0805f 0x23624e818e80c3))) (q (q (w 0x3e2050c1fd0c61 0x5b2052c4f909f6 0x68c00e40ad86fe 0x3260ee88d100a2) (w 0x8541e089510125 0x98442940d380a2 0x4fc46740dd8382 0xddc18040df8fd2)) (q (w 0x5420040f985b2 0x1fec193413187fa 0x51e3c883968267 0x5a61e183c108a5) (w 0x2440b8ca0701a1 0x4c1d180550e46 0x264072418f8416 0x15429a851701fe)))) (q (q (q (w 0x7d4246841504ba 0x4ac09687c303e2 0x1a6430b861d0252 0x1ab449089d90a42) (w 0x16b430b826c8133 0x14bc04c8255031e 0x82c0a7844d0a22 0x136c0ed40998d5a)) (q (w 0x254128833d0472 0x39641783cf0cc6 0x5a43af85070132 0x11b4206870d0af6) (w 0x82c22689af08d6 0xe8c02a871681ff 0x24bc339873d0d32 0xba4491412b841e))) (q (q (w 0x26bc2df86730742 0x4b62d586ab089a 0xa7c04b803303a5 0xf341e7811b065a) (w 0x15a4210841f04ea 0x21b430486030b96 0x4b412a869909a6 0x10340f1812b0c7a)) (q (w 0x1aac22689af0b56 0x18f408d80968067 0x1104331830f08da 0x9441e683cf083e) (w 0x15a436e86990a46 0x1cf415b83f30e22 0x19cc340859f0b4a 0x20842e6882902d2)))))) (q (q (q (q (q (w 0x1ab40198507104e 0x103410785ab0352 0x26419488688067 0x103408c811d03b6) (w 0x141c2bd844d01ca 0x83c2e487890d56 0x1c340b4875f0e3a 0x103407f84210066)) (q (w 0x17da04cc0330b92 0x26431e892f1126 0x1d7c3c486ab0a0e 0x1724386871d02d2) (w 0x83c1cf844d0066 0x9744d1842e8067 0x102c2d787530dc2 0x1a6425186ad0256))) (q (q (w 0x83c3af88930a0e 0x83204cc92f0ce6 0x1a0436a86990882 0x24bc33980990782) (w 0x125427986ac8133 0x1c8c157825d08be 0x134044838f0d8a 0x1a643f08595008e)) (q (w 0x1a042cf87070daa 0xf0c1e081690ce6 0x1a84107839f0796 0x22fa044c0990066) (w 0x120c3cb825304a2 0x1e84277825d0cc6 0xaf41ce40e589e6 0x16cc02784e310d2)))) (q (q (q (w 0x1a043f0851281ff 0x168c2d6818f01fe 0x141c35680e50c2e 0xf2c04c80890ebe) (w 0xcc350820f073e 0x145423983128113 0x38403185490afe 0x1d441d1884706a2)) (q (w 0x169436e859f0a7e 0x15a41e683cf072a 0x241ca829b0b3e 0xfc02780470d02) (w 0x83c0f1807b0b2a 0x18e04486ab0066 0xe7c04cc3cb0fc1 0x13ec18485b481c3))) (q (q (w 0x7c42b48509079a 0x77c26b86770c06 0x20a402783c1047a 0xc00380e10b66) (w 0xcc350820f00c6 0x24a019c0890d56 0x56c0b281f102e2 0x13c1e08905099a)) (q (w 0x110406f4063841e 0x18c34086d50d32 0x83c019892f0ce6 0x1b5449786728067) (w 0x110426440898d32 0x3861a9896e81bf 0x4a072c41b0bcd 0x19dc0ed411d85ee))))) (q (q (q (q (w 0x1ed4314412b870e 0x18cc2ba8668825b 0x206c4e681ec82cb 0x20943b089e682e3) (w 0x8cc0778896831f 0x1d1439041938472 0x6864f98754833f 0x5ca0d4c0071059)) (q (w 0x18ca01ac595006a 0x1c1c0a641738f72 0x5362e085bd0b5a 0x6d626b828f09e5) (w 0x7160a288cf03e1 0x201411d824f0169 0x186a0f3c115051a 0xb420e41eb8ef6))) (q (q (w 0xcd428d85450086 0x134c1c98191018e 0x31e38e870d09ae 0x59632b81650d25) (w 0x5c60b885711025 0x3420f6c93d0871 0x8543e8815701d2 0x34c027887c81d3)) (q (w 0x13ba069c3b5042a 0xb1c35f40e381c6 0x7be2c985ad0596 0x83c41084fd03e5) (w 0x5c0bb8942841b 0x8963e087548443 0x17042df85a30dbd 0x8fe36284ea8453)))) (w 0x139a125c39b03c1 0x25384ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,445897599628140562),(6,9187383865151929393302),(10,2089179),(15,222656339492894),(23,1783494179231195164),(25,1121496922797596759),(26,7822248241954135670935),(29,106663500800151),(48,9408897950512796254391),(49,1121513417485918361),(50,10256777044239291965461),(51,873798943896707223),(55,9408879931715770310831),(57,968373986047230103),(59,4503224827778176739569775680880786),(60,136903896236219),(62,1585455091161440277),(64,1261055728110739476),(67,846777283811979093234331959324),(68,9187514469540652834901),(70,1148547112495407279),(75,27505866598602031528951835),(76,117661972586587),(78,15238762559019636187170),(80,1116976278525124663),(82,77682892826165798889537686),(84,66527366176823),(86,139654688628923),(87,1121523313560445091),(88,140754200354985),(89,136904634491092),(94,1270046982970499095),(97,9187473960785855938706),(98,12986836624202514399262),(99,1878069769794682901),(100,8744716069821761413304),(103,995415377235370130),(104,12349350046),(105,1121514519010680968),(108,14832402589),(110,1441184319506030617),(111,1153058409308160169),(112,1153060607660564669),(113,15386305002356517388309),(114,229255355449379),(115,75263528436841001277137032),(116,1121514516997415048),(117,14966595740),(122,66499000716590270525923474),(124,70126220865768382243831944),(126,23622574105),(127,77682819084256290274877593),(128,23622557721),(135,195720317820963),(142,128106460676233),(149,968377286327066770),(150,193528409030742),(152,122609909481630),(153,8634121188616904990914),(154,6004321182253668927820097734909960),(158,1058473471284469929),(163,1531325034080534565),(166,1589907569941405783),(170,6715371531137471668297),(171,968378385838825625),(174,1396242340805787816),(176,65289669010055928265121957),(177,139103053717676),(178,9371909862031505948798),(180,186933688606873),(182,1144051209248342203),(183,1914088669464338473),(184,529894557473137027562447757350),(185,1143997876692246583),(188,22952984646),(189,1058459173606678686),(197,1441185969377484837),(198,1441211807900737568),(199,139650460467263),(201,9372022453122037629098),(202,1450155),(207,22885146683),(208,69824693215287),(212,8560329699376321839267),(215,42540346715011034460966101583880421512),(218,1720583973388656673),(226,1044962119492493475),(233,2435231456198285082642),(235,127558852796623),(243,5152271837708650179027357362536594),(245,3137616),(246,72241878051664672209567906),(247,1042371809908298628687777120264),(262,77078208483394547348611222),(264,66527702081572),(272,1139541563380555949),(274,69824693174327),(276,194076151357525),(277,113812272791734),(278,75264192465593805678387366),(279,1040445327000658083),(280,8560244124936155218056),(283,1144045712696787135),(287,1139539913106489500),(290,115466436884030001655537692),(293,121510330597540),(294,13691756731),(297,140754468831405),(298,136904701452441),(309,22818652245),(310,213880648228971),(311,25636626463),(312,12618608891993601409108),(313,11437553315291949621270),(314,1603350193733214249),(315,1121499123834806441),(323,139650796044470),(324,15906717853),(328,1544791303614152742),(334,188022327386179),(337,1878219302101246003),(338,1148518522038804630),(339,1058450378587398298),(341,1071984270166810819),(349,1459212463790161989),(351,8117540287063394943124),(353,28254470229),(355,188022327418947),(361,572015983460859954),(362,25570115669),(370,70126184012817579273388168),(373,562984042241654809),(375,138552223965370),(378,127558852403371),(380,17047142463),(381,767592345487607844760214749240),(382,8560262138234816569415),(383,65289853509026811628535944),(385,8560262140983932141704),(386,628944270603823729354176716872),(409,828731056752074774),(412,70730646913600100204798038),(414,103366643802266),(423,210030344265807),(427,1135024766325276824),(428,1044962120767660190),(430,69827377872956),(440,140754468823260),(441,16711622793),(470,14966522007),(491,104465886863513),(509,139652943790294),(511,139652943757487),(533,693311106394170870723267461140),(553,22818750664),(574,69824693125140),(578,170986541858943),(583,140754468823259),(588,7896062248093343768728),(593,126457259679815),(594,131405465313438),(599,28991832114),(600,846777891928318025),(604,544989434941472823),(605,25233924151),(615,9445854489053589078169),(635,572017632392757298),(647,213859441066002),(651,218257487577106),(653,220457182003228),(654,224855362748446),(655,27985420396),(657,53881774571556),(658,66526292525112),(659,3547457),(663,217708402933788),(664,136904701575337),(665,28253634610),(666,213860246470686),(667,264946674347497482404600463388),(668,217708537167902),(669,53881774571570),(671,3383639),(675,3350805),(677,3252503),(678,23576045938027306682605586),(680,3514649),(681,855787295844139173),(682,155585995964444),(683,3219739),(689,15200369340858342080520),(690,117110606332057),(692,3383643),(693,3416379),(696,3449143),(698,47832715681817),(699,3547447),(701,3416411),(702,12618608891989574074423),(704,139104060407995),(708,544968544220545055),(710,1121523314298650777),(711,3318085),(712,69825565515831),(714,101166345371796),(720,8120868937),(721,3449173),(723,3514709),(724,1040435979809480854),(726,3449175),(728,117110337765523),(729,136903493386393),(732,126941159072629492166385714),(737,3514721),(738,9150657044279408787622),(739,954863182198333499),(740,3416421),(741,3449189),(744,544996034964029478),(745,572017632728244265),(746,4685968447310783823923),(747,3383659),(748,3416427),(751,100066833662009),(753,932356736383549611),(754,27716763698),(755,27985199154),(756,1144014369434083388),(757,15704498285),(758,195720318378052),(759,1121514518205628585),(762,8120631328),(767,441400596197990425),(770,22952468567),(771,14966989000),(776,11806488197316097802265),(777,1058468521871622306),(780,1148557009912447198),(784,616563659809352239834249511062),(785,1076488967493869762),(794,1071983718196175011),(795,9187528014428355731650),(796,9445854488504840028313),(800,628943061087708304366296563838),(812,572015983460925502),(824,100064081977404),(826,9408893446363412684955),(831,1053968770869780564),(840,1153061708111864023),(843,15705358435),(846,1585455099685699653),(850,25502892157),(851,131403384914083),(856,12214329403),(857,100066833408057),(858,101166412488852),(859,66527030607922),(860,1139531665695416468),(861,1135035757347225668),(862,215509513912350),(863,2877989338365145890834),(865,1720477324451766382),(866,139104127639708),(867,3137657),(868,3383607),(869,1121499672852316308),(870,1071985916615409820),(871,77077581330128137985908905),(872,139103053766828),(873,954863186761908281),(874,56630687998025),(875,1121514518205505689),(876,93695551328666912121307177),(880,3481959),(881,272379151208766884959312298022),(883,3088741),(884,188031925026903),(887,495452590436966470),(889,1121523314097201315),(890,1071985917487964323),(892,1603335349118509092),(893,209464347910182),(894,136901479940246),(895,188023401275471),(896,28186746909),(897,69824827408446),(899,3383679),(901,130305819607204),(902,3416405),(904,846777891592773705),(905,100616656699542),(906,66526158192660),(908,1121523864994226360),(910,3416445),(912,25502392379),(913,136901949841558),(914,139100973129882),(915,136903694819497),(918,136901479809063),(919,140754200232119),(920,991257),(922,127005875314838),(924,986404878976213144),(925,1148521271623344282),(926,188023401275465),(927,2809888),(928,3137561),(929,196819494158374),(931,1144036913717919911),(932,136901815509156),(933,9335110968168362090649),(934,136904768684215),(935,23690125332),(936,47834460635156),(937,572013783363952702),(938,25636626487),(939,136904768675993),(940,8523849787),(941,572025879535648830),(942,27716673606),(943,140754200232089),(945,8120868932),(948,2883745),(949,1040432681274597526),(954,8781695141206379839646),(956,32342123319906909152313362),(958,136901815509155),(959,59380205264969),(960,8120868884),(961,25502392427),(962,226511610380409),(963,4706056358709591099121467049181255),(965,1153061706769293471),(966,3209985687998458675208),(969,1396163717200535577),(970,117110606168217),(971,1071985916682657955),(972,136901815623844),(973,1396148323836420118),(974,127558852329543),(976,25636626491),(978,1071983718196240547),(979,66527702040612),(980,140754200363177),(981,1121496923871953046),(982,67103500542403732950991004),(983,22817710153),(984,66526292410390),(985,188022327271449),(986,2883609),(987,2793497),(988,5838921753),(990,101714825781333),(991,20871659570),(993,3449191),(994,927842140230459543),(995,3137847),(996,13208364209366475661353),(997,139104060408012),(998,140754200223897),(999,9150544430646875717796),(1001,1144052860529213656),(1002,8389492768),(1003,8389099552),(1004,9187406393047214530718),(1005,69827377873003),(1008,119861130461347),(1009,210563725320228),(1010,22952861783),(1011,1153061708111864030),(1014,1585303355000004626),(1016,1396148323836420134),(1017,1396172513293557801),(1018,59380540809289),(1022,196819964190758),(1023,1058450378654703779),(1024,1148547113099706558),(1026,855787295844130979),(1027,1058450378654703791),(1028,1067481766225600674),(1030,122608164495519),(1032,1071983719337287846),(1034,107605171330660042675683368),(1036,8560293671679284551816),(1037,11437260581316170539046),(1038,27717001275),(1039,22817710157),(1041,1153058409308299417),(1044,1153058408100192409),(1045,188030851137688),(1046,8560329699376322068646),(1047,190221618995229),(1050,1747590174365548572),(1052,1153060608599883932),(1053,2883613),(1054,6198790603742216781847),(1056,128657222557782),(1058,102266125508775),(1060,188022326992915),(1061,1153058408100200601),(1062,140754200363191),(1063,23576857608285046507315228),(1064,103366375317668),(1066,210562315886617),(1067,2988723862498156314652),(1068,100065961246871),(1069,1148544913002586302),(1070,136901949841574),(1071,1148521271623344298),(1072,75263528319747960587092117),(1073,8744810636617775857818),(1075,574473699433001613256558190728),(1076,16980213949),(1079,3136257265096450080786),(1081,140754200109225),(1083,1153061708111863998),(1085,1153058408234295449),(1090,188022327271455),(1091,12684599417),(1092,9150657044278268182713),(1096,9371999959316109574342),(1097,1121523315305283753),(1100,8707921675158453280930),(1101,69824827285529),(1103,139100771614868),(1105,229254751510547),(1106,8486331036854419472534),(1107,1148548761762881719),(1108,12819243180),(1110,1153061708312830135),(1111,1040435979876753583),(1112,25703407638),(1113,1148536114761744543),(1114,11476992165),(1115,8120975410),(1117,9187473947590642647197),(1120,102266259726501),(1122,130305551278274),(1123,116560581918872),(1124,51512250320768887432064321741725777961),(1125,15906513102),(1126,981901827359596693),(1128,112162736898212),(1130,954870333856481429),(1132,139100973129898),(1133,1153058407294886057),(1134,1720503715952541823),(1135,1585451792022995016),(1140,1441211808303480877),(1141,954864287079399575),(1143,23019364460),(1144,136903493492905),(1146,94569275646117),(1148,109409796456535),(1149,572025879535271996),(1150,954864287280816280),(1152,1071986469458370723),(1154,117109331099801),(1155,69521056876091378421235864),(1156,118209782268057),(1157,1148520721666203814),(1158,119860593524939),(1161,1153061708111470767),(1162,1153061708111732943),(1169,68726725369924),(1171,1148544913472209071),(1172,963877533245440151),(1174,1004422027338637506),(1175,136902687924377),(1176,1153060608600015004),(1177,1153061708312797359),(1178,860289794953273506),(1181,69823694262946899401441442),(1183,1148539963388158127),(1186,75264155603631956639121576),(1188,17046167607),(1191,140754468315284),(1194,8154442768665032343698),(1195,1744982),(1196,1612349146919657510),(1197,139101912670395),(1198,77077064627628292944658578),(1199,117110606168221),(1200,65893504672012992762839186),(1201,139099832082580),(1202,139103053717667),(1203,75264118629069118711857314),(1204,1148544913472151727),(1205,1053946229137195179),(1206,56630553681970),(1209,100065759666233),(1210,1121513418693992617),(1212,1794210),(1213,210023768047743),(1214,103366442328217),(1215,140203773452446),(1216,1148519072331587750),(1218,92370051023005),(1220,104465886994601),(1221,1148547112495603902),(1222,127006345191593),(1223,1761442),(1224,1148544913002389663),(1225,131407411994782),(1227,140201558532279),(1228,860287595661549730),(1230,1144019320927740062),(1231,102815747006615),(1232,139651869827258),(1235,1720503715952058430),(1237,228705331503177),(1239,16913350765),(1241,140201558532283),(1243,1761493),(1246,14698168466),(1247,103365435662484),(1250,71939609590682877617750162),(1251,1144052860529082551),(1252,100616321048724),(1253,9187433415193459392658),(1255,100616656683156),(1257,130304745865389),(1260,128658296529007),(1261,92369178271801),(1262,1004420377399976102),(1263,229260523446379),(1266,8486331036854419472407),(1268,103366442459305),(1270,229260389007419),(1272,139654017630367),(1275,954852741670437013),(1276,126458200129607),(1282,9372081033454177394871),(1283,7969853728537095381128),(1284,9298230999066229555356),(1291,1121523864993865881),(1293,116558635663509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b40af811d0765 0x1d5c1dd80e91212 0x20b41568438823b 0x98645a81da82bf) (w 0x2362132c8190605 0x2d401080ef0306 0x12c028847710c6 0x1df44f481dd0192)) (q (w 0x2362147c2510426 0x22d4028829b92c2 0x9440ed81dd0b62 0xfc1ca86808567) (w 0x168c128821503ba 0x85412885650c2e 0xb2e019868c8573 0x236411c82790169))) (q (q (w 0xf5c05a42d184a2 0x97427a40cf819e 0x117c24180cf046a 0x60c362874b0636) (w 0x2415c88b504ee 0xb440cb801d0226 0x76c2b28079008e 0x94410a81dd009a)) (q (w 0x1ab2067c5070d5a 0x94414d42778a0e 0xcf414682348537 0x224c45a42d1816a) (w 0x120c15c84ee85b3 0x60c362831b08be 0x33c13b82d10042 0x240cb801d0a0e)))) (q (q (q (w 0x1e4026829b0226 0x77402381db0aca 0x13a2067c251042a 0x7406784e7068e) (w 0x134023829b032e 0x15940ed81dd00f2 0x1b2a067c251042a 0x7406180d70226)) (q (w 0xd1c4aa819b02c6 0x35e12884e709d2 0x253a13bc0171175 0x20e400e8863006e) (w 0x13a41a3800304ee 0x5b201bc25109ce 0x35c00a82b987c6 0xde12884e9006e))) (q (q (w 0x65c13b80530d95 0x92a06bc0c30226 0x255406b8163032e 0x141c06782510572) (w 0xdfc14d40d7806e 0x35c2c080170336 0x2334462839c832f 0xdf41bf843710ce)) (q (w 0x267401288cb0702 0x13042618193051a 0x8e4077820b06e6 0x7741bf88cc8497) (w 0x236411c80ef0496 0x35c2c0850704a2 0x6cc0b5424b806e 0x44c45a84770306))))) (q (q (q (q (w 0xef40ed80c90022 0x33c12884c3097e 0x1b12064c037032a 0x45440486cb00a2) (w 0xafa089c2510366 0x5ae362847700a2 0x1a6419c81550609 0x13043a6882d0d5a)) (q (w 0xdfc14783810566 0x141c067816b06fa 0xc1a0aac0370b02 0xa3c00782b30982) (w 0x33c1a2834106fe 0x5fc365416b806e 0x5ac00e847f00a2 0x92c064811302aa))) (q (q (w 0x65c06b858104a2 0x119401283248193 0x3bc00c8289051a 0x8e40c9829b000e) (w 0x68c45a812711b2 0x16b4415411384a2 0x5ae4bd81558c2e 0x60e344889b0c99)) (q (w 0xaa4172816b0c81 0x52421b8009070e 0x8e419e845b02fe 0x7844e58a1b0512) (w 0xdcc26084c30226 0x33c12882130416 0x1e406b85810a0e 0x1a7a089c0370192)))) (q (q (q (w 0x1a020a4c62b0306 0x5cc32b416b88fa 0x1f8c3aa416b82d6 0x5240b5864b0d26) (w 0x46416c83870293 0xab421a814882d7 0x4640b584bf070e 0x7ac279414984ba)) (q (w 0x1a1c3a7840282d7 0xfec1b5836d02d6 0x9e43ec8387055a 0x22d412e80090292) (w 0x8d422d817f08ba 0x14c50d82890472 0x44c0ed81dd007e 0x160423380c900f2))) (q (q (w 0x141c067825101ae 0x141c0564079806e 0x82c0ee4037806e 0x5c1f686b8815b) (w 0xc12886cb0036 0x189201bc03700f2 0xe401b40c9856e 0xde03c838300f2)) (q (w 0x140a06bc10901b5 0x36e115850106d2 0x42627781ad09e5 0xa0414186cf004d) (w 0x52645884f28227 0x73428b830f0799 0x424062416b8396 0x5ce1048156818b)))))) (q (q (q (q (q (w 0x4144d787d50d55 0x19343c9862a8307 0xdf41e441938cbe 0x56c21e4195873a) (w 0x68c240415b886a 0x6b60d18126832f 0x10da0e6c93b004d 0x8e20f5c1430d4e)) (q (w 0x3cc4b3424b82fe 0x9de10588a50042 0x16b42d1839504e1 0x9e61fc802684e3) (w 0x8e411980ef0519 0x18bc3db826a851b 0x84c28485ef10f6 0x56a147c4ed006e))) (q (q (w 0x1a644498495074e 0x1a8411e81db0962 0x18243c1821309ae 0x56e15b83930b46) (w 0x198a129c9d304a5 0xa6e3d7859f103a 0x22a40de822d0875 0x23ac07981250516)) (q (w 0x111439a898d027e 0xdc0b2413f84aa 0x8b6105873882cb 0x13c047416582ca) (w 0x22156c3c1042a 0xdf450d42b3870e 0xecc1af84648573 0xfdc24d89150986)))) (q (q (q (w 0xa340778859004e 0x263a077c2330472 0x3be10580ef02fe 0x77445a82b90471) (w 0xc92077c0ef03b6 0x8e623084650676 0x6f415cc387070a 0x3bc012817d0466)) (q (w 0xafe24b881081df 0xb66230836308c5 0xba60e487bf1035 0x1944346805b0291) (w 0x1d1c08e42f38c5e 0x55e10781571212 0x20c04280290089 0x11628484ca8053))) (q (q (w 0x25f217bc441142d 0x1240044301842a 0xc1600a83ec8093 0xc26026820903b9) (w 0x1ca188c7410f41 0x99418183b30046 0x244c3c5802680e7 0x7b421a4265922a)) (q (w 0x326064862683db 0x19e4324867f0bfd 0x3dc27f43038cb6 0x97c17443138a02) (w 0xc861e2872e863b 0xa4616682910e79 0x36c30983650f49 0x12543f380f70262))))) (q (q (q (q (w 0xc3429b40f790ee 0x265c17087a48647 0x126c24e8026864f 0x263c0bd82b88663) (w 0x45c0ce81c682f7 0xe9c449419d837e 0x37a0dfc98f0de6 0x841ac40df842e)) (q (w 0x71e1b184a90c46 0x4ca19ac2df0869 0x274a099c1c70556 0x11fc0d284e90982) (w 0x2cc00a833b0266 0x55436141a586fe 0x10f40aac48302ca 0xe14088873905c6))) (q (q (w 0xc54029800903be 0x5b43e582590632 0x2cc21f84eb002a 0x69427284c106fe) (w 0x50c0aa819c834b 0xa1c03b802705ea 0xf7c1ed8019045a 0xc64004816d070a)) (q (w 0x2cc0d28133062a 0x1ad203bc01506fe 0x2403b81438426 0x4cc00c831900a6) (w 0xdfc0598015034a 0xbc407c889080ef 0x226c32740f9878a 0x1972099c68b0c5a)))) (q (q (q (w 0x1c0c325815585d2 0x4cc44882c5081a 0x8c1ad87ac8267 0x25ac08b81290266) (w 0x13340fc81d503d6 0x8b40c7816501f2 0x5b41c2800f0692 0x3e61bf80b3002a)) (q (w 0x4ce325884102a9 0x3c0b287870e05 0x541bf816d031e 0x25ac08b81290266) (w 0x63c0fc81d503d6 0x138442684c70992 0x5b41c280f90682 0x3e61bf80b3002a))) (q (q (w 0x5401083ff0f59 0x4a40fc813282ab 0xbb421b8703099a 0x4ce44884a9058a) (w 0x4cc01181d70f59 0x8b40c7816502aa 0xe1400380f90582 0xdfc059801502da)) (q (w 0x181c01187ac81f3 0x4a40b8402386f6 0x6bc0fc81d5022e 0x8c1a484e10ca2) (w 0x5540c7896b02ca 0xe14007810b045a 0x7407c8637087e 0x1c00a816d12c6))))))) (q (q (q (q (q (q (w 0xe1407a837f0166 0x8e1bf805300ee 0x130c08883070351 0x7841a283410982) (w 0x8c27484eb03ba 0x2cc1c28963003a 0x26f41bf8053001e 0x6414487ca8047)) (q (w 0x8c0a189bc80ef 0xe341bf807700a6 0xdfc12a80b28047 0x1944206859080a7) (w 0x198c00a86ad0d42 0x1de00a837f02da 0x3d600a816d02ad 0x268417182371389))) (q (q (w 0x5140fa81f100d2 0x5b41c5838d0012 0x3d410780b3002a 0xdfc011805300ee) (w 0x30c09180088047 0x95c1bf838b071a 0x18ba011c0230da2 0x12fc1294053820a)) (q (w 0x1ea2034c257098a 0x30e22080778a12 0x3d61e082171125 0x263a07cc37f0165) (w 0x48e107806d0ed6 0x1414099c2250d59 0xecc21880d1140e 0x23c048804d01d6)))) (q (q (q (w 0x4c26681230ca2 0x1a041dd82b705ee 0x1362c6867306fa 0x1e6c35580790cc5) (w 0x185c30a857113be 0x1ab44a481fb09e2 0x120c4bf89930d42 0x15431e83890ca2)) (q (w 0x1aac4d7892280f3 0x198a047c6a10a0e 0x7ec0f3894905d2 0x103404781290ca2) (w 0x77c06a86cd0d42 0x18d408881150256 0x1ac1d78079087a 0x132c33982b7009a))) (q (q (w 0xe2409183bb0b1a 0xdf4340898f070a 0x13610a82f70c7a 0x170c34e83930d01) (w 0x183407385a30b5a 0x4c26b80330c12 0x13434682550a62 0x1aac33182430d56)) (q (w 0x1ae00a86950a0e 0xf0434082d50e41 0x1aac331806b0786 0x31c1ca406b8a0e) (w 0x1aac047c70d00f3 0x91c2aa40918d02 0xf3c26b832b013e 0x168c2b48609079a))))) (q (q (q (q (w 0x344a240c78b3e 0x31c1c982b10d3a 0x17c16280fb06da 0x20ec202840300aa) (w 0x16fc1d18179110a 0x1ec34080910b56 0x13434a86ab0d1a 0x954009400d8ca2)) (q (w 0x16ca02fc0f5055a 0x17a048c4d7047a 0x13434683a300aa 0x3404886090b5a) (w 0x1ac019821b0d56 0x1a54026868d0a0e 0x134165405f802a 0x32035c0150d2a))) (q (q (w 0x13441c8826b033e 0x544258681099e 0x3610a806b00be 0x73409883610de9) (w 0x1f9c07b831304fa 0x1a02048c49510ee 0x1a8420680e70efe 0x208c00986730122)) (q (w 0xcc026805f01be 0x13400a86950d1a 0x7242d185b8818f 0x33c33181690d62) (w 0x194404886a10ebe 0x119c273823d00d6 0x37c00a8695018e 0x13402f800d0d56)))) (q (q (q (w 0x1a84206853a801b 0xadc006813280bf 0x212c34084cf0ce6 0x123c011406b8ca2) (w 0x85403540238d2a 0x1a34019802280d7 0x198a011c06b009a 0x1824380816d048a)) (q (w 0x168c34a87070b7e 0xe4c019859f0e1a 0xadc026868d0d5a 0x133c33988290d02) (w 0x8c355806b041e 0xcc0734023801a 0x3d41bf80130d2a 0x13612a804d0d1a))) (q (q (w 0x134340825504d5 0x2463d0866280d7 0x167c38386ad019e 0x8c284800d00d6) (w 0xfac41c400d801a 0xf0c3af402389d2 0x31e019869480d7 0x185407f80b313da)) (q (w 0x141c20586ad0f42 0x1a64067806b0cc6 0x1ae35583c3001a 0xbe44bd87c70db1) (w 0x7ec35686990ca2 0x198c0ab86510392 0x18f43e680cf0a0e 0x1aac035868d0dae)))))) (q (q (q (q (q (w 0xf0c022406b801a 0x1ac10a84ed09a2 0x1c74352806a819f 0x346006815d0ade) (w 0x1a34036820d0239 0x5434a80d10066 0x112019c0cf0d5a 0x83c1e1817304f6)) (q (w 0x1a3407c80c6808b 0x1ac268800d008a 0x8414640458066 0xc0402388b505a2) (w 0x17a411e81dd03b6 0x34019821501f2 0x31e022806b0d5a 0xa4c1aa8103109d))) (q (q (w 0x9d43e48743052a 0x183c2e587c30a4e 0x4bc0fd84d70c12 0x22d44ae40cf8816) (w 0x7740ed80d1808e 0x6419480cf047a 0xc0406840cf802a 0x33c12688d103ba)) (q (w 0x18f40068699042a 0x5402286510066 0x1242067c06b018e 0x147429c85e102d6) (w 0x15a43fe874306aa 0x182430187c30a66 0x102c00a869509da 0x8f42a981da81a3)))) (q (q (q (w 0x4bc10a80d109ae 0x9a412e80c70066 0x11432880cf04ce 0x18f4006869900d6) (w 0x50c0044033925e 0x13340318448808b 0xcc00683c1041e 0x1ae02789c880c7)) (q (w 0x31e00980d301cd 0x31c1c183810089 0x1160318033009e 0x1122031c73d0d19) (w 0xbe2063c033001a 0xa8c01740cf938e 0x1d6c30a82c90492 0x269c32c82d311f6))) (q (q (w 0x1ab434c86a113b2 0x11c12582b2805f 0x15ec1e781dd012a 0x1d6430a823d0cc6) (w 0x1944017897b0bd2 0x33c3a9868d138e 0xcc3398699042a 0x11405986950d56)) (q (w 0x3a2017c6ad001a 0x56c06340478026 0xcc339802f0d56 0x26aa017c0450d02) (w 0x1ec017868d011e 0x1aac01986730d32 0xbe00680450d02 0x1a04355807b00f1))))) (q (q (q (q (w 0x1d5a03cc70d008a 0x1e42d58063005e 0x3401986730d32 0xcc2838638805f) (w 0x19ca017c02f001a 0x11434080330342 0x24a031c02f0d5a 0x16b401f85c10ed2)) (q (w 0x1a34166873d0ea2 0x19cc34c8013008e 0x3402286810066 0x4e0318651041e) (w 0x22414d828f0d19 0x19cc01786ad0026 0x3402286810066 0xeec36a868c8027))) (q (q (w 0x19cc02286810026 0x3600686990066 0x4f401384970ee9 0xbe17986ac8027) (w 0xce1c183810011 0x1a1432d82eb0c4d 0x18bc35882ea808b 0x18ba023c6ab0cc6)) (q (w 0x4c40464063801a 0x5ea03cc0250042 0x2264d0828b037a 0x23616b83b90765) (w 0x2e203ac00300e9 0xc05a40938006 0xe00180b68173 0x22002c0050169)))) (q (q (q (w 0xe4004403d807a 0x2ae05580088073 0x22053c0a70011 0x125422f40098096) (w 0x2d607886748097 0x140205bc975027d 0x1d3403940c78a0e 0x1c9c007843f05b6)) (q (w 0x3841b840cf876e 0x1cfc39e40238046 0x34e079807481a3 0x82c0a281f10dfa) (w 0x3da070c03301bf 0x3b400240e78d22 0x3b405c40058076 0x72c0724005800a))) (q (q (w 0x3961fb82788077 0x41410582290809 0x3ae104856481d3 0x2132078c12f0639) (w 0x261446a40f58892 0xe62ca88c70072 0x39207bc0cb0009 0x3fe27f850104fa)) (q (w 0x2b208ec36f0805 0x14244264123847a 0x1ab407e80c48257 0x18bc26b84d30322) (w 0x168c38385bf0c12 0x1a041c9859f0e1a 0x135c01f8122818b 0x168c38e83950247)))))))) (q (q (q (q (q (q (q (w 0x19ac07486248267 0x31415b868081d3 0xed41db83bb01d2 0x1aac08287d4818b) (w 0x191a074c9af00c6 0x141c190413d8f66 0x39422487a50066 0xc4c499802706ca)) (q (w 0x1bf209fc6190a0e 0x241c09388f500ea 0x82c39783bd00d2 0x394189813f087e) (w 0x120c30c85071266 0xeb43d5406981d2 0x1a64148868c827f 0x1a5c09f81290ce6))) (q (q (w 0x39403488db0882 0x3a428389330c32 0x1a6356800d0906 0x4c4283803701b5) (w 0x1ab428383130c32 0x4fe03480e90906 0x3941d58635131d 0x120c3568619027e)) (q (w 0x169c135413f81d2 0x19cc34b86f90b9e 0x84c0b381190d02 0x4fc008844906fa) (w 0x186407281b10372 0x3a424186ad018e 0x18f407886508023 0x4422285df0d32)))) (q (q (q (w 0x141c07f866300d2 0x1a5c35680e90906 0x3a428387cd027e 0xdc11540118d5a) (w 0x440988069018e 0x3a428383130c32 0x17a008c6ad0906 0x276421f8673056e)) (q (w 0x108a02fc0110d02 0x1a62e4870d028e 0x80403485870c21 0x19441058711047a) (w 0xadc22080630c7a 0x12b44ec843f0ce6 0x3a401b86630392 0x17e008868100be))) (q (q (w 0x70c13681011069 0x3a61be805e80d3 0x1a62e0861700d1 0x7bc08d872d02a5) (w 0x78c213813500d2 0x7c2b0805700aa 0x804082878d00b2 0x18f421f86730016)) (q (w 0x122403189d90882 0x7e00886a10916 0x15442e181010051 0x14d42a0801f0ace) (w 0x3a4346878d00b2 0x1224245805f0722 0x110431e82010016 0x4144ec843f0ce6))))) (q (q (q (q (w 0x7e00886a100c6 0x7c328889b12ad 0x46008806300be 0x142444d884d0ca1) (w 0x18c00883b50d1a 0x443e984ed09a2 0x23e200fc4d109da 0x10d434684d1135e)) (q (w 0x31400889d90906 0xa627680110e9a 0x1a8420684d10d75 0x33c02bc673056e) (w 0x7c340800d13b2 0x26bc47783a2803f 0x7c346805b09a2 0x7e03180290ca2))) (q (q (w 0x18c01b83110cc5 0x3c2014c01f0d56 0xea421d86990826 0x194431e81b90262) (w 0x84c331828501b6 0x13240fc8037109a 0x18640638313098e 0x7f402340598a0e)) (q (w 0x1640c1405b8ca2 0xa435684830d42 0x18a008c0630022 0x44c4c640598f6a) (w 0x82c06f803880bf 0x41410080828073 0x31e224871880d3 0xac420182fd0741)))) (q (q (q (w 0xbe401740db8726 0x19443c9868c805f 0x22442e40e98c5e 0x4a4430408991fa) (w 0x1f0c05680ef0ffa 0x185c328823d0d42 0x13bc2e9835d0fb6 0x198c34c863d001a)) (q (w 0x40635586ad0eb2 0x82c19987e113c9 0x1aac006868d005e 0x1b32017c6810166) (w 0x19c41058907116a 0xbc077823d049e 0x198c08084830052 0x1ab400686ab0eb2))) (q (q (w 0x170c1e180da8053 0x186c31785a30b5a 0x25ec328889b0c2e 0xbe35686810d1a) (w 0xbc014c43f0051 0xbc014812a805f 0x18bc3a0897a8053 0xa41db87cd0e5e)) (q (w 0x7ca014c6ad0a12 0x1792017c8af0f8a 0x40620880db839e 0x61e680010741) (w 0x241408dc1210065 0x29e053801c8257 0x7209ac01b1089 0x5dc05580a30636)))))) (q (q (q (q (q (w 0x141c35440ab82fe 0x4fe13f880d0a06 0x49a0a1c0a3047d 0x19b20a3c03f137e) (w 0x58415b80c9027a 0x2262064c3c70432 0x51c06481f7040e 0xe5401f889f03ba)) (q (w 0x1c3411981770726 0x12cc2f8853f0be6 0x19ea064c7ff131e 0x8d404a80c9079e) (w 0xd0c25985f30af6 0x4fc0a18163067e 0x5436285030a0e 0x74076880d1002))) (q (q (w 0x8cc0bb82350146 0xd445240a384fe 0x134a01cc20b0072 0x110c00940c98bd6) (w 0x132c1db84488027 0x15d434640ed8992 0x34c0f8413d80c6 0xb343a840d383ea)) (q (w 0x50e2058698827f 0x11820a3c1930d11 0xefc1ce415384c2 0x17602e850e82ab) (w 0x19420abc9db0979 0x56e317868d0f72 0xcc1be814502bd 0x58e08881de82c3)))) (q (q (q (w 0x59613d84990e75 0x7820b3c121139d 0x25940194169835a 0x5b64f8828a82d7) (w 0x5c61be88f113f1 0x2600482771251 0x60e0b6849b132d 0x80403480650109)) (q (w 0x840984065820a 0x3144e34069804a 0xe63f08038810b 0x1092062c54b0a71) (w 0x1942098c4b50dce 0x314032419383fe 0x1c8a032c00b01ba 0x198c13d873b01ee))) (q (q (w 0x2b611e8243015a 0x1e5a062c0cd0009 0x243423140f784f6 0x96c385849b0332) (w 0x77c06a82ef1412 0x52a0ccc0150f32 0xcec0cb419d8222 0x217427d846508c2)) (q (w 0xa9a0cbc8b5033a 0x242c391814b000a 0x77c0cc80d504f6 0x35600a81970f32) (w 0x42613781090d79 0xe4c1ca82b501c5 0x16ac2d6870d0c2e 0x18944b6862681c7))))) (q (q (q (q (w 0x25b40588698832f 0xadc11286ad0a0e 0xbac35581c90ce6 0x1da058c1fd04be) (w 0xa203bc44509a2 0x1de03b84d10722 0x191a0ccc2c30c2d 0x6d4202419f8eaa)) (q (w 0x1c342d185bf0c12 0x664356819f0f5e 0x2fc04f407780ee 0x1344042402b8056) (w 0x1b5434c408580ee 0x38c1d1409f8ce6 0x13cc12e872300aa 0x2cc34a80770d5a))) (q (q (w 0x18bc42a868d0722 0x214346809f125e 0x9c438e8122813f 0xe4403b86170c2a) (w 0x1fc08c8562817f 0x241c005875d0252 0x128c42e80d1027e 0x34031863d0d1a)) (q (w 0x13cc12e86730d32 0xe4404f8029017e 0x82c04286ad09a2 0xd4391400b80ee) (w 0x82c27980df04ba 0xdb411484028053 0xfec18f82dd06d6 0xbc0a2897900ce)))) (q (q (q (w 0x120c00f872310ba 0xa427984ef04ba 0x2c03b820b0d5a 0x185200fc0850722) (w 0x1dc00f86170266 0x2e268800b0186 0x183400fc5c300b1 0x54056402989ae)) (q (w 0x19e014800b005f 0x200403bc327131d 0x127c03b407f892a 0x1bc0724077932e) (w 0x8f4233815280df 0xae2042c4d709a6 0x26643f0811505c2 0x27e00a8435086e))) (q (q (w 0x10fc1db82db00e5 0xecc4cf804680e7 0x127c27c84a5022a 0x177c21a843903da) (w 0x19c00684d10016 0x1cc02b4047898e 0x2b6033800d001e 0x8e421b8115131d)) (q (w 0x2c00a80ad092a 0x11e02382df05c2 0x3c039869100ad 0x2b60058067001a) (w 0x10d4496809f1001 0x1cc1c88047066a 0x1254033800d001e 0xb5404240478016))))))) (q (q (q (q (q (q (w 0x1cc24a80470982 0x2c033800d001e 0x3c0398057015a 0x6fa005c067001a) (w 0x56a005c00b0426 0x2e006800b00ce 0x19c023c00d02b5 0x8f43a480ee80af)) (q (w 0x1824331811909ae 0x168c0e485eb0a46 0x25b43fa840b056e 0x2c34c805704d6) (w 0x19cc00680670ca2 0x4437d80c880e7 0x3bc11e87d6810b 0x16c0978105010a))) (q (q (w 0x1cc1db87270c7a 0x1a64328800d0c5e 0x1344033800b00ae 0xae2ab802a8017) (w 0x11844f883630949 0x14944ab405788c6 0x43c0e581e880b7 0xc5c2f180a680cf)) (q (w 0x5f40bb80ab004e 0x216062823a80e7 0x8243928a1b113d 0x29e065889e813f) (w 0x257a055c7b112ad 0xb62056c6c509c2 0x7ca05fc98f02fe 0x9ec184873b000a)))) (q (q (q (w 0x23f445240058412 0x124c22840c383ea 0x14bc08e846b0616 0x170c2f985d90bba) (w 0xf42062c40d0bf6 0x87c0e88517061e 0xa5412080c50bca 0x15ec2f8810501ba)) (q (w 0x5bc2fe85270be6 0xf42062c40d0bf2 0x15ec120821f0ef2 0x7442fc816f0be6) (w 0x32e01b86aa8193 0x376355800b0d01 0xe8c0964037806e 0x185c30d85ad0b86))) (q (q (w 0xdc2688a0481df 0x1a340a68404821f 0x20a43178105021e 0x134435680370a12) (w 0x9ec05740cb8196 0x21440240af8196 0x32c13d885d022a 0x33405a80b8810b)) (q (w 0x7dc15288050c42 0x32c13d80af010a 0xda042c0370066 0x267c39140af8066) (w 0x2bc07b817f0662 0xdfc065827b010a 0x15a41e74085806e 0x2d63da8626815f))))) (q (q (q (q (w 0x2e630f87b30c75 0xda065c37f0d29 0x214023403786fa 0x20f417d4037806e) (w 0x19440e488c904e6 0x192042c0370cc6 0x141c076406581fa 0x2445240cd8416)) (q (w 0xe7c02340098b2a 0x11e026839f01c2 0x2da026c39f06ad 0xfc21f859500be) (w 0x17042d1839504d6 0x194402c820b01be 0xdc3318681027a 0x11e1cf8047001a))) (q (q (w 0xdc33185c70089 0x1a32022c6ab0016 0x16fc02c4047808e 0x166340826b0e1a) (w 0xdf4023800d019e 0xc443174047808e 0x164202fc0370cc6 0x29419840b78286)) (q (w 0x198c1218028814b 0x212014c6ab006e 0x33e0c78085890a 0xdc0c785df0109) (w 0x58c06940858d5a 0x112400484cd0732 0x3402380850416 0x21601480230a0e)))) (q (q (q (w 0x185c2d6817102f1 0x141c01b86ad0122 0x11c01480850046 0x1fcc05c402986fa) (w 0x198c2b885ad028e 0x1a92042c651006e 0xdc35580850c12 0x141c06786ac810b)) (q (w 0xdf402380370046 0x3401488f10bbe 0x34478837d010a 0x352042c0470052) (w 0x1c8c03a89f10a0e 0x1e6402886cd0306 0x44408a814103be 0x82c397800901a6))) (q (q (w 0x23c41de837d010a 0x3402380370052 0x18342e180b48053 0x2c01b86630e42) (w 0x22401a40858d56 0x17bc06680c300e2 0x11c1058085006e 0xe2044c00d0052)) (q (w 0x243423240398166 0x494422805708ee 0x4ec4d0816d118e 0x3bc02a87130e46) (w 0x236c28386ad0122 0x3404280890072 0xdc02380290166 0x66404840398416)))))) (q (q (q (q (q (w 0x15e35680370d02 0x21626582650789 0x15c042850701b9 0xe41058029001a) (w 0x11400586d28073 0xa434040458d56 0x50c078863c80af 0x198c05880858d32)) (q (w 0x18aa044c651006e 0x22402b40b1832e 0xe432881c90162 0x3401480370cc6) (w 0x3405881fd008e 0x19440e480470052 0x15e01b86630072 0x1644071840b0af9))) (q (q (w 0x17bc43985070d5a 0x198c0fc86d30bbe 0x1143288695006e 0x2cc02b800d0072) (w 0x1ab2044c0470052 0x198c3288507016e 0x21432840b1806e 0x2c443980370cc6)) (q (w 0x15c0068039008a 0xa602380290112 0x1b8434b80110f91 0xa402386d90ae6) (w 0xdc33186510392 0xdc331825f0bbe 0x189a01cc63d0ca2 0x84c47885ef0606)))) (q (q (q (w 0xa402380370072 0x11647886808073 0x3cc1be80750011 0x10b409486fd10ba) (w 0x1ab404886170f86 0x82c0238697006e 0x25a004c0290022 0xf34086829f065a)) (q (w 0x96c0c38033079e 0x4640ef879900a2 0x172c2b48421083e 0xbc26c86090c06) (w 0x2428386ab135e 0x11434083bd0e5e 0xdc33180390416 0xbe02380290d2e))) (q (q (w 0x57201cc04701f1 0x198c0e484af0aee 0x19440238697006e 0x13bc35640458052) (w 0x185c02288730a0e 0x198c32881c90a66 0x440238697006e 0x1a54017800b0d56)) (q (w 0x186a022c0290072 0x141c3568091003e 0x2c355803711b6 0xa841a886be803f) (w 0x15ec1e783cd0136 0x13dc30a81d10baa 0xa2c35681a70122 0x34c12e80f3019a))))) (q (q (q (q (w 0xd408688fd10ba 0x114105801f0186 0xe4400586ab0022 0x198c01c8695005e) (w 0x11c0148697006e 0x7c0238698803f 0xbe02f86ac803f 0x33401740358a0e)) (q (w 0x11c01a872f078a 0x11c07a402f803e 0x240174035803e 0x11c34c80350a0e) (w 0x4bc37186a08013 0x724008825f0c7a 0x177c34c80370cc6 0xa402380090ca2))) (q (q (w 0xdc02689568013 0x344063868c805f 0x82c0318673020a 0x2c00f8681005e) (w 0x1a6400486ab008e 0x5434a4009808e 0x1a5c0b886ee8017 0x132c1e2868d0d32)) (q (w 0x11c00f82130a0e 0x2601480090022 0x16fc008c7b50c5d 0x2435589af0a3e) (w 0x1cf434c40098052 0x16b400f86730d1a 0xdc35688dd0c2e 0x2601480470012)))) (q (q (q (w 0x241be801f00b1 0x25c1e94009801a 0x1184039845e801b 0xa6004850c803f) (w 0x244b980a10ca5 0x103c2088086805f 0x39427e8806806b 0xe60048446806f)) (q (w 0x1aa2022c0090895 0x2432940478012 0x15e004850a809b 0x86202cc0090c7d) (w 0x242e2405f8012 0x1ce004888880c7 0x65203ac0090f9d 0x64c02340098012))) (q (q (w 0x21e2218112810b 0x1203fc06f00fd 0xf9434a4005802a 0x2261f38694802b) (w 0x24a04bc3cb0649 0xf2c00140938796 0x7e480801e8007 0x10aa04dc01b0d71)) (q (w 0x6e40b940a1805e 0x7ec02c40b19212 0x1ffa026c6b3009a 0x1664c780bf1366) (w 0xf42059c1c10a99 0x15ec25684550446 0xa7402e40b58bb2 0x1762ae85350746))))))))) (q (q (q (q (q (q (q (w 0x1f2c01980170609 0x262c18b822f126a 0x1254230804b06c2 0x25c09a89dc816f) (w 0xabc05b899700c2 0x2c073802900fe 0x12e24a84610096 0x9ec00f87250051)) (q (w 0x119c24a804b115a 0x9a030c9af003f 0x1bc42d89271322 0x34c01e81f480df) (w 0x1a3403e862e816f 0xe5401f85950412 0x17c429f85f30e1a 0x1a0425985fb0b86))) (q (q (w 0x1bc4c6800b0132 0x45a05cc03300fb 0x13ac2c081d512d6 0x7c44ee816b124e) (w 0x119c03e80b9028a 0x11c0378061003e 0xb1c3bc800c80c3 0x14fc08081d1105e)) (q (w 0x17cc2f888b70af6 0xa4a037c40d0966 0x3142c483a30166 0x73c064853f0a4e) (w 0x80c2f885fd03a2 0x21c31e84b3116e 0x11b4235806f0ce6 0x1a843468663081a)))) (q (q (q (w 0x9ec1a5804700ee 0x13b4030825d132e 0x7c21381e30016 0x7406c87ca803f) (w 0x117c4608175062e 0x229c4cb82d9131e 0x292030c0e50a0a 0x25c00c810b0006)) (q (w 0x27c003811508c6 0x7cc103819d0296 0x13ec45983d700e2 0x2c030849b0662) (w 0x18ba001c37d04ca 0x1544331863d00ca 0x17f429385fb0b86 0x21ba030c67302ae))) (q (q (w 0x3640168127021a 0x1d8c38a80bb002e 0xddc47487cb060a 0x17f41b588b70a4e) (w 0xb5c34084b30462 0x3c03089db06fa 0xe7c23381e30072 0x229c12e80470d2e)) (q (w 0x5e28289970696 0x263a016c2050c5d 0x59a030c8510242 0x9641be898f13ee) (w 0x119c001801700c2 0x1684339401781ca 0x1b41be808d0d02 0x14144cb801700c3))))) (q (q (q (q (w 0x11a00bc04701ca 0x10442b406180c2 0x18bc23584090e2a 0x14c016818d0d42) (w 0x170c293845305ce 0x17cc2fd85fd0e1a 0xdf434080470966 0x5c253834b00c2)) (q (w 0x5e07284670006 0xa64d7802904c9 0x5ea00bc01f002e 0x860108025093a) (w 0x7da012c141131d 0xa042828025075a 0xc8c22b40258162 0xa64131821d0482))) (q (q (w 0x149c0418151052e 0x17ec2fe85d90aa2 0x12f42e8846d0be6 0x1a64331863d020a) (w 0x7e402a86a10c5e 0x6dc4c081f711b2 0x11c01284830376 0x262401480210d2e)) (q (w 0x5c0d382810162 0x11a00bc01f0016 0x32012c62f0e62 0x2564331844f0202) (w 0x7d40f9812904f6 0xe841d182cf00aa 0x8242bd86e10a7e 0x942f985f90be2)))) (q (q (q (w 0x1a64235846d0966 0x7c00586a10d1a 0x672006c047002e 0x27240fa808b02b2) (w 0xe541d1803f00aa 0x17cc2f8870d0a7e 0x81c45a40178412 0x1c9450d81dd03c2)) (q (w 0x27200fc25111b2 0x4ac026402581b6 0x15c2744029805e 0x4ac09b80d2805b) (w 0x276a017c37d0066 0x76c028801d024a 0x7e443480eb03ba 0x1e9a020c0470052))) (q (q (w 0xb62026c697001a 0x1ab44cb804d0d8a 0x7c402a825d0292 0x46400c895703ea) (w 0x6c47a88b5008e 0x165402281c500d6 0xa4020804f03f2 0x6e15e81548033)) (q (w 0x1041f4804f0032 0x6601481f9005e 0x11c00c802f13b5 0x17a00cc1f90052) (w 0xa60ee81e10236 0x2600482a91189 0x2022017c207005d 0x217c13d88050366)))))) (q (q (q (q (q (w 0x84001404182ca 0x119411780968007 0x6e027801a8043 0x6a4026c6970f4d) (w 0x186074866280bf 0x53c0f2818b1029 0x143c03a81d30aba 0x22dc14e81190062)) (q (w 0x1a8420685ed0f4e 0xcc4ab810d0746 0x149c2f8853f0436 0x12f42f985c90bfa) (w 0x13ac023801908ce 0x17c436480608063 0x46402f4061897a 0x258c3ca804511ea))) (q (q (w 0x18402780330256 0x13ac23380470032 0x2da018c37d0062 0x5840a28045040e) (w 0x255c3748033000e 0x6425e85f10a7e 0xc4075837d008e 0x1140af86e88063)) (q (w 0x255c056812b0222 0x12f42f8853f0066 0x8c0238019136e 0x144004803109d6) (w 0x5ac018823f09d6 0x8e0b5802c8013 0xcc02d81390f39 0x20434540318886)))) (q (q (q (w 0x25405740458c5a 0x6ac02e405f846a 0xaec346845508a2 0x62c08f855f0b1e) (w 0x9744d980670696 0x107c36485d700be 0x119c2e4853f008a 0x116005803f0d2e)) (q (w 0x1e9c02284b90141 0x17ec2fe85510a4e 0x119c34b84bd0be6 0x53c018803f0f0a) (w 0x194417380190722 0xc60118009008e 0x11fc162834105fd 0x1d40d1839900b6))) (q (q (w 0x3c02380090032 0x1a44b440318062 0x76408b819b030a 0xcc0038145016e) (w 0xac41cc82e4800f 0xbc0078039083e 0x1a5c25e85f30b92 0x640188041000e)) (q (w 0x13ac2338009008e 0x1e0b5837d0046 0x18142d4400f8052 0x17c429f806309f6) (w 0xe744ab804d097a 0x6b423f88f5068a 0x6427484eb0136 0x78408c800d008e))))) (q (q (q (q (w 0x3c00381dd040e 0x11fa003c16b0046 0x13c00d84eb0136 0x1e004800702d6) (w 0x1c11f80510051 0x2c24a8020801f 0x6c10886988037 0x46410388b5035a)) (q (w 0x3c0f081dd0702 0x119c23b80510046 0x1c02384eb047e 0x28c1988220800f) (w 0x6e398862e801f 0x4c2003c16b000d 0x13ac1ce84670562 0x4641df80470032))) (q (q (w 0x24003804f03c2 0x1ac4331400782d6 0x8604886ac8013 0x6425b85f10e0e) (w 0x8e0038251008e 0x14c00c85f5008d 0x89c0c480348053 0xca432881c9116e)) (q (w 0x17c429f85f30ad6 0xa4c0818663097a 0x12f42fe8527052a 0x94400489b70d1a) (w 0x1c11e804710d2 0x56404540098032 0x7d414188f5020e 0x154055402f83e6)))) (q (q (q (w 0x240358209005e 0x964014804f0046 0x64023800704ae 0x260ff87f0800f) (w 0x1a0200cc2db0879 0x9440164023800e 0x7843de870a8053 0x8c00e81a312b6)) (q (w 0x760148289068e 0x15c00e825109cd 0x743638020803b 0x54498401d808e) (w 0x42200ac3710112 0x1e843c083cf0056 0x17cc2bd801504de 0x1c1c2e1834f0966))) (q (q (w 0x1a0425985f10bf6 0x7402b86ad000e 0x1ebc46f4015808e 0x17ec2e185f30e1a) (w 0x10c2a3859c803b 0xad43f6402186ea 0xec45185c30726 0x1c542f985fb0e1a)) (q (w 0x194404284bb081a 0xa600386810d42 0x94413d8005003d 0x72002c015000e) (w 0xc3c18680250b32 0x17c40068663016a 0x10342f3870d103e 0x1a04259800b0be6))))))) (q (q (q (q (q (w 0x1400380150d42 0x264093400d8052 0x444053824a803b 0x7e12882bf131e) (w 0x9c00f86c500b1 0xcc407f8037127e 0x7200fc2510146 0x2c0038013001e)) (q (w 0x3e12880150146 0x3c33687e500e5 0x5412880a30662 0x1bfc4248020801f) (w 0x14fc3d984031076 0x207c2d086990d1a 0x7740078651072a 0x170c1ca803f113e))) (q (q (w 0x17c42fd870d0a7e 0x168412884b30be6 0x162007c023001a 0x46434c821108ce) (w 0x1c341ca803f113e 0x3c00f84b30be6 0x8c00a800d04a2 0x212400086b6801f)) (q (w 0x1684331868d0392 0x7fc38683950af6 0x12cc2f985f10a7e 0x2409480188003) (w 0x168424a86630ce6 0x2a434c4009802a 0x1b2400080090cc6 0x5400584b30be2)))) (q (q (q (w 0x3400386810ca2 0x1cd40b44001801e 0x1194157803d0092 0x138423c86c50302) (w 0x1c24a804b0132 0x5403c80050016 0x1e002801501ce 0x6c20280fb002d)) (q (w 0x1c2fd85c30d1a 0x3400084b300f2 0x35a003c023002a 0x23d40d688b30126) (w 0x7740f08309040e 0x138426f84790d8a 0x1c132807f0006 0x17cc3868395007e))) (q (q (w 0x3400580230966 0x11c0008005002a 0x12cc04785f28003 0x600086aa8007) (w 0xf3c1d180bd0809 0xe0018680800b 0x17cc38e86a50001 0x221c07540078966)) (q (w 0xe03d80028013 0xcbc28d400b86fa 0x3042ac8191079a 0x134c1e7800509ae) (w 0x1c74003821b0d1a 0x170c29f85f30af6 0x12dc2f880cb0bf6 0x2c004812b0d66))))) (w 0x170c00880010006 0x2384b30bf6 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h44 h46 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1392 32),(R Z2433 u112 112),Z3868⟩,⟨(R Z550 u44 44),Z1578,(R (R Z2805 u114 114) u120 120),(R (R Z4119 u56 56) u120 120)⟩,⟨(R u48 Z752 48),Z1848,(R (R Z3259 u123 123) u125 125),(R u48 Z752 48)⟩,⟨(R Z1051 u69 69),(R u121 (R u105 Z2098 105) 121),Z3602,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z311 71),Z1439,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4017⟩,⟨(R Z602 u5 5),(R u1 Z1653 1),Z2850,(R (R Z4158 u56 56) u120 120)⟩,⟨(R u90 Z873 90),Z1892,Z3333,(R u90 Z873 90)⟩,⟨(R u70 Z1100 70),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3708,(R u70 Z1100 70)⟩⟩,⟨⟨Z434,(R u32 Z1484 32),Z2682,Z4046⟩,⟨(R u6 Z641 6),(R (R Z1743 u66 66) u114 114),Z3096,(R u6 Z641 6)⟩,⟨Z935,(R u70 Z1947 70),Z3412,Z935⟩,⟨(R u32 Z1168 32),Z2265,Z3760,(R u32 Z1168 32)⟩⟩,⟨⟨Z493,(R u32 Z1536 32),(R (R Z2748 u113 113) u125 125),Z4085⟩,⟨(R u7 Z697 7),Z1789,Z3199,(R u7 Z697 7)⟩,⟨Z991,(R u71 Z1999 71),Z3505,Z991⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2326 u125 125),Z3825,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u90 Z1404 90),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3876⟩,⟨Z557,(R Z1583 u96 96),Z2820,Z4126⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1852,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1060 6),(R u121 (R u105 Z2106 105) 121),Z3616,(R u6 Z1060 6)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1451 u61 61),Z2613,Z4022⟩,⟨Z616,(R u105 (R u65 Z1675 65) 105),(R Z2856 u120 120),(R (R Z4162 u56 56) u120 120)⟩,⟨Z898,Z1905,Z3341,Z898⟩,⟨(R u7 Z1118 7),Z2201,Z3716,(R u7 Z1118 7)⟩⟩,⟨⟨(R u90 Z453 90),(R u32 Z1497 32),(R (R Z2696 u114 114) u120 120),Z4066⟩,⟨(R u70 Z661 70),Z1749,(R (R Z3100 u122 122) u123 123),(R u70 Z661 70)⟩,⟨(R Z945 u67 67),Z1952,Z3424,(R Z945 u67 67)⟩,⟨(R u57 Z1229 57),(R Z2274 u112 112),Z3776,(R u57 Z1229 57)⟩⟩,⟨⟨Z506,(R u32 Z1540 32),(R u50 Z2758 50),Z4089⟩,⟨(R u71 Z720 71),Z1800,(R (R Z3207 u122 122) u125 125),(R u71 Z720 71)⟩,⟨Z999,(R u71 Z2004 71),Z3531,Z999⟩,⟨(R Z1344 u59 59),Z2372,Z3837,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u90 Z1415 90),(R u57 (R u50 Z2497 50) 57),Z3880⟩,⟨Z578,(R u32 Z1595 32),(R Z2830 u56 56),Z4130⟩,⟨(R u65 Z821 65),(R Z1874 u5 5),Z3318,(R u65 Z821 65)⟩,⟨(R u6 Z1077 6),Z2117,Z3651,(R u6 Z1077 6)⟩⟩,⟨⟨(R u1 Z382 1),Z1468,Z2626,Z4029⟩,⟨Z625,Z1693,Z3052,Z4166⟩,⟨Z913,(R u6 Z1918 6),Z3376,Z913⟩,⟨(R u71 Z1144 71),Z2214,Z3722,(R u71 Z1144 71)⟩⟩,⟨⟨(R u90 Z466 90),(R u90 Z1514 90),(R Z2721 u61 61),(R (R Z4073 u56 56) u120 120)⟩,⟨(R u70 Z670 70),Z1763,Z3158,(R u70 Z670 70)⟩,⟨Z957,(R u7 Z1971 7),Z3437,Z957⟩,⟨(R u57 Z1235 57),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3784,(R u57 Z1235 57)⟩⟩,⟨⟨Z519,Z1547,Z2762,Z4108⟩,⟨(R u71 Z727 71),Z1830,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z727 71)⟩,⟨Z1022,(R u48 Z2016 48),Z3575,Z1022⟩,⟨(R (R Z1370 u89 89) u123 123),Z2420,Z3858,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1426 u96 96),(R u57 Z2505 57),Z3884⟩,⟨Z593,(R (R u32 Z1613 32) u64 64),Z2845,(R (R Z4154 u56 56) u120 120)⟩,⟨Z845,Z1883,Z3323,Z845⟩,⟨(R u70 Z1091 70),(R u105 Z2147 105),Z3689,(R u70 Z1091 70)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z1479 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z4036⟩,⟨(R Z632 u69 69),(R u50 Z1710 50),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z632 u69 69)⟩,⟨Z928,(R u70 Z1938 70),Z3385,Z928⟩,⟨(R u71 Z1153 71),Z2258,Z3737,(R u71 Z1153 71)⟩⟩,⟨⟨Z481,(R u90 Z1526 90),Z2729,Z4078⟩,⟨(R u70 Z679 70),Z1778,(R (R (R Z3182 u46 46) u61 61) u64 64),(R u70 Z679 70)⟩,⟨Z980,(R u71 Z1991 71),Z3446,Z980⟩,⟨(R u90 Z1309 90),Z2311,Z3803,(R u90 Z1309 90)⟩⟩,⟨⟨(R Z526 u67 67),Z1572,Z2788,Z4113⟩,⟨Z735,Z1839,Z3245,Z735⟩,⟨Z1041,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3589,Z1041⟩,⟨Z1375,Z2427,Z3862,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1393 32),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3873⟩,⟨(R Z552 u44 44),Z1579,Z2806,Z4120⟩,⟨(R u48 (R u32 Z755 32) 48),Z1849,(R (R Z3260 u123 123) u125 125),(R u48 (R u32 Z755 32) 48)⟩,⟨(R Z1053 u69 69),(R u121 (R u105 Z2100 105) 121),Z3613,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z312 71),Z1445,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4018⟩,⟨Z609,(R u1 Z1659 1),(R Z2853 u120 120),Z4159⟩,⟨(R u90 Z876 90),Z1895,Z3335,(R u90 Z876 90)⟩,⟨(R u70 Z1102 70),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3710,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u32 Z1485 32),Z2683,Z4047⟩,⟨(R u6 Z644 6),(R (R Z1744 u66 66) u114 114),Z3097,(R u6 Z644 6)⟩,⟨Z937,(R u70 Z1949 70),Z3415,Z937⟩,⟨(R u32 Z1174 32),Z2269,Z3762,(R u32 Z1174 32)⟩⟩,⟨⟨(R Z495 u3 3),(R u32 Z1537 32),(R (R Z2751 u113 113) u125 125),(R (R Z4086 u56 56) u120 120)⟩,⟨(R u7 Z700 7),(R Z1794 u67 67),Z3200,(R u7 Z700 7)⟩,⟨Z992,(R u71 Z2000 71),Z3508,Z992⟩,⟨Z1322,Z2361,Z3830,Z1322⟩⟩⟩,⟨⟨⟨Z161,(R u90 Z1405 90),(R u57 (R u50 Z2490 50) 57),Z3877⟩,⟨Z574,(R Z1584 u96 96),Z2821,Z4127⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1860,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1069 6),(R u121 (R u105 Z2107 105) 121),Z3619,(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1453 u61 61),(R (R Z2615 u52 52) u59 59),Z4026⟩,⟨Z618,(R u65 Z1679 65),(R Z2857 u120 120),(R (R Z4163 u56 56) u120 120)⟩,⟨Z902,(R u6 Z1909 6),Z3372,Z902⟩,⟨(R u7 Z1126 7),(R u105 Z2207 105),Z3718,(R u7 Z1126 7)⟩⟩,⟨⟨(R u90 Z457 90),(R Z1506 u26 26),(R (R Z2699 u114 114) u120 120),Z4067⟩,⟨(R u70 Z664 70),Z1751,(R (R Z3101 u122 122) u123 123),(R u70 Z664 70)⟩,⟨(R Z947 u67 67),Z1958,Z3425,(R Z947 u67 67)⟩,⟨(R u57 Z1231 57),Z2276,Z3778,(R u57 Z1231 57)⟩⟩,⟨⟨Z507,(R u32 Z1541 32),(R u50 Z2759 50),Z4102⟩,⟨(R u71 Z721 71),(R (R Z1824 u44 44) u52 52),(R (R Z3209 u122 122) u125 125),(R u71 Z721 71)⟩,⟨Z1002,Z2005,Z3559,Z1002⟩,⟨(R Z1345 u59 59),Z2374,Z3840,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u90 Z1416 90),(R u57 Z2499 57),Z3881⟩,⟨Z579,(R (R u32 Z1609 32) u64 64),(R Z2831 u56 56),Z4131⟩,⟨(R u65 Z824 65),(R Z1875 u5 5),Z3319,(R u65 Z824 65)⟩,⟨Z1079,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3654,Z1079⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1476 u89 89) u125 125),Z2627,Z4031⟩,⟨(R Z627 u69 69),Z1698,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z627 u69 69)⟩,⟨Z916,(R u6 Z1921 6),Z3380,Z916⟩,⟨(R u71 Z1148 71),(R Z2221 u123 123),Z3724,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z469 u66 66),Z1516,(R Z2722 u61 61),Z4074⟩,⟨(R u70 Z673 70),(R Z1769 u3 3),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u70 Z673 70)⟩,⟨(R Z975 u52 52),(R u7 Z1974 7),Z3439,(R Z975 u52 52)⟩,⟨(R Z1237 u26 26),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3787,(R Z1237 u26 26)⟩⟩,⟨⟨(R Z521 u67 67),Z1549,(R u50 Z2770 50),(R (R Z4109 u56 56) u120 120)⟩,⟨(R u71 Z729 71),Z1833,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R u71 Z729 71)⟩,⟨Z1035,(R u48 Z2022 48),Z3577,Z1035⟩,⟨(R (R Z1371 u89 89) u123 123),Z2422,Z3859,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1428,(R u57 Z2506 57),Z3885⟩,⟨Z596,Z1640,Z2846,Z4155⟩,⟨(R u50 Z849 50),Z1884,Z3327,(R u50 Z849 50)⟩,⟨(R u70 Z1093 70),(R u105 Z2150 105),Z3690,(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1480 u89 89) u125 125),(R Z2645 u123 123),Z4038⟩,⟨Z633,(R Z1715 u2 2),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z633⟩,⟨Z929,(R u70 Z1941 70),Z3386,Z929⟩,⟨(R u71 Z1155 71),Z2259,Z3756,(R u71 Z1155 71)⟩⟩,⟨⟨Z484,(R Z1531 u96 96),Z2730,Z4079⟩,⟨Z682,Z1780,(R (R (R Z3183 u46 46) u58 58) u61 61),Z682⟩,⟨Z981,(R u71 Z1993 71),Z3467,Z981⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u105 Z2313 105),Z3806,(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩⟩,⟨⟨Z527,Z1573,(R (R Z2800 u114 114) u120 120),Z4114⟩,⟨Z739,Z1841,Z3246,Z739⟩,⟨Z1043,(R (R (R Z2062 u72 72) u112 112) u120 120),Z3591,Z1043⟩,⟨(R u32 Z1380 32),(R Z2429 u112 112),Z3863,(R u32 Z1380 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u32 Z1394 32),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3874⟩,⟨(R Z553 u44 44),(R Z1581 u96 96),Z2817,Z4121⟩,⟨(R u48 (R u32 Z758 32) 48),Z1850,(R (R Z3263 u123 123) u125 125),(R u48 (R u32 Z758 32) 48)⟩,⟨(R Z1054 u69 69),(R u121 (R u105 Z2102 105) 121),Z3614,(R Z1054 u69 69)⟩⟩,⟨⟨(R u71 Z313 71),Z1449,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4020⟩,⟨Z610,(R u65 Z1670 65),(R Z2854 u120 120),Z4160⟩,⟨(R u90 Z882 90),(R Z1900 u69 69),Z3337,(R u90 Z882 90)⟩,⟨(R u70 Z1103 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3712,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R Z446 u2 2) u26 26),Z1490,Z2693,Z4063⟩,⟨(R u6 Z647 6),Z1746,Z3098,(R u6 Z647 6)⟩,⟨Z939,(R u70 Z1950 70),Z3417,Z939⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R Z2271 u112 112),Z3763,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R Z500 u3 3),(R u32 Z1538 32),(R (R Z2752 u113 113) u125 125),Z4087⟩,⟨(R Z709 u47 47),(R Z1798 u67 67),(R (R Z3205 u122 122) u125 125),(R Z709 u47 47)⟩,⟨Z993,(R u71 Z2002 71),Z3512,Z993⟩,⟨Z1334,Z2363,Z3833,Z1334⟩⟩⟩,⟨⟨⟨Z187,Z1410,(R u57 (R u50 Z2493 50) 57),Z3878⟩,⟨Z575,(R Z1585 u96 96),Z2823,(R (R Z4128 u56 56) u120 120)⟩,⟨Z792,Z1866,(R (R (R Z3316 u96 96) u112 112) u120 120),Z792⟩,⟨(R u6 Z1073 6),(R u121 (R u105 Z2109 105) 121),Z3620,(R u6 Z1073 6)⟩⟩,⟨⟨(R u1 Z376 1),Z1457,(R (R Z2616 u52 52) u59 59),Z4027⟩,⟨Z619,(R u105 (R u65 Z1681 65) 105),(R u57 Z2927 57),(R (R Z4164 u56 56) u120 120)⟩,⟨Z905,(R u6 Z1912 6),Z3373,Z905⟩,⟨(R u7 Z1130 7),(R u105 Z2209 105),Z3719,(R u7 Z1130 7)⟩⟩,⟨⟨(R u90 Z459 90),(R u90 Z1512 90),Z2700,Z4071⟩,⟨(R u70 Z667 70),Z1754,(R (R Z3102 u122 122) u123 123),(R u70 Z667 70)⟩,⟨(R Z949 u67 67),(R u7 Z1965 7),Z3427,(R Z949 u67 67)⟩,⟨(R u57 Z1232 57),(R (R (R (R Z2297 u41 41) u46 46) u47 47) u61 61),Z3780,(R u57 Z1232 57)⟩⟩,⟨⟨Z510,(R u32 Z1543 32),(R u50 Z2760 50),Z4103⟩,⟨(R u71 Z723 71),Z1827,Z3211,(R u71 Z723 71)⟩,⟨Z1004,Z2011,Z3572,Z1004⟩,⟨(R Z1347 u59 59),(R Z2377 u112 112),Z3841,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u90 Z1417 90),(R u57 Z2502 57),Z3882⟩,⟨Z580,(R (R u32 Z1610 32) u64 64),Z2843,(R (R Z4136 u56 56) u120 120)⟩,⟨(R u65 Z830 65),Z1880,Z3320,(R u65 Z830 65)⟩,⟨(R u70 Z1086 70),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3663,(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1477 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z4033⟩,⟨(R Z628 u69 69),(R u50 Z1701 50),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z628 u69 69)⟩,⟨(R Z924 u3 3),(R u6 Z1924 6),Z3382,(R Z924 u3 3)⟩,⟨(R u71 Z1150 71),Z2252,Z3733,(R u71 Z1150 71)⟩⟩,⟨⟨Z474,Z1517,(R Z2725 u61 61),Z4075⟩,⟨(R u70 Z676 70),Z1775,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z676 70)⟩,⟨(R Z976 u52 52),(R u7 Z1977 7),Z3441,(R Z976 u52 52)⟩,⟨(R u90 Z1306 90),(R u105 Z2307 105),Z3789,(R u90 Z1306 90)⟩⟩,⟨⟨(R Z522 u67 67),Z1550,(R u50 Z2771 50),Z4111⟩,⟨(R u71 Z730 71),Z1834,(R (R (R Z3236 u47 47) u59 59) u64 64),(R u71 Z730 71)⟩,⟨Z1037,(R (R Z2034 u8 8) u56 56),Z3578,Z1037⟩,⟨(R (R Z1372 u89 89) u123 123),Z2424,Z3860,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1430,(R u50 Z2547 50),Z3886⟩,⟨Z599,(R u1 Z1644 1),Z2847,Z4156⟩,⟨(R u50 Z858 50),Z1886,Z3328,(R u50 Z858 50)⟩,⟨(R u70 Z1095 70),(R Z2169 u122 122),Z3696,(R u70 Z1095 70)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z1481,(R (R Z2646 u113 113) u123 123),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u6 Z635 6),Z1730,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u6 Z635 6)⟩,⟨Z931,(R u70 Z1944 70),Z3388,Z931⟩,⟨(R u71 Z1156 71),Z2263,Z3758,(R u71 Z1156 71)⟩⟩,⟨⟨Z487,Z1534,Z2736,Z4080⟩,⟨Z686,Z1784,(R (R (R Z3184 u46 46) u58 58) u64 64),Z686⟩,⟨Z986,(R u71 Z1994 71),Z3488,Z986⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u105 Z2315 105),Z3821,(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩⟩,⟨⟨Z528,Z1575,(R (R Z2801 u114 114) u120 120),Z4117⟩,⟨(R u48 Z746 48),Z1846,Z3247,(R u48 Z746 48)⟩,⟨Z1045,(R u121 (R u105 Z2093 105) 121),Z3593,Z1045⟩,⟨(R u32 Z1381 32),(R Z2430 u112 112),Z3864,(R u32 Z1381 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u90 Z1403 90),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3875⟩,⟨Z555,(R Z1582 u96 96),Z2819,Z4122⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1851,Z3291,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1057,(R u121 (R u105 Z2104 105) 121),Z3615,Z1057⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1450 u61 61),Z2594,Z4021⟩,⟨Z612,(R u65 Z1673 65),(R Z2855 u120 120),Z4161⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1901 u69 69),Z3339,(R (R Z894 u66 66) u114 114)⟩,⟨Z1110,(R u105 Z2198 105),Z3713,Z1110⟩⟩,⟨⟨(R u90 Z450 90),(R u32 Z1496 32),(R (R Z2695 u114 114) u120 120),Z4065⟩,⟨(R u6 Z650 6),Z1748,(R (R Z3099 u122 122) u123 123),(R u6 Z650 6)⟩,⟨Z942,(R u70 Z1951 70),Z3420,Z942⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R Z2272 u112 112),Z3775,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z503,(R u32 Z1539 32),Z2753,Z4088⟩,⟨(R u71 Z717 71),Z1799,(R (R Z3206 u122 122) u125 125),(R u71 Z717 71)⟩,⟨Z998,(R u71 Z2003 71),Z3514,Z998⟩,⟨Z1336,Z2365,Z3835,Z1336⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1411,(R u57 (R u50 Z2496 50) 57),Z3879⟩,⟨Z577,(R u32 Z1590 32),Z2824,Z4129⟩,⟨(R u1 Z795 1),Z1869,Z3317,(R u1 Z795 1)⟩,⟨(R u6 Z1074 6),(R u105 Z2112 105),Z3639,(R u6 Z1074 6)⟩⟩,⟨⟨(R u1 Z379 1),Z1462,(R (R Z2618 u52 52) u59 59),(R (R Z4028 u56 56) u120 120)⟩,⟨Z622,(R u105 (R u65 Z1684 65) 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4165⟩,⟨Z907,(R u6 Z1915 6),Z3375,Z907⟩,⟨(R u71 Z1139 71),(R u105 Z2211 105),Z3721,(R u71 Z1139 71)⟩⟩,⟨⟨(R u90 Z463 90),(R u90 Z1513 90),Z2703,Z4072⟩,⟨(R u70 Z668 70),Z1760,(R Z3103 u123 123),(R u70 Z668 70)⟩,⟨Z951,(R u7 Z1968 7),Z3432,Z951⟩,⟨(R u57 Z1234 57),(R (R (R (R Z2299 u41 41) u46 46) u47 47) u61 61),Z3782,(R u57 Z1234 57)⟩⟩,⟨⟨Z516,(R u32 Z1544 32),Z2761,Z4107⟩,⟨(R u71 Z726 71),Z1828,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R u71 Z726 71)⟩,⟨Z1013,(R u48 Z2013 48),Z3574,Z1013⟩,⟨Z1356,(R Z2381 u112 112),Z3854,Z1356⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1421,(R u57 Z2503 57),Z3883⟩,⟨Z590,(R (R u32 Z1612 32) u64 64),Z2844,Z4153⟩,⟨(R (R Z840 u89 89) u113 113),Z1881,Z3321,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1089 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3665,(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1478 u125 125),(R (R Z2642 u113 113) u123 123),Z4034⟩,⟨(R Z631 u69 69),(R u50 Z1707 50),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z631 u69 69)⟩,⟨Z926,(R u70 Z1935 70),Z3384,Z926⟩,⟨(R u71 Z1152 71),Z2257,Z3735,(R u71 Z1152 71)⟩⟩,⟨⟨Z478,(R u90 Z1525 90),(R Z2726 u61 61),Z4076⟩,⟨(R u70 Z677 70),Z1777,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u70 Z677 70)⟩,⟨(R Z977 u52 52),(R u71 Z1988 71),Z3443,(R Z977 u52 52)⟩,⟨(R u90 Z1307 90),(R u105 Z2309 105),Z3801,(R u90 Z1307 90)⟩⟩,⟨⟨(R Z524 u67 67),Z1571,Z2787,Z4112⟩,⟨(R u71 Z732 71),Z1835,(R (R (R Z3237 u47 47) u59 59) u61 61),(R u71 Z732 71)⟩,⟨Z1039,Z2038,Z3579,Z1039⟩,⟨(R (R Z1374 u89 89) u123 123),Z2425,Z3861,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1434,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4015⟩,⟨(R Z601 u5 5),(R u1 Z1647 1),Z2849,Z4157⟩,⟨(R (R Z866 u2 2) u26 26),Z1890,Z3331,(R (R Z866 u2 2) u26 26)⟩,⟨(R u70 Z1097 70),Z2170,Z3707,(R u70 Z1097 70)⟩⟩,⟨⟨Z421,(R u32 Z1483 32),Z2681,Z4045⟩,⟨(R u6 Z638 6),(R (R Z1742 u66 66) u114 114),Z3095,(R u6 Z638 6)⟩,⟨Z933,(R u70 Z1946 70),Z3390,Z933⟩,⟨Z1158,Z2264,Z3759,Z1158⟩⟩,⟨⟨Z490,(R u32 Z1535 32),(R (R Z2747 u113 113) u125 125),Z4084⟩,⟨(R u7 Z691 7),Z1786,Z3198,(R u7 Z691 7)⟩,⟨Z987,(R u71 Z1997 71),Z3495,Z987⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u105 Z2320 105),Z3823,(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩⟩,⟨⟨Z539,Z1576,(R (R Z2802 u114 114) u120 120),Z4118⟩,⟨(R u48 (R u32 Z749 32) 48),Z1847,(R (R Z3258 u123 123) u125 125),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1048,(R u121 (R u105 Z2096 105) 121),Z3596,Z1048⟩,⟨(R u32 Z1382 32),(R Z2431 u112 112),Z3866,(R u32 Z1382 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
