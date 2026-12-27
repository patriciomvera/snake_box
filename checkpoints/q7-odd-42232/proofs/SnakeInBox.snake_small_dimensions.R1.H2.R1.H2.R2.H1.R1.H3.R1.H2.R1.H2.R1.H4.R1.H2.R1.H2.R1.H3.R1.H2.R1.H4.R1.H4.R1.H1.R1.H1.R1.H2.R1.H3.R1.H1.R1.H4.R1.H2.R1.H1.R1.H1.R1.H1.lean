import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2457314 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 8523341871) (lf 1925227) (lf 136353669906516)) (node (lf 120409073868947) (lf 936859236700815496) (lf 1728691) (lf 120409073868947)) (node (lf 792726454291169416) (lf 14430150867) (lf 3244337) (lf 792726454291169416)) (node (lf 837768498751226002) (lf 1135028616763637916) (lf 3441021) (lf 837768498751226002))) (node (node (lf 1433759) (lf 6644359235) (lf 16980484331) (lf 138553901154406)) (node (lf 1302559) (lf 1053962173398221003) (lf 140754468831420) (lf 1302559)) (node (lf 1053937981860438178) (lf 121510599237781) (lf 3244363) (lf 1053937981860438178)) (node (lf 8120639541) (lf 140202699612375) (lf 119858042454056) (lf 8120639541))) (node (node (lf 3556941843) (lf 117111478853827) (lf 16040943823) (lf 3556941843)) (node (lf 11476967587) (lf 7449747535) (lf 17249067261) (lf 11476967587)) (node (lf 4228259887) (lf 999917878962077846) (lf 3375457) (lf 4228259887)) (node (lf 105016045559963) (lf 1859683) (lf 139650057355316) (lf 105016045559963))) (node (node (lf 14362534034) (lf 127008023109831) (lf 16040960209) (lf 14362534034)) (node (lf 98967590600869) (lf 1712209) (lf 3178765) (lf 98967590600869)) (node (lf 1369121227842879528) (lf 121510733373595) (lf 3424627) (lf 1369121227842879528)) (node (lf 8389107765) (lf 7449927751) (lf 128655343566906) (lf 8389107765)))) (node (node (node (lf 13020446866) (lf 140200551866543) (lf 130307900137643) (lf 126458199326806)) (node (lf 1286173) (lf 1663051) (lf 141303956054201) (lf 1286173)) (node (lf 58827831877675) (lf 14698602707) (lf 3506485) (lf 58827831877675)) (node (lf 11363446580124630417428) (lf 8523604059) (lf 3359103) (lf 11363446580124630417428))) (node (node (lf 1543675923) (lf 14161584323) (lf 139104127639725) (lf 139653681234026)) (node (lf 6375858207) (lf 14832738507) (lf 69826438225983) (lf 6375858207)) (node (lf 11879686315) (lf 972894631594852500) (lf 3375445) (lf 11879686315)) (node (lf 466985) (lf 140202699579599) (lf 138549740404776) (lf 466985))) (node (node (lf 46732801187861) (lf 1630279) (lf 16040911023) (lf 46732801187861)) (node (lf 12013854883) (lf 7449862223) (lf 3162371) (lf 12013854883)) (node (lf 11879702699) (lf 136903762043081) (lf 3514795) (lf 11879702699)) (node (lf 855787295844155546) (lf 811043) (lf 1753174) (lf 855787295844155546))) (node (node (lf 153935386148872) (lf 1646665) (lf 140753462198480) (lf 153935386148872)) (node (lf 95668787273890) (lf 14027448521) (lf 3211535) (lf 95668787273890)) (node (lf 97318457409704) (lf 990912328639266970) (lf 3252619) (lf 97318457409704)) (node (lf 103916399665325) (lf 130857387704486) (lf 116561655005256) (lf 103916399665325)))) (node (node (node (lf 1638537) (lf 139650796044446) (lf 1071986469458690218) (lf 139652339056726)) (node (lf 12684861595) (lf 12175328513094859710530) (lf 2072701) (lf 12684861595)) (node (lf 129204361732267) (lf 14698569875) (lf 3522875) (lf 129204361732267)) (node (lf 103915996881045) (lf 8523604047) (lf 3506559) (lf 103915996881045))) (node (node (lf 3422773267) (lf 14161633475) (lf 1957999) (lf 3422773267)) (node (lf 12819095703) (lf 15906513101) (lf 1720444884026638398) (lf 12819095703)) (node (lf 11879686309) (lf 1540282755446358086) (lf 3539285) (lf 11879686309)) (node (lf 12416614568) (lf 1144036915530088606) (lf 109963242962996) (lf 12416614568))) (node (node (lf 117110136348821) (lf 12027736546106405347394) (lf 131407411994831) (lf 117110136348821)) (node (lf 3557072931) (lf 16040730831) (lf 3227907) (lf 3557072931)) (node (lf 11745452199) (lf 136354006221000) (lf 3359083) (lf 11745452199)) (node (lf 4094124085) (lf 15504007331) (lf 2031736) (lf 4094124085))) (node (node (lf 50031738707987) (lf 110514274869385) (lf 140753461969072) (lf 50031738707987)) (node (lf 101716168335525) (lf 5839167571) (lf 3162391) (lf 101716168335525)) (node (lf 3557187603) (lf 121510733455517) (lf 3449251) (lf 3557187603)) (node (lf 139100906021021) (lf 991335) (lf 128656283091016) (lf 139100906021021)))) (node (node (node (lf 1679517) (lf 175926021685296) (lf 1941613) (lf 138553095848026)) (node (lf 14832378013) (lf 129207314800843) (lf 208915598770236) (lf 14832378013)) (node (lf 102816082649251) (lf 186922681647124) (lf 3522881) (lf 102816082649251)) (node (lf 846776247694688404) (lf 69825364451359) (lf 102265856147496) (lf 846776247694688404))) (node (node (lf 10403111059) (lf 46734412128323) (lf 69826438291503) (lf 10403111059)) (node (lf 1319068) (lf 8707854109071898132676) (lf 140754603065534) (lf 1319068)) (node (lf 15906218149) (lf 122609976533143) (lf 3490135) (lf 15906218149)) (node (lf 34638576115739) (lf 2883678) (lf 126455917625396) (lf 34638576115739))) (node (node (lf 1237015) (lf 127007486189767) (lf 140203773452495) (lf 1237015)) (node (lf 99517413499043) (lf 14966972615) (lf 3514795) (lf 99517413499043)) (node (lf 16040452263) (lf 1558297154224275482) (lf 3309935) (lf 16040452263)) (node (lf 68723570860085) (lf 7315677253) (lf 116560715481146) (lf 68723570860085))) (node (node (lf 120409073885339) (lf 114912455598217) (lf 679987) (lf 120409073885339)) (node (lf 97318121808009) (lf 6107619411) (lf 3244315) (lf 97318121808009)) (node (lf 12148170915) (lf 139103053717661) (lf 3219847) (lf 12148170915)) (node (lf 1135011022429847708) (lf 991305) (lf 117661971955796) (lf 1135011022429847708))))) (node (node (node (node (lf 1335443) (lf 8523341855) (lf 13355938164705535475786) (lf 138552693194836)) (node (lf 837756402579759250) (lf 972888033719779464) (lf 15168323762) (lf 837756402579759250)) (node (lf 828759099802173576) (lf 14698586323) (lf 3375413) (lf 828759099802173576)) (node (lf 1482805) (lf 1135028616360984732) (lf 3473789) (lf 1482805))) (node (node (lf 1695903) (lf 6644392003) (lf 15906726093) (lf 139653412798566)) (node (lf 2080595991) (lf 5436448843) (lf 140754468700348) (lf 2080595991)) (node (lf 1053944579064422562) (lf 121510330671253) (lf 3178833) (lf 1053944579064422562)) (node (lf 3825639465) (lf 122610245099679) (lf 126455112319016) (lf 3825639465))) (node (node (lf 46732801122323) (lf 117111747322053) (lf 16040943791) (lf 46732801122323)) (node (lf 12013838499) (lf 5302214727) (lf 17249067257) (lf 12013838499)) (node (lf 7449485359) (lf 999917328870719638) (lf 3408225) (lf 7449485359)) (node (lf 105015911211163) (lf 843875) (lf 1523770) (lf 105015911211163))) (node (node (lf 14362591383) (lf 963883583378350274) (lf 16040960177) (lf 14362591383)) (node (lf 127004935774371) (lf 5436465225) (lf 3195149) (lf 127004935774371)) (node (lf 11879702701) (lf 999920078253867210) (lf 3473779) (lf 11879702701)) (node (lf 8389107757) (lf 61029808365639) (lf 136351925076026) (lf 8389107757)))) (node (node (node (lf 4899282953) (lf 140200551866527) (lf 131407411765419) (lf 128657222615126)) (node (lf 1946378261) (lf 58829979623499) (lf 17181909208) (lf 1946378261)) (node (lf 58827831894059) (lf 14430134467) (lf 3522869) (lf 58827831894059)) (node (lf 11363464596172608667668) (lf 6376054863) (lf 3383707) (lf 11363464596172608667668))) (node (node (lf 1812111379) (lf 15235326147) (lf 16980484301) (lf 138555109113976)) (node (lf 10671579287) (lf 15906480331) (lf 210015244632158) (lf 10671579287)) (node (lf 11611234469) (lf 990909030104334484) (lf 3391829) (lf 11611234469)) (node (lf 8120639529) (lf 140202699579551) (lf 139649252048936) (lf 8120639529))) (node (node (lf 99516339626131) (lf 56630687899719) (lf 17114718415) (lf 99516339626131)) (node (lf 15235113123) (lf 14027448523) (lf 3187075) (lf 15235113123)) (node (lf 11879702695) (lf 136903762026697) (lf 3424613) (lf 11879702695)) (node (lf 846779546229620890) (lf 7181492323) (lf 1785946) (lf 846779546229620890))) (node (node (lf 1269787) (lf 5436416009) (lf 140753462198448) (lf 1269787)) (node (lf 126455515504802) (lf 14027432137) (lf 3244303) (lf 126455515504802)) (node (lf 1466419) (lf 999919527894007962) (lf 3375481) (lf 1466419)) (node (lf 103916399665309) (lf 127008761233574) (lf 117661166649416) (lf 103916399665309)))) (node (node (node (lf 630813) (lf 139650795946142) (lf 1071986469458493610) (lf 126458467762266)) (node (lf 14832345243) (lf 120410416455883) (lf 25502392428) (lf 14832345243)) (node (lf 102815948431523) (lf 8043744303020015894674) (lf 3350935) (lf 102815948431523)) (node (lf 846777897163571364) (lf 8523603999) (lf 3539327) (lf 846777897163571364))) (node (node (lf 10134659219) (lf 15235375299) (lf 69826438324327) (lf 10134659219)) (node (lf 14966579351) (lf 14832738501) (lf 141304358756543) (lf 14966579351)) (node (lf 12685025453) (lf 1540282755446358038) (lf 3359063) (lf 12685025453)) (node (lf 16644513972) (lf 1144036915530023070) (lf 116560312827956) (lf 16644513972))) (node (node (lf 98966516703378) (lf 118210990497987) (lf 131407411994799) (lf 98966516703378)) (node (lf 3557105701) (lf 13893198023) (lf 3326211) (lf 3557105701)) (node (lf 12819226795) (lf 136354006204616) (lf 3391851) (lf 12819226795)) (node (lf 8389107771) (lf 15772442819) (lf 2064508) (lf 8389107771))) (node (node (lf 10404224882845128286226) (lf 119311039013063) (lf 140753327751344) (lf 10404224882845128286226)) (node (lf 101716705222823) (lf 6107603027) (lf 3424537) (lf 101716705222823)) (node (lf 3959840803) (lf 139103053766861) (lf 3506553) (lf 3959840803)) (node (lf 139100905971885) (lf 843849) (lf 136352864600136) (lf 139100905971885)))) (node (node (node (lf 1679533) (lf 175926021652528) (lf 8389501035) (lf 139652607492186)) (node (lf 12684861589) (lf 129207314768067) (lf 141304224653533) (lf 12684861589)) (node (lf 129205167055019) (lf 186922681532436) (lf 3547567) (lf 129205167055019)) (node (lf 1515577) (lf 69825364418639) (lf 109962437656616) (lf 1515577))) (node (node (lf 12013756563) (lf 5704818755) (lf 13503516619794991923246) (lf 12013756563)) (node (lf 1335331) (lf 5436465227) (lf 140754602934462) (lf 1335331)) (node (lf 15906349229) (lf 999917878962176198) (lf 3359067) (lf 15906349229)) (node (lf 11584834534455804051498) (lf 23623090256) (lf 128654940913716) (lf 11584834534455804051498))) (node (node (lf 1252047977422446610) (lf 127008023060679) (lf 140203773452463) (lf 1252047977422446610)) (node (lf 99517413531813) (lf 16040714439) (lf 3547567) (lf 99517413531813)) (node (lf 16040583343) (lf 122610379350219) (lf 3482023) (lf 16040583343)) (node (lf 68723570860061) (lf 6644342821) (lf 117660227125306) (lf 68723570860061))) (node (node (lf 102815008776339) (lf 119310502109321) (lf 203416228479026) (lf 102815008776339)) (node (lf 101716705222793) (lf 5839151123) (lf 3277083) (lf 101716705222793)) (node (lf 12148170899) (lf 1135028616763703500) (lf 3375485) (lf 12148170899)) (node (lf 1135011022027194524) (lf 991273) (lf 119860995244116) (lf 1135011022027194524))))) (node (node (node (node (lf 1597587) (lf 69823216705583) (lf 13355938164705535475754) (lf 139652204838996)) (node (lf 981871590655615122) (lf 972891882211819656) (lf 2039929) (lf 981871590655615122)) (node (lf 828759099802157192) (lf 14295916739) (lf 3391797) (lf 828759099802157192)) (node (lf 11363464596172608782372) (lf 1826911) (lf 3506557) (lf 11363464596172608782372))) (node (node (lf 1695919) (lf 13356277955) (lf 15906726061) (lf 136355146301546)) (node (lf 4228112411) (lf 14027432139) (lf 139104060407996) (lf 4228112411)) (node (lf 3020251173) (lf 990910679573217476) (lf 3211601) (lf 3020251173)) (node (lf 66524279119913) (lf 140202699612367) (lf 128654135607336) (lf 66524279119913))) (node (node (lf 3557007381) (lf 112163609419970) (lf 17114718439) (lf 3557007381)) (node (lf 15235063971) (lf 7449731147) (lf 17249050873) (lf 15235063971)) (node (lf 7449468971) (lf 119311441764553) (lf 3440993) (lf 7449468971)) (node (lf 855787295844221098) (lf 876643) (lf 1638472) (lf 855787295844221098))) (node (node (lf 153935386165268) (lf 1035941177416278210) (lf 17248936145) (lf 153935386165268)) (node (lf 127005338443943) (lf 1513254010252525640) (lf 3326221) (lf 127005338443943)) (node (lf 11879702697) (lf 999920078253867162) (lf 3506547) (lf 11879702697)) (node (lf 8389107741) (lf 131407143297191) (lf 138550948364346) (lf 8389107741)))) (node (node (node (lf 145140367032329) (lf 105015844126878) (lf 129207851638955) (lf 136353804124246)) (node (lf 4093878293) (lf 58829979639883) (lf 17181909176) (lf 4093878293)) (node (lf 10994736874783114616866) (lf 14430134419) (lf 3359035) (lf 10994736874783114616866)) (node (lf 101716973740181) (lf 8523604055) (lf 3408255) (lf 101716973740181))) (node (node (lf 1812127763) (lf 13624729795) (lf 16980484269) (lf 139654620758136)) (node (lf 12819095707) (lf 14027432133) (lf 210015244632126) (lf 12819095707)) (node (lf 12684992683) (lf 990910679573102740) (lf 3424597) (lf 12684992683)) (node (lf 991289) (lf 1144036915530088654) (lf 1474612) (lf 991289))) (node (node (lf 117108525670547) (lf 56630687883331) (lf 17114718383) (lf 117108525670547)) (node (lf 8338730055520019054755) (lf 14027448519) (lf 3195139) (lf 8338730055520019054755)) (node (lf 12819243183) (lf 119311374647496) (lf 3457381) (lf 12819243183)) (node (lf 855786745484361882) (lf 15772475619) (lf 1884262) (lf 855786745484361882))) (node (node (lf 50031738724379) (lf 114912455614661) (lf 130857723101360) (lf 50031738724379)) (node (lf 1384489) (lf 114912791199944) (lf 3260687) (lf 1384489)) (node (lf 3959857203) (lf 121510733455565) (lf 3408249) (lf 3959857203)) (node (lf 139100906021045) (lf 130857387475110) (lf 119860189937736) (lf 139100906021045)))) (node (node (node (lf 147339658756124) (lf 1441185969646010416) (lf 1062978719843958954) (lf 128657491050586)) (node (lf 10805813397) (lf 129207314784459) (lf 208915598770236) (lf 10805813397)) (node (lf 129204227498147) (lf 1744981) (lf 3408193) (lf 129204227498147)) (node (lf 846777897163571348) (lf 52232909938767) (lf 98967321215016) (lf 846777897163571348))) (node (node (lf 10403094675) (lf 8338874188302428700867) (lf 69826438324303) (lf 10403094675)) (node (lf 14966841503) (lf 15906480325) (lf 140203773386943) (lf 14966841503)) (node (lf 15906250925) (lf 119311441748167) (lf 3408215) (lf 15906250925)) (node (lf 16644513960) (lf 1144036915261587614) (lf 117659824472116) (lf 16644513960))) (node (node (lf 116558702747794) (lf 127007083520195) (lf 140203773485263) (lf 116558702747794)) (node (lf 3557138469) (lf 14966972619) (lf 3416479) (lf 3557138469)) (node (lf 16040452267) (lf 1794139) (lf 3457387) (lf 16040452267)) (node (lf 33539064504365) (lf 15772442787) (lf 2080894) (lf 33539064504365))) (node (node (lf 10404368998033204142098) (lf 114912455614601) (lf 811091) (lf 10404368998033204142098)) (node (lf 97318121824393) (lf 5704933443) (lf 3490073) (lf 97318121824393)) (node (lf 3959840787) (lf 139103053766813) (lf 3539321) (lf 3959840787)) (node (lf 139100905971869) (lf 843817) (lf 138551887888456) (lf 139100905971869)))) (node (node (node (lf 13691617436) (lf 175925887434800) (lf 8389501005) (lf 128658296356966)) (node (lf 14832345237) (lf 981897982156300482) (lf 139104127525053) (lf 14832345237)) (node (lf 129205167022243) (lf 119311307530437) (lf 3227975) (lf 129205167022243)) (node (lf 3825639465) (lf 69825364418591) (lf 116559507521576) (lf 3825639465))) (node (node (lf 7748434236364146507923) (lf 5704851525) (lf 16040943847) (lf 7748434236364146507923)) (node (lf 2885984291) (lf 5436465223) (lf 140203706269886) (lf 2885984291)) (node (lf 8707709976289488486564) (lf 999917878962176150) (lf 3391835) (lf 8707709976289488486564)) (node (lf 11584834534455804051482) (lf 23623090256) (lf 136351522422836) (lf 11584834534455804051482))) (node (node (lf 118208171532435) (lf 127007486173379) (lf 9372022478413690945710) (lf 118208171532435)) (node (lf 94569275629730) (lf 16040845519) (lf 3383707) (lf 94569275629730)) (node (lf 8781505959783715651750) (lf 122610379350171) (lf 3359091) (lf 8781505959783715651750)) (node (lf 4094074925) (lf 1603340847549022244) (lf 119859250413626) (lf 4094074925))) (node (node (lf 120407194820755) (lf 119311039013001) (lf 1859795) (lf 120407194820755)) (node (lf 6789194545579406164104) (lf 6107586627) (lf 3260715) (lf 6789194545579406164104)) (node (lf 12550824099) (lf 995415378645057692) (lf 3391869) (lf 12550824099)) (node (lf 1564735) (lf 598057) (lf 126458065109076) (lf 1564735))))) (node (node (node (node (lf 1597603) (lf 69823216705567) (lf 131407546245323) (lf 119861129461846)) (node (lf 981886983818403986) (lf 972891882211803272) (lf 25233924152) (lf 981886983818403986)) (node (lf 1400875) (lf 14295916691) (lf 3424565) (lf 1400875)) (node (lf 11363464596172608782356) (lf 6376087639) (lf 3539325) (lf 11363464596172608782356))) (node (node (lf 13825851550) (lf 13624713411) (lf 139104127639757) (lf 138554169589866)) (node (lf 4228112407) (lf 13758980293) (lf 2089087) (lf 4228112407)) (node (lf 4094042157) (lf 990910679573217428) (lf 3342673) (lf 4094042157)) (node (lf 8120639541) (lf 140202699612319) (lf 136350717116456) (lf 8120639541))) (node (node (lf 5704687637) (lf 116561924366530) (lf 16040911055) (lf 5704687637)) (node (lf 11476983971) (lf 7449731143) (lf 141304291885304) (lf 11476983971)) (node (lf 7449600047) (lf 136903762043093) (lf 3490145) (lf 7449600047)) (node (lf 855787295844221082) (lf 811075) (lf 1736788) (lf 855787295844221082))) (node (node (lf 153935386165256) (lf 1035945575865442498) (lf 17248936113) (lf 153935386165256)) (node (lf 127005338427555) (lf 14027448525) (lf 3162383) (lf 127005338427555)) (node (lf 11879686313) (lf 999920078253801626) (lf 3539315) (lf 11879686313)) (node (lf 68723570810909) (lf 130857387704518) (lf 139650460008506) (lf 68723570810909)))) (node (node (node (lf 1376393) (lf 139650796044462) (lf 1071986469458690250) (lf 138552827412566)) (node (lf 10537361557) (lf 58829979607107) (lf 16711876792) (lf 10537361557)) (node (lf 102816082665643) (lf 14698569923) (lf 3391803) (lf 102816082665643)) (node (lf 103916265447573) (lf 6376054815) (lf 3441023) (lf 103916265447573))) (node (node (lf 3422740499) (lf 15235342531) (lf 1135037413930401964) (lf 139654889193596)) (node (lf 14966579355) (lf 14832771277) (lf 210015244501054) (lf 14966579355)) (node (lf 15906218155) (lf 1761367) (lf 3490133) (lf 15906218155)) (node (lf 136901614280873) (lf 1004422578034032798) (lf 102266661453876) (lf 136901614280873))) (node (node (lf 117110136283283) (lf 56630687948871) (lf 140203773485287) (lf 117110136283283)) (node (lf 1351717) (lf 14966989007) (lf 3219847) (lf 1351717)) (node (lf 16040468655) (lf 136354006221012) (lf 3178857) (lf 16040468655)) (node (lf 1548349) (lf 15504007363) (lf 1917034) (lf 1548349))) (node (node (lf 50031738740763) (lf 119310502125765) (lf 1153052362329948336) (lf 50031738740763)) (node (lf 97318121824421) (lf 1728595) (lf 3293455) (lf 97318121824421)) (node (lf 3557187619) (lf 139103053766869) (lf 3424633) (lf 3557187619)) (node (lf 139100906021037) (lf 1071983720075411622) (lf 126457259802696) (lf 139100906021037)))) (node (node (node (lf 1417373) (lf 175926021685304) (lf 1071985919098699946) (lf 136354072559706)) (node (lf 12684894365) (lf 120410416439491) (lf 25502392380) (lf 12684894365)) (node (lf 129205167038635) (lf 186922681647172) (lf 3440961) (lf 129205167038635)) (node (lf 828761849185206420) (lf 69825364451415) (lf 1376296) (lf 828761849185206420))) (node (node (lf 12013707411) (lf 1613893) (lf 69826438324271) (lf 12013707411)) (node (lf 8191210140627843104918) (lf 15906611405) (lf 140754603065566) (lf 8191210140627843104918)) (node (lf 12684992677) (lf 122610110881991) (lf 3424599) (lf 12684992677)) (node (lf 1531963) (lf 23623090256) (lf 119858847760436) (lf 1531963))) (node (node (lf 116560313417877) (lf 118211393167559) (lf 140203773485231) (lf 116560313417877)) (node (lf 99517145063587) (lf 16040714443) (lf 3449251) (lf 99517145063587)) (node (lf 12819226791) (lf 1558297154224275530) (lf 3285391) (lf 12819226791)) (node (lf 33539064504349) (lf 1053968771877191842) (lf 109963645616186) (lf 33539064504349))) (node (node (lf 120407194837147) (lf 119310502125705) (lf 811059) (lf 120407194837147)) (node (lf 101716168335497) (lf 5704933395) (lf 3195163) (lf 101716168335497)) (node (lf 12550840499) (lf 139103053717709) (lf 3187075) (lf 12550840499)) (node (lf 851282596235411612) (lf 8121016393) (lf 139651399532616) (lf 851282596235411612)))) (node (node (node (lf 148439304618014) (lf 5033746499) (lf 8389500973) (lf 136354877866086)) (node (lf 14832607389) (lf 1053955576194228418) (lf 140754468831452) (lf 14832607389)) (node (lf 837765199746654370) (lf 121510330785941) (lf 3342663) (lf 837765199746654370)) (node (lf 466997) (lf 122610245099727) (lf 117659019165736) (lf 466997))) (node (node (lf 1220629) (lf 5704884293) (lf 17114718443) (lf 1220629)) (node (lf 6644129827) (lf 6376005711) (lf 141304359002361) (lf 6644129827)) (node (lf 1433647) (lf 972895731106496662) (lf 3318163) (lf 1433647)) (node (lf 105016045559979) (lf 2883664) (lf 138550545711156) (lf 105016045559979))) (node (node (lf 10604437650) (lf 127008023044291) (lf 17248936173) (lf 10604437650)) (node (lf 98967590576290) (lf 8781650092566125297862) (lf 3211529) (lf 98967590576290)) (node (lf 1450033) (lf 121510733439179) (lf 3391859) (lf 1450033)) (node (lf 4094074909) (lf 1892455) (lf 126456320278586) (lf 4094074909))) (node (node (lf 120409073901723) (lf 972891882211819716) (lf 1859763) (lf 120409073901723)) (node (lf 828759099802173604) (lf 6107586579) (lf 3178801) (lf 828759099802173604)) (node (lf 12550824083) (lf 1135028616763703452) (lf 3416479) (lf 12550824083)) (node (lf 8523341883) (lf 1621361843396739112) (lf 128657088397396) (lf 8523341883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a318c1a10b59 0x38c1f546338356 0x18de26b85808c6b 0x13a231cc4e9003d) (w 0x400f84cd0af2 0x18f614b82348c77 0x125231fc25b0675 0xe941b1464183c2)) (q (w 0x109c00e46438532 0x15dc29144278852 0x191e25f84b88c8b 0x12da322c64509cd) (w 0x10b400e4649897e 0x13242bb84e08c97 0x1052326c001002a 0x2327c3d30536))) (q (q (w 0x133c27144c98992 0x127a271c4e9002a 0x130425046518982 0x4ec155801c8ca7) (w 0x109a32ac411082e 0xdcc00e465783e2 0x196e26e85288cb3 0x9a32ec3cd0905)) (q (w 0x103a32fc3a7074a 0x196c29946618842 0x198e04083648cb7 0x12e2332c09f038d) (w 0x130425b46678982 0x19ae18384828cd3 0x19b610583ab0979 0x15b2337c03f0631)))) (q (q (q (w 0x112c25b46718afe 0x9a33ac4c10ce7 0x19e610586778412 0x12da33dc2ab093d) (w 0x56c013467d8986 0x15ec2c585508cff 0x106c32084030aa3 0x106c2014681878a)) (q (w 0x10f420b4683878a 0x1a1e08e84168d0b 0xcf233fc2db0cfd 0x2344c301068e) (w 0x133e26784cd078e 0x61233dc2a90cf5 0x13f2345c16d03b2 0x141227ec4fb0aae))) (q (q (w 0xd1419f46718ce2 0x93c198468d8602 0x14721cac2f9072a 0x1a3e275851d8ad2) (w 0x1432346c25b0d19 0xe841a1450d89ba 0x1a4e2c585888d23 0x6bc24746958ad6)) (q (w 0x1a662bf852a8d2f 0x14bc34dc5490a11 0x1364297469d8312 0x1a5634a848689b3) (w 0x135434fc56d090d 0x142a351c52b0d43 0xa6c1b546a589b6 0x1a8635085048d4f))))) (q (q (q (q (w 0xd0a354c56b090d 0xe2425746ab8746 0x1abe1a4848a8d5b 0x123a358c3470915) (w 0x15f424b46b3868e 0x15fc2be46b589aa 0x12e235cc56d0d6f 0xa641b546bb888a)) (q (w 0x162c2ae46bd873e 0x74c24b46bf8a06 0x13742c484ae8d83 0xcc416384aa8d87) (w 0x1b0e36185028d8b 0x13da363c34b091d 0x1d427484f78af2 0x5dc0e344e9803e))) (q (q (w 0xc241d083648d93 0x12bc16484ac8d97 0x1b3e05a82128d9b 0x1a5a368c4d70add) (w 0x152427a46d3868e 0x14162bf850489eb 0x1452160c2c10955 0x135c2a246d58a0a)) (q (w 0x1b5e0cd848c89af 0xf9a36cc157004d 0x116425b46db84b6 0x12ba36fc3a90dbb) (w 0x18dc29646e1871a 0x18de31b85068dc7 0x732325c42b0c95 0x89413246e58102)))) (q (q (q (w 0x1ba623f84108dcf 0xb02375c1d90379 0x162c29942bf857e 0x1bb632d83308583) (w 0x125a29bc5710a6d 0x162437046ef83c2 0x10fc33e46f189ba 0x1bd6349857a8de7)) (q (w 0xfa237bc3cd07cd 0x5dc32e46f9888a 0x1bee22383e68cbb 0xf9a37ec1a1090d) (w 0xb2c23846ff84b2 0xdd432c470185ae 0xfcc1fa859a8cb3 0x17bc1fe85a28e07))) (q (q (w 0xd1c30247058e06 0x2c03447078c22 0x112423847098346 0x1c3615982468e17) (w 0xf9c1f5844901d1 0x1bee13086fa8e1f 0xfa2388c67b0539 0x192a389c44901ce)) (q (w 0x128c250871586f2 0x1c6618183648e2f 0x1c6e11382a7048d 0x10ec277853f0ab1) (w 0xc2435e471d803e 0x1c7e02381868d7b 0x1322390c41b0925 0x11c18c44c98996)))))) (q (q (q (q (q (w 0x52391c2f10997 0x7440c244e189c2 0x61a392c1a102da 0x106c3204045808a) (w 0x138e271801e8e4f 0x1252266c5790999 0x131424645798836 0x2c0d480688e53)) (q (w 0x1cae1c684aa8017 0x120a26dc4db0a31 0xa7c1b5451987ae 0x1cbe0d684868e5b) (w 0x15b426a857d0925 0xee2399c4870e63 0x162426ec4dd0a82 0xc6239ac4ab0b13))) (q (q (w 0x6bc246473785e2 0x1cee17883168e73 0xee239ec23d062d 0x14ac26a873f8a86) (w 0x11c295c73709ab 0x137626e85328e83 0x125a299c6ed0e6d 0x135c2b746ed839e)) (q (w 0x15be24384d78772 0x196c18b4743835a 0xbc4125823d0662 0x14d42bf855e8cb7) (w 0xc00283d68e8b 0x1d261e6840e8e8f 0xa12351c6a30631 0x7a3a5c25b0692)))) (q (q (q (w 0x13c0cc468f8d1e 0x1d3e0fe84b88e9b 0x150a3a8c0d30309 0xee424b87538d6e) (w 0x1bd4255475583c2 0x125a3acc4930eaf 0x76424b475b8dea 0x1d7e20c846c8ebb)) (q (w 0x1cb22a8c5510809 0x18fa396c0050102 0x15242a347618602 0x13ae275801e8a8f) (w 0xc4e00180070625 0x61a3b1c1ff0959 0x1d96297869b8d36 0xfa23b3c3010675))) (q (q (w 0x604241476981c6 0x14003822f0ed7 0x111425b476d84ca 0xc6a3b8c4c10edf) (w 0x17c1a14773847a 0x20a3bac00504be 0xd143b0403b8076 0x1dde206836a8ec3)) (q (w 0x122a279c57109e5 0x15c42a54779897e 0x1dee262848a8a97 0xf9a296c5710a59) (w 0x5b40c2477d887a 0x1304261862a8eff 0x11ec3a283308f03 0x1e0e04d864a8e8b))))) (q (q (q (q (w 0x1e1630b834b0bd9 0x184a3c3c227053d 0x2441b4878507e6 0xcac3258787064e) (w 0x1e0c21582ef05f2 0x1c115876a8f0b 0xc743c4c245000a 0x60c30f848b0696)) (q (w 0x1e360b6847a8f17 0x1e342f1478f8bae 0x4123c6c78f0696 0xd2c13d85a70366) (w 0xf741fa80cf0f12 0x1e342b1855b0a9a 0x9ee11b8183063a 0x138a18ec57709cd))) (q (q (w 0xa34145810b8216 0xf74201840501aa 0x158c2ad854d0aaa 0x9c0b680a108f6) (w 0x122c31286170bc6 0x7c43c583f304f6 0x113411b864b0112 0x118c21584190f02)) (q (w 0x10fc22586510f0a 0x42a13dc431088a 0x10141ca828b0212 0x15fc2aa85350806) (w 0x11ec2b1855f0ab6 0x7c42f1816d0213 0x9c32580a10112 0x42e20c86250c2e)))) (q (q (q (w 0xd2c145c3f30b89 0x9ec19685cd0216 0x19443c28783089a 0x10c4222843f0896) (w 0x9ee04883688217 0xc0c19587870c96 0x18721cac7830856 0x1942201c3c3078a)) (q (w 0x100c225810b072a 0xa7a085c445087e 0x8c61b283670462 0xbe408443958cbe) (w 0x17640b683950bf6 0x192c04481f10122 0x194405084190856 0x42c2ff85fd004e))) (q (q (w 0x100c226844b0862 0x1daa044c445087e 0xd0a050c005000e 0xfcc2f441098eda) (w 0x122c273c3490217 0x11142fc86010bfa 0x12ec05883428a9b 0x158e1a283ab0dce)) (q (w 0x1db61a583f30bd5 0xc0419385630655 0x1db22b1c60d004e 0x1e0c2b1848b068e) (w 0x1e04044854d0ca2 0x1824222844b089a 0x1e0c2b1848b068e 0x1114044854d0ca2))))))) (q (q (q (q (q (q (w 0x2263c0844d0896 0x146c17985310631 0x61c1ca850b0bda 0x10fc32580470122) (w 0x10ac0e7844d0896 0x66c1f983958ca2 0x12ea285c4c1091a 0x153601386790756)) (q (w 0xabc24f45638b86 0xd1c193476d85da 0x5b42e147818602 0x11c421582ec8f0b) (w 0xd24106814d08d6 0x12e41d483ab0916 0x1db23c4c4c3096e 0x4cc0fb446188c2))) (q (q (w 0x1db624f8473013e 0xbcc0238765062d 0x73c11e850b0c26 0x1afc0c3450b888a) (w 0x22428583948d7f 0x158a044c4850922 0x1b2c044439582da 0x4ec24e81f70122)) (q (w 0x66c1a484610eda 0xe540c1848d0916 0x130c3c4844b089a 0xe56179873c8113) (w 0x11862ec85d70bba 0x3a224ec4c30915 0xf9c1f683d102ae 0x11143b884b9066e)))) (q (q (q (w 0x1de426186af0e0a 0x59422684708a17 0x11c35f878e8ac7 0x175c2f682f303a2) (w 0x17a41f985fc8d7f 0x11c0e8869a8d97 0xfcc18b85df0a5e 0xbbc36586bf047a)) (q (w 0xeac25d80b10212 0x1e142018183004e 0x1a6e1d486748a5f 0xbb40cd85630a5d) (w 0x128c32982b7091a 0x130c35780890a16 0x82425c40898d36 0x15342b1c44d0a5f))) (q (q (w 0x1ac434d84c30112 0x19e43c440898986 0x1a6c261843f0972 0x1afe36c83ec8a9b) (w 0x122c25c83ab066e 0x1a6c26184450ee2 0x1b2c2a680888d97 0x9c05881088113)) (q (w 0x12ec25b8679089a 0x60c04483a10612 0x1b2c34d84c30d5e 0x12340d785ac8113) (w 0x22626180890a16 0xbb2084c55f08f5 0x74c2f042b18562 0x64c04d80548a17))))) (q (q (q (q (w 0x6c0fb454d832e 0xe243a1455f8032 0xde41bb801c8d37 0xb3416d846c8d97) (w 0x15141dc42cd84c6 0x844010820e8e7b 0x2c405a8688841f 0x24433d801c8423)) (q (w 0x1c643b6c3630276 0x1de6181836f0946 0x7340e280910ca9 0x1e2617c85fa8cab) (w 0x12f21fbc3f70bd1 0x94c19d45e98742 0x1e36129833e8f17 0x19161728645003d))) (q (q (w 0x12523c7c4330955 0x7122bec57f0afa 0x37a3c8c0c9018e 0x1ba40e247938182) (w 0x133626680008dd3 0xcc23cac6b70a69 0x1e661cb879785f2 0x125a3cdc393095d)) (q (w 0x4bc09041e783ce 0xc7618e801e8f3b 0x1e7e21184250039 0x15b23d0c0af038d) (w 0x15fc2a9457d8afa 0x141e2b885068aa7 0x121a3d1c6d1090d 0x156c2aa457d8afa)))) (q (q (q (w 0x11ac16884728aab 0xb74167847085a3 0x1e9600d81fa8ab7 0x85a3d3c09f0706) (w 0xa9c3c347a9833e 0x1e4e09587928f0f 0x1a123d5c3d10c69 0xf443894685879a)) (q (w 0x1cb6188872c8e27 0x2343c3d50d0d 0x134c00044d189a2 0x5627280148003) (w 0x7a269c4ed003d 0x157423d401f89de 0x13b62b0847a89cb 0x11ea277c56508f5))) (q (q (w 0x152429c447b8ace 0x144628d85108a73 0x139228dc58b0a75 0x15fc28744e58b16) (w 0x14ee2bf853c8a1f 0x13b2084c57f0211 0x15dc27844ed8ae2 0x13462b484d089e3)) (q (w 0x7a269c55709a5 0x144c000401f8a7e 0x5628980148003 0x105a289c30b0ee9) (w 0x1d4229ec40f025e 0x37229fc16d033a 0x15260cb8195026e 0x34c3454557809e)))))) (q (q (q (q (q (w 0xc0bd85568abb 0x158609484108aaf 0xc922b2c17b0cd5 0x165a2b3c329013a) (w 0xf3c1f345698352 0xc141e984828ae3 0xec401183ac8aef 0xf540bc8482875b)) (q (w 0x15fe01083b48763 0x20a2c5c1d30af1 0x106c314466b815e 0x1dd60ff84ae8ea3) (w 0xb6413347ad8b86 0x1ebe059806284cf 0x10423d8c79f081d 0x16aa3d9c11d0f3e))) (q (q (w 0x106c2e747b587f6 0x1ee61f886088f6f 0x85232ac11d0ca9 0xb6414247bb83a6) (w 0x89419f47bd859e 0xe1c30d47bf8652 0xe3430347c18c22 0x14fa3e0c7c10712)) (q (w 0x6942d6453f83a2 0x1a4c3ba47c38b2e 0x1f163e184870ad6 0x18ea3e3c2f90665) (w 0xfec2cc47c98792 0x7fc361853e8f97 0x19360ea864c8d87 0x1f123e6c7b50c59)))) (q (q (q (w 0x1f163e587cd0f82 0x169c2f186c30b79 0x1f163e087cd0f8a 0x1f2e305844f0c11) (w 0x1f3e1e183c5070e 0x1f462fd83870bf1 0x1f4e2db83870b69 0x14823eac3fb0b3d)) (q (w 0x1652148c29109a2 0x12ec3e2452187f6 0x1f5e1fa861e8f8b 0x13843ecc23f062d) (w 0x12402181d50992 0x6243bf83c70792 0x5b434c85050212 0x186c36185a083ab))) (q (q (w 0x1b5c0ea47db8f82 0x1f7636186108daf 0x612880010a3d 0x141429f451f8586) (w 0x11ec352853e8fbf 0x1f86179816d08f7 0x1cdc11e80430001 0xf241e383c3062e)) (q (w 0x1c4151864c8003 0xd641ab877f00da 0x14a4298851b0d4a 0x1f841e383c90002) (w 0x67415e80d305e6 0x14d42a18331076e 0x1f74036c2f30fbe 0x16343ba42a38f82))))) (q (q (q (q (w 0xc5c1ed86d6857b 0x16ac15e86990212 0x1f043ed82f30546 0xff428f42a382da) (w 0x1814361859c87b7 0x147a151c7c10546 0x147a298c3c30792 0x14c4084817307ea)) (q (w 0x4241e484cc8c9b 0x8140dc82c50c72 0x14e42c884af0956 0x1bc038864d0662) (w 0xd641ab823d0476 0xaf434c853b062e 0x16542db85b505e6 0x1f0415185c10b66))) (q (q (w 0xa8e26884f88373 0x28c084807302de 0xaf619883330a62 0x8ec024804309ba) (w 0x1cdc1ac835704d2 0x1a6429d8461062e 0x17742ed82f30e7e 0x1f040dc85d90b5e)) (q (w 0x20dcc7c50976 0x14ec19883570586 0x1634296853709da 0x60b682f10b1e) (w 0x4257806d0b55 0x8ec014864c8003 0xcc41998357047a 0x14dc29d83170e6e)))) (q (q (q (w 0x12bc2c7858d0a5a 0xbc400085c10b2a 0x16340d181d48003 0x16842db84af01a6) (w 0x617880010c36 0x34c17986d70b19 0x167c30385b5095e 0x63e080010c22)) (q (w 0x18142ce86c30b65 0xaf2000c7c10002 0x9a411d80490086 0x1cec39b835906ae) (w 0x1a6429d853708c2 0x12bc39f82f30b1e 0x179c2d785dd0bb6 0x185a15ec7c10bb2))) (q (q (w 0x422161c5a107f6 0x1934298859502da 0x13e63ea860c88c3 0xa410f823d08c1) (w 0x14ec18c8357062e 0x16741fd86008053 0xcc4199802908c3 0x14dc16184f905f2)) (q (w 0x12bc2c7858d0a5a 0x1f0415e80010f9a 0x168c22785a48003 0x1c8a014c3c3078a) (w 0x192401484ef09b2 0xbc40b6806d0b52 0x16e422785ba857b 0xcc2161c3c3078a)))))))) (q (q (q (q (q (q (q (w 0x8f411d864d09ba 0x42418b835702ea 0xb0c39f86990a76 0xaf42ca85bf0c92) (w 0x113c30a42bd85e2 0x11ec1e183c50c26 0x18640b682c38c92 0xbc415e85a10b6e)) (q (w 0xf0c1e287ca857b 0x5b4265852909ca 0x181c2da864905e6 0x17fa15ec2bd0c1e) (w 0xf0c1e285fd089e 0x5b4324847b09bb 0x17e42d9860305f2 0xaf615e859d0bf6))) (q (q (w 0x12da298c3fb0b45 0x1bf2014c06d0052 0x169c01484e50ad6 0xa60b682f100da) (w 0x1b624381d50ad9 0x185c0eac0d3034a 0xbc401486138b42 0x19361fd85bc8053)) (q (w 0xa601486a58b2a 0x69406982f300d9 0x18342cf86070b6a 0x137425b40298052) (w 0x694243856d0212 0x16cc30082f902da 0xa42ce85fb0bf2 0xb0c30c4029857a)))) (q (q (q (w 0x5b417883870b42 0x139429484ca80db 0x181c32482f30f9e 0x1f4c0b6806d0c1e) (w 0x18340ea859e80db 0x184a0eac2f3070e 0x1f4c0ea860705e2 0xa601487d100da)) (q (w 0x17742ed83870e7d 0x1b434c84ca80db 0x16bc2ec85dd05e6 0x6e40fe80010052) (w 0xb1c34782508003 0x122a014c2050956 0xa42fb806d8696 0x16341e383c307fa))) (q (q (w 0x14d41998331014e 0xbe423d87df05f2 0x68c3bf402982da 0x163c28384a3039e) (w 0x127a0dcc0d30dc2 0x6e431481d58842 0x1c41ed41b9878a 0x14ec198835906ae)) (q (w 0xbe42c7858d0a6e 0xaf61e483c70786 0x4b41ab82890829 0x109c28184a10a36) (w 0x12bc31486cb0a7e 0xf140dc8379057a 0xbe423d82f90782 0xaf427641b982da))))) (q (q (q (q (w 0x6e431786e10b1e 0xa60b682f90052 0x6e62c984db0f51 0xaf60ff81d10dc2) (w 0xee2014c0290b56 0x162437042c38a8e 0x170423dc1ff07b7 0x1b0c2db40298052)) (q (w 0xa6014861b0b42 0x18442cf86c30b69 0x15aa014c7c10052 0x1f0c24381ff0de2) (w 0x1bf226ec6c30b4e 0x18b42d5853f0ce2 0x138a26ec7c109ba 0x1a92309c207040a))) (q (q (w 0x401484f909ba 0x98a000c3ad036e 0x27c1be402985b6 0x13760e8818686fb) (w 0x43da86b10c59 0x1b5e00787bc8ce3 0x1b0c1c486b10c2d 0x19c6338800107f6)) (q (w 0x1a3405986d70765 0x166c2d183450ec2 0x1ac42d383f907e2 0x13422d1c0010ce2) (w 0x1ac432642ff85fe 0x168e00085a30b2a 0x7fc0e881b9095d 0x81416287c88373)))) (q (q (q (w 0x12ac038806f0446 0x13941ac8357095e 0x132c294851b0d26 0xe242ce82f302da) (w 0xff42f6406f8b42 0xe242458349040b 0xe2436142238d86 0x132a111c2230c2e)) (q (w 0x14a60d180470d3a 0x1bc11183fb00dd 0x14a2000c5a30002 0xbcc2d5816d01a6) (w 0x168c000861b0c0a 0x1c415d82908003 0xd641ab83b7047e 0xc5c1e383c9078a))) (q (q (w 0x14b4276853b0a8e 0xbcc2c7858d0b22 0xb92037c3890eea 0x8f415d84c90a46) (w 0xd5c1db823b047e 0x14b429d8547062e 0xbcc2c7858d0b22 0x1bc3ba817502e6)) (q (w 0x17042d985b70712 0x9ea000c5a30002 0xad4122801d044e 0xdbc193832b0696) (w 0x19aa037c13b0606 0x7433d8369006a 0xc0c3bc806f0136 0xdbc251849f0276)))))) (q (q (q (q (q (w 0x1c616a878680df 0x1282111c1b700dd 0x141c29f427b884e 0x127c3b683648523) (w 0x7fc3d442bb8946 0x145c32584a1039e 0xc2415d83750522 0x1b0c1c2838d0bf2)) (q (w 0x5160a284e88523 0x88e11182910b39 0x6dc111806f0c09 0x88e36185a880df) (w 0x7fc148c1d10f51 0x164c264c4db078f 0xe34358860e89d3 0x1bc301862f0446))) (q (q (w 0xe143ba406f8002 0x88e1b783030576 0x88c2c787c30f45 0x34c3bf42238b4e) (w 0x128c0e7858f0a0e 0xe143bc40d386de 0xdbc24f80d30eea 0x1184111819d0446)) (q (w 0x13242ba40d38f9a 0x16a41fd862a8447 0x61c04581bc8993 0x1bc06984c88a47) (w 0x1240c340018002 0x13b2037c16d03ae 0xbc419940d385e2 0xf5408a84108a53)))) (q (q (q (w 0x1ea436a81868b47 0x19360e885b7808e 0x1932335c2bf076d 0xc5a338c16d03fe) (w 0x1a8a11cc2f50472 0x8e426882f70086 0x1a6418e84eb09c2 0x19c211cc4870ada)) (q (w 0xfe42cd46718346 0x19ee33885968b37 0x13d438486af0bed 0x74402381870a12) (w 0x1d9439b450982da 0x184402381d10d3b 0xfec316816d0a12 0xbc430845098b56))) (q (q (w 0x16ac0ce85088d47 0x47a000c0010cf6 0xbdc2664509818e 0x14a217ac4cb05ea) (w 0xf24267467b871a 0x16d41c683da899f 0x7fc1fe85b10d5e 0x17042ca85210b7a)) (q (w 0x19aa000c00107b7 0x141c2ae45218722 0xcc22aec75d0b02 0xe6c362466b858e) (w 0x16ac0d1855c8737 0xbec01683328d87 0xb8e17183bc8d8b 0x15b41dec6b70eb9))))) (q (q (q (q (w 0xb0c2c246d5890e 0x10602081448587 0x61c0de81bb095a 0x15ec283850d0d26) (w 0x5b40ec875d0b02 0x148a36bc3910726 0x16042bd85070a1a 0x79e0b681d903ce)) (q (w 0x148e25783bd0b19 0x67c29181e70dad 0x79e1aa800103fe 0x16ac36bc55d0001) (w 0xb403a46f183ce 0x68c378402d8146 0x148a051c1e70b56 0x79e2d081ff0712))) (q (q (w 0x67405180010dae 0x28e051800103ce 0x6760d1855d0b55 0x600080a30d85) (w 0x136c051c1d3042d 0x148e36081e78b0e 0x1b5e0d486c383fe 0x1bc62c686b70d81)) (q (w 0xf6a384c1ff0145 0x13cc2a240018002 0x1d960b6864c87b7 0x1160b681d70089) (w 0x19c430082230df9 0x15b428284dc83af 0x16740d386fd008e 0x75e0b681d70b4e)))) (q (q (q (w 0x7fc111c1d10379 0x16841b7871900d6 0xe140eb816d07f6 0x121c2b6850f0712) (w 0x14520d3c4c9034e 0x7443d481bd0a1e 0x1ac0ff84dd82da 0x18ac30b836f0e32)) (q (w 0x75c1c28389034e 0x23c01a8052834f 0x185e144840e83af 0x1dd2338c0af06d1) (w 0x2bc01e41a7834e 0x1de61fd85a88edb 0x120a3bfc25f0ae1 0x13a40d347b587aa))) (q (q (w 0x1e8e3d18580834f 0x165a36ac6d5034d 0x169a0d2c6d5034a 0x169c0d381a30aba) (w 0x19c41b141a5834a 0x426281a4834f 0x1c640eb83268abb 0x61c02081ba8ce3)) (q (w 0x1454283850f008a 0x7441e384dd0a2e 0x12b41aa816d0346 0x13a425783930d9a) (w 0xe240dc404183fe 0x1042ae8619008b 0x68e1a4863e8083 0x19c226ec2f10661))))))) (q (q (q (q (q (q (w 0x167c181836f068e 0xe141c4838d0b42 0x69402085a90372 0x6e60cf8764834b) (w 0x1040ff81a50b3a 0xc0418187c08083 0x13a631b8186834b 0x67c05183bd0a29)) (q (w 0xc92020c04103fe 0x1f321dec301068a 0xbcc18b455d8082 0x18bc262855c8c6f) (w 0x16ac0ce80410002 0x75c19540418082 0x157602086a4833b 0x18fe11382a70489))) (q (q (w 0x42df84c50ab9 0x76c24b40018082 0x6a60d4870883b7 0x15760ff86f1095d) (w 0x17042ca86d70001 0x5429340018082 0x1060cf871e802b 0xd5a293c5110b0d)) (q (w 0x4322cac57b0a36 0xd6205ec0bd024a 0xb64373410d85e6 0x10f41f44125867e) (w 0x1a9612183bc8ce3 0xf3c36ac3d10011 0x1bc6055805e8daf 0x1d961e4816f0211)))) (q (q (q (w 0x13b23bec3cd0ef9 0x1e721e4c3c902de 0x1ef636481cb02a6 0x1f160e3812d0399) (w 0x188c3e4c3f50b55 0x1f3617984ca8f97 0x1f3e0f981f50039 0x936126824f0c75)) (q (w 0x10be00c8017085d 0x78e20f81e30931 0xda231dc38d0f59 0x1d4c24c47d185aa) (w 0x83224cc1e1077e 0x1b4439747d5804a 0x145e10b85170fb7 0x1f7605a80af0391))) (q (q (w 0x1a6408483d9062d 0x1f7e21e86da87b3 0xf6635b83d90925 0x1f8624386b90ddd) (w 0x46c20847e38342 0x3540ee81848fcb 0x81e103879a830b 0xcaa3f3c4e50ad5)) (q (w 0x10d418e47e98606 0x13a62748494886b 0x1bba34ec0470d39 0x61c28387eb8b02) (w 0x7323f6c1e1008e 0x84a3f7c11b0412 0x1adc37747f182b6 0x1fd607283ec8fe7))))) (q (q (q (q (w 0x14523fbc2f30631 0xe9425e47f98d6e 0x110420747fb88aa 0xe5c25747fd8532) (w 0x138e10184e28fff 0x20063f684790995 0xcc2401c4330959 0x12e2402c2f9070e)) (q (w 0x114c3f24807889e 0x5bc0c447e5879a 0xe341db416f81a2 0x6640d780dc8313) (w 0x24c0424809832a 0x20360f986ca9017 0xa7228bc1ad0a2d 0xe5c25542a7854e))) (q (q (w 0x204615a8244901f 0x1a417a84df0019 0x14aa006c04702de 0x1f4438c40498092) (w 0x3941f440698606 0x109c0fa84a282df 0x127c0f8864a83eb 0x5cc08442f58946)) (q (w 0x13ec26884cf00e6 0x51c26984eb0c72 0xb14052802b0116 0x14ec1ab810d095e) (w 0x43617e82fe8057 0xbf615b809f0039 0xbfe188830f0011 0x133e18083470649)))) (q (q (q (w 0x3a268c00f0501 0xb1c12844d3835e 0xb1e1c684ab0662 0x137e0f481eb0039) (w 0x71227dc11d0829 0x912295c1ed02ee 0x2041b447d18456 0x15e1a580569027)) (q (w 0x72a00ac01505c9 0xa6c1b148158102 0x206602a8198902f 0x198a40dc1d30929) (w 0x1a4c1cd46638622 0xb24335439b8582 0x19ae18784828593 0xcca0f2c1e5092d))) (q (q (w 0xcce25780a7814e 0x99201bc0370905 0x67c400481d845a 0xb8e1c882e29003) (w 0x124a093c12702c1 0xe3417883310f2a 0xee43a984928f2b 0x8740a081608ea7)) (q (w 0xc243484141842e 0x87608e841082c3 0x372348c1ed0949 0x76424a481f8182) (w 0x18d613186349043 0x14a189c3130905 0xe241db48238006 0x209e1808482904b)))))) (q (q (q (q (q (w 0x1bc2414c6ff004d 0xb4c40e46f18072 0x14260a88508903b 0x5ba27dc3d509f5) (w 0x87c28f482b8892 0x1fb60cf87ec8a3f 0xdfa3dfc3050f7d 0x9a1bdc37b0032)) (q (w 0xab4123437f82b2 0x16a2156c283050a 0xfcc2fa482d87ea 0x20c604d81fa905f) (w 0x20ce023819f00c9 0xe0a41ac4d50995 0xdac1b180930566 0xe4041471b8e36))) (q (q (w 0x20e600b8382906f 0x16c241dc2a9053d 0xb1438e483d87e6 0x12bc2558357028e) (w 0x16ba41fc6930a36 0x1d5c39048418eea 0x210e34987628eaf 0x5207dc0fb001d)) (q (w 0x8fc046824f083e 0xcc424984970312 0x1adc2a3873b0e6e 0x16342c8852d0a6e) (w 0xe3432d82f10b1e 0x236058803c802b 0x16c20c4c05d0011 0x1e40e5423f87f2)))) (q (q (q (w 0x211616983e68b23 0x12f2055c0ab106d 0x5f4004483788b6 0x8b414e484782fe) (w 0x2cc3b6484985a6 0x127a3b6c47f08fa 0x54c08f41f583ea 0x47e207841307aa)) (q (w 0x1e82425c36d06d1 0xcc02f47a1816a 0xd8c04980aa909b 0xb5c184836b02c2) (w 0x213e21384108157 0x1eba0fcc09f03f1 0xe9c01348518672 0x215609c819890a7))) (q (q (w 0x37a42bc7cf0942 0xdb400e4859826e 0x1084209485b86e2 0xbc43f3848690bb) (w 0x714056880a8fcf 0xfc4298480b8396 0x110422180268a63 0x7bc08981c490bf)) (q (w 0x2186042801d015a 0x1b3625686cd0e39 0x154238ec3010b91 0x15461e285790836) (w 0x183a2bcc4c105e9 0x7bc36548638e42 0x13042bc871710cb 0x7c40f7801c8af3))))) (q (q (q (q (w 0x1204028819883e3 0x72c056808490cf 0x3640f9819890d3 0x210c2bd486b8902) (w 0xfa401483ea9087 0x21b621587ce8053 0x64a437c4a3093e 0x203424f487181ae)) (q (w 0xd2c24e480d8942 0x1c5c436880c90e7 0x21d61a38766901b 0xd8c03c82950039) (w 0x21e6181871910ef 0x7243bc87706c9 0x1e04267809b056a 0x10d621b843490f7))) (q (q (w 0x30e06480c30201 0x5a243ec261004d 0x4d62388469026a 0xc36186830b0011) (w 0xfba43fc14d08dd 0x97c004488184be 0xca42b380529107 0x159e226866680a7)) (q (w 0x76441085270379 0x149e1fd859a83b3 0x9a2cdc4c11019 0xfb2333c3ab0752) (w 0x11fc0cb480d84b6 0x221e22784bc910b 0x1cec18b82f30c0d 0xfc35081869113)))) (q (q (q (w 0x1e1c1b446a18656 0x1282034c30300d2 0x205a0f9c1f3085a 0x55c1094817861e) (w 0x164626f85909117 0x5dc20884230f3e 0x223e1c6860c911b 0x1822448c3d10905)) (q (w 0xe343074893871a 0x20b431048958c5e 0x64e0d78192912f 0x120a438c1af10e1) (w 0x23c04148998192 0x56c0a984109137 0x227e1058026913b 0x98a066c1190199))) (q (q (w 0x14fc2d44119866e 0x188a29fc5e50b7e 0x226a450c5f707e6 0xbfc1b1489b806a) (w 0x10cc31048a3874a 0x89413148a58c4e 0x22a61138008914f 0xd0a111c16d0445)) (q (w 0x5ec3a648ab8de2 0x204e18888128e9b 0x662456c02705aa 0x2b404148af89be) (w 0x21fa041c36b0126 0xf4004487f82b6 0x22ce01d836a9163 0x22d604e809f0331))))))))) (q (q (q (q (q (q (q (q (w 0x22de0bc817b0011 0xc3c002829b0105 0x178c3ae85bc8107 0xd6c25a840e9173) (w 0x22f639585da9177 0x4f2457c177115d 0x142a45fc153029a 0x1782285c4970e42)) (q (w 0x7fc2f248c183fe 0x91415983629187 0xff42d348c58c7e 0x2bc44d48c78be6) (w 0x182c46086e09193 0x1e163c285ac9197 0xda2466c5a30011 0x72464c3631192))) (q (q (w 0x233603b807d119a 0x233e1ea81150829 0xcfc468c0330011 0x235616b878691a7) (w 0x188246bc4bd06c6 0x1f400448d987e2 0x23760da854891b7 0x3f600881b301f9)) (q (w 0x22f246fc38d0bb5 0x1a8c30248bd8ec6 0x223e447862c8d47 0x1aaa470c1ff0bbd) (w 0xe400446ab8612 0x99616c82648073 0x12bc460843311c1 0x189c0d485a49183)))) (q (q (q (w 0x7842d741a98bc2 0x1bbc2d745e183a6 0x1b02471c49703a6 0x1a6439d48439086) (w 0x15fe012857e91cb 0x1692066c0cd004d 0x732473c62507f6 0x154c20248e9823a)) (q (w 0x3340738026880b 0x732066c17d07a2 0x5f447448eb80fe 0x23b6261856291d3) (w 0x11be16782dd08dd 0x23be2f983f30c3d 0x189a460c8c10955 0x10cc2e74627878a))) (q (q (w 0x23b401348f18956 0x17c41fe85a491e7 0x17d41fe85a88b4b 0x23de0bb848291eb) (w 0x175247cc6ef0b75 0x1c8430e48fb83fe 0x9c03f836a91fb 0x482480c30f11ff)) (q (w 0x240e36481cb02a6 0x24161b582a909be 0x9a41cc01b1071 0xa5c0044907852e) (w 0x24263e2885a852f 0xc72485c36d115d 0xd44192490d8872 0x244640e8342921f))))) (q (q (q (q (w 0x216c04f82a90705 0x198c3e281c706d6 0x241433149138102 0xcaa482c1770102) (w 0x5fc40a491590b6 0x245e03f8026902b 0x228a48cc3a50ce5 0xa7c4094297852e)) (q (w 0x246e42d87189147 0x245618180511229 0x67648d885b0339 0x1fa248ec09306d5) (w 0x1c9c2dc491f809e 0x24860eb87e88e4f 0x138a0efc1df042d 0x4ac40f41e583ca))) (q (q (w 0x1e408b801c89c7 0x184a40fc1c7038a 0x1f3c252461383b6 0x90c1b682b89247) (w 0xae6211829505d6 0x207e0bb84df103d 0x79243cc85b10f1 0x5fc48941e58402)) (q (w 0xf540be8654924b 0xe8c08d80268cab 0x5fc48986bd039a 0x4f2493c3090102) (w 0x7a40b3811701b6 0x5dc2c8801c9253 0x24ae03c836a8b23 0x5fc489808d004d)))) (q (q (q (w 0x244e04e801c811b 0x175a27dc29509f5 0x1b042ef492d8d82 0xf4c14d853c925f) (w 0x138448684ac9263 0xe441c981db0c26 0x1386212892883b7 0x8560e881a10429)) (q (w 0x120a111c06b0445 0x171a309c74702fe 0x1a43f4474785e2 0x127c32587830122) (w 0x1a61b7871703aa 0x71a486c10f0389 0x5f40e5492982a6 0x13ee21184fa9267))) (q (q (w 0x21e23c5c78b116d 0x204004453d8a7a 0x54406380ea90f3 0x183c36085da926b) (w 0x24e61d084b6926f 0x2452496c92d0be9 0x1ddc40a4915802e 0x16b23bbc47d0102)) (q (w 0x1954004468b8d16 0x36442d493b8412 0x15263f48549032e 0x12da484c35d1211) (w 0x1e7c3fe493d887e 0x24f6260893c927f 0x54c42e835b03a9 0x14f614c853c9283)))))) (q (q (q (q (q (w 0xa6449f891d0c85 0x1fa4056889a923b 0xaa41b547198e32 0x249618889249137) (w 0x2aa4a1c20b0012 0xf0c2dc40ab85b6 0x171c26585ac928b 0x1d627e80748997)) (q (w 0x183227ec0230fa9 0x10a446740d381a6 0x9a1afc65906be 0x10cc30244298cea) (w 0x10cc2fb47d58bfe 0xff42cf44338be2 0x181411e85f68b3f 0x181434e86108be3))) (q (q (w 0x233e46181b88d3b 0x1794301862f0b7e 0x25260ab80ea928f 0xd941b1881d1155) (w 0xfcc2fb494b8612 0x175e1f985d6929b 0x128a4a7c0d70a99 0x1964437486d90da)) (q (w 0x16624a8c4c503e6 0xff42d5495387ea 0x224c2ae43fd8bee 0x16ae2ef86210c46) (w 0x18142fc838d0ab9 0x5431d48938c06 0x175444985d30b92 0x16ae2e185ab0c77)))) (q (q (q (w 0x16cc47187f9078d 0x1d2449c6030c0a 0x1a2c21c80bd00de 0x12b40dd81bd0b5a) (w 0x143417b8803040e 0x15ec28384ed0d26 0x1e1447181d30b02 0x6e42df406f83fe)) (q (w 0x1be0ff806f00eb 0xf0c44980bd8baa 0x175c0cd8703035e 0x12342d586af06aa) (w 0x23840f3892e8373 0x10e62ef86210c46 0x6e6246819b0372 0x1d022dfc65b0be9))) (q (q (w 0x1fb2345c60f112a 0x233c31747ed82da 0x2002401c8930fda 0x179447188cf8dc6) (w 0x200e40185d912ab 0x2f2449c8930bb1 0x2554449819b0786 0x170a05ec3551126)) (q (w 0x139e273863b8c76 0x5ac23c866f0329 0x10ce1f984328cdf 0x2344004817b1011) (w 0xdac40e829b0686 0x6f403584330762 0x15ec296850d0cde 0x74c36088430b02))))) (q (q (q (q (w 0xd240ff84e70612 0x20e40fc863b0912 0x18ec1a4882f0372 0x6e631d8349129a) (w 0xd240dc88031079 0x18ec1a485d70c76 0x202406284828373 0xabc1c1809d116a)) (q (w 0x1e2c129870d050e 0x7e40d784d30e06 0x123c184833b1072 0x1ba0fcc63b0372) (w 0x224c05e85c1128a 0x123c0cd835503f2 0x6bc4a9406f8372 0x7e405e85ae83f3))) (q (q (w 0x1be0dc848f00de 0x17320dcc19b0871 0x23c02a406f80de 0xd244a5408f806a) (w 0x1bc31d81f9891e 0x1b840fc86088867 0x2384497857b0d26 0x1bc21986210c46)) (q (w 0x161c0ed877483f3 0x144420e841f0b1a 0x1ac37581d90a1e 0x16cc0b681ff06ca) (w 0x1b0c2ea41d98bb2 0x76e0cd81af12a6 0x16ba0ecc1d90c09 0x136c0cd80bd0e12)))) (q (q (q (w 0x170205ec8e30b0e 0x160429680bd1002 0x1bc0ed81d911c6 0x1be2d5830903f2) (w 0x230c03a81af1059 0x1bc2f286030c5e 0x1be0fc81b903f2 0x182a03ac6830bfd)) (q (w 0x155403a82f10d06 0x1d62c0858309da 0x2b414482ef06d5 0x1e14106807509da) (w 0x24441b540758b02 0xd2401380ad0162 0x1d428540bd8612 0x2f421886f30806))) (q (q (w 0x246433e844d093a 0x1d603784c30976 0x161c26d80a312a5 0x1d40d785cd0a16) (w 0x12340cd81fd0de6 0x174c03784c30976 0x1d62cf85ea80df 0x16ca0dcc4fd0979)) (q (w 0x7662fc8605057a 0x76e3ae86e30e45 0x170431787ed0bcd 0x113405e41f98c0a) (w 0x2f625b84bb1232 0x170c2e3864d0b59 0x12ec0fe82bd8f0a 0x254425f848d0336))))))) (q (q (q (q (q (q (w 0x141c38f441d80de 0x16b434e84ad0b1e 0x11740ac80ff0336 0xb440e781370862) (w 0x192c0b384a108d6 0xa020acc3750cb2 0x1c0416982cb01f6 0x91c1b38231069a)) (q (w 0xc3c048848d0916 0xaec251864b0856 0x76207dc4c5093e 0x131407d800102b2) (w 0x10742e188fb12a2 0x603789510f0a 0x3ee23982d105d9 0xdd432c81670c96))) (q (q (w 0x123415d81b106e6 0x131400083090d5e 0x3ea000c06f12a2 0x196432584a10266) (w 0x22620acc37306ea 0x404075835f07aa 0x123424581b104fa 0x11ac2218473026e)) (q (w 0x19644a881590266 0x13140ea84210942 0x1872000c06f0002 0xe343c7406f87e2) (w 0x7661f8862281d7 0xbf2123c38f0771 0x89c153427d8276 0x46616c8118844f)))) (q (q (q (w 0x212a153c3d50f65 0x4ec43d42bb8606 0xd7e0bc887085fb 0x198a041c083102d) (w 0x8242b3438f915a 0x107e22b893a883b 0x1ef2219c3a51239 0x6c42b443982ee)) (q (w 0x12260bb890288bb 0x16da043c861010d 0x20404644e7833e 0x360cf800c811b) (w 0x105c44e82ab1091 0x1b641f7802702a6 0x201c36f84b70756 0x14462278939079a))) (q (q (w 0x21a17ec27d05f9 0xbcc01540878006 0x139428180408057 0x18040e8816d05e2) (w 0xf0c00085e30c1a 0x1d3a020c0010c3e 0x9c0e884e7089a 0xd3424e44e582da)) (q (w 0xe9c1d284e489cf 0x139602085c70986 0x163c27682f10b91 0x13940b685d50f5a) (w 0x139602085c7070a 0x13942ec87410bb5 0x12e2272c041070a 0x12e2281c4c3089a))))) (q (q (q (q (w 0x10fc0ea84211176 0x155626183c10806 0xac623882b108d5 0x17f42ef81db0c41) (w 0xa8a0edc3c30c12 0x884362802d017e 0x19ec19881bd0376 0x163c2c685370a1e)) (q (w 0x188c47087750092 0x177c0ed81d10aaa 0x11dc1e185fd0c12 0xe141aa84e508ea) (w 0x25042b3402d8082 0xb601685d08083 0x136c28181fd0145 0x174c2858587004e))) (q (q (w 0x174c0f3881a8093 0x8340a6846b0832 0x12421f84b903fa 0xe94261848d0336) (w 0x16b2024c001074e 0x1752024c04912a2 0x2fe1c285d30aba 0xbc42c7878509d9)) (q (w 0x25442e085b51082 0x41c28049017e 0x2fe16186c08093 0x1adc08486ed0cdd) (w 0x1242e341db8d32 0x17341e185c3005a 0x149417283be8093 0x5cc11e823b099a)))) (q (q (q (w 0x151c39d87d902ea 0x16042c2852d01a6 0xbc405f86c10716 0x12430085e30c1a) (w 0x1964436865081a7 0x18ac0b9c4c103e6 0x12401685bd01a6 0xb6024861f0786)) (q (w 0x18b444785890ee9 0xb602485e3005a 0x130c476889f0975 0x34e37a86ee8093) (w 0x5d614d811d0011 0x5d414f80070241 0xe0c0e5809d011a 0xdac15487a71072))) (q (q (w 0x5d6010807f06ca 0x79e14c892b127d 0x122110c8cf0ddd 0x23b4261891910a6) (w 0xa8e242802d0093 0x1952172c3d30cd5 0x12bc25581fd0862 0x11c611085c68717)) (q (w 0xa8c238868b0c05 0x20c401e42a38b5a 0x11c60bf87a10f8a 0x110417286870011) (w 0x192c25044778532 0xbd41b9837503e2 0xb415184e5898a 0xa6c20b42a3890a)))))) (q (q (q (q (q (w 0x115c08d841f07a6 0x149614d8900883f 0x107c0bf80810fdd 0x13cc283800c883f) (w 0xe9c25d45558a5a 0x167e33c8583804e 0x16ae1d3820b0975 0x4820acc15905e9)) (q (w 0x1e424445af8f8a 0xf22dbc4df003a 0x2043d78489031e 0x250a244c177120a) (w 0x244c0ca45d7874e 0x24941b581bf052a 0x204188817710ee 0x18b614a84de8c13))) (q (q (w 0x138c06e81371029 0x4de172800881bb 0x110e221811b1119 0xb41518177026d) (w 0x1ebc046463b890a 0x19360408311007a 0x64440a87a10c11 0x18260bb80230c9a)) (q (w 0xe3c0e3827d0ff9 0x19460408213004e 0x1604335c4970ba5 0x14ca337c7370a5a) (w 0xc44241453385e2 0x121401681770c76 0x19bc2e3463b8546 0x64c33dc03f039e)))) (q (q (q (w 0x138401186090c9a 0x5dc4a88137035e 0x64e242802d0546 0x14d40ed85bf0c41) (w 0xa0402c82f10a52 0xf040c880f9007a 0xfc33740f988fa 0x11b42e380f9110a)) (q (w 0xb9c1c28267039e 0x24940e3870d04fa 0x84c013838f103e 0x6bc1e9819310be) (w 0x254431d81370102 0x121401682a302ee 0xdac14a859081f3 0x20407c857f0236))) (q (q (w 0xb40bb84e1026e 0x18ec23e82a3090a 0x1ddc316836a81f3 0x1db20c8c08108fa) (w 0x6440bb87a10cf6 0x9f40b4846c8327 0xe3c3e281c7059e 0x6440408213004e)) (q (w 0x3e409b819310be 0xa8c0bb89510c76 0x6442bf8485005a 0xb40bb863b026e) (w 0x137a07cc2a3090a 0x9c03f81cb09f6 0x474221888d0882 0x3e209bc17707aa))))) (q (q (q (q (w 0xb415181370092 0x229439a40f9890a 0x64e3178895026f 0x1d441c681db0e7d) (w 0x64e17884030326 0x17543ca83e10e55 0x64c2e981db0b1a 0x3e40d782f10806)) (q (w 0x64e2e682a312a2 0x1d5a0edc4c30e71 0x1f542ff8603071a 0x76c0c985fd0c0a) (w 0x64e151895101f2 0x1a4c3e480eb0b9d 0x225c3db84930af6 0xa8c4a880f90b9a))) (q (q (w 0x121401680490326 0x4ec0fd40498b92 0x38609c80e081f3 0xcf411686f106d5) (w 0x16b20c9c3090676 0x8ac15641fb9066 0x20ec1b2422b8506 0x94c378828386d6)) (q (w 0xc2419d833d04ae 0xab609081c88547 0x174c173c6ef0b59 0xf0647885cc871f) (w 0xfcc2d885550fd5 0x56626281588883 0x20ba221c17d0f69 0x42c0ac80ed0882)))) (q (q (q (w 0x594081410b8b9a 0x1af41d186d9004e 0x2449380810322 0x5dc24183b105ca) (w 0xdaa081c0110612 0xf02172c3091156 0x110624b857b0d26 0x73c2e982e5070a)) (q (w 0x8cc1178055032a 0x35c2db83d70032 0x40c309854d01b6 0x42c0bb81af0906) (w 0x22840ac80490612 0x19440a9881480ab 0x174493817f0eee 0xc2419e81930012))) (q (q (w 0x64c00486630f4e 0x40e11085ac80bb 0x42e004805f0f19 0x72c25781cf0eb5) (w 0x20401381fd02a6 0xe8c085892702fe 0x174c02e8385073e 0xc2422186af098a)) (q (w 0x12402a83490d2e 0x4dc08185c680bb 0x1abc26282a3070a 0x12402a83490d2e) (w 0x1c1402ac5d500ba 0x11a40a7816880bb 0x73c35a410388e6 0x54e49481ca826f)))))))) (q (q (q (q (q (q (q (w 0xd2424780550361 0x54a0acc05d0092 0x2144013803d031e 0x2404081910746) (w 0xc240bb84830886 0x206403c81528323 0x11043e5419382ee 0x9c0628193039e)) (q (w 0x225c1eb83850746 0x94c0c882a30c26 0x134c241822b04ae 0x1394247815902ee) (w 0x1241a480550612 0x1adc471405580ba 0x5663d6858d00bb 0x17540c8c5890f59))) (q (q (w 0x602a8001070a 0xe8426180bd0915 0x1492024c0490002 0x2202ac0210046) (w 0x15403f892511d2 0x64e3a385c8817b 0x183a117c28b0b99 0x95e30585b50d02)) (q (w 0x5a409481330389 0x12bc37a84948517 0x9f4155836685cb 0x1b920e0c4df0382) (w 0x4bc40a436782fe 0x1106169827e87af 0xb6e1f482db07d5 0xf9a16bc2d71089)))) (q (q (q (w 0x9a24ac3eb06fe 0xfa407380c711d6 0x2f43f2802681cf 0x5440aa83e8817b) (w 0x134e12e863c82ab 0x1fc47b87a70391 0x11241bf830f0242 0x1241f583e70012)) (q (w 0x1a9a1bfc4e51072 0x1e7c004807905fe 0x2205ec925017a 0xd9403f8495045a) (w 0xabc23644e186c6 0xfa41c1814b056e 0x24041b5844900f2 0xc3c270837f045a))) (q (q (w 0x249402480bd0012 0x2e405b40bd89ca 0x27c118437f80c2 0x1fc0e3837f0032) (w 0x1c4c0738027087a 0x249402480bd02fa 0x8f42f544e189ca 0x14b42e38795062e)) (q (w 0xff42e984970b02 0xb3420c848305de 0x1e440e782490516 0x974004817d01c6) (w 0x111c16d882907ce 0x1b5c2708023004a 0x138627289250092 0x2f427dc17d1121))))) (q (q (q (q (w 0x138418486d70df6 0x2f602484e5124a 0x2740bf81530119 0xaa414d83830012) (w 0x23dc1b2836b0f4e 0x1b6433f83e8811b 0xc4404644e1892a 0x15603f80550012)) (q (w 0x1f92046c8f702e9 0x23401380cd01c2 0x3360be804911ee 0x72a070c89b0e59) (w 0x114434341138226 0x27c40a41758532 0x13821c1c3830242 0x79a02ac04900aa))) (q (q (w 0x156272805505fe 0xbc427683d90c4d 0x12b412b858f0b1a 0x1aac21885c70baa) (w 0xa24004822d07ce 0x2341b5816b02fe 0x1fc02a81fd11ee 0x2f402484e10162)) (q (w 0x97443c405589ca 0x111c16b83e706d6 0x15602482ff00aa 0x174c172838d0b91) (w 0x3340e783090baa 0x1e407184190396 0xa9c0ba83e90822 0x2f40fe843d023a)))) (q (q (q (w 0x1540be84e50092 0x5d600c87a4819b 0x10120f3c7a70462 0x174c2c6841b078a) (w 0x10c42ea84ad0b9e 0x72c08380c707d2 0x1fc06681fd03ce 0x13940be804909c2)) (q (w 0x19aa12bc055017a 0x12b4172c58d0d6e 0x72c0e783d98baa 0xf9c1f58431018e) (w 0x6bc4a7440582fa 0x22d411845258006 0x72c06088190032 0xf62294c17d0006))) (q (q (w 0xf660e783e90862 0x5a41ec83e508d9 0x137c0f481c105d6 0x101413185250a52) (w 0x1fc046830904ae 0x139405e81fd09c2 0x154389817d000e 0x84a046c0cd0092)) (q (w 0x154389808d0046 0x198a02ac049017a 0xe0a046c08101c2 0xdac41c80250526) (w 0x1b5c0408663011a 0x15423e83d1079a 0x104202ac04909ca 0xf9a05ec117084a)))))) (q (q (q (q (q (w 0xfa2066c2d905ba 0x22070c14f0296 0x46c20b83670536 0x16bc0e6414b88a6) (w 0x2cc05a8470829f 0xed444184948383 0xd9a12bc0cd000a 0x95c004802702aa)) (q (w 0xe3a0aac0cd09c2 0x12ac2c682578d6e 0xe141f384310baa 0x15427282ff11ee) (w 0x4843ee42938092 0x8b40d388390f4e 0x1fc0e080090526 0x139402a81550042))) (q (q (w 0x55602482ff11ee 0x52e270814b004d 0x14d42e481930661 0x9240a583a304ae) (w 0xbfc47b81550efa 0x15406684e5070a 0xb94255414b8092 0x18a42a8862e82ab)) (q (w 0x73c083843102aa 0x1e840e688e901ce 0x1c4c013807f016a 0x1394066814b02fa) (w 0x39e02a83850092 0x12aa083c4e30395 0x1c4c013414b8eb6 0x240bf814e82ab)))) (q (q (q (w 0x5441b341a78042 0xa4e109814e8383 0x8aa172c6590f4d 0x8ae12d8349001e) (w 0xe0e0ba87a71145 0xcdc01e818f091d 0x1b640e0418f8672 0x54c1c1818f07da)) (q (w 0xa4c01284490afe 0x11f402a86d70102 0xf341e883cf08fe 0x63e272804901ce) (w 0x69a0e0c27d08d9 0xf340c7807f016a 0x15407383cf07a2 0x9741f340558092))) (q (q (w 0x82441b40e788b2 0x2412a8570831f 0x2464013429388b6 0xe3e02a84c311da) (w 0xd940f388390559 0x175c0a7830f02ee 0x82c1d380210046 0x7ac1bf42ad80fe)) (q (w 0x22440e3830903ce 0x12fc49282ad02fa 0x82c03f85ab110e 0x1541c78023074e) (w 0x114c20b41e78092 0xe3e1318494855b 0x120a0b7c45302dd 0xe9436e43d982f6))))) (q (q (q (q (w 0x114e0d8848c880b 0x1134281814d0561 0xe9c106447190e6 0x1c1225fc67d0972) (w 0x8cc3b544e390e6 0xdac1418005000e 0x160c10684b5015a 0xc0c25f84e303b6)) (q (w 0x2464238859f08e2 0xac40b280268467 0x10fc37983a709c6 0x8ce119891910e6) (w 0xc9a238c34b0d2d 0x21e225ac3031192 0xa6429e836b07a6 0x12fe18183a508aa))) (q (q (w 0x8ca0cec3030339 0x130c24642338986 0x82c03f837e89c7 0x198c190803c89cb) (w 0x5fc040894300c6 0x19f2031c303000a 0x14a61198525888a 0x4661f683cf0231)) (q (w 0x14a41d283a711e5 0x15361e782628a53 0xf9a0dcc4590371 0x8b42b8455184c6) (w 0x2b4141836b0aab 0x4ac0e54583897a 0x16460bb88af03d2 0x1382297c52f004d)))) (q (q (q (w 0xe9c10681570232 0x127420284b70972 0x8cc29484c3088a 0xf3c07389008233) (w 0x46643981188467 0x722202c303121d 0x43c0b182ed0382 0x101442d836d06ba)) (q (w 0x111429780270966 0x70608c83a5074e 0x72616b83d1052d 0xf5a073c3cf01cd) (w 0x3a40b3846d0276 0xdac16582d307da 0x231a14bc0090102 0xfa407182cb8a4e))) (q (q (w 0xc0c42d829707a2 0x198c0e4435d804e 0x39c1ae83d786c6 0x111425e820b004e) (w 0x46418181c1031e 0x231431f82328383 0x20415d4233831e 0x12542b887d10012)) (q (w 0xe9c0aa88a7088a 0x70431f8233074a 0x134c01341558606 0x15341f641c1879e) (w 0x116c119c0e507d2 0xd7626080688577 0x141435b850b0a7d 0xb2e15d82ca880b))))))) (q (q (q (q (q (q (w 0x4641d383a5004e 0x1b5c31a8008893b 0x14a622284bc89a7 0xfb2297c0230b05) (w 0x8340dc815704c6 0x1f0c34f453f897a 0x101646384050a9b 0x6e429f83cf09c1)) (q (w 0x554181852f097a 0x154229fc445093a 0x127444380830866 0x113c1e681550606) (w 0x1f414141558a7e 0x246c0018296893b 0xd0c28986f100be 0x63c336802704c2))) (q (q (w 0x55422283a10606 0xd8c31f87188a27 0x11142f483a10606 0x209a29fc51302aa) (w 0xfbc12f82830076 0x1b641b883a10606 0xe840dc403b8bd2 0x1d3407e840484bf)) (q (w 0x1b5c23681390276 0x1b64176803b029a 0xd7408c825f004e 0x17a429f836d10b6) (w 0x14bc0aa8513088a 0x5541d08303088a 0x14f433680268077 0x113c1e683a1031e)))) (q (q (q (w 0x4ee38c888681fb 0x104412fc12908d9 0x216c1b6879f05da 0x113c462813b06e2) (w 0xe8444380fd0106 0xec1e683030866 0x4e4236403b82aa 0x1872041c167020a)) (q (w 0x17ba07ec3f10e4e 0xec09dc3f107f2 0xee01d811911de 0x4020aac3f10b99) (w 0x97c20943ef81b6 0xc0c490836484bf 0xa6434384be880b 0x1e7c46644bf88aa))) (q (q (w 0xd8c1b2829500ee 0x95411a4077902e 0x1adc24987788a27 0x14be3e184870ada) (w 0x14f6105807f0f89 0xec1a2800300c5 0x14fe104890c80c7 0xa0e169822d0505)) (q (w 0x2152169c1b301fd 0x1f5c2d3459f84fa 0x1adc07e45a78a62 0x17442e9872f0ada) (w 0x16be39785d081fb 0x170a2d8c1550ba1 0x1adc2e785d30b16 0x1cbc2dbc56d0b17))))) (q (q (q (q (w 0x1d0c2e845bf8ba2 0x17ae22283ec8baf 0x17be1c281190bad 0x464304c35d0b7d) (w 0x175e1c285d68c27 0x12f2202c5ef0809 0x18242f7844d0412 0xd1415146098232)) (q (w 0xba4220461d8076 0x189e10584bc8883 0x234040844106d5 0x241c49980088883) (w 0x3e409782df06c2 0x59c041846d04ee 0x9642d3408385d2 0x14a13bc00f0502))) (q (q (w 0x9c17482770106 0x6cc42d83710606 0xc0c03184408107 0x20a031c35d0076) (w 0x18c304835d0c4e 0x46401d85ef080a 0x112c27280268107 0xdc430e80630106)) (q (w 0x18e30485ef080a 0xa42041c28306d5 0x178c31588b90ff2 0x18c30941b38b7a) (w 0x9de24e802680c7 0x198c3c381c901f9 0x4641ae830306c6 0xa5a0e4c5ef00c6)))) (q (q (q (w 0xc0c414802707a2 0x12f410480fd0076 0x17bc0e4885b0c4e 0x18c120811906ba) (w 0x112c47f40fd8076 0xc0c07e88d5089a 0x18e30980630bde 0xd9403f86770979)) (q (w 0xf5c2d840fd8606 0xc0c08c80fd0393 0x1c6425e40fd8bde 0x16fa07ec5ef01fa) (w 0x3f4226844b122e 0x17bc1b2811906ba 0x7243c340fd8606 0xc0c2f7836301fa))) (q (q (w 0x83446b41c98232 0x1e1c01180250392 0x17bc181836301fa 0x1adc24985d281fb) (w 0x10642d7856d0393 0xa1c007816708da 0x4c423642838642 0xba414188af0b3e)) (q (w 0x5dc26f853f004e 0x14f429f80270896 0x4641ae817709be 0x18c07e836d10b6) (w 0x4641ae85bf0076 0x65406d81b48263 0x4640bb84df115e 0xdb409883230c26)))))) (q (q (q (q (q (w 0x18e03180fd10b6 0x55207ec00504ed 0x4642e84131879a 0x221c1e684e084ef) (w 0x554141c021004a 0x9de13b85ef00c6 0x1dc13b8643004d 0xc0c03185ef087e)) (q (w 0x12fc33c84bc80ef 0xf344144291887e 0xba414c825e85bf 0x216c1b8879f004e) (w 0xec13b8077087e 0x1742b6425f80c6 0x6ca02ec5d30e5e 0xa4402e84bd03fa))) (q (q (w 0x10fc2f7811906ba 0x2c425e405d80c6 0x23340bd804f007a 0xc0c02e825f0012) (w 0x24c42f7803b0572 0x10fc1b8879f0b46 0xee03b885b00c6 0x23d420d852f118d)) (q (w 0xf610485670b4a 0xf1403a87e70ba1 0xe843c285a50ad2 0xaec01e803b08c2) (w 0x54a01ec3a1074a 0x2040bf85670706 0x176002803b0412 0x57409c84b308d5)))) (q (q (q (w 0xb4c226879301be 0x18e389816501ca 0xbc4084854d0ba1 0x1e1427c88e7078a) (w 0xa4c02e806308c2 0xe8401d803d0e26 0x1ae4285403d874a 0xe941d082ca80bb)) (q (w 0x9f4155881280c7 0x52426f82eb08da 0x82404083670d92 0x162c29a4075889a) (w 0x1fd412485c909ba 0xfec05f859880ef 0x137449b40df8ef2 0x15b42b586b70582))) (q (q (w 0x113403b80de8233 0x18ac05f85e280ef 0xa4c03a85c700ee 0xf40b980630e26) (w 0xf601d83a1070a 0xf430083f70bf9 0xf409d40638076 0x187c32d85f280eb)) (q (w 0xe1403180750c1a 0x1bf2031c03d0742 0x18c4243407589ae 0x23641f888fc80ef) (w 0x37e397856d0d6e 0x191209cc41d007a 0x13741db8247049e 0x14b429b85470fb2))))) (q (q (q (q (w 0xbc439085810b0a 0x183430f86010c56 0xe1420e81390c4a 0xe8401e803b027e) (w 0xb2031c06304d2 0xe8401d806302aa 0x1d0c016403d807a 0xac4139870a80c7)) (q (w 0x55c0a6848b07da 0xf402485030986 0xf61d2803b089a 0x10622b84c10081) (w 0x106420881510df1 0x16740e981ab0afa 0x107c01d86030bb2 0x1041e6882b08ae))) (q (q (w 0x46431984868273 0x107c1d083850272 0x92402083cd1056 0x1062e8803d0efa) (w 0x18a08cc6c10ba5 0xe8401e841f0082 0x1382020c03b070a 0x1241e683a7074a)) (q (w 0xf340b740638076 0x10403185028273 0x1dc401ec65f007a 0xf422686688083) (w 0x63c14185be80c7 0x17440aa8063007a 0x4ee06d819880c7 0x4fe19e825b06a5)))) (q (q (w 0x12422d803d0cf9 0xb6a031c03b00c6 0x171a0abc3d101c6 0x16ac214416f8076) (w 0xf4031817f8982 0x18c43c287e6831f 0x63c2e683cb02e6 0x1043dc804102de)) (w 0xb2037c04100de 0xf401d806f02fe 0x16c04100c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144051209986597076),(5,153936527171604),(6,102770059122647514674012200),(10,14130777986340582252629),(15,222656339492894),(20,8523413693230766112934),(21,8458710629300250970653264991240213),(22,1148557008905658582),(27,124258908020883),(28,106663500800151),(29,17114554581),(30,17114587355),(34,69825095753781),(36,136904634491092),(41,7969952822025031942290),(42,1144051209248342203),(43,9187455940339495567509),(46,207273646833789),(49,17114554543),(52,140754468692181),(54,140754200207561),(56,128657827389637),(58,8120942645),(59,25234407545),(65,8634076146023964139674),(67,76472601789873624123146395),(68,140204713124055),(70,70730351788228314702241939),(71,14228349077),(80,1017928977594400948),(81,1441220604396527672),(83,12617996332616565383199),(85,77077839544019371282784442),(94,1071985919098577069),(95,8389378107),(97,806241101665296520),(102,127008761438415),(105,25703718965),(110,8080516169785152913555),(111,138554170458233),(112,127008761061551),(115,140203236384963),(117,1720444883825385559),(124,1135037410910306460),(125,1153051260670771376),(126,70730351788228314702135443),(129,1153051260938977448),(131,6936818042712920203418),(132,229254751731762),(133,65289927305008104080654482),(134,218259165700130),(137,6936818042713255731354),(140,25503432763),(143,71939794188730202729169068),(146,569519823655680271254642270358),(147,1369127825113989160),(152,15772442745),(154,1153052360450621608),(155,27985944701),(156,129208119845033),(157,6936791021115491557524),(159,614088083142954120394057506966),(160,11807285334449940955176),(162,274849892430181496961257136146),(165,572025879535534140),(167,70729171052474814881349786),(169,846779546229661850),(170,1884281),(171,127007485927587),(172,837768495261261918),(176,1148538315932745878),(186,138552223965364),(194,1387139475112869933),(196,968380583385489559),(200,12483289182),(201,14363033683),(206,8191340774156578226348),(209,9187519002281500098761),(210,139652272644191),(211,70729318639943150436868250),(212,96723363782128062251917418),(220,1148544913472348346),(224,69823546702512806597869726),(228,27986460780),(234,140754468823260),(235,12080865429),(236,139653412798585),(237,140204444131497),(239,1441185969377550365),(241,25502392365),(242,114852638899377333298782252),(243,136903896236219),(248,139101912670395),(249,140754468380845),(250,1153060608600146101),(252,9372081013111265853566),(253,153943708180502),(258,119860189937705),(259,210015244214303),(263,17047216314),(264,1121514519010992287),(266,11806461176817845182512),(270,8781713157805590405283),(272,8389304373),(273,1414215499306721333),(275,119860593516741),(277,75264155689208047080120488),(279,1884360),(280,70730351792736862132076698),(281,71939609626716073086017705),(284,20106297634198736015212106583418060828),(287,109963243364404),(294,31133049908326391303356434),(299,27986460852),(306,1035950523265114306),(307,1035950524204638402),(317,1153060608599883932),(318,15906611389),(325,7010605019008362463400),(331,323987199270348919887083909996295686037666),(337,8634076146024366923977),(339,1071985916481134748),(342,8671010170415783207082),(344,1153052360316616880),(350,954865387664031800),(351,210015244394575),(352,3383639),(353,3121246),(355,7748727318113949533057877208006722),(356,1540292101295194191),(358,8707827083075684679856),(360,140753327743152),(363,127008761307339),(367,8781708652005261951134),(369,193522569961545),(370,8154447285458933547180),(371,25502843005),(378,140754468700347),(382,1121526613773295805),(383,14698569890),(390,14430134434),(393,8338910223697456808099),(398,213860246470686),(409,115465033918152339079446559),(431,1121499673456353443),(445,138553297944788),(446,995415378645057725),(447,67103279050846817729331346),(453,14094370921041806483550),(455,69823804974949734934921374),(458,186923084324937),(461,1860056470931521615),(470,139652943790294),(472,129206710608035),(478,990910129817329860),(480,1720503715952058462),(483,175930383753269),(484,231452701007907),(492,124258908283027),(493,2892057),(503,6678514083336373452936),(510,139651399876734),(513,15705358435),(531,139104127639708),(532,1148557008099983518),(535,138554371817629),(537,9408897947763815891151),(538,1751970081485447198),(540,71637488735172821102379162),(545,129206710657187),(553,140754199937192),(558,9445872475962764271764),(567,1153051261945897136),(568,1121513418693976233),(571,8670956116773887688850),(573,69825297309755),(580,38884361254313801317847275665511170195),(586,1040455772562571422),(588,68726725148725),(590,579423041849166354041235824787),(602,8117553799512148492474),(612,138555109474428),(613,186931205275730),(614,216058464321554),(615,1121517267924459716),(616,936859236700815528),(617,69823362217059869948977298),(618,2793566),(620,3514709),(621,3547457),(622,1540282755446382662),(623,112162871140533),(624,1040455772562514078),(625,17114800312),(627,1148554808540168392),(628,37782916629923850497703956),(629,217708537167902),(630,231453774987314),(631,235302065684530),(632,3186967),(633,3449113),(634,3514649),(635,3219739),(637,127007687401635),(638,13893099706),(642,3416373),(643,3449141),(644,102266125508775),(645,208922914275453),(646,3383611),(647,3416379),(648,1153061708111864023),(649,69823804956933137469309123),(651,8120680508),(652,8634112169872106864802),(653,3383643),(654,3252551),(655,3763473600595984924690),(656,210030344265807),(657,68723637968952),(658,140204444541150),(659,13423149177),(660,140203236507838),(661,1139515171880214698),(662,3449173),(664,15436415097),(665,423386199433461780),(667,3449175),(668,3514711),(669,3416411),(675,3514721),(676,542282119738843478152698986644),(677,3449189),(680,71939609680763667063832770),(681,3416427),(682,130857387516099),(683,959367887847751827),(685,140752455327920),(686,69827377741883),(687,112712626946228),(688,8781713157805590323373),(689,140754602647727),(690,124259109609619),(692,1376313),(695,8120942648),(696,130857387475139),(699,129206912049330),(700,140204712829115),(702,563016481123041336),(703,139652943757487),(705,5172603779120559642254789488263327),(708,3137630),(709,229265087742138),(712,7527113854721228750996),(714,1715923141182242890),(717,140204712829109),(731,207274855186618),(747,2031839),(752,102266662002749),(756,1148548761561784510),(757,140203236311206),(760,1144030867007455301),(779,1071986469458690123),(792,12080586809),(793,11275280441),(795,186923084324932),(796,215509513912350),(799,13624737989),(800,208915598770229),(802,2988723862498156331038),(803,1148557009912447166),(804,1148557009912447198),(805,16980484252),(807,1062978719374139562),(809,140204713017532),(810,1071985916682657955),(811,1139541013624758459),(812,139103053766828),(814,1058472920119468213),(816,1139541563380875466),(817,999920078253678739),(818,8154316667325106069658),(819,140202699579566),(822,1148548761293119647),(824,129208120262822),(825,140754602934479),(826,140204712902863),(828,140201558532283),(830,140204444598494),(832,563010433742094389),(833,1630371791967707210),(834,129208120066218),(835,1071985917487964323),(836,1121518367436087446),(838,1040449725718405270),(839,179775386009630),(840,1139540462862295221),(841,3383679),(842,25703686200),(843,136903694655657),(844,3416405),(845,8523817051),(847,27918278712),(848,4462657538735940263678972145344562),(849,1144031967324389459),(850,990910129817362633),(852,27649843256),(854,210015244476478),(855,140754200223945),(856,140754200223957),(857,136903627808952),(859,3416445),(861,140754603008190),(862,1058466323385409690),(863,8781690623862655934622),(864,25502392379),(865,69827377455160),(867,136903493492920),(868,855787295844245658),(869,139103053717676),(870,115457101723629448165965854),(871,139652943569070),(872,3449209),(873,1121514519010910377),(874,127008828309650),(875,15504007314),(876,113262516822174),(877,1071983720075550921),(879,1153061707843297487),(880,210015244443710),(881,3121493),(883,1035941177416278213),(884,71939794188723605458084010),(887,25502392373),(888,1269911),(889,140204444573918),(891,130857656180934),(892,140203236540582),(893,127008761372879),(895,1071983720075485385),(898,15436677288),(899,9372067505057135509588),(903,1040455772025454754),(904,9445872496305608679618),(905,15503581347),(906,139104127525077),(907,140754468643004),(909,9298158932677642305733),(910,14295916630),(912,25502392427),(914,1387175209643450404),(916,16980582584),(919,3080313),(920,25301065836),(921,68727597793336),(924,140754199945385),(925,186922815889476),(926,3440734),(929,991326),(930,3615985224646304251954),(932,1071986469458731210),(933,9187518998432739565704),(934,959370086870974611),(936,1144042956669296749),(937,8389492830),(938,8389378101),(939,572025879535640670),(940,572025879535648862),(943,130855843790957),(944,1040453574143418569),(945,210015244632123),(946,229253677752355),(947,999917878962200774),(948,1071983720075174051),(950,1022439721631121555),(951,140754603008222),(952,140204712976606),(953,186922681573396),(954,210015244501051),(957,16980582616),(958,15772475590),(959,130857387614403),(960,1121517267924459668),(961,139104127262869),(962,12483723315),(964,981901272838471763),(967,1720444883825385566),(968,855787295844130979),(969,12080996517),(971,1540282755714834502),(972,1540300897656692806),(973,210015244238879),(974,1067481766225600674),(975,15906726044),(976,1004406083547447455),(977,25569468472),(980,175926021685301),(981,127006881947811),(982,210019204194398),(984,1071985919098699932),(987,15704498285),(989,11806479191216354689072),(991,7969961830873486770324),(992,139652608213087),(994,855786745484386458),(995,1540282755714834454),(998,186923084324917),(999,139101912670389),(1000,124808261599429),(1001,981902378591313972),(1004,186922681647181),(1005,3448953),(1006,1004406083547381919),(1007,1058472921193439433),(1008,68727597367349),(1009,8389599285),(1010,1062978720179380399),(1012,990912328840544404),(1016,139654017310878),(1017,27985420341),(1018,1071983718196175017),(1019,186923084324884),(1021,1148547112294277310),(1023,1720444882751512638),(1026,188022595969094),(1027,1153061708111863998),(1028,75262569062031781549850772),(1029,66801195160903945496641682),(1030,1071983719337238694),(1031,1720444884026613847),(1032,130305551278274),(1033,990912328102273171),(1034,986391685037899923),(1036,64080005230596461146898578),(1040,1711436585125765173),(1041,98966986522773),(1042,193522570059856),(1045,127008761045161),(1048,1135011022027194517),(1049,153937332576278),(1050,51682751430709),(1052,138553297895597),(1055,1022576859755666034014544347166),(1056,14094150240809358442548),(1059,13020651699),(1060,119860459299015),(1062,10604437653),(1063,9335124487216131555484),(1068,103915929772194),(1069,121510733455532),(1070,1139541563380678826),(1071,16040943774),(1073,1711506411228061782),(1074,1139532216055341243),(1075,7859263338287885222045),(1076,539799590273130441112164728978),(1077,9335002860335821774996),(1079,140754468700341),(1081,140204444393673),(1082,1121518367436087494),(1084,986394983572717723),(1086,1040449724778659998),(1087,1153051260939133103),(1088,8781690634858913095846),(1089,1040449724778561682),(1091,1148547113099706558),(1092,1531343734435389508),(1093,139650795888798),(1096,127007687327907),(1098,1144052858179518559),(1107,963883583378350277),(1108,111613651992722),(1111,918837140468826260),(1112,63475763668198435427893396),(1113,549711573879875083351862001820),(1114,995395035397914781),(1115,13020602547),(1118,1720492717882990702),(1119,8707723493685574607012),(1120,14094366441083222614110),(1125,14094366432287129591914),(1128,106663500767381),(1129,65289927305006456960729237),(1132,138553901154425),(1133,986394981894971547),(1134,9150400309960302149780),(1135,963872583362273338),(1137,208919693000829),(1138,229254013558852),(1142,140204444180655),(1144,1720503709039648862),(1147,124258908332213),(1148,1711496513341857898),(1149,17046167611),(1154,4746633558828370686730265003573395),(1156,67405768890801585246396594),(1157,66801232166982083801284756),(1158,7010609527555859275949),(1162,986405429537317021),(1167,8117553797861740028051),(1169,1139540462862434485),(1170,9298158932676165722259),(1174,1711506410289184840),(1177,846779545692692634),(1178,15436439719),(1182,140204713009374),(1187,9372081013111265853564),(1188,126456656355490),(1192,139104932815029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457314,get4 s2457314 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457314 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc00482971209 0xfec2d6859702ae 0x82c01380e70fc6 0x18c222803d097a) (w 0x18ca020c02d0ba6 0x11f417f83e901c6 0x8342db84870b06 0x1040dc8445097a)) (q (w 0x1060168063007a 0x1744020802d01bd 0x10601e893d005b 0xf4016843f0979) (w 0x82c031802680df 0x20423b406f80de 0xbfc219836b08fe 0x1bc22a82990d0e))) (q (q (w 0x3a2016c02d007a 0x1b042e1406f818e 0x462073c6b70ba6 0x170c397856d0d6e) (w 0xb62e88041005a 0x2c4056808302c1 0x18c01385290612 0x1060aa803d005a)) (q (w 0x2c436d83530679 0xec443844f079a 0x18c0168309004e 0x1060aa8041007a) (w 0x20e020803d0ce9 0x2ae05584fd0bd1 0x48448282e51029 0xec00486631072)))) (q (q (q (w 0xf9a08cc063007a 0x11640e0811907a2 0x104011806304c2 0xc24041803d0e36) (w 0x37a031c03b005a 0x193a031c0630106 0x2040e180090f3e 0x1af43fd868700f2)) (q (w 0xb403184550532 0xb402080ab0082 0x130c016c5d1007a 0x18e11682628083) (w 0x8c2040c8b51031 0xdfc05b80190132 0x1dba041c02300c2 0xec024803d0082))) (q (q (w 0x113425b402d805a 0x10942b0846a8077 0x170c41085ac807b 0x1c5c22f84a48083) (w 0x2ae179861a8133 0x5a40a4814d0389 0xbcc178860681bf 0xed20a6c3190233)) (q (w 0x8d20b0c3af005a 0xcfa0b7c47f0902 0xcc002868904ca 0xce180832900a6) (w 0x21d20b9c4c50d61 0x5fe01180b30dce 0xd1c18081250d11 0x44e0be8112824b))))) (q (q (q (q (w 0x63e2d683c70b85 0x71a0d5c7630b85 0x21320d9c1f1108e 0x136c0c7417f82fe) (w 0x7060f085d28373 0x1920e1c2570a29 0xc7402d82e307b6 0x80c10084ff09e2)) (q (w 0x3542e287a90282 0x7040c3818b02e2 0x17542d680ed065e 0x123c0cd803f0386) (w 0xb9a02dc173068e 0x174c02d85070b02 0x2cc19d405b82e6 0x1411287bf00be))) (q (q (w 0xc9c19482b3048a 0x16e1a3830100b6 0x172a02fc1b90b0d 0x17c47140658712) (w 0x1f1441881c681ab 0x62e0f084e8830f 0x6540e0c04f0011 0x170a0e1c1af06be)) (q (w 0x8c62ea85d30d86 0x168211ac1190f11 0x8f42fa4205840a 0x186420d8614848f) (w 0x95e3a8862e849f 0x170a12fc7b70ba5 0x4642fc426191f6 0x7141304119846a)))) (q (q (q (w 0x2b43f8423583fa 0x462132c1cb038a 0x137213bc6a3005a 0x15a43614283872e) (w 0xa4630786110bb6 0x175437080e70b19 0x1752073c2610522 0x170c3e085c908f6)) (q (w 0x41a073c0e712a2 0x128432588b50126 0x5dc26282f503da 0x78c0f286e0820f) (w 0x17542e9839b0fb2 0x1adc2a2852d0b8e 0xee42a086930a86 0x4643e081e38b92))) (q (q (w 0x39e07381e7020e 0x185a083c7210bfd 0x8c20f2c3cd087a 0xf6400442318ad2) (w 0x8c2148c3cd0762 0x79412f423183ce 0x14ec24983570832 0xbcc1dc85430d6e)) (q (w 0x7962e380650b96 0xefc2f882e10e95 0x16142968547062e 0xc32149c6050b02) (w 0x10f447b8411023a 0x179c20c8257079a 0xbcc14986c10926 0x174c0f286050c36)))))) (q (q (q (q (q (w 0x796073800f0462 0x14b418b823d0b89 0xff41c483b90a8a 0x25442e3820505e6) (w 0x39c0f2877b0692 0x816112870e81cf 0x812118c1791121 0xb3c0b04205879e)) (q (w 0xa4e33e81350416 0x1b5c48f863f1025 0xa5e18181770906 0xc4400480e30051) (w 0x17d215cc47d061e 0x6a434185a90016 0x164c279855309b6 0xd1c45e858f0b1a))) (q (q (w 0x6a618184828017 0xa5a005c00b0ba9 0x18fc0bb85490642 0x20c01342bb8d8e) (w 0xfc3f4836106b6 0x10f415d820f0016 0x138c21884470892 0x155c24783470e52)) (q (w 0x2e363863f0512 0x155436a82d70aa1 0x123c1a386c70016 0x84074400b8aae) (w 0x6a40bb88b28107 0x97448a808302c2 0xf3c2b883e9044a 0x20e1818347000e)))) (q (q (q (w 0x20c074c2310011 0x3a2041c3030aae 0x1632074c3030aae 0x9842ea84ad0b16) (w 0x3a41e781a902ee 0x2c0418431087a 0x2e247872909c6 0x12ac21886d707cd)) (q (w 0x14dc19882490b12 0x17243e082f90e7a 0x155c00585d50b96 0x2e24784e3068e) (w 0x173c0e785770385 0x1eb40bb8721092e 0x150c2a086b70d26 0x174c2ea800b0772))) (q (q (w 0x1752005c72909c6 0x2c2e48083871a 0x2e247834709c6 0x2c197819303c5) (w 0x1862074c4e30e52 0x1dd417985e503ce 0x15042968693062e 0xd2412383b90a8a)) (q (w 0x172a0c9c62f0c1e 0xc5c17987ad03ce 0x8f4161892c8353 0x150c09b81948387) (w 0x1fdc09bc3b9007e 0x5dc0f3823d0bda 0x220c3be41c38386 0x5dc0bc817b0a16))))) (q (q (q (q (w 0x1adc24b81cf032a 0xc6c0d4803f0b1a 0x3a40c983490386 0x123c27187290016) (w 0x70e2ae85da8353 0x5dc0f381370299 0x3a40c981a90386 0x123c27187290016)) (q (w 0xf3419a88f6826f 0x135409b414d8efa 0x179c0f3861a826f 0x1adc18b86c105e6) (w 0xee42a285430a5a 0x4dc30883490be2 0x1ca400580e90326 0x176209bc48f09c6))) (q (q (w 0x1adc3608107029a 0x180c2fc83b90a86 0x2c24780e9026e 0xe2412740e98e52) (w 0xe2430c413784ae 0x33c0cb41938c5e 0x8f41e2803f07ba 0x17ec2f686150ee6)) (q (w 0x1c1c2f886368353 0x152c29681a90712 0x4dc0c984930b02 0x1f041978349029a) (w 0x138c247817703ce 0x4de074800b0e52 0x1724271808301d1 0x10c43af83dc8107)))) (q (q (q (w 0x33c18b876308ea 0x39c2e28105047a 0xefc10c82e102be 0x123c1a480110b8e) (w 0x152c0e981ff09c6 0x15ec34985810a5a 0x161c26d85850a8e 0x170c041800b0d82)) (q (w 0x175439485d3026e 0x1b0c2ee400b89c6 0x2c0cd81910712 0x129c13080a28107) (w 0x103a051c58709b6 0xf3421e8291045a 0x124c28584190efa 0x33c05185c2819f))) (q (q (w 0x7940cd80830606 0x2c0d78491094e 0x13c06e890a8107 0x5dc4488009052e) (w 0x28e18188f7079e 0x23da067c0dd0e99 0x2418280830dae 0x6bc24884a703ca)) (q (w 0x1edc3a940dd8016 0x3a6183865d00ca 0x1e440e681eb0109 0x21606381770426) (w 0x10c413281cf0295 0x214011826307ce 0xc040d28029018e 0x1c0bb84a711ee))))))) (q (q (q (q (q (q (w 0x3a406e871307a2 0x129c0f280830146 0x20e00581af0922 0x2162bb85650011) (w 0x10c40bb83cd0caa 0x12ac3d685cf03fa 0x1adc3498721095e 0x7941dc85430a82)) (q (w 0x2c0d78491094e 0x33c0f484888147 0x22441e683cf0012 0x1b0c2ed817711ee) (w 0xe241c687610c0e 0x6bc0cd8385034a 0x79404180a3094e 0x124400581af094e))) (q (q (w 0x23b414984b88107 0x17542e184c3088a 0xee42a186b70d82 0xcbc041800b035e) (w 0x72c09480de8147 0x1ac3a4850b02ee 0x73c1ab83590512 0x218c305406b892e)) (q (w 0x31e24881070d62 0x33407080b5004d 0x31c37983cd100e 0x150c29d806b05e6) (w 0x11ac23482e1076e 0x130c0d784930832 0x2c05182c3088a 0x1444390861480d7)))) (q (q (q (w 0x130c161806b0c0e 0x18a2035c0a3005a 0x1b0439085e70cba 0xc041dc85430d6e) (w 0x28c03581e50c22 0x20c248800b035e 0xe1429285d480d7 0x172a035c08300d6)) (q (w 0xe1c2ea8083805a 0x1c7419340a3871a 0xae01584aa818f 0x33e19c80b30929) (w 0x129206ec1af0015 0xe143a140df884e 0x7b4434852a81c3 0x30440440e982ee))) (q (q (w 0x1b2c00e8081013a 0xadc0bb880b025e 0x2060f684a10946 0x30600b809d1011) (w 0x7421c803508b9 0x5dc00180c104f6 0x7b425084a3056e 0xb41b780548007)) (q (w 0x7b425180030102 0xd601282128007 0x21aa001c4c50005 0x12ea040c6cb063e) (w 0x41627e84b905ba 0x41e2558147095d 0x1ec2097c00500a5 0x6e42c94137879a))))) (q (q (q (q (w 0x6461e68670829b 0x64e2248447004d 0x17da0d4c7930201 0xa9409b41b987f2) (w 0x10f400c842308da 0x4de424877c8033 0xcb4195830106a1 0x78e20383e68387)) (q (w 0x78a09fc13f0685 0x78e1e682ab1092 0x79619f80cf0675 0x9540f5c24104fd) (w 0x8b62ca84928433 0x1fda123c11d1265 0x996249824f8dc6 0x2213fc7ad0ba9))) (q (q (w 0xe243ac404d809a 0x17540f380648523 0x56c10584288527 0xdec14984b70976) (w 0x20d20adc38503ce 0xa4e2e585ad05e6 0x56c14942978b8e 0x171c0f3837b0006)) (q (w 0x714056821282b7 0x13140ad40ad8396 0x172a0adc1e706f6 0xa720e2c331070e) (w 0xa4e20884170556 0x15ec34984b10ba9 0xaae0bb81ca853b 0x58201ac0230069)))) (q (q (q (w 0x12c00442b785ba 0x127c1be84a08097 0xb2e05a81608577 0x1f4c1c6802d0b81) (w 0xb740f242cf8b6a 0x68e1a4825b0346 0x40c0ad873903ed 0x27c00d8377055e)) (q (w 0x1db407e41e5898a 0x1df40c984490dae 0x9cc15d802d0002 0xb4407d834b00ae) (w 0x1f3c099847308d6 0x11f424581e5003a 0x131424f84a1013e 0x17540a684b080af))) (q (q (w 0xc4407e8261070a 0x3240c040fd805a 0xbfc3d581b08193 0xfac07e80c90906) (w 0xb4000877d0892 0x3ec1a582730576 0x11cc23582d10862 0x743e781f10266)) (q (w 0x27c246848b03ca 0x15c262849f0942 0x304062831280af 0x163c13f40c1916a) (w 0x464060816b09da 0x2ac30240c58f82 0x3141a487048157 0x5ba062c0e70806)))))) (q (q (q (q (q (w 0x22240e282370492 0x136429c85c90b8e 0x326201816b09de 0x2406482050a25) (w 0x11fc240817902f6 0x9dc1a680c10542 0x3142538089020a 0x192c21580030e72)) (q (w 0x1b2c32c842104fa 0x13142458057085a 0x3062ad86748007 0x9c0b0844d0cf9) (w 0x12e405a84b6818b 0x13bc26c84ca8193 0x324222840301f7 0x2240608277018a))) (q (q (w 0xc2628785094e 0x108421686cb02b6 0x1942ea40c180ae 0xc06080fd852e) (w 0x15c21686cb0cb2 0x1b2c32c80fc8183 0xe0018057085a 0x3240b0815b0209)) (q (w 0x118c0018089096e 0x10b426286cb0182 0x1e1407d400380ae 0x31406484450806) (w 0x22413b84c5020a 0x1f4405040c1894e 0x1d1207dc32b1022 0x17242e2824b0146)))) (q (q (q (w 0x3ec17780fd8b9a 0x32443984450806 0x22408280c50182 0x128c3c1842b0842) (w 0x21bc17a878500ae 0xe3a044c4c50006 0x100c07e40c182ae 0x2403080b70182)) (q (w 0xeb423e8305060e 0x10ac034817301f6 0x1e1404b80910f06 0x224107842110de) (w 0x131400184a305ea 0x21bc15e80570c96 0x224130848d0336 0x186262800305ea))) (q (q (w 0x21bc030834b0579 0x984246819b0916 0x131400182f50112 0xa7c1e780a080c3) (w 0x41b4836505aa 0x24417782970003 0x22403084210856 0x21bc02b864b0946)) (q (w 0x194262800305ea 0x24421580010156 0xbd4044842110de 0x192c26280030946) (w 0x603082ef00ae 0xbbc000806d01f5 0x21bc17a842b00c2 0x15c00184a30f06))))) (q (q (q (q (w 0x21bc2294001898a 0x600084c50006 0xe2e482f90b95 0xcec19f80b30215) (w 0x1c002834904a6 0xea433940578616 0x1a612786ee80c3 0x1272036c0dd0091)) (q (w 0x1618880050046 0x7e44a3805f0a15 0xb402a806d0002 0x17e0d186da80ab) (w 0x1436b80a109a5 0x16b2036c2b90046 0x1e14194803f0316 0xb3449284191022))) (q (q (w 0x222c066825d0012 0x2260168303004e 0x98c048c8a7025d 0x38c07980890046) (w 0x66c18183e907ce 0x53c0ac85d48047 0x1f40028385016a 0x401685d30d2e)) (q (w 0x1f636b83d108fe 0x232c2d6841b0315 0x1e142bd86930baa 0xfc0eb818711c6) (w 0x204c25a403f8652 0xfc31f824506da 0xf3c36b807d0426 0xb42e9802308fe)))) (q (q (q (w 0x66c00086970606 0x16a011c055091e 0x8ca044c697005a 0x1540448023004a) (w 0x57413881a88047 0x594046820f007e 0x11fc36b85d30afe 0x3943fa880d07d2)) (q (w 0xc0c000802d004a 0x154247819b0d2e 0x1f4013403f8046 0x3dc174828480fb) (w 0xca2046c25907da 0xde0048303006e 0x161c26d818f0ba9 0x3e43ce88150082))) (q (q (w 0x9b42368419085e 0xb400085d3006e 0x38c07982550012 0x23403e83e907ce) (w 0x123c34b8023007e 0xa74471402380aa 0x13ec0d3403784c2 0xe1405a80af006e)) (q (w 0x174c21886970606 0xb423282190326 0x154011848b0002 0x14c13880c2806f) (w 0xc0c24180050012 0x64c34b83eb006e 0x122c232821908ce 0xa1201bc0550046)))))))) (q (q (q (q (q (q (q (w 0x119401b80f707ca 0xde011848b091e 0x14a01fc07f00d9 0xc0c002836b1152) (w 0x95a002c0e3007e 0xfe24988f90eae 0x15ec34984ab0ba9 0xb40028385007e)) (q (w 0xfac0488028800b 0x64c01b8089000a 0xc0c00085d3088e 0x8c21880550d2e) (w 0x1124223807c800b 0x1722002c023000a 0x67c2d640238146 0x8c16186408053))) (q (q (w 0xde2e9825f0b5a 0x138201fc19307d9 0xde413d4041816a 0x4ac07440538946) (w 0x274365836f009e 0x1561838008809f 0x152004c07b0011 0x113c3a44055860a)) (q (w 0x1ee06e80e680db 0xb7a03ec30d11a5 0x1542414089889e 0xf3c1e888d0811b) (w 0x25e1f885de8123 0x35204ec3930771 0x17a050c3470d2e 0x11c034405f8612)))) (q (q (q (w 0xe6410184ae808f 0x28e159824480d3 0x1afa055c39d0665 0x76c38240b38326) (w 0x16e369805a8183 0x1e6a061c25303d5 0xfd42e640cd8406 0xfd403585cc81ab)) (q (w 0x1a02071c1b10b2e 0x172c21a831d051a 0x17341ff80050a9e 0x80c07685cf090a) (w 0xa8c03240058402 0x3ac3c785c9070a 0x7842e787a9000a 0x136c2bd869304d2))) (q (q (w 0x6bc2d686410b0e 0x21cc1a585d50f6e 0x1a24011400581c6 0x19c1dc8059070a) (w 0x161413584f30a8e 0x171424984990b02 0x38c0d785ad000a 0xda002c7b70336)) (q (w 0x1734247800b068e 0x1424885c507e6 0x61a002c0050d8e 0x12c458400b83ae) (w 0xf3c1e881c0806f 0x19616c86488097 0x10632480410c8d 0x19e26e88e50a69))))) (q (q (q (q (w 0x38e24f86570945 0x14e071886500a5 0x1a22071c8790395 0x216c48487c50de2) (w 0x3a61e687de81cf 0x11ac01e814902d1 0x904192403d8822 0x3de333852481d7)) (q (w 0x1061f380650081 0xa24249841900d9 0x150c35b853b06ae 0xb400180230772) (w 0xb42e5813901ee 0xf3422780410ba6 0xf3c1e881888007 0x73405782b68083))) (q (q (w 0xfe42fa40658972 0xae11d802a815f 0x14cc26e80670a6a 0x19e1cb880f07c2) (w 0x120a07bc7cd0b69 0x1edc24940cb8196 0x3ee1f7852681f3 0x9a07ec8410b81)) (q (w 0x243201dc1610076 0x4f4365410b917e 0x20402a4119894a 0x30e1a280c28103) (w 0x492097c7dd0765 0x111c067412582fe 0x33e36d87610d1a 0x49626781250f01)))) (q (q (q (w 0x44a09cc2eb050d 0x1b2c1b781f1010e 0x112c01d408786ee 0xee25d84b70416) (w 0x2ca089c4c30d75 0x19f403083ab066e 0x130c222848b0226 0xa4c0a8806e80c3)) (q (w 0xfa41f3825904aa 0x1be01683cd089e 0x71a059c2bf0c89 0xac18c40098012) (w 0x14dc34c858f0e76 0x42e9402b8a6a 0x25604a80b88227 0x19a037c00300dd))) (q (q (w 0xd242e685c9002a 0x172c18a807b0d2e 0x16b200ac5ad0baa 0xc5400a804900f6) (w 0xf2428f40158442 0x16b413285810086 0x1df43db80f9045a 0x172c01582830492)) (q (w 0x17240ac82f103ce 0xf7c2ea831500f6 0xa42015c2690046 0x1df42e584310f6e) (w 0x8ac12d805f0db6 0x542ea83150056 0x45c0478808802b 0x5dc0fe8235038e)))))) (q (q (q (q (q (w 0x16242d684af0716 0x73c07c83890442 0x1242e585d5092e 0xeea015c315002a) (w 0xc403980130166 0xf0c31c84ed09ee 0xd642e682c5014a 0x12ac257810706ae)) (q (w 0x1614349851b0a8e 0x170c01585810af6 0x172c1c482f304d2 0x542ea83150092) (w 0x1242e583890aba 0x4e2ea8315002a 0x562ea83890b11 0x1240f3807b0bc1))) (q (q (w 0x172a015c315092e 0x163435b802b002a 0x171426a8394802b 0x512018c5d50712) (w 0x74c0de81bb0116 0xc5c18d847905ee 0x8f429081ab040e 0x79c13085c3002a)) (q (w 0x14342c0852d062a 0xac2c285470af6 0x175400980310b96 0x184009c0130b8a) (w 0x160429684ca802b 0xb42e582f301f2 0x3740098003062a 0x4c18a84e68007)))) (q (q (q (w 0x71407b402b802a 0x8dc17084d10492 0x14dc2a38317076e 0x124c2c085850a5a) (w 0x8c01685cb05e6 0x1edc0358003002a 0xe015801300de 0x4c01680470b95)) (q (w 0x4c06080158b5a 0xba409a402b8006 0x158c01d80c5056e 0x2fc2e140318986) (w 0x130c01586af0046 0x99c14040438026 0x10fc09082b5000e 0x12e403282eb0206))) (q (q (w 0x1e8405a84df03d2 0x5dc01d85630062 0xac357800f0086 0xc00984c303b6) (w 0xb5c0314003802a 0x1fcc2c687ac800f 0x1992007c5d5036e 0x39c15983810126)) (q (w 0xc0400583270652 0x4bc01c833c8017 0xca2009c0e302a6 0x11b413a827900fa) (w 0x4c42c82fd0202 0x9c42f81650236 0x2c4a480350422 0x1402b88470886))))) (q (q (q (q (w 0x12442ea81830142 0x2c01187548017 0x49411280a28017 0xe1401187670066) (w 0xc2e3800b0eaa 0xe2c1e0400b8306 0x69400785c301a6 0x11f424085c7011a)) (q (w 0x2e2ea80030016 0x3e2b985470139 0x1282009c25b0bd5 0x19d416a8413037e) (w 0x824013844b0842 0x11bc33a40158416 0xc43985c68057 0x171c00181128063))) (q (q (w 0x174c018800a8067 0x11c41a585ad0002 0x12005c033045e 0x171c005805b01d2) (w 0x129c00085d30006 0x1403085d4800b 0x1d542d640058016 0x406e80318ba6)) (q (w 0x1600580050046 0x1acc01180010061 0xc2e3806b0362 0x35400280010ba6) (w 0x1742000c0050b2e 0xe2e6800107e2 0x171400083f90ba1 0x2e1fc85c4800b)))) (q (q (q (w 0xc9c121804d0039 0x1f02018c055064a 0x1802019c385033a 0xd0a01ac6030fc6) (w 0x42201dc25b061a 0x3ac018404385f6 0xde4043403180aa 0x130400a84b8808f)) (q (w 0x45c3654015887e 0x126029849b0dd2 0x4fc11c80bb0619 0x86c02c81dd0286) (w 0x6840ef88330f52 0x9340b88042809b 0x14e1ea821c8087 0x61202bc1670279))) (q (q (w 0x1b2c018405b8342 0x1f940f182ac8063 0xaaa02fc3cd0236 0x1322030c1e9021e) (w 0x211c00440638002 0x196145846c8013 0x19e00081ad0ba1 0x1f3c25c82a9023d)) (q (w 0x10fc0f984a103ea 0x1ae21084c1002a 0x213c1e9871110b9 0x7dc099812d0056) (w 0x5421f802d013e 0x13040ea806b0842 0x174200ac4210ca6 0x1bec013402b8002))))))) (q (q (q (q (q (q (w 0x1bfc002405f80be 0x72429a406b887e 0x1bc3cb85c880df 0x1ac33c84bd070a) (w 0xb42e583e70492 0x55420c8015087e 0x1ae01581310056 0x55402fc3cd00bd)) (q (w 0xb4015806b0cda 0x148c2f1406b887e 0x19c0aa80010c56 0x7f42eb84bc80df) (w 0x54035800100de 0x1424342406f887e 0x1ac03781e30322 0x4da035c02d084a))) (q (q (w 0xb40c885090036 0x1b421f83cd0822 0x1c1f3406f80d6 0x2141a78138800f) (w 0x5d4152806501ea 0x212442380090032 0x22412a8679044e 0xb437f86f907ce)) (q (w 0x14c03683cd002a 0x1ac03787e5087e 0xf3403680070002 0x17a003c06b087e) (w 0xb403780070cda 0x16f2001c003087e 0x430040078002 0x5600083508013)))) (q (q (q (w 0x131a00cc0010c55 0x40da402d8002 0x196000813e80bf 0x70a035c00111b9) (w 0x401a406d8002 0x6000804c806b 0x1752026c36b0b95 0x5f4023406f8006)) (q (w 0x1ce1bb86a4808f 0x164203dc3cf1101 0xc0c2e5401b8036 0x21618485ca80fb) (w 0x172a043c2ff0b95 0xa6c2e54089852a 0x2361cf85ca8117 0x172a047c2990b95))) (q (q (w 0xdcc2e540938746 0x27e1b785ca813b 0x172a03fc07f0b95 0xd842e5407980f2) (w 0x28e1ba85ca8143 0x172a052c35b0b95 0x236c2e540b390f2 0x2e61b285ca816b)) (q (w 0x172a05fc3630b95 0xd541d940c186d2 0xfe072803e818b 0xd5a069c0e10ee1) (w 0x23401340d5851e 0x4ec00e408d8126 0x1ac051809d0f9e 0x8c401c80910172))))) (q (q (q (q (w 0xe60428483079e 0x184048808d00c9 0xf3c00e80b30036 0x8c424180a3013a) (w 0x6e042869102ee 0x18609481630159 0x1a3a048c0b30171 0x41c05582c70592)) (q (w 0x302049c2f9101e 0x23c207409d80f2 0x2b6044801c811f 0x103a05ec40f017a) (w 0xe1405f40ad815a 0xf34228808e817f 0x3761e88768811f 0x38604583d3081d))) (q (q (w 0x1e407082a70165 0x38e04484148167 0x192a053c0a9014d 0x39625280a980a2) (w 0x39e0ca80d700bd 0x1b419382291021 0x54252864b00a2 0xc04054832a802b)) (q (w 0xe2434a83c080db 0x1ab405f409d813a 0x121c2b586931182 0x1dfc0ec809d04c2) (w 0x10ac22f863f048a 0x128c252806d0c96 0x1b6015830100ce 0x1a4c0dc82610d59)))) (q (q (q (w 0x5204ec4870ad6 0x129200ac59b00da 0x5600a806d8842 0x5dc02580810905) (w 0xe1c1c486108153 0x1ae06d806a817f 0x662075c177115e 0x24d407d406b80d6)) (q (w 0x18402780a90232 0x1c5400886cb02ee 0x27c04e80150056 0x46033802b002a) (w 0xddc365804701d5 0x66406c806a80c3 0x44030809c80d7 0x5404f802b00ce))) (q (q (w 0x192c25240118b36 0x18605f83b8802b 0x15cc2a380e5013e 0x1d9a04ec02b0e5e) (w 0x30c17480270f42 0x13c08581c104a6 0x741a28177008e 0x11e38a805100e6)) (q (w 0xd02025c04b019d 0x94010884d018a 0xd140e0812304a6 0x24d407f818d0196) (w 0x14c406d816700ae 0x12c028801d0602 0x1c54039802b008e 0x4404e80e5013e)))))) (q (q (q (q (q (w 0x30403880b8803b 0x15407388668043 0xfb428c40258902 0x65402f80d701e2) (w 0x90413788b70332 0x26401283270656 0x96008801d002a 0x182023c3890955)) (q (w 0x19c24385730a8e 0x12e012809f0056 0xca412088b700d5 0x1b2c040804b068a) (w 0x166c008801d004a 0x1a6c2ea401180da 0x166c008809f0056 0x73c28b802a8023))) (q (q (w 0x166c00881ed04c2 0x760eb80b88023 0xc2010c1d70041 0x5e06f8247002e) (w 0x26c0f788230061 0xe2a00bc1d7002e 0xc9c0638055072e 0xe5c07e4017802e)) (q (w 0x1fc42f40258b6a 0x22406080318166 0x170c02280068097 0x7c41218032808b) (w 0x2e403c801503de 0x5604f8011070a 0x1084252804b03e1 0x18c42b74033813e)))) (q (q (q (w 0x5600280150022 0xd141de8021064d 0x4404f8033002a 0xf0c0214015800a) (w 0xbe406a80928043 0x10ea019c8f10b9e 0x156401984010042 0x29c3b2839b003e)) (q (w 0x16b42e482f90f32 0x15b429d800504d2 0x11c0a384a90582 0x121c2b586930d5a) (w 0xd5a00fc0110c62 0x7c00a4033843e 0xf3c37881b2803f 0x1cc1e080cf0d1a))) (q (q (w 0x10c02480168087 0x1ab425581fd0862 0x1cc0f883450022 0x541c48005003e) (w 0x1b440088076802b 0x175401580150b1e 0x9441f18108802b 0xcc266851d005e)) (q (w 0x1e643e3863909d6 0xe6c08384ab0156 0x15ac29d86930582 0x18c438e84870ada) (w 0x1f402a80bb05de 0x9a4008802b002f 0x175400a81a5000a 0x2e40ff8222802b))))) (q (q (q (q (w 0xee41c282cf11be 0x15cc2a3809f0022 0x121c2b680150a1e 0x24a00fc0110c62) (w 0xbe43b280330042 0x1dd403485db100a 0x11c0a384a90a76 0xb0400f80250d5a)) (q (w 0x121c2b6856b0d26 0x18c400a800504d2 0x4400e401f8022 0x7c04f8345064e) (w 0xe143d6401d800a 0x863ed858e803f 0x7600e8015003e 0x5400e83890f59))) (q (q (w 0x5a00ec02b0042 0x7403e8045034a 0x5400282690022 0x562bc80058baa) (w 0x1aec3b881050595 0x5e00280150982 0xbb4350871510fd 0x1b64009807b048a)) (q (w 0x32410681cf0abe 0x1aec22287170dbe 0x1e1431885ad0982 0x5400880050602) (w 0x136c0a04013802e 0x121c28081d10aea 0x16c39280d1021a 0x5b404185050212)))) (q (q (q (w 0x15b404b85ad07f6 0x140018403090e 0x4c0088631002a 0x21c04840058056) (w 0x4e21380ac8023 0x5610d8127042d 0x7b432580790871 0x5e04282310036)) (q (w 0x15d426d83fb0029 0x10d427f84a9090e 0x19200ac393086e 0xe401d401b80b2) (w 0xfe43bf85c5116e 0x7604282310862 0x136c00a80010b75 0x121c2b9857509ea))) (q (q (w 0x12a400e86310b8e 0xe4c1c88385000a 0x840d540018046 0x171a00ac005002e) (w 0x6c0fd4017800a 0x18c4243857309ea 0x140008015002e 0x5540118085070a)) (q (w 0xac2ea87430712 0x234404a80b68003 0x4441078199004e 0x4c05e81150256) (w 0x248c05180a50142 0x104404488b70f9e 0xf34047866101c2 0x5540008421087a))))))))) (q (q (q (q (q (w 0x1b3c0518010800b 0x2f442381f1038e 0x38401887e500a6 0x10f41e6840f0112) (w 0x16b2008c0010842 0x1b340a185c3042a 0x4413081ab019a 0x1a4c000840107be)) (q (w 0x121c2ba84db0ad6 0x17540aa80050c62 0x1d0c2ea83890056 0x3c41f40018056) (w 0x15ac2e382f307e2 0x162008389090e 0xac0aa80d30001 0x18a007c0af0003))) (q (q (w 0x446c40118002 0x1e43cf80308027 0x44076800c802b 0x141434c85ad04d2) (w 0x121c2b984f50ada 0x16ca006c5ad0fc2 0x18c4000800d006a 0x1adc377800e801b)) (q (w 0x3411f84870ada 0x884004400d8c62 0x40068019000e 0x2600085d2800f) (w 0x10f423482e11049 0xb424980f90832 0x15b42b986b70a8e 0x3624380010012)))) (q (q (q (w 0x1edc00087330c5d 0x4006862f00de 0x10401f808c801b 0x33c3b0825b0d1a) (w 0xf3421e803c801f 0x4439984190f6e 0x1d2008c001005a 0x2bc000800f112a)) (q (w 0x4400685ad000e 0x1e2d687e10002 0x363d1800301f1 0x1882003c009000e) (w 0x16e434f80010fe6 0xb2003c00707e2 0x1c01540018002 0x1b0c31140078052))) (q (q (w 0x3e009809707e2 0xfc42ef81d30af9 0x4c00780030f6e 0x4602e8486801f) (w 0x1eb2009c00f01d2 0x1eea00bc5e711be 0x142c21e846b02be 0x136c1308001001e)) (q (w 0x15ac34980170aea 0x15b435b84930832 0x340098017890e 0x2dc04a88b0801b) (w 0x22dc0468189016a 0x1dfc41580dd10fa 0x10f41e680850dee 0x20c1078017000e))))) (q (q (q (w 0x4e0068527001e 0x70407980ef032d 0x1dfc00082b1116e 0xf3437d819101ba) (w 0x149c0038003087a 0x4a006c00f001a 0x16006806f000a 0x1aa434987ff0b91)) (q (w 0x4c001806f04c2 0x160048011000a 0x12006c037000d 0xe140a5400580ce) (w 0x224234804d0862 0xbac00280150846 0x1c00281cf09be 0x137c21180e2801f))) (q (q (w 0x4608e824707aa 0x22c204800d0179 0x134058840b081a 0x54c36486cf0426) (w 0x5dc043800f0556 0x440038005002a 0x160038005002a 0x1e3db87310e5d)) (q (w 0x400240038006 0x6003806f0016 0x1c000869b00dd 0x1580090006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h76 h91 h114 h120 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u12 := (R (R (R Z4017 u27 27) u76 76) u91 91)
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have good : Claims4 f s2457314 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1543 32),Z2700,Z4120⟩,⟨Z625,(R Z1848 u116 116),(R u121 Z2944 121),Z625⟩,⟨(R Z1000 u116 116),(R u121 Z2093 121),Z3547,(R Z1000 u116 116)⟩,⟨(R Z1263 u91 91),(R Z2379 u112 112),Z3876,(R Z1263 u91 91)⟩⟩,⟨⟨(R u71 Z311 71),(R u1 Z1656 1),(R u120 Z2781 120),Z4156⟩,⟨Z686,(R Z1902 u69 69),(R (R Z3206 u122 122) u125 125),Z686⟩,⟨(R Z1053 u69 69),Z2156,Z3665,(R Z1053 u69 69)⟩,⟨(R u32 Z1388 32),Z2420,Z4039,(R u32 Z1388 32)⟩⟩,⟨⟨(R u12 Z424 12),Z1721,(R u120 Z2835 120),(R u12 Z424 12)⟩,⟨(R u65 Z824 65),(R u7 Z1968 7),(R u120 Z3292 120),(R u65 Z824 65)⟩,⟨(R u7 Z1118 7),(R Z2221 u123 123),Z3758,(R u7 Z1118 7)⟩,⟨Z1457,Z2488,Z4062,Z1457⟩⟩,⟨⟨(R (R (R Z524 u67 67) u76 76) u91 91),Z1789,(R u120 Z2888 120),(R (R (R Z524 u67 67) u76 76) u91 91)⟩,⟨(R (R Z897 u66 66) u114 114),Z2011,Z3372,(R (R Z897 u66 66) u114 114)⟩,⟨(R (R Z1186 u8 8) u56 56),Z2311,Z3837,(R (R Z1186 u8 8) u56 56)⟩,⟨(R u32 Z1494 32),(R u52 Z2600 52),Z4085,(R u32 Z1494 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1575,Z2736,Z4126⟩,⟨Z633,Z1852,Z3097,Z633⟩,⟨Z1013,(R u121 Z2102 121),Z3569,Z1013⟩,⟨(R Z1293 u58 58),(R u48 Z2385 48),Z3880,(R Z1293 u58 58)⟩⟩,⟨⟨(R u1 Z370 1),(R u65 Z1675 65),Z2788,Z4161⟩,⟨(R u7 Z706 7),(R u70 Z1940 70),Z3231,(R u7 Z706 7)⟩,⟨(R u70 Z1086 70),(R Z2167 u122 122),Z3707,(R u70 Z1086 70)⟩,⟨(R u32 (R u12 Z1392 12) 32),Z2425,Z4046,(R u32 (R u12 Z1392 12) 32)⟩⟩,⟨⟨Z440,Z1746,(R u120 Z2839 120),Z440⟩,⟨(R u65 Z832 65),(R u7 Z1978 7),Z3317,(R u65 Z832 65)⟩,⟨(R u71 Z1139 71),Z2257,Z3763,(R u71 Z1139 71)⟩,⟨(R Z1478 u125 125),(R u57 (R u50 Z2497 50) 57),(R (R Z4067 u27 27) u91 91),(R Z1478 u125 125)⟩⟩,⟨⟨(R (R (R u12 Z553 12) u16 16) u44 44),Z1799,(R u120 (R Z2906 u116 116) 120),(R (R (R u12 Z553 12) u16 16) u44 44)⟩,⟨(R (R Z945 u67 67) u91 91),(R u120 Z2043 120),Z3384,(R (R Z945 u67 67) u91 91)⟩,⟨(R (R Z1210 u72 72) u96 96),(R Z2327 u125 125),Z3854,(R (R Z1210 u72 72) u96 96)⟩,⟨Z1512,(R (R Z2642 u116 116) u123 123),Z4102,Z1512⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R Z1583 u91 91) u96 96),(R Z2748 u125 125),Z4131⟩,⟨(R u70 Z667 70),(R Z1875 u5 5),Z3158,(R u70 Z667 70)⟩,⟨Z1034,(R u121 Z2109 121),Z3596,Z1034⟩,⟨Z1312,(R u48 Z2390 48),Z3885,Z1312⟩⟩,⟨⟨(R u1 Z385 1),(R u65 Z1684 65),Z2806,(R u1 Z385 1)⟩,⟨(R u71 Z729 71),(R u70 Z1947 70),(R (R Z3237 u59 59) u61 61),(R u71 Z729 71)⟩,⟨(R u70 Z1095 70),(R (R Z2191 u44 44) u59 59),Z3715,(R u70 Z1095 70)⟩,⟨(R (R (R Z1422 u76 76) u91 91) u96 96),(R Z2431 u112 112),Z4051,(R (R (R Z1422 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z466,(R Z1769 u3 3),Z2844,Z466⟩,⟨(R u50 Z854 50),(R u71 Z1994 71),Z3321,(R u50 Z854 50)⟩,⟨(R u71 Z1148 71),(R (R Z2274 u76 76) u112 112),Z3801,(R u71 Z1148 71)⟩,⟨(R u32 Z1482 32),(R u121 Z2529 121),(R (R Z4074 u27 27) u91 91),(R u32 Z1482 32)⟩⟩,⟨⟨Z599,Z1829,(R u120 (R Z2910 u116 116) 120),Z599⟩,⟨Z979,(R u57 Z2067 57),Z3422,Z979⟩,⟨(R u57 Z1226 57),Z2362,Z3861,(R u57 Z1226 57)⟩,⟨Z1517,(R u52 (R u50 Z2649 50) 52),Z4108,Z1517⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u32 (R Z1611 u16 16) 32) u64 64),Z2753,Z4138⟩,⟨(R u70 Z674 70),Z1892,(R (R (R Z3184 u46 46) u58 58) u64 64),(R u70 Z674 70)⟩,⟨Z1041,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3619,Z1041⟩,⟨(R Z1320 u122 122),Z2398,Z4034,(R Z1320 u122 122)⟩⟩,⟨⟨(R u65 Z405 65),Z1698,Z2824,(R u65 Z405 65)⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),Z1952,(R (R Z3259 u123 123) u125 125),(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u70 Z1102 70),Z2214,Z3722,(R u70 Z1102 70)⟩,⟨Z1440,(R (R u48 (R (R (R Z2458 u16 16) u44 44) u46 46) 48) u64 64),Z4057,Z1440⟩⟩,⟨⟨Z474,Z1778,Z2849,Z474⟩,⟨Z876,(R u71 Z2002 71),Z3337,Z876⟩,⟨(R u71 Z1155 71),(R (R Z2299 u46 46) u61 61),Z3824,(R u71 Z1155 71)⟩,⟨Z1488,(R u50 Z2547 50),Z4079,Z1488⟩⟩,⟨⟨Z616,Z1838,(R u57 Z2928 57),Z616⟩,⟨Z989,(R u57 Z2076 57),Z3445,Z989⟩,⟨(R u121 Z1251 121),Z2374,Z3868,(R u121 Z1251 121)⟩,⟨(R Z1531 u96 96),(R u52 (R u50 Z2661 50) 52),Z4113,(R Z1531 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1544 32),(R Z2721 u61 61),Z4121⟩,⟨(R Z627 u69 69),(R Z1849 u116 116),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z627 u69 69)⟩,⟨(R Z1002 u116 116),(R u121 Z2096 121),Z3563,(R Z1002 u116 116)⟩,⟨Z1269,(R Z2381 u112 112),Z3877,Z1269⟩⟩,⟨⟨(R u71 Z312 71),(R u1 Z1659 1),(R u120 Z2782 120),Z4157⟩,⟨(R u7 Z697 7),(R u6 Z1909 6),(R (R Z3207 u122 122) u125 125),(R u7 Z697 7)⟩,⟨(R Z1056 u69 69),Z2161,Z3689,(R Z1056 u69 69)⟩,⟨(R u12 Z1389 12),Z2421,Z4042,(R u12 Z1389 12)⟩⟩,⟨⟨Z431,Z1730,(R u120 Z2836 120),Z431⟩,⟨(R u65 Z826 65),(R u7 Z1971 7),(R u120 Z3295 120),(R u65 Z826 65)⟩,⟨(R u7 Z1120 7),(R Z2222 u123 123),Z3759,(R u7 Z1120 7)⟩,⟨Z1468,(R u57 (R u50 Z2490 50) 57),(R (R Z4063 u27 27) u91 91),Z1468⟩⟩,⟨⟨(R (R (R Z525 u67 67) u76 76) u91 91),(R Z1794 u67 67),(R u120 Z2889 120),(R (R (R Z525 u67 67) u76 76) u91 91)⟩,⟨Z928,(R u48 Z2016 48),Z3373,Z928⟩,⟨(R u120 Z1193 120),(R Z2323 u125 125),Z3839,(R u120 Z1193 120)⟩,⟨(R u32 Z1496 32),Z2606,Z4087,(R u32 Z1496 32)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z1576,Z2742,Z4127⟩,⟨(R u6 Z638 6),Z1860,(R (R (R Z3099 u116 116) u122 122) u123 123),(R u6 Z638 6)⟩,⟨Z1019,(R u121 Z2104 121),Z3570,Z1019⟩,⟨(R Z1295 u58 58),(R u48 Z2387 48),Z3881,(R Z1295 u58 58)⟩⟩,⟨⟨(R u1 Z373 1),(R u65 Z1676 65),(R u120 Z2793 120),Z4165⟩,⟨(R u71 Z723 71),(R u70 Z1941 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z723 71)⟩,⟨(R u70 Z1089 70),(R Z2168 u122 122),Z3708,(R u70 Z1089 70)⟩,⟨(R u32 Z1393 32),Z2427,Z4047,(R u32 Z1393 32)⟩⟩,⟨⟨Z453,Z1754,(R u120 Z2840 120),Z453⟩,⟨(R u65 Z837 65),(R u71 Z1988 71),Z3318,(R u65 Z837 65)⟩,⟨(R u71 Z1142 71),Z2263,Z3778,(R u71 Z1142 71)⟩,⟨(R Z1479 u125 125),(R u57 Z2499 57),(R (R Z4068 u27 27) u91 91),(R Z1479 u125 125)⟩⟩,⟨⟨Z580,(R u52 Z1818 52),(R u120 (R Z2907 u116 116) 120),Z580⟩,⟨(R (R Z950 u67 67) u91 91),(R u120 Z2049 120),Z3385,(R (R Z950 u67 67) u91 91)⟩,⟨Z1216,(R Z2328 u125 125),Z3858,Z1216⟩,⟨Z1513,(R (R Z2644 u116 116) u123 123),Z4103,Z1513⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z1585 u91 91) u96 96),(R Z2750 u125 125),Z4134⟩,⟨(R u70 Z668 70),Z1880,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u70 Z668 70)⟩,⟨Z1035,Z2112,Z3613,Z1035⟩,⟨(R Z1317 u122 122),(R u48 Z2392 48),Z3886,(R Z1317 u122 122)⟩⟩,⟨⟨(R u65 Z396 65),(R u65 Z1685 65),Z2817,(R u65 Z396 65)⟩,⟨(R u71 Z730 71),(R u70 Z1949 70),Z3247,(R u71 Z730 71)⟩,⟨(R u70 Z1097 70),(R (R Z2193 u44 44) u59 59),Z3716,(R u70 Z1097 70)⟩,⟨(R (R (R Z1424 u76 76) u91 91) u96 96),(R Z2432 u112 112),Z4052,(R (R (R Z1424 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1774,Z2845,(R (R Z468 u66 66) u76 76)⟩,⟨(R u50 Z860 50),(R u71 Z1997 71),Z3327,(R u50 Z860 50)⟩,⟨(R u71 Z1150 71),(R (R Z2275 u76 76) u112 112),Z3803,(R u71 Z1150 71)⟩,⟨(R u32 Z1485 32),(R u121 Z2531 121),(R (R Z4075 u27 27) u91 91),(R u32 Z1485 32)⟩⟩,⟨⟨(R Z601 u5 5),Z1830,(R u120 (R Z2911 u116 116) 120),(R Z601 u5 5)⟩,⟨Z982,(R u57 Z2070 57),Z3434,Z982⟩,⟨(R u57 Z1234 57),Z2363,Z3863,(R u57 Z1234 57)⟩,⟨Z1525,(R u52 (R u50 Z2650 50) 52),Z4110,Z1525⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u32 (R Z1612 u16 16) 32) u64 64),(R u50 Z2758 50),Z4139⟩,⟨(R u70 Z676 70),Z1895,Z3198,(R u70 Z676 70)⟩,⟨Z1045,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3620,Z1045⟩,⟨Z1375,Z2399,Z4036,Z1375⟩⟩,⟨⟨(R u65 Z411 65),(R u50 Z1701 50),(R Z2829 u56 56),(R u65 Z411 65)⟩,⟨Z792,(R u7 Z1962 7),(R (R Z3260 u123 123) u125 125),Z792⟩,⟨(R u70 Z1103 70),(R Z2217 u123 123),Z3733,(R u70 Z1103 70)⟩,⟨(R Z1450 u61 61),(R (R u48 (R (R Z2459 u16 16) u46 46) 48) u64 64),Z4058,(R Z1450 u61 61)⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z1780,Z2850,(R (R Z500 u3 3) u27 27)⟩,⟨Z882,(R u71 Z2003 71),Z3339,Z882⟩,⟨(R u71 Z1156 71),Z2304,Z3830,(R u71 Z1156 71)⟩,⟨Z1491,(R u50 Z2551 50),Z4080,Z1491⟩⟩,⟨⟨Z618,Z1840,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z618⟩,⟨Z994,(R u57 Z2080 57),Z3446,Z994⟩,⟨(R u121 Z1252 121),(R Z2376 u112 112),Z3873,(R u121 Z1252 121)⟩,⟨(R Z1533 u96 96),(R u52 (R u50 Z2662 50) 52),Z4114,(R Z1533 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1549,(R Z2722 u61 61),Z4122⟩,⟨(R Z628 u69 69),(R Z1850 u116 116),Z3052,(R Z628 u69 69)⟩,⟨(R Z1003 u116 116),(R u121 Z2098 121),Z3564,(R Z1003 u116 116)⟩,⟨(R Z1291 u58 58),Z2382,Z3878,(R Z1291 u58 58)⟩⟩,⟨⟨(R u71 Z313 71),(R u65 Z1670 65),(R u120 Z2783 120),Z4159⟩,⟨(R u7 Z700 7),(R u70 Z1935 70),(R (R Z3209 u122 122) u125 125),(R u7 Z700 7)⟩,⟨(R u6 Z1063 6),(R Z2164 u122 122),Z3690,(R u6 Z1063 6)⟩,⟨Z1390,Z2422,Z4043,Z1390⟩⟩,⟨⟨(R u12 Z433 12),(R (R Z1742 u66 66) u114 114),(R u120 Z2837 120),(R u12 Z433 12)⟩,⟨(R u65 Z828 65),(R u7 Z1974 7),(R u120 Z3301 120),(R u65 Z828 65)⟩,⟨(R u7 Z1126 7),Z2251,Z3760,(R u7 Z1126 7)⟩,⟨(R Z1476 u125 125),(R u57 (R u50 Z2493 50) 57),(R (R Z4065 u27 27) u91 91),(R Z1476 u125 125)⟩⟩,⟨⟨(R (R (R u12 Z550 12) u16 16) u44 44),(R Z1795 u67 67),(R u120 Z2893 120),(R (R (R u12 Z550 12) u16 16) u44 44)⟩,⟨Z931,(R (R Z2034 u8 8) u56 56),Z3380,Z931⟩,⟨(R u120 Z1196 120),(R Z2325 u125 125),Z3840,(R u120 Z1196 120)⟩,⟨(R u32 Z1497 32),Z2639,Z4088,(R u32 Z1497 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1581 u91 91) u96 96),Z2745,Z4129⟩,⟨(R u6 Z650 6),Z1866,(R (R (R Z3100 u116 116) u122 122) u123 123),(R u6 Z650 6)⟩,⟨(R Z1027 u5 5),(R u121 Z2106 121),Z3589,(R Z1027 u5 5)⟩,⟨Z1298,(R u48 Z2388 48),Z3882,Z1298⟩⟩,⟨⟨(R u1 Z379 1),(R u65 Z1679 65),(R u120 Z2794 120),Z4166⟩,⟨(R u71 Z726 71),(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z726 71)⟩,⟨(R u70 Z1091 70),(R Z2169 u122 122),Z3710,(R u70 Z1091 70)⟩,⟨(R u32 (R u12 Z1394 12) 32),(R Z2429 u112 112),(R (R Z4048 u27 27) u91 91),(R u32 (R u12 Z1394 12) 32)⟩⟩,⟨⟨Z454,Z1760,(R u120 Z2841 120),Z454⟩,⟨Z840,(R u71 Z1991 71),Z3319,Z840⟩,⟨(R u71 Z1144 71),(R (R Z2271 u76 76) u112 112),Z3780,(R u71 Z1144 71)⟩,⟨(R Z1480 u125 125),(R u121 Z2525 121),(R (R Z4071 u27 27) u91 91),(R Z1480 u125 125)⟩⟩,⟨⟨Z590,Z1826,(R u120 (R Z2908 u116 116) 120),Z590⟩,⟨Z951,(R (R Z2059 u72 72) u112 112),Z3386,Z951⟩,⟨(R u57 Z1223 57),Z2360,Z3859,(R u57 Z1223 57)⟩,⟨Z1514,(R (R Z2645 u116 116) u123 123),Z4104,Z1514⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u32 Z1609 32) u64 64),(R Z2751 u125 125),Z4135⟩,⟨(R u70 Z670 70),Z1886,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z670 70)⟩,⟨Z1037,Z2117,Z3615,Z1037⟩,⟨(R Z1318 u122 122),Z2393,Z4032,(R Z1318 u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1687,Z2820,(R u65 Z399 65)⟩,⟨(R u71 Z732 71),(R u70 Z1950 70),Z3257,(R u71 Z732 71)⟩,⟨(R u70 Z1099 70),Z2198,Z3718,(R u70 Z1099 70)⟩,⟨(R (R (R Z1426 u76 76) u91 91) u96 96),(R Z2433 u112 112),Z4053,(R (R (R Z1426 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1775,Z2846,(R (R Z469 u66 66) u76 76)⟩,⟨(R u50 Z863 50),(R u71 Z1999 71),Z3331,(R u50 Z863 50)⟩,⟨(R u71 Z1152 71),Z2276,Z3806,(R u71 Z1152 71)⟩,⟨Z1486,(R u121 Z2532 121),(R (R Z4076 u27 27) u91 91),Z1486⟩⟩,⟨⟨(R Z602 u5 5),Z1832,(R u57 Z2926 57),(R Z602 u5 5)⟩,⟨Z983,(R u57 Z2072 57),Z3437,Z983⟩,⟨(R u57 Z1235 57),Z2365,Z3864,(R u57 Z1235 57)⟩,⟨Z1526,(R u52 (R u50 Z2651 50) 52),Z4111,Z1526⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u32 (R Z1613 u16 16) 32) u64 64),(R u50 Z2770 50),Z4153⟩,⟨(R u70 Z677 70),(R Z1900 u69 69),Z3204,(R u70 Z677 70)⟩,⟨Z1048,Z2145,Z3645,Z1048⟩,⟨(R u32 Z1386 32),Z2401,Z4037,(R u32 Z1386 32)⟩⟩,⟨⟨Z417,(R u50 Z1707 50),(R u120 Z2833 120),Z417⟩,⟨(R u1 Z798 1),(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),(R u1 Z798 1)⟩,⟨Z1105,(R Z2219 u123 123),Z3735,Z1105⟩,⟨(R Z1451 u61 61),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z4060,(R Z1451 u61 61)⟩⟩,⟨⟨Z513,Z1784,Z2858,Z513⟩,⟨(R (R Z894 u66 66) u114 114),(R u71 Z2004 71),Z3341,(R (R Z894 u66 66) u114 114)⟩,⟨Z1158,Z2306,Z3833,Z1158⟩,⟨(R u32 Z1492 32),(R (R u50 Z2566 50) u58 58),Z4081,(R u32 Z1492 32)⟩⟩,⟨⟨Z619,Z1843,(R u121 Z2942 121),Z619⟩,⟨Z998,(R u57 Z2081 57),Z3522,Z998⟩,⟨(R u121 Z1260 121),(R Z2377 u112 112),Z3874,(R u121 Z1260 121)⟩,⟨Z1534,(R u52 (R u50 Z2663 50) 52),Z4117,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1550,Z2729,Z4123⟩,⟨(R Z631 u69 69),(R Z1851 u116 116),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z631 u69 69)⟩,⟨Z1004,(R u121 Z2100 121),Z3566,Z1004⟩,⟨(R Z1292 u58 58),(R u48 Z2383 48),Z3879,(R Z1292 u58 58)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u65 Z1673 65),Z2787,Z4160⟩,⟨(R u7 Z703 7),(R u70 Z1938 70),Z3211,(R u7 Z703 7)⟩,⟨(R u6 Z1071 6),(R Z2166 u122 122),Z3696,(R u6 Z1071 6)⟩,⟨(R u12 Z1391 12),Z2424,Z4045,(R u12 Z1391 12)⟩⟩,⟨⟨(R u12 Z437 12),(R (R Z1744 u66 66) u114 114),(R u120 Z2838 120),(R u12 Z437 12)⟩,⟨(R u65 Z830 65),(R u7 Z1977 7),(R (R Z3313 u96 96) u112 112),(R u65 Z830 65)⟩,⟨(R u7 Z1130 7),Z2252,Z3762,(R u7 Z1130 7)⟩,⟨(R Z1477 u125 125),(R u57 (R u50 Z2496 50) 57),(R (R Z4066 u27 27) u91 91),(R Z1477 u125 125)⟩⟩,⟨⟨(R (R (R u12 Z552 12) u16 16) u44 44),(R Z1798 u67 67),(R u120 Z2894 120),(R (R (R u12 Z552 12) u16 16) u44 44)⟩,⟨Z937,(R u120 Z2040 120),Z3382,Z937⟩,⟨(R u120 Z1202 120),(R Z2326 u125 125),Z3841,(R u120 Z1202 120)⟩,⟨Z1500,(R (R Z2641 u116 116) u123 123),Z4089,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R Z1582 u91 91) u96 96),(R Z2747 u125 125),Z4130⟩,⟨(R u70 Z664 70),Z1869,(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 Z664 70)⟩,⟨Z1032,(R u121 Z2107 121),Z3591,Z1032⟩,⟨Z1307,(R u48 Z2389 48),Z3883,Z1307⟩⟩,⟨⟨(R u1 Z382 1),(R u65 Z1682 65),(R Z2804 u114 114),Z4167⟩,⟨(R u71 Z727 71),(R u70 Z1946 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z727 71)⟩,⟨(R u70 Z1093 70),Z2170,Z3713,(R u70 Z1093 70)⟩,⟨Z1416,(R Z2430 u112 112),Z4049,Z1416⟩⟩,⟨⟨Z457,Z1763,Z2843,Z457⟩,⟨Z845,(R u71 Z1993 71),Z3320,Z845⟩,⟨(R u71 Z1146 71),(R (R Z2272 u76 76) u112 112),Z3793,(R u71 Z1146 71)⟩,⟨Z1481,(R u121 Z2528 121),(R (R Z4072 u27 27) u91 91),Z1481⟩⟩,⟨⟨Z596,Z1827,(R u120 Z2909 120),Z596⟩,⟨Z978,Z2064,Z3388,Z978⟩,⟨(R u57 Z1225 57),Z2361,Z3860,(R u57 Z1225 57)⟩,⟨Z1516,(R Z2646 u123 123),Z4107,Z1516⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u32 (R Z1610 u16 16) 32) u64 64),(R Z2752 u125 125),Z4137⟩,⟨(R u70 Z673 70),Z1889,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u70 Z673 70)⟩,⟨Z1039,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3616,Z1039⟩,⟨(R Z1319 u122 122),Z2394,(R (R Z4033 u27 27) u91 91),(R Z1319 u122 122)⟩⟩,⟨⟨(R u65 Z402 65),Z1693,Z2821,(R u65 Z402 65)⟩,⟨Z735,(R u70 Z1951 70),(R (R Z3258 u123 123) u125 125),Z735⟩,⟨(R u70 Z1100 70),Z2201,Z3719,(R u70 Z1100 70)⟩,⟨Z1428,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z4054,Z1428⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),Z1777,Z2847,(R (R Z473 u66 66) u76 76)⟩,⟨Z873,(R u71 Z2000 71),Z3333,Z873⟩,⟨(R u71 Z1153 71),(R (R Z2297 u46 46) u61 61),Z3823,(R u71 Z1153 71)⟩,⟨Z1487,(R Z2537 u114 114),Z4078,Z1487⟩⟩,⟨⟨Z610,Z1834,(R u57 Z2927 57),Z610⟩,⟨Z985,(R u57 Z2074 57),Z3443,Z985⟩,⟨(R u121 Z1249 121),Z2372,Z3866,(R u121 Z1249 121)⟩,⟨(R Z1528 u96 96),(R u52 Z2655 52),Z4112,(R Z1528 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u1 Z1653 1),(R u50 Z2771 50),Z4155⟩,⟨(R u70 Z679 70),(R Z1901 u69 69),(R (R Z3205 u122 122) u125 125),(R u70 Z679 70)⟩,⟨(R Z1051 u69 69),Z2150,Z3651,(R Z1051 u69 69)⟩,⟨(R u32 (R u12 Z1387 12) 32),Z2419,Z4038,(R u32 (R u12 Z1387 12) 32)⟩⟩,⟨⟨Z421,(R u50 Z1710 50),(R u120 Z2834 120),Z421⟩,⟨(R u1 Z811 1),(R u7 Z1967 7),Z3291,(R u1 Z811 1)⟩,⟨Z1110,(R Z2220 u123 123),Z3756,Z1110⟩,⟨Z1456,(R (R u48 (R (R (R Z2461 u16 16) u44 44) u46 46) 48) u64 64),Z4061,Z1456⟩⟩,⟨⟨(R (R (R Z521 u67 67) u76 76) u91 91),Z1786,(R u120 Z2887 120),(R (R (R Z521 u67 67) u76 76) u91 91)⟩,⟨(R (R Z896 u66 66) u114 114),Z2005,Z3352,(R (R Z896 u66 66) u114 114)⟩,⟨Z1163,Z2307,Z3835,Z1163⟩,⟨(R u32 Z1493 32),Z2594,Z4084,(R u32 Z1493 32)⟩⟩,⟨⟨Z622,(R Z1846 u116 116),(R u121 Z2943 121),Z622⟩,⟨(R Z999 u116 116),(R u57 Z2083 57),Z3545,(R Z999 u116 116)⟩,⟨(R u121 Z1261 121),(R Z2378 u112 112),Z3875,(R u121 Z1261 121)⟩,⟨(R u32 Z1538 32),(R (R u52 Z2672 52) u56 56),Z4118,(R u32 Z1538 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
