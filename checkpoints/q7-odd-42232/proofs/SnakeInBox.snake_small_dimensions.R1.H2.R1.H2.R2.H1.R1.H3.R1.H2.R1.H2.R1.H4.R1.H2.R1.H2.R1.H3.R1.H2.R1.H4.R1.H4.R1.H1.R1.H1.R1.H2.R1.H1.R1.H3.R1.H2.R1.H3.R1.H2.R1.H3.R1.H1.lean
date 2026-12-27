import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2476096 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (lf 15906218155) (lf 16040714443) (lf 210015244632126)) (node (node (lf 1187977) (lf 131957099724906) (lf 1187977) (lf 1187977)) (lf 1515577) (lf 14832853149) (lf 3309863)) (node (lf 837756402579759250) (lf 8523341871) (lf 136905372803303) (lf 3424615)) (node (lf 11611185315) (lf 1646665) (lf 69826438324271) (lf 16107044869))) (node (node (node (lf 1613957) (lf 136350717116456) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 6107586579) (lf 141304358969585)) (node (lf 10537345173) (lf 136901614297241) (lf 69825364418591) (lf 3359031)) (node (lf 14832378013) (lf 1144019320927797406) (lf 1630363545496281130) (lf 3359091)) (node (lf 127005338443943) (lf 1663051) (lf 140203773452495) (lf 12482723847))) (node (node (node (lf 630801) (lf 126456320278586) (lf 630801) (lf 630801)) (lf 132503030849709) (lf 14899929238) (lf 3350935)) (node (lf 100615985488019) (lf 105015911211163) (lf 140202699579551) (lf 3547567)) (node (lf 12819112095) (lf 1614019) (lf 8389533805) (lf 3375485)) (node (lf 8560118005452542083208) (lf 5167996997) (lf 132507057856721) (lf 16912539772))) (node (node (node (lf 647199) (lf 128657222615126) (lf 647199) (lf 647199)) (lf 12617973908) (lf 122610245001371) (lf 3293455)) (node (lf 828750302635278472) (lf 12685107373) (lf 1925283) (lf 3424599)) (node (lf 1335331) (lf 56630151012419) (lf 1080994218401956012) (lf 10201636888)) (node (lf 129205167055019) (lf 15906611405) (lf 2072701) (lf 15435874321)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 1712209) (lf 141304358887647)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 31339772715033) (lf 2072797) (lf 3457321)) (node (lf 2214830107) (lf 69823216705567) (lf 136904835915945) (lf 3359083)) (node (lf 30239321546787) (lf 44535120437257) (lf 110621361574202983892762670) (lf 16912449541))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 16040452267) (lf 1802388) (lf 17249050873)) (node (lf 47830433718291) (lf 136901614182553) (lf 17114587355) (lf 3522871)) (node (lf 1302559) (lf 1441185969646010400) (lf 130307900137643) (lf 3506547)) (node (lf 127005875364007) (lf 58829979607107) (lf 8855513644349823500462) (lf 14362001415))) (node (node (node (lf 630829) (lf 138550948364346) (lf 630829) (lf 630829)) (lf 1080961229026328720) (lf 8120885321) (lf 3547567)) (node (lf 6715326495144419672198) (lf 855787295844155546) (lf 17248805073) (lf 3342661)) (node (lf 14966579355) (lf 1613893) (lf 68727060930605) (lf 3473789)) (node (lf 58827831877675) (lf 6241787981) (lf 8892402629997261095088) (lf 10201735192))) (node (node (node (lf 1302663) (lf 139652339056726) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 120960977551514) (lf 3490073)) (node (lf 50031738724379) (lf 139100906021021) (lf 23891312676) (lf 3490139)) (node (lf 2886000675) (lf 98531217785703672605851654) (lf 62129856929895) (lf 12214902838)) (node (lf 3288703019) (lf 6376005711) (lf 208915598639164) (lf 16107044881)))) (node (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 132505178595529) (lf 140754603065566)) (node (node (lf 10403111059) (lf 139654620758136) (lf 10403111059) (lf 10403111059)) (lf 8120639529) (lf 16980353229) (lf 3309867)) (node (lf 6241394717) (lf 105015911309471) (lf 132506789159081) (lf 3309935)) (node (lf 56628540153895) (lf 128106595147913) (lf 132507192090799) (lf 1187847))) (node (node (node (lf 1630343) (lf 128655075131446) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 1761367) (lf 3162371)) (node (lf 47830836371475) (lf 34638576115739) (lf 14967038111) (lf 3522875)) (node (lf 6375612447) (lf 4765294659) (lf 1071986469458493610) (lf 3408249)) (node (lf 10920724719606218145828) (lf 120410282221763) (lf 1657386792662171696) (lf 15436144742))) (node (node (node (lf 1679505) (lf 126457259802696) (lf 1679505) (lf 1679505)) (lf 3691405331) (lf 1794139) (lf 3244301)) (node (lf 1253401) (lf 4094124077) (lf 140752388325536) (lf 3162443)) (node (lf 1318945) (lf 11953832472922519257092) (lf 132507057873101) (lf 3408255)) (node (lf 10994736874783114616866) (lf 13758980293) (lf 679987) (lf 12215001142))) (node (node (node (lf 1695903) (lf 136354072559706) (lf 1695903) (lf 1695903)) (lf 11437260579666835947542) (lf 68725718605853) (lf 3490079)) (node (lf 10404224882845128286226) (lf 1564735) (lf 196819964190790) (lf 3514795)) (node (lf 1351843) (lf 127007486189767) (lf 69826572574823) (lf 13422862408)) (node (lf 3288703013) (lf 6375989319) (lf 141304224522429) (lf 16912449553)))) (node (node (node (node (lf 565253) (lf 119858042454056) (lf 565253) (lf 565253)) (lf 3154468903) (lf 16174948553) (lf 140203706269886)) (node (lf 10268876947) (lf 12416639129) (lf 69825364451415) (lf 3309873)) (node (lf 12684861595) (lf 140200551833775) (lf 1080992019110232232) (lf 3441009)) (node (lf 88859811120685952352403462) (lf 936859236700815496) (lf 140203907735759) (lf 11274616839))) (node (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703017) (lf 47834326425623) (lf 3227907)) (node (lf 118207768879251) (lf 11584825526706189451290) (lf 122610245099679) (lf 3408193)) (node (lf 6375858207) (lf 5570617411) (lf 62129722712109) (lf 3506553)) (node (lf 10920724719606218129416) (lf 129207314768067) (lf 1657386792527724592) (lf 16107233392))) (node (node (node (lf 918828892453732484) (lf 138551887888456) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685090965) (lf 52232909905947) (lf 3162383)) (node (lf 88520954912905) (lf 68723570860061) (lf 1925351) (lf 3178833)) (node (lf 10625473221738958618640) (lf 918844288368394372) (lf 139104396091597) (lf 3539327)) (node (lf 102815948431523) (lf 14832771277) (lf 141303956185273) (lf 13422960712))) (node (node (node (lf 139273) (lf 131956831289446) (lf 139273) (lf 139273)) (lf 104465954168998) (lf 16980353243) (lf 3178789)) (node (lf 102815008776339) (lf 8523341883) (lf 16040911047) (lf 3457381)) (node (lf 2751766563) (lf 127008023109831) (lf 69826572574767) (lf 15435874309)) (node (lf 7315365933) (lf 14027448519) (lf 1153060608667254972) (lf 92369177608216))))) (node (node (node (node (node (lf 548899) (lf 119856968712216) (lf 548899) (lf 548899)) (lf 11879686309) (lf 14966972615) (lf 210015244501054)) (node (node (lf 1319057) (lf 136355146301546) (lf 1319057) (lf 1319057)) (lf 3825655849) (lf 139103053766861) (lf 3375401)) (node (lf 981871590655615122) (lf 8523341855) (lf 132506789404873) (lf 3457383)) (node (lf 11611218085) (lf 44535120453701) (lf 69826438291535) (lf 16107217008))) (node (node (node (lf 73735) (lf 138549740404776) (lf 73735) (lf 73735)) (lf 12819243183) (lf 14832672917) (lf 17249067257)) (node (lf 1253525) (lf 12416524441) (lf 12913148743045081579550) (lf 3408183)) (node (lf 12684861589) (lf 4094042145) (lf 1630362445917274154) (lf 3391859)) (node (lf 127005875314855) (lf 58829979623499) (lf 140203773452463) (lf 12483354682))) (node (node (node (lf 368645) (lf 128655343566906) (lf 368645) (lf 368645)) (lf 132503030849705) (lf 14430027926) (lf 3416479)) (node (lf 118208171532435) (lf 855787295844155546) (lf 9371950412022486253726) (lf 3490115)) (node (lf 14966595743) (lf 13624729795) (lf 7584194637) (lf 3391869)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 141303419314385) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 131955757547606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349374612) (lf 122060556427466) (lf 3326223)) (node (lf 828750302635262088) (lf 12685107357) (lf 128658297077922) (lf 3490135)) (node (lf 2617548835) (lf 56630687883331) (lf 1135037413930401964) (lf 11274616837)) (node (lf 129205167022243) (lf 8707854109071898132676) (lf 68726792364093) (lf 15436226662)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 62127843418185) (lf 141304358887615)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 66524279136297) (lf 1810589) (lf 3522857)) (node (lf 4093878299) (lf 69823216672815) (lf 128108608430249) (lf 3391851)) (node (lf 56627600613411) (lf 128106595147973) (lf 132507192090855) (lf 16912523388))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 1605780) (lf 17249050865)) (node (lf 30238650343447) (lf 1116994424628641944) (lf 14967070879) (lf 3359035)) (node (lf 2214846491) (lf 1441185969377509408) (lf 16040943819) (lf 3539315)) (node (lf 8486285992611741450374) (lf 12175256455500821782594) (lf 9372026984762365821102) (lf 14362402902))) (node (node (node (lf 9887797121271134814212) (lf 139650460008506) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080961229026295952) (lf 5839069209) (lf 3383707)) (node (lf 7895918115861830975622) (lf 103366643761306) (lf 17248788641) (lf 3211591)) (node (lf 12819095703) (lf 4899512387) (lf 8389501005) (lf 3539325)) (node (lf 58827831894059) (lf 7315529805) (lf 9445818464107209818288) (lf 11274616849))) (node (node (node (lf 1433735) (lf 126458467762266) (lf 1433735) (lf 1433735)) (lf 30239992635415) (lf 122060489179290) (lf 3162395)) (node (lf 50029859659795) (lf 16980091053) (lf 195720318058532) (lf 3277149)) (node (lf 3422871587) (lf 118210990497987) (lf 69826572574827) (lf 12482723845)) (node (lf 3020251173) (lf 7449747535) (lf 1711436585126035516) (lf 16107315312)))) (node (node (node (node (lf 873787397950718084) (lf 102265856147496) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 16174948559) (lf 140754603065534)) (node (node (lf 84672462880915) (lf 139654889193596) (lf 84672462880915) (lf 84672462880915)) (lf 8120639513) (lf 16980353181) (lf 3457325)) (node (lf 6241624093) (lf 140200551866551) (lf 136904835670185) (lf 3342703)) (node (lf 56628540137507) (lf 128107132035269) (lf 140203907735783) (lf 1187975))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 6376054855) (lf 3187075)) (node (lf 47832446984211) (lf 11584834534455804051498) (lf 17114587343) (lf 3277117)) (node (lf 2080595991) (lf 5033730115) (lf 1941613) (lf 3424633)) (node (lf 10920688686960707141640) (lf 129206375243971) (lf 13577312605488510795824) (lf 15704342535))) (node (node (node (lf 1417373) (lf 128656283091016) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 52233044189211) (lf 3260685)) (node (lf 2214797321) (lf 4094124061) (lf 1153043565163184288) (lf 3195211)) (node (lf 2214846493) (lf 13490495683) (lf 132507057873069) (lf 3441023)) (node (lf 96218878664867) (lf 14832738507) (lf 24830951474) (lf 12482723857))) (node (node (node (lf 1695919) (lf 138553095848026) (lf 1695919) (lf 1695919)) (lf 11437233557518980268054) (lf 1567303803656044572) (lf 3522847)) (node (lf 10404368998033204142098) (lf 4228341815) (lf 196819964190758) (lf 3375461)) (node (lf 1368227) (lf 127008023060679) (lf 62129856897103) (lf 14362001413)) (node (lf 4094042157) (lf 7449731143) (lf 140754468831452) (lf 16912621692)))) (node (node (node (node (lf 1122437) (lf 126455112319016) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 8855378520966094717072) (lf 141304359002361)) (node (lf 10537312403) (lf 16711622839) (lf 52232909938719) (lf 3162419)) (node (lf 14832345243) (lf 140200551833759) (lf 1117020816129196200) (lf 3457393)) (node (lf 96218610196643) (lf 1044945627757707400) (lf 140203907735727) (lf 11275395112))) (node (node (node (lf 7379454313395251101828) (lf 109963645616186) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7583703085) (lf 12617996332616565440534) (lf 3260675)) (node (lf 100615985504407) (lf 11584834533905444192282) (lf 140202699612367) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 11880072519325024026691) (lf 8389501035) (lf 3539321)) (node (lf 128104447385737) (lf 981897982156300482) (lf 141303419363561) (lf 16643981319))) (node (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 12416491669) (lf 12765570287955625001034) (lf 3211535)) (node (lf 101715631349909) (lf 8389107757) (lf 1892547) (lf 3211601)) (node (lf 10805829785) (lf 1630279) (lf 139104396091565) (lf 1105925)) (node (lf 129204227498147) (lf 15906513101) (lf 17181909224) (lf 14362001425))) (node (node (node (lf 270353) (lf 136354877866086) (lf 270353) (lf 270353)) (lf 104465954168982) (lf 14832853149) (lf 3227941)) (node (lf 120407194820755) (lf 4228309039) (lf 16040911015) (lf 3506533)) (node (lf 3020234789) (lf 7896134315035445444742) (lf 69826438324327) (lf 15436128358)) (node (lf 90673421238059478307651620) (lf 14966989007) (lf 139104060407996) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 16040714439) (lf 1720444884026638398)) (node (node (lf 1450129) (lf 138554169589866) (lf 1450129) (lf 1450129)) (lf 3825655833) (lf 139103053766813) (lf 3408169)) (node (lf 981886983952629915) (lf 69823216705591) (lf 132506789404841) (lf 3506535)) (node (lf 774711505958748292) (lf 5436416071) (lf 69826438291503) (lf 16643981317))) (node (node (node (lf 188423) (lf 139649252048936) (lf 188423) (lf 188423)) (lf 11745452199) (lf 1802436) (lf 17249067249)) (node (lf 1286293) (lf 16711622825) (lf 14967070935) (lf 3424567)) (node (lf 14832345237) (lf 11806195463340117327904) (lf 1630363545428901930) (lf 3424627)) (node (lf 100617059360931) (lf 50033081278531) (lf 9372026984762366017742) (lf 13422362631))) (node (node (node (lf 368669) (lf 131953878499386) (lf 368669) (lf 368669)) (lf 132503030833321) (lf 122060220711062) (lf 3449251)) (node (lf 118209782145171) (lf 104466222637226) (lf 14967087313) (lf 3195205)) (node (lf 10671579287) (lf 1630403) (lf 7584194605) (lf 3416479)) (node (lf 8560118009301034107016) (lf 7315497035) (lf 141303419314353) (lf 17046757502))) (node (node (node (lf 1302673) (lf 136353804124246) (lf 1302673) (lf 1302673)) (lf 12617810068) (lf 122060556427418) (lf 3408153)) (node (lf 1269787) (lf 16980091067) (lf 23891640388) (lf 3359067)) (node (lf 2885984291) (lf 56630687948871) (lf 1135039063399170220) (lf 11275378728)) (node (lf 1053937981860438178) (lf 5436465227) (lf 208915598770268) (lf 15704342545)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 12396576851988690042896) (lf 141304358756543)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 16980353229) (lf 3162411)) (node (lf 6241361947) (lf 69823216672799) (lf 136905372803273) (lf 3457387)) (node (lf 30239724216359) (lf 128107132035271) (lf 140203907735787) (lf 17046683653))) (node (node (node (lf 1237127) (lf 119858981978166) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 14765555860) (lf 17249018097)) (node (lf 47830836387863) (lf 1531963) (lf 14967038159) (lf 3391803)) (node (lf 2214846487) (lf 1441184869865881632) (lf 16040943787) (lf 3252619)) (node (lf 1384489) (lf 12175328513094859710530) (lf 1974385) (lf 14630469639))) (node (node (node (lf 1286289) (lf 117661166649416) (lf 1286289) (lf 1286289)) (lf 3959873587) (lf 8120885273) (lf 3178765)) (node (lf 7896026205551489900678) (lf 104466155389082) (lf 140752388325584) (lf 3227975)) (node (lf 14966579351) (lf 5167947843) (lf 8389500973) (lf 3359103)) (node (lf 58827831861283) (lf 6241755205) (lf 9445818464106941382832) (lf 11275477032))) (node (node (node (lf 1695879) (lf 128657491050586) (lf 1695879) (lf 1695879)) (lf 34638307581975) (lf 1810525) (lf 3195163)) (node (lf 50031738740763) (lf 16980091037) (lf 195720318058532) (lf 3318163)) (node (lf 11208532131) (lf 127007083520195) (lf 62129856929871) (lf 12483338298)) (node (lf 4094009387) (lf 5302214727) (lf 1711436585126035516) (lf 16643981329)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 14027432137) (lf 140754602934462)) (node (lf 1220629) (lf 66524279021593) (lf 1826911) (lf 3178801)) (node (lf 10805813403) (lf 140200551866543) (lf 1117024664621465800) (lf 3375473)) (node (lf 56628540203047) (lf 128106595131529) (lf 132507192058063) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 3288719401) (lf 5839052823) (lf 3195139)) (node (lf 47832447049751) (lf 11584834534455804051482) (lf 17114587295) (lf 3350935)) (node (lf 4228112411) (lf 5570601027) (lf 7584194667) (lf 3449251)) (node (lf 10920724715757726105608) (lf 129207314784459) (lf 13577312605488510795824) (lf 15704580202))) (node (node (node (lf 1679517) (lf 131954818023496) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 51133398278219) (lf 3293453)) (node (lf 84626873552489231146975240) (lf 8389107771) (lf 140752388227232) (lf 3293515)) (node (lf 2214846489) (lf 13758931139) (lf 139104127639757) (lf 3473791)) (node (lf 102816082665643) (lf 15906480331) (lf 2039929) (lf 12483436602))) (node (node (node (lf 927837191354318982) (lf 139652607492186) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437260579666835849238) (lf 1810651) (lf 3211553)) (node (lf 102814874558611) (lf 4228341807) (lf 196819494158374) (lf 3391845)) (node (lf 1400995) (lf 118211393151171) (lf 62129856897071) (lf 14362386518)) (node (lf 7315267629) (lf 7449862223) (lf 140754468831420) (lf 17046683665)))) (node (node (node (node (lf 1220741) (lf 128654135607336) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 6107619411) (lf 141304359002353)) (node (lf 1220755) (lf 101717107875993) (lf 69825364451407) (lf 3195187)) (node (lf 10805813397) (lf 860289795624386718) (lf 1925227) (lf 3482023)) (node (lf 100616656707747) (lf 1044949476249747592) (lf 140203773485263) (lf 12214255623))) (node (node (node (lf 237585) (lf 117660227125306) (lf 237585) (lf 237585)) (lf 7583703081) (lf 122609976533143) (lf 3293443)) (node (lf 118208171548823) (lf 105016045559979) (lf 140202699612319) (lf 3473729)) (node (lf 10805829787) (lf 13356277955) (lf 7315742797) (lf 3187075)) (node (lf 6789194545579406164104) (lf 1053955576194228418) (lf 132507192074449) (lf 16644104312))) (node (node (node (lf 385041) (lf 119861129461846) (lf 385041) (lf 385041)) (lf 12684927125) (lf 12765570287955625000986) (lf 3244303)) (node (lf 828750302635278484) (lf 8389107741) (lf 1892515) (lf 3342673)) (node (lf 10805813401) (lf 56630151028807) (lf 1135039063399416012) (lf 1187845)) (node (lf 129205167038635) (lf 14832738501) (lf 17181909176) (lf 14362484822))) (node (node (node (lf 401425) (lf 138553901154406) (lf 401425) (lf 401425)) (lf 101167352037526) (lf 14832853197) (lf 3309861)) (node (lf 120409073901723) (lf 4228309023) (lf 131407143297191) (lf 3359079)) (node (lf 10773096719422698307588) (lf 8486430125394151096454) (lf 61030076833871) (lf 15704342533)) (node (lf 11611234469) (lf 13893198023) (lf 2089087) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 128653061865496) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 16040845519) (lf 1720444884026638398)) (node (node (lf 1712273) (lf 139653681234026) (lf 1712273) (lf 1712273)) (lf 8120639543) (lf 1810637) (lf 3424553)) (node (lf 1286173) (lf 69823216705583) (lf 136904835915977) (lf 3539303)) (node (lf 1368103) (lf 5436416069) (lf 110621361578709332567638062) (lf 16644087928))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 12819226795) (lf 14765555860) (lf 141304224751857)) (node (lf 1237015) (lf 16711622809) (lf 14967070927) (lf 3473719)) (node (lf 14832607389) (lf 1441185969646010416) (lf 131407546245291) (lf 3473779)) (node (lf 127005875298467) (lf 58829979639883) (lf 9372026984762366017710) (lf 13422878792))) (node (node (node (lf 630813) (lf 136351925076026) (lf 630813) (lf 630813)) (lf 797232803100295312) (lf 122060220711062) (lf 3482023)) (node (lf 118209782210711) (lf 104466222637210) (lf 17248805085) (lf 3293509)) (node (lf 12819095707) (lf 1663171) (lf 68727060930637) (lf 3441021)) (node (lf 1400875) (lf 5436448837) (lf 9445818464107210014928) (lf 10200743953))) (node (node (node (lf 1695889) (lf 138552827412566) (lf 1695889) (lf 1695889)) (lf 103366442385556) (lf 999920078253801626) (lf 3424537)) (node (lf 32437673631771) (lf 139100906021037) (lf 23891640356) (lf 3391835)) (node (lf 3422855203) (lf 98530627489893313900199942) (lf 1957999) (lf 12214255621)) (node (lf 1417261) (lf 5436465223) (lf 208915598770236) (lf 15704662122)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 14027448521) (lf 140203773386943)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 3825541145) (lf 16980353181) (lf 3195179)) (node (lf 4093911069) (lf 105015911309487) (lf 136905372803241) (lf 3285391)) (node (lf 56628003282983) (lf 114912455614601) (lf 132507192090831) (lf 17046741118))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 14765555860) (lf 1157564759124410608)) (node (lf 47832447000599) (lf 34638710399027) (lf 17114587351) (lf 3440955)) (node (lf 4228128799) (lf 1597507) (lf 15772246187) (lf 3375481)) (node (lf 26940786663461) (lf 120410416455883) (lf 1657386792662171728) (lf 15435874311))) (node (node (node (lf 1417361) (lf 119860189937736) (lf 1417361) (lf 1417361)) (lf 3691405347) (lf 8120770585) (lf 3195149)) (node (lf 7896026205551422750854) (lf 1548349) (lf 122060556337312) (lf 3342663)) (node (lf 14966841503) (lf 5167980613) (lf 139104396091627) (lf 3383707)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 9445818463007429755056) (lf 12214255633))) (node (node (node (lf 1433759) (lf 131956025983066) (lf 1433759) (lf 1433759)) (lf 11437260579666835947558) (lf 68725718605901) (lf 3277083)) (node (lf 50031738707987) (lf 1135011022429847708) (lf 1892455) (lf 3342687)) (node (lf 11476967587) (lf 118211393167559) (lf 62129856929839) (lf 13422362629)) (node (lf 7315234859) (lf 6375989323) (lf 141304224653501) (lf 16644186232)))) (node (node (node (node (lf 303109) (lf 117659019165736) (lf 303109) (lf 303109)) (lf 7449485359) (lf 16174948557) (lf 1153061708313116862)) (node (lf 10268876947) (lf 12416639145) (lf 52232909938767) (lf 3211569)) (node (lf 10537361557) (lf 140200551866527) (lf 1117024664621465768) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 1044949476249747652) (lf 132507192058031) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 138550679928886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7583703087) (lf 52232641470535) (lf 3219847)) (node (lf 100615582834835) (lf 11584834534455803985946) (lf 122610245099727) (lf 3375425)) (node (lf 6375596055) (lf 5033746499) (lf 68727060930667) (lf 3473785)) (node (lf 10920724719606218145800) (lf 129207314800843) (lf 1657386792661942320) (lf 16107044871))) (node (node (node (lf 1679533) (lf 136352864600136) (lf 1679533) (lf 1679533)) (lf 11289668611578869858322) (lf 51133398278171) (lf 3326221)) (node (lf 101715094462613) (lf 68723570860077) (lf 140752254009504) (lf 3342667)) (node (lf 2214830105) (lf 13758963909) (lf 139104127639725) (lf 3506559)) (node (lf 129204361732267) (lf 14027432133) (lf 25233924152) (lf 13422362641))) (node (node (node (lf 1187857) (lf 128658296356966) (lf 1187857) (lf 1187857)) (lf 105015777091735) (lf 14832853197) (lf 3277089)) (node (lf 120409073885339) (lf 4228341791) (lf 15638257863) (lf 3424613)) (node (lf 1351717) (lf 127008023044291) (lf 69826572574799) (lf 14630469637)) (node (lf 4094009381) (lf 14027448523) (lf 140754468700348) (lf 17046839422)))) (node (node (node (node (lf 1351813) (lf 131952670539816) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 6107586627) (lf 17249067261)) (node (lf 10537345173) (lf 136901614297257) (lf 69825364451359) (lf 3277107)) (node (lf 12684894365) (lf 1144019321196232862) (lf 1630363545496281162) (lf 3539313)) (node (lf 100617059377319) (lf 1044949476249731208) (lf 140203773485231) (lf 12214919222))) (node (node (node (lf 368657) (lf 119859250413626) (lf 368657) (lf 368657)) (lf 91882494582086001678942224) (lf 14899929286) (lf 3326211)) (node (lf 118209782161559) (lf 105016045559963) (lf 140202699579599) (lf 3522881)) (node (lf 10805829783) (lf 13624713411) (lf 7315742765) (lf 3219847)) (node (lf 8560118009301034123428) (lf 1679437) (lf 141303419347177) (lf 16912449543))) (node (node (node (lf 647185) (lf 126458199326806) (lf 647185) (lf 647185)) (lf 12617973924) (lf 12765570287405265141786) (lf 3260687)) (node (lf 828746454143238280) (lf 11658900734477227884572) (lf 1925315) (lf 3359063)) (node (lf 725166411895472272) (lf 56630687899719) (lf 1135039063399415980) (lf 1187973)) (node (lf 102816082649251) (lf 15906480325) (lf 16712007864) (lf 14630920282))) (node (node (node (lf 663569) (lf 139653412798566) (lf 663569) (lf 663569)) (lf 104465886920854) (lf 16980353243) (lf 3227943)) (node (lf 120409073868947) (lf 8523341879) (lf 1071984270166769830) (lf 3408231)) (node (lf 11342749859) (lf 8486466157489704943750) (lf 69826438324303) (lf 15704563818)) (node (lf 12684992683) (lf 14966972619) (lf 210015244632158) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225641484491055 0x10aa44bc2911021 0x5fc13148998146 0x227604e842a9137) (w 0x1cba44fc0bf0885 0x174c2eb87210e9e 0x228e32287469143 0x196c03148a58bca)) (q (w 0x18d439f865a914f 0x654454c00500c6 0xdcc21f48ab8326 0x22be1828600915b) (w 0x22c61db84bb08c5 0x15562ab855500b1 0x1a82459c17709cd 0x22de39788b58e9e))) (q (q (w 0x1cf432648b984de 0x22ee002804b0c62 0x13ca318c6310009 0x18dc32748bd8ad2) (w 0x193e32d86378096 0x16232dc2e90aa9 0x64413744838906 0x23060578270917f)) (q (w 0x119237cc6470df1 0x130430c48c381fe 0x1c7438148c5862e 0x22aa464c6a7118f) (w 0x1cc2059c0b50166 0x1842465c6f50e8a 0x17ca466c5990c3a 0x137400948cf87aa)))) (q (q (q (w 0x234e310861091a3 0x1c2246ac22f00e9 0x147a384c7410e9e 0x5dc13248d78a76) (w 0x236e29a852091b3 0x233a46ac40511a9 0x27421448cf87a6 0x237e31185dc91bb)) (q (w 0x13c2470c74f0df9 0x176a471c3650afa 0xa6c13e48e58c5a 0x1b3639686cc91cf) (w 0x1d4a474c4b109a9 0xdcc22148eb8e6a 0x1aae32586aa91db 0x1cda33fc72d0cfd))) (q (q (w 0xd7427848ef8e3a 0x1ccc39a871891e3 0x23d6470872e91e7 0x1cbc47bc74f0e99) (w 0x177a47dc60111f3 0x18a42ee48fd854a 0x240614b827c91ff 0x1a22481c47508c9)) (q (w 0x12bc22048ef91de 0x241e2588440920b 0x1cc4484c7450e85 0x24361bb84469217) (w 0x1092487c5930c25 0x191c344491186aa 0x1a2616a85e88c8f 0xb1a489c29b04f5))))) (q (q (q (q (w 0x1d34301491585ca 0x23e430149178c96 0x24662a084e691f3 0x1802336c73f0cd9) (w 0x23f248dc60307ea 0x1ccc2eb491d8a26 0x248635d891f8c8a 0x248e39987350d75)) (q (w 0x192c492c72f0bad 0x24a630089278e9a 0x180a335c73d0cd5 0x1914399492b924e) (w 0x1a843a786b6925b 0x24be1ab84248d43 0x1802498c50d0bb5 0x15c447d48eb91d6))) (q (q (w 0x1bc433448fb8bae 0x156e2ad80588cd3 0x1102499c7450de9 0x249c2ff4935894a) (w 0x24e61f585fe926f 0x181a49dc29b0bb9 0x176a49ec49d0afe 0x8ac03a493f8a02)) (q (w 0x12fc2d086109283 0x251649986849287 0x13ca4a3c313058d 0x15c427849498ae2) (w 0x156e2ac855a9297 0x253600c801709d1 0x1bca4a7c4af0c29 0x1cd4343495191ee)))) (q (q (q (w 0x254e2c185fe8d0f 0x13d2345c6490d15 0x2496492864b0dfa 0xdf24aac5410bc9) (w 0x25442ff4957867a 0x18c320866292b3 0x24e2331c6ef0c83 0x15042f346ef87d2)) (q (w 0x13c24adc2d51273 0xa9c47f495d86be 0x257e47086f291ff 0x17724b0c2a70bbd) (w 0x1cd43704963854e 0x259617f86028dc3 0x37a469c58d11a5 0x23dc3a049678146))) (q (q (w 0x25ae14085de92d3 0x175a4b6c9690bc9 0xbfc300496f8e62 0x25ce29d877c92e3) (w 0x25d6256836f0889 0x25924bbc19d04f9 0x12142414979892a 0x21c2b185ce8907)) (q (w 0x1352027c04f00a2 0x17324bdc083010e 0x68c0e1497d8b2e 0x17d4249855a92ff) (w 0x1cf436849818bee 0x139445286f68da3 0x261629d85e49307 0x261e39886430e86)))))) (q (q (q (q (q (w 0x1cca318c6330c61 0x19340254633914a 0x26262bd8970914b 0x149429083c50755) (w 0x193e3278062878b 0x139231ac73f0c69 0x23ac352498b8a6a 0x14ec2f3498d84de)) (q (w 0x26460c884f4931f 0x9c24c9c3490859 0x13924cac0af05e6 0x15ec2794997869e) (w 0x266e14d825e9333 0x16c2451c8a30ded 0x934138499d835e 0x2686451898e933f))) (q (q (w 0x268e32286f709cd 0x139a4d2c57b09e1 0x192435f49a78de6 0x1afe3ac83290c93) (w 0x1cc432186f509cd 0x26a62b585fe8deb 0x17224d5c56709e1 0x8f42d849ad8ace)) (q (w 0x33c14c80e2935f 0x20403287930196 0xd6c1cc49b18106 0x8f40db49b38692) (w 0x26de17f8274936b 0xa0414980e10f91 0x23424dcc0830102 0x23463c9875f09b6)))) (q (q (q (w 0x26ee006800f09c5 0x192c390c7210ba5 0x26fe0c984f2937b 0x27063e480bf01c1) (w 0x270e3f184d90fcd 0x1d4c4e2c7350e01 0x1a9639a86a4938f 0x64427949c98ea6)) (q (w 0x273628987cd1397 0xe724e7c5d70fdd 0x2044e8c3730a0e 0x14cc27249d3810e) (w 0x19143a985fe93ab 0xb1c3ea49d78e02 0x14b629682cc93b3 0xaaa4edc3490855))) (q (q (w 0x28c3e449dd8146 0xa4c4e087d093bf 0x20c0408281050e 0x26ae1ad89aa9383) (w 0x3c04683590855 0x1e4c028875f0192 0x15a427849e180ca 0x279626c87e293c7)) (q (w 0x279e14d84c70bb9 0x1cc44f4c9c10bad 0x25564aa87430c86 0x17a448fc91f0e8d) (w 0x1fbc236895493d7 0x255624487f313ce 0x172a4f6c6330bad 0x17942b38533098e))))) (q (q (q (q (w 0x190c3a687430bfe 0x21439787310c96 0x1fdc24a846d010e 0x1fac25784890fe6) (w 0x25a42ff495592aa 0x273a4f8c5e513df 0x1fbc4e0895513ce 0x28c071495593ce)) (q (w 0xa344f3c7c9139f 0x27ce04180810502 0x1d344fac74f0e29 0x27e6470874093ef) (w 0x15042b885e5139a 0x14344e987eb0fc6 0x27344b189e0939b 0x1f8a4e6c5db0fa2))) (q (q (w 0x143c28087cd1322 0x1c042f285410fd6 0x1d4c32586450e82 0x110c1ad89650e9a) (w 0x27363e885db139a 0x27862eb85410c65 0x17942b385330b95 0x190c3a687430bfe)) (q (w 0x175c39787310c96 0x1faa4fdc087010a 0x1fbc4fdc9fb13c2 0x12542368281139a) (w 0x12bc24487f30fee 0x27ea4e6c4c712aa 0x1fdc24a846d13e6 0x1f4425784890fe6)))) (q (q (q (w 0x1fba4aac4c712aa 0x131c4e689550bba 0x19423a84c292ab 0x1792033c95500ce) (w 0x1f22321c6430e86 0x14443e649cd889a 0x112414589f38fb2 0x1d042f249fb8bae)) (q (w 0x27fe37e89fd8c96 0x1f640c8835f09ea 0x143429987e30f9a 0x17342e585010a1e) (w 0x28063f98087010a 0x13cc37e853b13f9 0x143c2ed49fd8322 0x1f9c4fe87cd1407))) (q (q (w 0x159c2c9858d0fc6 0x13a4fec7f31402 0x261c4fd4a01810a 0x1fcc2c687e71402) (w 0x27ec29986329403 0x1fbc50085cd0b96 0x1fcc043808513fa 0x25543ee80670912)) (q (w 0xa444f949fb88da 0x18cc4f9c5d70892 0x2142e685cb0a66 0x261c4f94633810e) (w 0x18cc2c687e7009e 0x1fba027c7f3010a 0x1f4402786339276 0x25543ee846d13f6))))))) (q (q (q (q (q (q (w 0x13e263848900ce 0x1f2405b80a31361 0xa1c14989b90fa2 0x1fac23689e100cf) (w 0x12243f98955009e 0x10ec4d984e4930f 0x192c32286df0dee 0x10742f287410e8e)) (q (w 0x1f6423a87df0a82 0x21c04080af0896 0x12243f9849508da 0x25543ee804f0fd6) (w 0x13c4b187c8809f 0x273a027c9870fde 0x19160418081054e 0x18ca027c4c7009d))) (q (q (w 0x131c02787d1130e 0x18ce2a084e4809f 0x2642325c7090a41 0x5dc27446df86b6) (w 0x1c0c27847098692 0x197403147038e3a 0x9c4059826e8cbb 0x1f6617c86008167)) (q (w 0x1c6a4aac62b09a9 0xac44ec471b8e3a 0x117430180e505e2 0x24422042b18e42) (w 0xbe43ea82c70206 0x1361788065009a 0x1d3c37387530561 0x1ccc39787450e6a)))) (q (q (q (w 0xac624c841d0e62 0x2792390c2f104f1 0xfd424f80630b0a 0x13432c86010c06) (w 0x12c3f3864d0e7a 0x152c29d82cf05ba 0x1fdc2f285e90a9a 0x1cd431287430ea6)) (q (w 0x1cc439987eb0e8a 0x1dc3ae85d713c2 0x20c26a87df0f22 0x13c3f9846d010e) (w 0x10ac04688d0809b 0x1444e9837706b2 0x1c044a587e30ebe 0xd6c2f287470e6a))) (q (q (w 0x1fac3fb843f0a82 0x1fbc31686230882 0x13543f9846d009a 0x13602780870106) (w 0x17fc4d485711385 0x17943a0874f0e9a 0x1fac3fb85410932 0x1de3f9862d0c46)) (q (w 0x1fdc2f482cf0561 0x1fac3a286250e86 0x1fbc2eb89e10e62 0x11b402687dd00ee) (w 0x20c26a87df0fe6 0x19a026c04f010e 0x19e31687ef1382 0xa04040844d13cd))))) (q (q (q (q (w 0x1f72158c083009a 0xac602682b11382 0x1f3414786450f91 0xd6c4a587e30a12) (w 0x1fdc3ee843f0bbe 0xac43f7862300ee 0x17943a387350e02 0xa0403387eb0a82)) (q (w 0x11b43f984d5009a 0x1f7c02780870106 0x1f34289839c809b 0xac61ad843e80ef) (w 0x1802026c4890099 0x252c3f1464585e2 0x11e4026464d91a2 0x13623a804c8e67))) (q (q (w 0x16ba3a6c52f0599 0x1b04354475d8a82 0x1e4604e82608d53 0x1f562a089ff1295) (w 0x1d523efc52f08d5 0x1cd433347038e06 0x1bde39a86f68ccf 0x190e2d786430e2d)) (q (w 0x14cc4c3c23d0b71 0x26ce189827e9363 0x26e600e80210859 0x2706278895f09c9) (w 0x19621dec33f0779 0x52c22346598e7a 0xc6c26086149387 0x2766257861093a7)))) (q (q (q (w 0x7600e80210855 0x2796121859b0b99 0x279e2cd83150c25 0x24fa4a0c02f1281) (w 0x1c8c2e949f38c42 0x934179826e8e47 0x210a4fec28313f7 0x18842ed49ff85aa)) (q (w 0x28160a7831e9403 0x281e246848f00b1 0x180a380c8eb0e01 0x53c22048eb8942) (w 0x162505c14b1413 0x118c1068119119e 0x11fc2fb8a0d88ca 0x1540298560941f))) (q (q (w 0x284e0d3827e9423 0x285612683050569 0x157a50bc1a304f1 0x1c5a2aec55d00ae) (w 0x157e2d885e71212 0x157a37ec9f50df9 0x71c46d49f58a82 0x286e1b5843e9433)) (q (w 0x17fa50ec1e30589 0x10542674a1f8af6 0x288e2b386189443 0x1b12512c1fd0589) (w 0xd6c22246c58e7e 0x1bb43634a27814e 0x18d631a80048d8f 0x24e2514c5370bcd)))))) (q (q (q (q (q (w 0x1d0e39887450e86 0x195602586ed0ca9 0x18a49cc20103c9 0x154c02c46598cb2) (w 0x7541184a2b8aa2 0x1c2e3a2870a945b 0x1c32517c495099d 0xd41ce470d8e3a)) (q (w 0xe0e1c185ae9463 0x139a519c9f70c01 0xef251ac24f02fa 0x7c0c243bd87a2) (w 0x860108358803f 0x9220c2c02f0355 0xb406741ab810a 0x33601680cc819f))) (q (q (w 0x322065c02d0195 0xc446a40c9805a 0xe601580388493 0x57a01bc02b006d) (w 0x214125415f8106 0x91e04282468497 0xea1acc0870835 0xc41be403b8056)) (q (w 0xdee018837a86fb 0x255a1bfc03106fd 0x1fc206441b8062 0xd4600c8350881b) (w 0xd9a1b4c02906d1 0x9c0cc43678052 0x65e01381968333 0x5620bec01702f9)))) (q (q (q (w 0x1f411f415980f6 0x23562b4895c847f 0x12455c0271155 0x18ec00246398c72) (w 0x18f631e80048c77 0x12a002c63f0009 0x1944025463f8ca6 0x12e32b804a8ca3)) (q (w 0x18a329c65f00c5 0x19c409d40638cc2 0x4ee339813a8caf 0x95a0fdc69303f5) (w 0x1a7412b465f8d36 0x95e34f82568cc3 0x174a19dc6c30675 0x1c942e946718e4e))) (q (q (w 0x1a4e39485d28ce7 0x7ea2e9c72b0ba5 0x1bc437141fb8e3a 0x1a7637886e88d37) (w 0xcea32bc6f10cad 0x1b04358433b8de2 0x4ee360813a8d3f 0x1ab2358c74f0dc9)) (q (w 0x1d1437346ad8e8a 0x1b0e3a287228d83 0x1a32339c7350ce5 0x1cf432f468d8e7a) (w 0x1a3e39f868e8cbf 0x1982369c73f0da5 0x1cb433d46618e7e 0x18e639686388cf7))))) (q (q (q (q (w 0x18fa31dc70f0c75 0x1c3c329463f8e1e 0x1b5637686d48ca7 0x18a31ec6ed0c79) (w 0x1ad400240638dda 0x12e35a804a800b 0x4a016c02d0025 0x1d6c009406d80da)) (q (w 0xae01580128d6b 0x4a017c02f0025 0x1a400940318062 0x1ae035801280d3) (w 0x4a371c7930025 0x1e6c00946e58f46 0x1ba63d880128dcf 0x4a376c7970025))) (q (q (w 0x1ed400946f18f4e 0x1c763e280128e1f 0x4a391c7bd0025 0x1e7c00947258f82) (w 0x1ca63d580128e4f 0x1d2009c7b90025 0x2403a4007800e 0x2e00580748013)) (q (w 0xda01cc01b0071 0x6c01d40378036 0x5600a86b48077 0x1b8a00dc01b0055) (w 0x1db4372402b8ebe 0x1ad63b286e680eb 0x1bb2371c77b0dd1 0x1dc437846e58ec2)))) (q (q (q (w 0x1ba63bf870e8dcf 0x1c8a376c78f0e39 0x1e2c39246f18f0e 0x1c763b487268e1f) (w 0x4a391c7750e51 0x5ec27340138f06 0x9bc35083268e4b 0x93417982830322)) (q (w 0xbcc14183268d43 0x1ca628385de8e4f 0x98c1308209003d 0x9ca396c09d0e57) (w 0x1b0c27a84398872 0x3439647358322 0x1cf6062827a8e5b 0x1cfe14782830ff5))) (q (q (w 0x1cfc40882850ff1 0xee040803a8e8b 0xe623a7c17104bd 0xd5c1cc475b86a6) (w 0x21fc4c888388ebf 0xc143014761904a 0x150429d88808ecb 0x1db64b288268ed3)) (q (w 0x4023b8c53b09c9 0x14ec44347758292 0x180a3bfc4e50ef7 0x1db63b6878385f2) (w 0x110a066c14d0199 0x20c23c3c031005a 0xa2c3fc478b8a76 0xa543fd478f851a)))))))) (q (q (q (q (q (q (q (w 0xc9a3c7c78f1022 0x110a3c9c2f305aa 0x2a3cbc787068a 0x14c23cdc4bf0982) (w 0x93413741d783ae 0x1e8e33688a68f3f 0xfb41b480050d9d 0x1b0c3a840058052)) (q (w 0x1c92367c76506d3 0x14fc0fd47a78a7e 0x1e8e3d180f083f7 0x176a350c23d0d41) (w 0x3bc45d47ab8a0e 0x1ed615085dc8f63 0xb4411c81c903f5 0xc1c32741fb82f6))) (q (q (w 0xc1413842d18612 0x1b4636888a48f73 0x108420f80ed1151 0x1f060c889988f7b) (w 0x6e40db81630331 0x1f1605f827a8333 0x24da4abc23d064d 0x62c4544a378af6)) (q (w 0x107c3614a39831e 0x28f605f84409477 0x193a51fc9db09d1 0x180a520c7e10f5e) (w 0xa444954a438612 0x18e2523c2f9148b 0x29c2204a498842 0x22ba526c4951497)))) (q (q (q (w 0x11fc21448af8ad6 0x11a40478774949f 0x293c0918059119e 0x17cc10689b9141e) (w 0xef23bac47f0bee 0x15542fa48cf87fe 0x17dc50685f29373 0x14f629e8520941b)) (q (w 0x283e0058007005d 0x6e2528c0af0ff1 0x283a529c07900fa 0x269a52ac1a706f2) (w 0xbcc41c49a7937a 0x9c4526860294af 0x21ea52cc6a30ea2 0x228c2f34a5b8af6))) (q (q (w 0x1a8c35682b494bb 0x298600486f094bf 0x1baa531c0090d69 0x3ca532c4730c7e) (w 0x175a099c1330112 0x179a45cc1911172 0x3ca533c2d70a9a 0x3ce15982b704aa)) (q (w 0x1c923dcc24d0f71 0x4cc50a4a698a9a 0x179c0f782b294d7 0x22dc3cf41ef85ae) (w 0x19da536c1910bae 0x5242344a6f8ca6 0x11741e1845e94e3 0x29d618288c094e7))))) (q (q (q (q (w 0x82538ca7108c5 0x10a253bc33d0716 0x242452c4a7988da 0xd74381895294f7) (w 0x2424351435d8b06 0x29f61e884688e07 0x18da537ca6f02b1 0xf440104a7f8e4a)) (q (w 0x2a0e2128a81867e 0x1e7a542c18b09e5 0x95415a4a878322 0x15044ce84e69513) (w 0x15242f3499d9292 0x177a16bc2d70a93 0x22b44334a8b8a02 0x103402586dc951b))) (q (q (w 0x2a462b58600951f 0x10a2549c4890bed 0x13c26b4a958912 0x13e4bd8083010e) (w 0x25ee18385790c01 0x2a5e03f807d0b6d 0x26a254cc6f90ce1 0x283a54dc98b12a2)) (q (w 0x103254ec4b1095a 0x15c443b4a9f8db2 0x82550c5ff1352 0x198c2514aa3890e) (w 0x198e23a84288947 0x10a4215848714ed 0x176c1c98358954b 0x135c26883fb07ae)))) (q (q (q (w 0xfee3148489085e 0x116a553c69f0e95 0x21ca554c7410d62 0x17da555c48908ea) (w 0x113c42c4aad8c56 0x2ac61a48424955f 0x2ace227844b10c9 0x110c201c4030835)) (q (w 0x2ade24e8952956b 0x2ae6004800b0059 0x2aee1f88139114d 0x2af626d84dd0dd1) (w 0x16c255fc1450191 0x87410a89490dfa 0x1092560c5710a82 0x13942f2834908da))) (q (q (w 0x1c5c37b8ac39212 0x2b162a08a970e32 0x2b04563c6371575 0x18040fb834f0226) (w 0x13944a685e50bce 0x1bdc48488f709ce 0x150438c87170e2a 0x16ba564c0290ae2)) (q (w 0x15045648385870a 0x2b162b88ac50ae2 0x1bdc38d838309c9 0x2b142ff87530eaa) (w 0x5f21c1c5710a82 0x44c562c6550cfa 0x2a5c0fb8163079a 0x25244ce85e50bce)))))) (q (q (q (q (q (w 0x1c6c27384e5129a 0x1d5437b89c51212 0x15c42a087530ea2 0x2b261e3840c933b) (w 0xf242064acb87e2 0x139437c87490bca 0x16bc32c86d91596 0x2b0409c8541152e)) (q (w 0xfc41c180290c02 0x2b062b8899d0bfe 0x9e2563c029158d 0x1b141a84acb8536) (w 0x10cc1b346c5879a 0x179419886c50d96 0x1c5c37b890909ca 0xe0c1f88ac10e32))) (q (q (w 0x15c44ce85ff0a82 0x1b741c3840c8663 0x44c0fb804b0dde 0x139c2f38a970b5e) (w 0xf3449989090e32 0x1f5437f89c50032 0x267419884f11382 0x1c82198c5410ae2)) (q (w 0x2a642724383830e 0x1b2e1e083508d8b 0xfea377c3130589 0x57a1fdc11f0246) (w 0x1c8626684d70286 0xfec02c87d587b6 0x12242f985f7041a 0xb6c1e48a8e87f7)))) (q (q (q (w 0x26762f385e505ba 0x117c07880890875 0x1c6438b86e10d82 0x22944d7841d0cd6) (w 0xf9c1f583e914ca 0x26741e4806107ca 0xb6c16e82d50bca 0xcb2030c5410bce)) (q (w 0x1b6a044c2dd02ae 0x1c5a078c40d14fe 0x15ac27289af1266 0x1c6c03085b887cb) (w 0x8f43a887551212 0x2ac427240618a82 0xb2c113893887d3 0x5a40e7466b858e))) (q (q (w 0x4f426742198432 0x29fe47985d69273 0xb543504a8f8b5e 0xb1c0ff82cc8d43) (w 0x2b0636186a29533 0x1392566c41d0ce5 0x2b463a38acf8dee 0xe72569c33d06fd)) (q (w 0xf7c02c4ad58832 0x17dc2f982e705d2 0x9c23bac77508fe 0x16256bc2f31582) (w 0x22a256cc2eb05da 0x98256dc36306ca 0x2b7e1538add8146 0x17b62a682db0bd9))))) (q (q (q (q (w 0x1d02570c3ff08d1 0x15040094ae3937a 0x2b9e28985de95cb 0x1c9a574c49912c9) (w 0x8f40d84aeb847a 0x2bbe15485dc95db 0x2332578c44d0dc9 0x1bd42eb48cd8966)) (q (w 0x2bce20c839e8deb 0x185257ac2ff04dd 0x187c3084af78952 0xcac087832695f3) (w 0x2bee14081bc821f 0xeaa57ec6a904e5 0x18fc3594aff8666 0x2c061e685e48d67))) (q (q (w 0xc3413881370c05 0xc362bf8658826f 0x236a581c46d0bd1 0x246c2514b058ad6) (w 0x14242ef4b078c06 0x78418a82cc9613 0x2c3611783209617 0xb32587c3f109e1)) (q (w 0x7c41934b1183c2 0x2c56316893e9627 0x184258bc2e504c9 0x15a42d84b198966) (w 0x2c760c3827e9637 0x179c58fc9090d71 0x8ac0c24b21864e 0x18642dd86149647)))) (q (q (q (w 0x2c9611181aa8b77 0x4be09781310c05 0x2c9e2ce84bb0c31 0x68c50b8b250379) (w 0x2cae30e86149653 0x184a596c4990c05 0x8cc2e44b2f8626 0x2cce2bd86009663)) (q (w 0x9fa59ac3310025 0x127c3014b37818e 0xb7423885e89673 0x3b417b813a9677) (w 0x2cf624c89a881db 0x179a59fc1450195 0x184a5a0c54d05b6 0x143c4724b438c3a))) (q (q (w 0x2d1e063827a968b 0x22ee0bd81791175 0x7a5a4c61f0be5 0x2d2e1308265054a) (w 0x40a5a6c61f0bed 0x18ac2f94b4f8236 0x6aa5a9c48916a3 0xf441dd4b55840a)) (q (w 0x2d6624c85fe96af 0x825adc4490dcd 0x46c1644b5d87be 0x7432d411b824e) (w 0x155600e85548593 0x120a02cc01d00b1 0x742ad4483803a 0x196e00e89808ab7))))))) (q (q (q (q (q (q (w 0x281a4c0c01d1455 0x743cb4a07803a 0xc600e80308f2f 0xba3c3c01d0f0d) (w 0x74036402f803a 0xb600e802c80db 0x1aa034c01d00d1 0x74507406b803a)) (q (w 0x28ae00e8a54941f 0xfea506c01d1419 0x744dc43fb803a 0x295600e8ab89373) (w 0x2b6254ec01d1539 0x743ba4ab9803a 0x1dd6167832c803b 0x20f256cc23b0c9d))) (q (q (w 0x2012543c85f150e 0x9bc1388191015e 0x1c372426f950e 0x2d7e3e480090016) (w 0x40a570cae108c9 0x262a5b0c09d014a 0x13b25b1c5d71196 0x229a5b2c019002e)) (q (w 0x180448d812f042e 0x1c005871c96cf 0x265a3e8c7d10012 0x106426649978a96) (w 0x155417685f696d3 0x17cc174855a96d7 0x4343d14b6d8bee 0x43622f845b026a)))) (q (q (q (w 0x281c2ad82e70be9 0xba09acb6d091e 0x13fc26d80b909ba 0x29223d1c37311da) (w 0x49c02c4a49883e 0x23cc2d84b6f87c2 0x1d5a5b8c23d0bae 0xa9c01b4b738d3a)) (q (w 0x142447e4b75854a 0x1c4e320871296ef 0x1625bcc20d00b1 0x97c5bdc2e105c6) (w 0x97c0918b7896fb 0x2c8c13d4b7984c6 0x174421c4b2384fa 0x2dfe29a851e8873))) (q (q (w 0x209a5c0c2e50589 0x28c4e64b8385aa 0x2b4c1cf49cd8852 0x1344e64ad3873a) (w 0x2e160518428939b 0x28be0438083145d 0x38c070808d019d 0x95e31d8256819f)) (q (w 0x20c0408065019d 0x10741b48b2c80cb 0x1b0c35188c0819f 0x18ee1a08b5c86d3) (w 0x11a25aec3410041 0x2c7c1944b8781fe 0x2e2e316804e9713 0x19344d7835b00ed))))) (q (q (q (q (w 0x1d4c3aa89c50e36 0x21c0408a2f1352 0x13421283410042 0x1fac2b4853500a2) (w 0x24743e640779716 0x1dc44998717135e 0x1dc3fb861b0fe6 0x1f9c4dd85350ad2)) (q (w 0xd040108349009e 0x1f8c028804d084a 0xaa03bcb8b0fd6 0x1dc326c4e1013a) (w 0x13421283410852 0x1dc04e88d080ef 0x9e203bc04d0852 0x13c015860d02e6))) (q (q (w 0x10a43e480650132 0x1cdc2eb844d0502 0xd242a084e50df2 0x1dc3f787dd0682) (w 0x1fac312804e80cb 0x15044c1406580ca 0x109425780648f93 0x137c46e802a80cb)) (q (w 0x232c1f4498389c2 0x2a6c3f580670bae 0x13c21283490a76 0x1fbc03287f7092a) (w 0x13e4c187e700ee 0x133a032c53b09cd 0x13e0438083009e 0x13a033c0ff0595)))) (q (q (q (w 0x554194404d809a 0x1fcc3998424809f 0x27343f74083809a 0x2bec5b1498380ee) (w 0x21404087eb0a2e 0x2d424ddc0770fde 0x1fcc39984e50a66 0x27360418349009a)) (q (w 0x1cdc2eb829513bd 0x14443e689cd0df2 0xac0b881731376 0xe2c221808d11a2) (w 0xd041a480770fde 0x10a4028808316ba 0x1f9c02687f30e66 0x1732015c9830fba))) (q (q (w 0x13c43fb85670c3a 0x1fcc0438085134a 0x1cdc4f44085809a 0x1f8c1ad8085118e) (w 0x21c040839d06e6 0x1fbc028808316ba 0x14d44e0407780ee 0x1f8c03b87eb0ad2)) (q (w 0xac1ce835b06e6 0x21c04089830fba 0x1440418b5d0692 0xd04214864d0fce) (w 0x1343f987330106 0x1360fa83268057 0xdf2028c34506fd 0xee42314077868a)))))) (q (q (q (q (q (w 0x20e17f88c08103 0x179a042c2db064d 0xc0c09d408785aa 0xc042c286008277) (w 0xd1625784ce83eb 0x15221bfc23715b1 0xa1c13a438b85b6 0x193615085de8a93)) (q (w 0x24a2399c1110651 0x17ca3e6c2ff050e 0xd0c1be47dd8a9e 0x15ac51989ae8687) (w 0x1f9e38084f28fc7 0x1fbe17f87eb8322 0x7a3f9c2910bad 0x234613c87f782da))) (q (q (w 0x139c167817704bd 0x180a494c53b131e 0x7cc11f49838606 0x1cc449984e483e7) (w 0x180410e84f29377 0x15044c3421d8b0a 0x16263898588939b 0x10920b1c16309cd)) (q (w 0xa942ee471386a6 0xcb410a823e93bf 0xbcc4cf42158652 0x27a60ce8278933f) (w 0xb7a517c0a304c9 0xb942fd42df8d66 0x28ce0b7801e8d67 0x98a54dcafd0e0d)))) (q (q (q (w 0x2bee0518ad98546 0x9f2575c2d515d5 0x9e257ec0bf0532 0xc143cf4b518626) (w 0x283e0048a0e9717 0x2cfa4a0c02b1281 0x2c3714b3f8122 0x2e360158009000e)) (q (w 0x2e3e1cd83f9073d 0x2afa55ec4d91579 0xff41a14abf8122 0x1b2e19986ca8687) (w 0x1255dc0291575 0x1de45204005866e 0x28e60138a389483 0x22ea56dc02915b5))) (q (q (w 0x1fc07848bb802e 0x169403985a681e3 0xac08b80588b4b 0x20e14280828b4f) (w 0x9fa1f2c53507c9 0x1c3e8802f005a 0xac260879b0012 0x283e0158a0e9723)) (q (w 0x283a5c9c0c70881 0x52c124422d845a 0x2c003870e972b 0x16a25cbc02b0012) (w 0x167c3094b99845e 0x2e762ce86109737 0xc645cd4b9f897e 0x2e860cf82789737))))) (q (q (q (q (w 0x29525d1c0bd0881 0x18425d2c02b000e 0x2e560158615172a 0x21125d3c0910201) (w 0x52c18e4ba98a82 0x2eb657185e49757 0x1e0a5d7c57b0fdd 0x2ece0438bb192d2)) (q (w 0x235a4e0c57b1381 0x27bc4c24bb58742 0x2ede1ad89a493df 0x2ee63ec8969010d) (w 0x18525ddc1c70a41 0xd642664bbd8c46 0x30e0618068977f 0x18422e7c5110b9d))) (q (q (w 0x2f0e2598bc18b32 0xc9a5e2c2870bad 0x256a5e3c2db0476 0x247c0434bc99212) (w 0x2f2e20c84ce923f 0x12b45e6c36f087d 0x2f4607b82ca979f 0x1bac453849f08e5)) (q (w 0x44c0fb863f0c6e 0x26142c084e7132e 0x57a239c98f0a76 0x5145d346eb823a) (w 0x2f4e2d18618974f 0xdec5eac00f0195 0x2f66062827e97af 0x2dae0158b6b0be5)))) (q (q (q (w 0x2ce17982870165 0x181630289c709e5 0xac243848b00b1 0xb14114861897b7) (w 0x2340644bdd862a 0x298a5f0c44117bf 0x21a531c02b0016 0x82c1334b1f963e)) (q (w 0x49c1774be3841a 0xac5bd4be58412 0x2f9e316893096f7 0x504222838d09a9) (w 0x1844117831d1756 0xd621c6c4af129e 0xf6626884d507b2 0x2232066c43d0199))) (q (q (w 0xf842164bab85fe 0x8b413f4be987be 0x2c530422d8c26 0x82c1324a618056) (w 0xac55c85f517d7 0x2fbe312894e97db 0x8a416681190205 0x10fc2028ba517ba)) (q (w 0x12bc06280c70c32 0x47c56e4405920a 0x120423e805897bb 0xc427f44818056) (w 0x283c003800b0012 0x2cb44494bf18056 0xdc427f4bf390e6 0x2fde281859517eb))))))))) (q (q (q (q (q (q (q (q (w 0xb2c1628147169d 0xb2601582c8969f 0x1622aac02b0aa9 0xac12440598056) (w 0xe601580388493 0x120a01bc02b006d 0xac2ad44838056 0x196e015865a8ab7)) (q (w 0x281a4c0c02b1301 0xac3cd4a078056 0x2e015800a8f37 0x22003c02b000d) (w 0xac51540098056 0x28360158a0c9457 0x26e21fdc02b07f5 0xac52a49b98056))) (q (q (w 0x2a760158a9c94ab 0x7255cc02b1571 0xac5b6401d8056 0x4d6015813496db) (w 0x2de25bec02b16f9 0xac5ba4b798056 0xae0158b6e96eb 0x2bd25b7c1d90589)) (q (w 0x626141824f0312 0x132589c1f71625 0x14ec325404d83f2 0x18ac09a41f9931e) (w 0x97c4ee8264826b 0x277617f882a8c97 0x40a5fcc3a30c9d 0x13425fdc2cb028e)))) (q (q (q (w 0x168c30945c38b86 0x604175826497fb 0x124c55c8aac97ff 0x2d4c249c5590ab6) (w 0x30062448b48955b 0x17cc601c5591571 0x5fc12f4c058bee 0x30264848688980f)) (q (w 0x302e2bd89d71331 0x17d42f984911571 0x28062868a00981b 0x196e32d8c031819) (w 0x1fea601c293100d 0x2de2607c293050e 0xa7c2ef4b79852e 0x187c4a74c118a26))) (q (q (w 0x2d362448b4c929f 0x118c07b83b500b1 0x16fc1074c1388ca 0x157410745c58b8a) (w 0x40c1db85c50496 0x92e039807100b2 0x2e9260ac1a304f9 0x305e4f386130b32)) (q (w 0x1862186c5810619 0x1e6c2234c198626 0x16842d18ba48f37 0x242e48586889837) (w 0xb260ecbdb0851 0x2e8260fc4dd09b6 0x80c0d54c21852e 0xe720d5c1c30382))))) (q (q (q (q (w 0x13dc2234c23806e 0xa5c60a4bf197e2 0x1c0048722984b 0x47c0af4c278016) (w 0xde400380309853 0x8f42af4c2b86ee 0x30be0aa864e985b 0x91a618c297142d)) (q (w 0x17362e685c7040e 0x6e2619c0c5088d 0x2261acb130472 0x30de203814f045e) (w 0x30e6003800b0dd9 0x30ee0a78407045e 0x307a61ec2230b95 0x31064768c3f818a))) (q (q (w 0x2cda61bcc371875 0x2f6460f4b378636 0x31c60d4c3b84fe 0x310e1bb80309837) (w 0x2be25fac5a117e9 0x131c2124c458966 0x31260cf827e988f 0x2d0a625c3410849)) (q (w 0x2a9c15a4b438b36 0x306c1248444954f 0x92630a86110636 0x1b25f8ca5517e1) (w 0x182c26e8bf109b6 0x9fa5f8c3190636 0x284c621879b005e 0x2fc430c8bd31836)))) (q (q (q (w 0x186427e8bd88f37 0xc6c61544fd9866 0x3461984fd0632 0x13f43cd824889fb) (w 0x168c3078b908493 0x1e5a27ec249097e 0x184c18c84dd14aa 0x92425f84c109fa)) (q (w 0x1c18c822c89fb 0x12fc26084fd018a 0x6a461d44fd8492 0x13f43068b910f2f) (w 0x1862124c249097e 0x196a27ec31b096a 0x140c3d1461d8c3a 0x1e6e08c81048cb7))) (q (q (w 0x1ec23d1c29112ad 0x2f45d247b181d2 0x284e0c1826692af 0x10a41ee8a071572) (w 0x20aa52ac8990146 0xef42344b91887e 0x2461c4bd395c2 0x13cc47a85d697b3)) (q (w 0x52c0a282cc97e3 0x2f465bd8bd09837 0x110c615c4490e45 0x1b45308031005a) (w 0x92a619c06b00d2 0x17ec317851302e2 0x119416082bf01ee 0x2d8a61cc3af001a)))))) (q (q (q (q (q (w 0x28c3754c3b850e 0x1c41fb8663099e 0x310e25d84630976 0x118a626c3930999) (w 0x25442724c4f894e 0x1332629c60318a3 0x11841fb80211872 0x445708c4f075e)) (q (w 0x112c4074c399886 0x215262ac85b1887 0x21a262bc87906be 0x315c4e04c5598aa) (w 0x223443c888110c6 0xa9412f49c18ed2 0x31661528c0698af 0x220a62dc6250999))) (q (q (w 0x232c3bf4a5b94b6 0x2ccc4a8877098bb 0x2546441887b111e 0x144426681810495) (w 0xebc1fb802100b2 0xb04008800d08c6 0x2b8415f85fb01ee 0x1dc4447424b9872)) (q (w 0x129c12543f79106 0x222c4c588848497 0x1540808ae09873 0x92c008800d0042) (w 0x45c0804c5f80e2 0x318e198884498c3 0x40408a84a7099d 0xe4c038800d15c2)))) (q (q (q (w 0x2242125c24b18be 0x23dc39b86030bae 0x224262fc6f30df2 0xb544fa495192a2) (w 0x2092632c23d0ad2 0x224c62e8c678fe6 0x223461d883898bb 0x303c2eb4c3b910e)) (q (w 0x221429a888a98d3 0xc5c0044c6b8ed2 0x12a42314c6d862a 0x192638c3bd18df) (w 0x11244344c738dee 0x2f4c630842898eb 0x31de270806f001a 0x31e60a7814708c9))) (q (q (w 0x215c432844b1015 0x20c4632881098f7 0x112c4064c65904e 0x216463fc86718fb) (w 0x31e463b80089903 0x23e46344c778496 0x216422488669907 0x1cbc48b877e990b)) (q (w 0x245e6078c6918be 0x245e48b8c831125 0x249a641c92d1789 0x2e1448b4c87850e) (w 0xbc41a484dd12a2 0x31e4004830f062a 0x92c1de8463092a 0x31dc5e982bf0bf6))))) (q (q (q (q (w 0x32262ec874e922f 0x14342e583d70041 0x32360c0820e9917 0x316428c835700b2) (w 0x13740088c891916 0x88c113822f122e 0x245e982bf01ee 0x138463b824b18f2)) (q (w 0x15402b82ee8497 0x1dfe3bf8892922f 0x179a63bc3311111 0x23c6304c898ed2) (w 0x221c4c5888c9917 0x24b42eb83f69317 0x317c3bf86030ea6 0x1bcc47088d487ef))) (q (q (w 0x1dfc434887f10b6 0x22f262fc887111a 0x1c0094c8f8322 0x324e64584289923) (w 0x211264acbd3028e 0x325e421884716c6 0x221464cc57b10f9 0x327604880ca9937)) (q (w 0xc21bdc33d06f5 0x10fc5d280c506ea 0x314a650c441193f 0x314e5cb86e90a76) (w 0x2242651ca8108c5 0x3296434885b0892 0x329e1de833f00d9 0x129c5ec800b18a5)))) (q (q (q (w 0xbc41a4830f0626 0xd040354c53892a 0x31e46298c6f0642 0x329c23182bf0bf6) (w 0x32541258bd301fe 0x3256039831c98a7 0x20f4654c44d0ff9 0x221c29b888c9957)) (q (w 0x32be4e389a4995b 0x2a1e4158a87102d 0x20dc43e87c11045 0xffc5c34cb1910a) (w 0x329c2314cb3800e 0x271c5994ca79186 0x223c63b887a996b 0x23740354c779122))) (q (q (w 0x32e61258341196f 0x12a465dcc9308c9 0x32e463c831f18f2 0x14c41608468997b) (w 0x5dc2e28012997f 0x17161f484e90a82 0x1cdc5e286230de1 0x14ac30885c50df2)) (q (w 0x118c1a483130fa2 0x17ec5cb8c1303ba 0x1b463c8465057e 0x32f4461808100d6) (w 0x2bc2295c24b18a6 0x14342e2ca61170a 0x13645c683310026 0x1114391852b0dda))))))) (q (q (q (q (q (q (w 0xafc54085fb172e 0x1ac036802d0062 0x204461846508c6 0x31e465e8c530496) (w 0x309a578c4a90a57 0x27144ae8cc18f0e 0x13645c686070ea6 0x101c61b800b0dce)) (q (w 0xbc45408cbf0ace 0x181e63c8cb3092a 0x171261bccb30f0d 0xcc45c645c580da) (w 0x171428685070026 0x1bb43878c370e46 0x92c303835300da 0x14ac65c8cb318a6))) (q (q (w 0x92e5788c79197a 0xba415f8a7d00b1 0x32f412585fb05ce 0x14ae5bd82648497) (w 0x208a2e2c22f1879 0x20dc43e888f14da 0x138403446079092 0x51c04980688e1f)) (q (w 0xa641314a6d8296 0x20f405787fc94fb 0x30de14b826295e3 0x2e9245cc28b1171) (w 0x12dc5d24c3d8296 0x82629c8ad11da 0x257c3e04cb38a22 0x89c111820e8f83)))) (q (q (q (w 0x92e23a824a92bf 0x32e643c857b1101 0x32e42b8856b10ed 0x17a44c289fe9973) (w 0x841ee8c6e997b 0x1c41de4c6f9502 0x181a65fc4631976 0x208c41b828b05e6)) (q (w 0x1332303c849111e 0x330e254862508ea 0x330a080c0070201 0x16ea637cc6f0726) (w 0x2542661c24b0952 0x25464238835060a 0x2122662c2f91085 0xf742314cc785f2))) (q (q (w 0x32fa664ca810042 0x1e2c2724ccb88ea 0x333e3b88842999b 0x224c3bf88a31309) (w 0xc146674cd1910e 0xc1441b4ccf999a 0xa2c40e4cd39092 0x9fa666cccd0ee2)) (q (w 0x11a45d381010352 0x2e9c624810099ab 0x12ac66a851b08d2 0x333a080c4a7077a) (w 0x175c66987311266 0x2e143c74c4987ee 0x31443b2478f9892 0x220c44788350a76))))) (q (q (q (q (w 0x1254652878f108e 0x11243ff478f894a 0xa1c44a4c519002 0x141465289511892) (w 0x8402a81010f1e 0x11d424a824b0692 0x4066618ccb094a 0x17fa3c7cc5d1121)) (q (w 0x24cc47b87711932 0x175c66287310e5e 0x32c13d43f787ee 0xfdc140872d170a) (w 0x12943c784950692 0xfde1a484750956 0x21ec3b8857b12b1 0x12541fb8883111e))) (q (q (w 0x13d21fbc3490f1e 0x1b1447088b50872 0x93437981910516 0x1dec43f88251072) (w 0x224443488930efe 0x1bdc666428b9096 0x31243b686070ea6 0x1f043b844398516)) (q (w 0x2084447883510f6 0xfdc14584391106 0x129408085030a22 0x92c1a48ccb092a) (w 0x52464541019986 0xfde5e98a4f0517 0x40421cc47f197e 0x32ec047870e8203)))) (q (q (q (w 0xa2c23446c588ca 0x1384016477f88c6 0x1f06221878f818a 0x1ad403a8a470de1) (w 0x125404e84e10dda 0x40463784291976 0x1d425586c480eb 0x2fc203ac1010852)) (q (w 0x3ec38741018322 0x1b163bf842881f7 0x11d403a8cb307a2 0x254617f882680eb) (w 0x10a24acc4010779 0x11d465f8bd30516 0x293e1988832948f 0x3272624c18304bd))) (q (q (w 0x67c13c827f053a 0x24319801298bb 0x2f62319c007172e 0x2e5c5c68009166a) (w 0x4f465d4b35800e 0x31be2328393099e 0x326623a84a91992 0x291a64ec4751975)) (q (w 0x138465b4ca589b2 0x32742538ca5166a 0x1d45238c9908ea 0x11941c9893880eb) (w 0x11d403a84ab1992 0x24e6155872a80eb 0xb221cc43900e9 0xed455c408d811a)))))) (q (q (q (q (q (w 0x10e42fd86630efe 0x1b0a03ac07508fe 0x93441a4439849a 0x32661798832948f) (w 0x2a1a64ec1a504fd 0x2a1e41e882b05e6 0x742652c58d0c2d 0x32ce15c82b50436)) (q (w 0x1192627c3b7189d 0x97a65bc4ab01f6 0xbe44204cbb852e 0x295e52b884a997f) (w 0x32fa048c0910059 0x330e3018cc50af6 0x20ea662c1110659 0x11344264ccb85f2))) (q (q (w 0x118a628cc511566 0x6444fe4ccd894a 0x333e2b887d893fb 0x25a634489690fb1) (w 0x1a225dbcbb7087d 0x188c57b4bb19762 0x3356179882e95ef 0xa6c13181710e55)) (q (w 0x92c57b807499af 0x2094350883899b3 0x336e425887f111a 0xef466ec0711915) (w 0x2cd25e9c77f17a6 0x32dc62784e100d6 0x27423a8cd917a6 0x2a043bf4bd38cc6)))) (q (q (q (w 0x11d45e9850d0eff 0x1dfa5e9c0750cc6 0x11d43318bd30a0e 0x336c4494bd380ea) (w 0x33662b887ee989f 0x21f44458823106e 0x1b40348b3499b7 0x18a42f94cdf80d6)) (q (w 0x1d603a8bd308fe 0x217a5e9c4a918b5 0x20d262dc8510892 0x2ebc4154ce185fe) (w 0x2ebe42f881710c2 0x2072671c21d0c9d 0x1dc2672c8830fe6 0x5dc27649a19342))) (q (q (w 0x33a64848c8899cf 0x329a675c569135d 0x7740ec8cdf0952 0xd5c5bd8059058a) (w 0x33b604e80a50a2a 0x1bb424a8295146d 0x329c37286e30d6a 0x7740ec86f10dd2)) (q (w 0x2f4c5bd8059058a 0x2e141c983570a22 0x10a4676809d014a 0xb1412c81bc8dc7) (w 0x240ef819b0486 0x30ac373419b82fe 0x3334253819b0de2 0x146c01c8cc914e2))))) (q (q (q (q (w 0x2e1467686e31502 0x1c8a371c429013a 0x314c37886e5089a 0xb1c0ea81d901fa) (w 0xd5c5bd8059058a 0x10a404e80a5170a 0x30cc37341d58dc6 0x10a404e81d509ba)) (q (w 0x92c03a86b30dc6 0x1645b78cde83ab 0x1b8e1ab850d16f6 0x8cc62f8cb90abd) (w 0x31ac0b981bd1382 0x1c8431685191902 0xb14167825d04b2 0x1acc270800903be))) (q (q (w 0x18b439041df8072 0xf5c25381df19be 0x846648a71199a 0x1acc1a486e31502) (w 0x92c57b8b8500ea 0x754331809d014a 0x4c1f286ec83bf 0x142426e86b5157a)) (q (w 0x2bdc04e81df0a02 0x75412583490cc6 0x2dec512852a83ab 0xf74211848103bf) (w 0x1d603a824b03aa 0x14820eac1e30599 0xbfc417424b8e16 0x1ad65d588328abf)))) (q (q (q (w 0x1b8e445856b1125 0x20c2372cc4310d1 0x3dc02c46e985fe 0x1c8e231846507a2) (w 0x20724e0ccb90bfd 0x17e2512c81b0af6 0x11843a64a378c56 0x1d3631089e688c3)) (q (w 0x225a538c9651061 0x26a435a4897850e 0x17fa55ec60314e2 0xd0403a4af79986) (w 0x17a41e785e680eb 0x2eae29d884296df 0x29c22e1c5c3099d 0x208a5e9c5ff0af6))) (q (q (w 0x23244fe4c2b935e 0x9061208a2c9867 0x9e2516c2f914ad 0x3f42354c538532) (w 0x26944414c5f8016 0x89c0f24cc390f6 0x1202676c2c70596 0x11d42124cef9532)) (q (w 0x1c5ad8c2699e3 0x29825adc0090016 0x33bc4614a61800e 0xec402c4cef81fe) (w 0x33ce232846301ee 0x180267ac4810859 0xc3c004496d92da 0xb9c2414cf78622)))))))) (q (q (q (q (q (q (q (w 0x21641af886685cf 0x33e624084648907 0x1802670cce11121 0x15c42af4cfb9972) (w 0x33f630185ff0d6a 0x119e23385290595 0x14a6165852908d1 0x193a67fc4751709)) (q (w 0x29467a4d0182ae 0x11ac23d8ba699eb 0x10fc220834308c6 0x2dc0164343894a) (w 0x2e9e16a8c2c816f 0x10b2616c70d0ea9 0xa4c3fc4d03813a 0x245c65d4d058522))) (q (q (w 0xe144f14d0796f2 0x1d1c3a489c50e36 0x2ed423143858ad2 0x109a5dac98508da) (w 0x1d40af839901b2 0x170c2df813d022a 0x240c20c847516d2 0x1c2c4848bb4884f)) (q (w 0x2ed623a8b688b87 0x147c292853f0431 0xeae33080010756 0x16fc29fc0750849) (w 0x34263158b688cc3 0x342e09e811502bd 0xeae369868f0755 0xab4157898f198d)))) (q (q (q (w 0x10dc19c8366855f 0x73c29e433987e2 0xabc1b3c3ab0092 0x1a3c36683390d86) (w 0x24240138abb0cba 0xabe09c83f10e16 0x114415785c30fe1 0x6440c78937092a)) (q (w 0x1cc42bd8bf10316 0x2ccc39b88c7134a 0xabe2eb872f11ee 0x1f6419c83670d85) (w 0x2aec32e868f0d9a 0x6440c780270af6 0x4e41f8870b0316 0x4d43e943679666))) (q (q (w 0x269415783670fb2 0x1cdc39788c711ee 0x175c5f889370e62 0x24a2157c57b08a2) (w 0xaba1b3c9331212 0x2b1a157c3810522 0x2ccc0fb83cd0226 0x26144c789a5043a)) (q (w 0x231c47b80650ee2 0x1cdc39789331212 0x10fc40b43ab8e62 0x1bfc4d2835b0866) (w 0xeac2eb828106ce 0x12543e587631046 0xce40b586c28757 0x197434086cd032e))))) (q (q (q (q (w 0xfc4180813900c6 0x23dc4d28b331312 0x1cc439b872f118e 0x5ae2bd85d717e2) (w 0xa4c3fc847f1709 0x1e641d5816b0673 0x1b4457f416b8f96 0xf340fb811307da)) (q (w 0x1943b8898f11ae 0x24243a986f713de 0xeae2ff87510e16 0x26941d583391045) (w 0x17fc49b8753138a 0xabc3b187cb02d6 0x146c1c084510af6 0xabe1f78afe82d7))) (q (q (w 0x148c2c082d5039d 0x1a4436b82af11ae 0xf3408986550096 0x26144c781f702f2) (w 0x242438580650ee2 0x14ec3bc87e11266 0xa5467f88048673 0x11fc35943ed8bae)) (q (w 0x32fc48a80f70ab6 0x18ac60243f185e2 0xce443e843788f2 0xce622883ed0e62) (w 0x17fc30183030619 0x2264402430d914a 0x1d4c49685d7052a 0xd241e68113061a)))) (q (q (q (w 0x1dc44c2898f02f6 0x1f84499890900ca 0x1fca0bdc7790f5e 0xfc452242958e62) (w 0xce414a817b10fa 0x28ca0b5c16b1036 0x275403a417b83fa 0xc3667882958692)) (q (w 0x339419cc7311266 0x8e4042416b82d6 0x8e61da83e2810b 0xfb6014802709e9) (w 0x24cc2a58b0109c9 0x1ccc2f443f19212 0x1924398890905ba 0x77402c453d8e76))) (q (q (w 0x1b461e784e48d9b 0x1b5e0c7858509e5 0xb1c16280f70d99 0x2ae42fd46cd96f6) (w 0x1dc61f384f08e67 0x318248ac00714c5 0x204681842d01f6 0x1f419540fb88ca)) (q (w 0x1d4678492980f6 0x135c08e866293ab 0x120405284289467 0x26042408a3294c7) (w 0x27542a985bf0b82 0x32320b5c16b1467 0x12046094ac783b6 0x29a44518b409603)))))) (q (q (q (q (q (w 0x160c1b284f09147 0x32361ad8cc298c3 0x1d444cc83831665 0x271c66143838dfe) (w 0x1fb43c283ab0bfe 0x271e43d88830af6 0x1bfc661835b084d 0x220c43d857b0b86)) (q (w 0x109e22889c7092a 0x109a294cb7b0a51 0x5ac447851b1466 0x109e24a8bb482d7) (w 0x83a0b5c43702d5 0xb8412281dd0306 0x28ce5e880588a37 0x125423a851b1825))) (q (q (w 0x47c2694bd182d6 0x260407b848108ce 0x2f442df85c10aa6 0x1a2442040f7892a) (w 0x20465b8c92823f 0x3dc24a84751206 0x1ebc239885081ef 0x2d942bd857f0fc2)) (q (w 0x24cc24a853b0b86 0xb8462444679212 0x1794236846288e7 0x2a0429986f90e92) (w 0x14446788075052a 0x2032269c49502d6 0x134c42c844f19fe 0x146a269c16b0a22)))) (q (q (q (w 0x32ec670451b8aa6 0x66a2e1c2e10306 0x22642d38039075e 0x118c21680fd0de2) (w 0x120467c8cf30e46 0x18041788cef0b86 0x223c24a84670ea2 0x211a0cdc87b0af6)) (q (w 0x223c29d819b1772 0x3dc441887b0af6 0x3de0b5851109a6 0xb0467a852900e9) (w 0x12043668a3300b2 0x66c2a8853e8337 0x66e0b5851b0902 0x180a1d7c6f70619))) (q (q (w 0x1d4a233c5111996 0x66c23384d3875e 0x20f2233c0f702d6 0x144422483430f06) (w 0x33345408cf08687 0xd0c0b5452988ea 0x134c0cd80f708ce 0x211c26987828687)) (q (w 0x66e1a180f70336 0xd0e0b585110a51 0x15ec2ff83ab195d 0x1dbc3eb88530757) (w 0x1dcc3ed83aa88cf 0x44410a43ab90c2 0x119c22483aa8a53 0x66c1a18c8518b6))))) (q (q (q (q (w 0x11440b5851101ee 0xd0c4e3888e8687 0x3de22880f70336 0x3dc23c854f0a7d) (w 0xd0e54184628337 0xeae23f866116d9 0x11fc0b585110685 0xfdc212416b81ee)) (q (w 0x66c23f816b0756 0x16440eb40f781ee 0x24cc14a416b9302 0x89e11382c68337) (w 0x137c27080670dd9 0x33c21d5c48103ba 0x212a1fbccd10692 0x11b41fb86890756))) (q (q (w 0x170426643ab9126 0x1d1c1d5853f0b7e 0x224a1d5c0f7075e 0x138437643f79606) (w 0x221c26f83f71186 0xfde44982cf131e 0x3ea233c18717e1 0x179c236853300ea)) (q (w 0x263c44383f70bd2 0xebc3a383ab059e 0x3ee21b80f71126 0x319a1d5cbe300e9) (w 0xce607b88910672 0x3ec44884a518e9 0x3dc19c851110b6 0x218c198886681ef)))) (q (q (q (w 0x222c667884881f7 0x2941c987208673 0x11d467f8663084a 0x3dc3178515075f) (w 0x22641d5848087ef 0x12021d5cb850146 0x105411c443797c6 0x11e45b58ab90bde)) (q (w 0x11e42aa80750bf6 0x1be439b8c688473 0x15840c182951976 0x1d41ab82390bde) (w 0xebc3318cf1014a 0x3dc28a851719fe 0x32341cc429587ee 0x1bcc20a83df11c2))) (q (q (w 0x5dc0c184e700b2 0x8e40298a62875f 0x8e607b83f70a2a 0x145428b81bb075d) (w 0x284444488830a6a 0x6ee07b83f70bf6 0x5f457f86d50cf9 0x16bc1e38b1307ce)) (q (w 0x139c66189bf0a3e 0x1c2c38d864909ca 0x1d543ac86f7138a 0xa1459987530ea2) (w 0x21ec2b8883519c2 0x32ea1d7c8830a6a 0x6ee07b85170376 0xb9442384d30fb1))))))) (q (q (q (q (q (q (w 0x11e443d85710376 0x202c11c83af07ee 0x6b414a888919fe 0x6ee07b851708a2) (w 0x209a14ac5550bf5 0x6f21d7c7d912e2 0x175a269c209040a 0xb242fb453f8526)) (q (w 0x2cca164c555090a 0x4b40ac44858d7e 0x203c1498b62825b 0x22446788b850692) (w 0x8e44438479111a 0x3de0dd80f707ee 0x15d427982130b61 0x2f120ddc8c70e36))) (q (q (w 0x2e401642139216 0xfde45a82748473 0x19a2a8c4a90c21 0x1aa033c0ff0fbe) (w 0xc6430945bf89c2 0x166418e86168b83 0x26f22e1c07100e6 0x16ea135c4f504d6)) (q (w 0x2d456d45bb8626 0xc4c60b822c816b 0x19864fe88348bdf 0x1a235fc3df0849) (w 0x264236ac31719de 0xd7c376c9fd1192 0x1986330887a8de3 0x1862391cba90bc9)))) (q (q (q (w 0x24572476f828e 0x255c22047df800e 0x17a416a8ba88fc3 0x52c07048c98bca) (w 0x2f143e848e18282 0x2ce12680b29217 0x20f24abc9f909e5 0x16a24dfc83b0892)) (q (w 0x1b424e3c07100de 0xd944f146d1879a 0x278e18c861886cb 0x19e24fcc0711929) (w 0x27f440f46798d1a 0x298e43c8a339066 0x2b9642289af1025 0x2bfe11b857513e9))) (q (q (w 0xb5404382f3154d 0x11fc5064aa7849a 0x208c3788836941b 0x216a378c84910b2) (w 0x322581c8530af6 0x2db60a58b13801e 0x335c59184df0119 0x9d25e8c29b09c2)) (q (w 0x318c4254c139392 0x26bc37e89ca982f 0x30ce61989ca98b7 0x318e101820504c9) (w 0x324263ac08d0e55 0x15a44434c8d8012 0x15c44494c919972 0x188c5ca4c939116))))) (q (q (q (q (w 0x33c264ac441087e 0xf62637c47518de 0x31bc6514caf8282 0x1f8a637c47519e2) (w 0x14d44d747e38a6a 0x32de63785da9947 0x177a661c2a90bbd 0x2b044fe4ccb8536)) (q (w 0x4fc0af4ccd849a 0x9341428994827f 0x333e31485da932b 0x27a40ce83190355) (w 0x1ec03e832c8357 0xae106802a99a3 0x314219fc33f16ad 0xf041574b578baa))) (q (q (w 0xf062528c94855f 0x28aa516c2ad1459 0x13bc6484a2b8352 0x5ae029816a98a3) (w 0x77a202c3130809 0x2c3ef41df80ae 0x2fb602b8bec8fbf 0x317259ac00b1669)) (q (w 0x2d9451a4c5d80de 0x2d9e03e8b66946b 0x18ca55ec5fd1579 0x1fc4ce46338016) (w 0x3c65b280f0933b 0x2952628c5ad18a1 0xc643cb4a558546 0xfee31483fa8f2f)))) (q (q (q (w 0x28c25b8c29116e1 0x1c343384a318832 0x2c00486e68ce3 0x305c42446e7800e) (w 0x32562a0888c9923 0x219a677c1871595 0x93436746f18de2 0x293e52788368d9f)) (q (w 0x317a679c4df0b7d 0x144c6614c5f8772 0x12f462f86d499eb 0x75607e81d500de) (w 0x1b5667980ff1615 0xb9e2f982e70be9 0xcaa11bc2370b61 0xc5c30a4c5f8c92))) (q (q (w 0x13c225ec4bd19e7 0x2a640f24cf986c6 0x2e944d987d09533 0x7545c649b3941e) (w 0x26ba0eac6d5164e 0x32b46288c8f0dfa 0x22344438839104a 0xed45bd46fd9126)) (q (w 0x19e07f806708d6 0x222a235c6fd10fd 0x94431c46fd9856 0x208c2b48c5a9857) (w 0x1d42656c885106e 0xb241734d0386ce 0xb9e05f89768593 0x25de43b87ef1039)))))) (q (q (q (q (q (w 0x2e8265accb51349 0x25044894ba1861e 0xbfc138491391ce 0x204c3f788269a1b) (w 0x298e53188449a1f 0x2f4e5e9855f0c05 0x2c0c40a87ef1051 0x89c165481590a2)) (q (w 0x1c0498259044f 0x3fc03384b9019a 0x330a033c4e10062 0x27f441b40cd8a1e) (w 0x70a581c8491046 0x193a688c243033e 0x193e3be87b30fca 0x20ba656ccad1115))) (q (q (w 0x25c2689c839149e 0x4bc19449719972 0x201419888089a2b 0x3ee07d885e9a2f) (w 0x1ba2648cc911081 0x1f8c4424d198a76 0x346e449888b1046 0x347619887ef103d)) (q (w 0x134268bcd171019 0xa9c46f4d1f9a16 0x4c2a08c5a9a43 0x2e345cb8d23922a) (w 0x31b44d9800b000e 0x329a636c317062a 0x10fa653c0110102 0x30b43004d2586f2)))) (q (q (q (w 0x15ac29a8d278a3e 0x34ae0ec82ca9a53 0x214a68dc2ff1a35 0x20da696c8550ad6) (w 0x209268dc8931a36 0xb32697c88d135e 0xbfc41b4a999532 0x34ce15387289a63)) (q (w 0x1ac27f84d90b55 0x26422d5c031005e 0x64414480af1536 0x144c2ed4a9b86be) (w 0x34de00e8cf09a6b 0x31c623a8c7119e1 0x11ca378c6f110f9 0x11d42314d39854a))) (q (q (w 0x31c425d86110802 0x100425488d28803 0x31c62548cb691a7 0x15442b3859d18d9) (w 0x2e5c0038d228aa3 0x2c9c0ea85671366 0x234c26f85510c26 0x138436a82c9097a)) (q (w 0x2c020eac40118e2 0x10040ea84a91a72 0x112c41541d598e2 0x226403a85de8593) (w 0x28c1538437054e 0x2642154401970a 0x217c22588508133 0xbc45114437900a))))) (q (q (q (q (w 0xfa42368984897b 0x7522a8c9331212 0x136c66441d58c46 0xb840fe82ca8dab) (w 0x68427f48d38a56 0x11f623e8b5c8343 0x182426d802f09fd 0x742ae402f8bb6)) (q (w 0xba00ec5d900ea 0x12ec1bd847d170e 0x740ea84dd1502 0x75436a88df19e2) (w 0x760ea89f319e2 0x74540847d0d89 0x13640ea401d99e2 0x176a00ec3c1003a))) (q (q (w 0x754283802f8c46 0x14ec447401d803a 0x187c50641d59106 0x11d4254834286f7) (w 0x9140c181c48687 0x11f64e3876e8783 0x218225dc29904f5 0x36433146098a46)) (q (w 0x133c1ce811502be 0x1d4038840f07fa 0x118c2ae8cf1077a 0x11d4254890306f6) (w 0x13c443e40d98686 0x1b560158bea822b 0x242a3b7c03515a5 0x1b3418986331196)))) (q (q (q (w 0x16fe2df8a611916 0x16fa319c9bb18d1 0x33c421483490e1e 0xdec48180811162) (w 0x11d423183b5003a 0x198a00ec0d90952 0x12a4481801d011e 0x36618c8c9c803b)) (q (w 0x2fd21bdc1e50ddd 0x18945da45bf8346 0x761a1801d0952 0x13ca0d0c50b0341) (w 0xbcc41843438aea 0x2ec25d44a99086 0x8ec29c85b08977 0x7f60fe81e48477))) (q (q (w 0x922279c4dd0e55 0x166c2e0424984d2 0x231c1b2899c8a73 0x1cc439b8a8f1212) (w 0x13c447a8bc486cb 0x175c67487308b83 0x1c3e4ce89868d9b 0x29ba458c409130d)) (q (w 0x278a095c12b0212 0x2c64648f58b3e 0x26ce142880a9217 0x2dfa4ddc18709fd) (w 0x2e5421f49e38ad6 0x3032506c90513e7 0x112c4344a6f8c52 0xa9c5ee80e295a7)))))))))) (q (q (q (q (q (q (w 0x6740e040e3814a 0x3ec4344b0182fe 0x3de00e80f6964f 0xc9c19482351a01) (w 0x2e561ab842e970f 0x28c2f88bb59572 0xe4401d4bdd95be 0x7c40d78ac48723)) (q (w 0x7c627385b102c6 0x11022d8cacd10e9 0x5345ef4ab5956a 0x1db45268d0c959b) (w 0x1adc47b86bb0d4a 0x303631489de97eb 0x31c65bd83571131 0x2ad420d807117bd))) (q (q (w 0x327617f882c991b 0x32de439853b10d9 0x9d23bdc77b1125 0x20da578c79f15e2) (w 0x28b44a8478b8f16 0x51c586495194ae 0x20da516c2cb058a 0x189c6024a579706)) (q (w 0x2e0e5fb8ba48c4f 0x10a2602c4d914e1 0x15f428f4cc987ba 0x4840af457d874e) (w 0x1e4a674c4cd09aa 0xbc46774b1f963e 0x34360528a9499df 0x32a510c4871441)))) (q (q (q (w 0xe7246ec14d11ba 0x13a2691c4190a06 0x1cc4167893311b2 0x37c14085d713d6) (w 0x11b42448423172e 0x2c003801b174a 0x23665c283490012 0x23645af844d1981)) (q (w 0x2366004800b000e 0x2d6a1ccc4190731 0x6c46c83990f0e 0x2400580070062) (w 0x259c5af48d994c2 0x6c5d282810526 0x2d6e004800b000e 0x11b424489e1172d))) (q (q (w 0x309c2268b5f170a 0x1c00588d90026 0x1e1c5308b5b0012 0x4e00480070016) (w 0x2d2220ac4150ebd 0x1d7e5a68489041a 0x4a46cc50d15a9 0x33645ec4a6191be)) (q (w 0x177c289891514c2 0x144e0098729171a 0x283c28988e70e39 0x240038013174a) (w 0x36c1fd45138016 0x12242688c4d085e 0x2e9401884430986 0x2c00480070bb6))))) (q (q (q (q (w 0x4c69b85ad0a26 0x105455c8b4c81b7 0x1c018801b01b6 0x4a06dc0090016) (w 0x1c762898415854e 0x1a9c484871b0e1d 0xbc413a8a0f8d46 0x316c2b385730c26)) (q (w 0x244c3e88191015e 0x24541408381002a 0x110c6138b8d1a6a 0x337c3ef8ba50062) (w 0x2c00480070f56 0x2e5c2d685130026 0x5638e8b5f01b6 0x333c31185ab1669))) (q (q (w 0x1c28980150bb2 0x16b400980090016 0x112c20a8b5e802b 0x240038787184e) (w 0x36e00a86e70016 0x259a20ac2a716bd 0x24003801b174a 0x112c289cb5f0016)) (q (w 0x309c00a86e701b6 0x1c004800b0f0e 0x112c46c86e6802b 0x1e1c61380310036) (w 0x1c004800b0026 0x144c003c0151216 0x2400384148013 0x2fec5c040078026)))) (q (q (q (w 0x1a4003400985ca 0xb1a005c06d00d6 0x5608182270642 0x17dc5a78201140d) (w 0x2d2a00dc2e50bea 0x2fb2018c053024a 0x26e402c866b011e 0x17dc1f0800d0062)) (q (w 0x6a018c2e50bea 0xb942fb803108fe 0x10a41ef85a68037 0x1cc1dd4031884a) (w 0x6e314801a80d3 0x1ae11e828f0361 0xc82036ca070851 0x101c30a40db80e6))) (q (q (w 0xeea092c9f90c26 0x14c42e583470826 0x17dc24789b8882b 0x123e18d800688ff) (w 0x144e24c8b3d1809 0x169e00384b31739 0x16ae2ff82210c05 0x1b9e26084bf000d)) (q (w 0xc6418d85bf000d 0x11cc50386b28b7f 0x28c54a471d852e 0x18e41d4810c8f0f) (w 0x185a086c24f04a2 0x1894257843f1356 0x189425786168fa3 0x236605280588fbf)))))) (q (q (q (q (w 0x20aa485c2990f89 0x207a48ac83d049a 0x40643c88330202 0x13041b981a1000d) (w 0x265440244c1897e 0x261a4b3c841105e 0xfc431b43c98792 0x126443949ab914e)) (q (w 0x165c2ca80069373 0x29862b588888b2f 0x20224e1c14f1385 0x7a146c833051a) (w 0xf6c2b04b358416 0x281c2668b6b0be6 0x2d2629a8a8e8be7 0x2d3e407856b100d))) (q (q (w 0x2d6e052848b0851 0xb0a5abcb5718f5 0xb0e02b81d916f6 0x2276010889d0015) (w 0x2d7e404844d10c5 0x223c4488969108d 0xdb41a9839692d3 0x2e5e3128bc2971b)) (q (w 0xc1e2c283070c01 0x984395818105dd 0x27f44254b9d94fa 0x2e9643f8839104a) (w 0x20604088c30015 0x1a04dc09b0015 0x2d62461c317062a 0xaa45844bc38ae2)))) (q (q (q (w 0xb140a3832097b3 0xcc44284bed8596 0x7c2428c85510b2 0x1cc18f41f18a8a) (w 0x49c2144bfb80e2 0xc3c58840a18142 0x10a41ee842a824f 0x2bb2588cb7b04b2)) (q (w 0x1a576c919128a 0x2f445f04c05829e 0x23c08b8103096e 0x313625f8440984f) (w 0x2fb40a38abf000e 0xc82660c2c50596 0x1a190c071189a 0x23c16383211412))) (q (q (w 0x99426f800b011a 0xa6c660817b03c6 0x51c613800683c7 0x9840bd82c50596) (w 0x520f1c1e304be 0x1bc0478117126a 0xb141878abf062a 0x75a00ac22703c2)) (q (w 0x137c03380570776 0x1384221801f166a 0x54132826100e6 0xb14187822f157e) (w 0x78a00ac1e1044e 0x1e7a00ac01509b2 0x18da033c24d1582 0xebc635069a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,13825851550),(4,9335034388831546867858),(5,13020446866),(9,136353267695774),(10,75264303209102596143120536),(13,16980582587),(14,2089179),(15,94569275629730),(16,112163609419970),(21,15906611389),(22,106663500767378),(23,17114800360),(24,130306893250715),(27,11275534473),(28,13423018121),(29,13423149193),(37,15089778950057228369924),(38,1441211808303480877),(39,11806195463340117188633),(40,126458200178887),(44,13691617436),(48,948299853193820261145548816388),(49,14942214005766452543494),(50,195721459228708),(51,3025545283704615002150),(52,981896882577490095),(53,10920981420936486223897),(54,16979951764),(58,129758010237125),(59,126457663258823),(64,8670969634721742938274),(65,11437553330685045260313),(66,11806479191216153272361),(67,208915598770235),(68,11806479187917081387033),(70,106663500767381),(72,106663500800151),(76,13154590867),(77,106663500816533),(80,12684861593),(89,421970241644703555866608611577192878489604),(90,17115575191170419564760689313000325124),(91,873798943896707223),(97,968380583385489559),(100,819742003801809042),(101,963857191877664914),(102,136905372278937),(103,572007186294095922),(108,1148518522038804630),(109,1144028117624864926),(113,136899735003272),(118,130869688371029469389119510),(120,881445951957044213214049804316),(121,6369374840931900075437192479227932),(123,136355080093915),(125,9298240003518382465110),(128,594280738806981887224770838584),(134,2433861836607928409737972631427313985704641059885557006340),(135,1441185969377509405),(138,13209003790334295916614),(141,995399983804268701),(143,14020561426196525269084),(146,1153061706232447158),(147,1058448729051619482),(149,23575750731573682906464262),(150,1297054836503805975),(151,210015244001311),(153,1270064574820999191),(154,16980517051),(155,115463853326510728799469599),(157,130870905869634289627512854),(159,88521156264087),(172,1297054836638056472),(175,88521290514584),(177,195720317820963),(181,1085496716369977517),(189,11476992165),(190,1315075283132653602),(194,1035923583082487970),(196,1396185707164540963),(203,10846928735012546469922),(204,6004321182253668927820097734909960),(205,229263812550853),(208,8781690621113876734121),(213,631421964144838831098360520840),(221,1914091971288031279),(234,1135043461243666541),(235,7971157823259966379557825250639876),(239,104466155413652),(247,114859537981652103437107245),(248,61151708623732727290889177053299605508),(249,11216124833512066236456),(250,210015244574767),(252,563010433741979690),(253,1914088669464338473),(254,1053937981793280162),(265,563016480049291319),(266,792373507637275007030577659936),(268,1342104577746755623),(270,1720571878760570927),(275,103366643802266),(278,77380661222659848177696918),(283,1657386792662171695),(284,968380583385440407),(285,1657386792662163501),(287,11216124826914795126824),(288,72846562137747238805676198),(291,97318457409704),(292,140203236450487),(293,1878061525001658410),(299,163425616602532670644250787844),(309,124834799207883084621340695),(311,51512250320768887432064321741725777961),(325,122608030015637),(326,8855256894083771007033),(330,1139539913106489500),(343,1486240109874995269),(344,14899929159),(353,855786745148760218),(356,963870380714803225),(360,21103076649220553042591711637287256068),(363,1711436585461309485),(367,307032101584110996091390001156),(371,7932928714643200041113),(387,1720444883556589615),(390,23892664539),(408,69827377897575),(412,115461714013176409472598119),(413,15827675751098868072515),(415,119860593516741),(417,1612350795918204966),(418,1148538865688641696),(424,1459208065542299714),(428,1080978823360118984),(430,572013783833763913),(434,4203860631213348552322733386106325688694276100),(435,229260523446379),(436,26297162121900239830269977),(445,631420149132809441467375648930),(446,1035941177416278210),(447,2292105426830165765949484571869188),(449,15348519832271620759655),(450,14056927950305380589641),(453,208915598811181),(454,77380661344270783220236470),(456,128106460676233),(460,1085478024404041864),(469,128107802984601),(471,1720477324451766382),(478,128656686538949),(480,8892375579808234807432),(482,896368328881499156793367478314),(484,13577312604387992510505),(492,9445813951709476094112),(498,572019282264227881),(500,23892557932),(502,24025817095),(504,27985420365),(507,15237289858851003482134),(509,139104932987032),(512,16711901337),(513,1035950523265114309),(514,1148537766176841911),(518,1513254010252525640),(522,5192893617573557370561997401620650),(525,1035941177416278213),(531,1153054010456481887),(539,1035945575462404198),(540,229253677801527),(560,8670974137770540777659),(563,752167665607172152),(565,628949711139100025436203450494),(569,102816686645417),(574,77077876491556762013655195),(575,140754468823228),(576,14832853164),(577,9298122893429356421191),(578,38387342839901100647579680),(583,1148531167496429742),(585,16980517101),(593,235235811468354868127023104006),(596,1053944579600760895),(605,104465886863513),(606,140202631618623),(608,77077802691065819533222057),(617,6973698017312745242760),(633,127005942415508),(638,140203705950367),(649,115460938988684098751127639),(653,1085496715363328169),(660,6491123774565774360724352868352029),(661,112162736734356),(662,1076489516310028442),(668,1153061708514123951),(670,1697925783156621341),(671,25233924121),(676,11437526295343385591830),(680,229256563884139),(682,139104127639708),(685,139104396091548),(686,138554573168874),(687,1035927978377003071),(702,13355929156956256428111),(708,2555858464789129534723152861593606),(715,132507192058014),(722,1144046262788374758),(723,1153061708111397022),(725,210015244501039),(728,15533302544224018423858),(733,9408924973210071949495),(735,77077581330124838779936937),(736,544996034964144183),(737,77380661380303428932550838),(738,9445818463005819003055),(742,77380144857964063808143528),(743,77380144848943669944123561),(745,28991701042),(758,208915598639149),(759,77380661380294631497326750),(761,1153060608935706796),(770,4685968447312394436646),(771,76171477256712379035877500),(772,109416420715180136038219818),(782,17114833137),(787,139104932995292),(792,14351864145614343290884),(793,819738703186198596),(795,14499483139698522718212),(796,14647012050793696116740),(797,15906439365),(798,14942159955973048942596),(799,14794631044877875544068),(800,15089787958356128956422),(801,4612194985665668808784),(802,210019539738734),(803,3481897),(804,3547457),(805,1116996073896083620),(806,136904768413849),(807,579387977797812130688010534940),(808,14610163604140780027908),(809,14794640053176776130566),(810,14942204997467551956996),(811,129660762420795607546544150),(812,14351918195407746891782),(813,8892402627247341117593),(814,14610172612439680614406),(815,14351828127814655426578),(816,93700901641122298884218921),(817,1794196),(819,3449113),(820,3514649),(821,8744810636617775857818),(822,3219739),(824,24361189426),(825,28253503538),(828,2449701),(829,3252517),(831,3252519),(835,3449129),(836,208915598639163),(837,3547433),(838,3186987),(839,3219755),(841,28723265586),(845,3514711),(846,3514715),(847,3547451),(848,4612194981814089474089),(850,3449143),(852,3547447),(853,3383611),(854,3416379),(856,3383643),(857,139104060407995),(858,1144046258962169919),(863,15906603213),(864,3416411),(865,27985068082),(866,120960977551546),(867,3318085),(869,178125917454405),(870,8855491066420986871864),(871,572008835225968695),(872,23891517517),(873,3219787),(874,130306960367764),(875,1612358492499599401),(879,1612398074918264873),(880,3449175),(881,9372081028500267327595),(882,1144031963297857609),(883,140202699579566),(884,1053942376886517823),(885,88521290481813),(886,463909248486006825),(887,1148521271623344298),(888,623991300930566785466662977660),(890,66527701696548),(891,3449189),(892,3481957),(894,111230473644515311555035244),(896,197370860912702),(897,3121463),(900,23892369573),(901,3416427),(902,3481963),(903,7708226811039650114531746854019076),(905,14765596867),(909,3481969),(910,1139540460647669929),(912,1153042464845824152),(913,14020606462192798892090),(914,195720317870121),(915,11806186455591039664169),(916,136904701452472),(917,101166345371796),(918,12349407379),(921,139104060408012),(922,8458651263486426340319734364782633),(926,968378385838825619),(927,100065759141929),(929,207266331369532),(930,100066833662009),(934,1148554810351902895),(935,12617973923),(941,936859236700807304),(942,1657393389933281360),(943,17114833069),(944,108208232837426736717086790),(946,1720444882952609847),(948,131957099831405),(950,1720477324451766366),(951,574473699359187614264108327065),(952,1612349146651041871),(954,1441255788365873184),(957,1144052859521712237),(959,8117553790714981597333),(961,210015244501051),(963,2072729),(965,1135035761172521014),(967,1058464122952671383),(968,12617973907),(969,11806479189566885912624),(971,1148544913002389679),(973,981888635099136155),(975,11437260581316170539046),(977,11806461204855593074729),(979,195720250761257),(981,140754200355017),(984,15121510078609214046209153087049875460),(986,140754199961753),(988,11437553315291949621270),(990,15121652085187000624538223610226065412),(992,1058464123221196983),(994,968378385838825625),(996,68727060791364),(998,69827109437495),(1000,13209017307186599542887),(1002,9445800439811014885528),(1004,210015244632123),(1006,1153060609002922204),(1007,1148550412104294590),(1008,999917328602087577),(1009,572019282264178729),(1011,572017632728301606),(1013,4685968447310246895657),(1015,572017632728244265),(1017,25233924137),(1019,94569275646117),(1034,628944270603823729354176716872),(1064,9298240003517442941000),(1098,963880283634868278),(1099,100066833408057),(1100,1605785),(1101,101166412488852),(1102,112163609395362),(1103,118210789040281),(1104,66525956866098),(1105,8388976681),(1106,14315015698961427202052),(1107,14462598659850004201478),(1108,1582191371073917402547305542893572),(1109,2089281327771555914135819929124868),(1110,127008492937417),(1111,14093884491596361588791),(1112,1657439569421631529),(1113,23892107372),(1114,3383607),(1115,3088695),(1116,4464575970687882510377),(1117,188186834760201105790816354310),(1118,1612350796187099174),(1119,93695551328666912121307177),(1120,93694961032856553415655449),(1121,140201558532283),(1122,1148548761293119647),(1123,3481959),(1124,1711499812279394396),(1125,3088741),(1126,140204713058511),(1127,128657827389637),(1128,7010591510957923827877),(1129,918837139931873428),(1130,13208377722364716834889),(1131,1630371791967707210),(1132,13691617429),(1133,1630365194897940522),(1134,1004423677545218199),(1135,17114800312),(1136,860288694569083016),(1137,1612347497383649359),(1138,16712081640),(1139,136901479940246),(1140,1153039716066787487),(1141,1720444882482872351),(1142,127008023060630),(1143,3088681),(1144,1612349146651025481),(1145,3088753),(1146,1148547112495407279),(1147,3383679),(1148,207266465431614),(1149,4686017992406457630776),(1150,16712007849),(1151,16980582553),(1152,100616656699542),(1153,14899962010),(1154,17114521750),(1155,14429708438),(1156,3416445),(1157,118210252169369),(1158,1040453574143271062),(1159,1153061708514517182),(1160,14765629635),(1161,1121509569195131030),(1162,963872587053187123),(1163,138552223965370),(1164,195721459277860),(1165,210015244378174),(1166,16711753897),(1167,563016481123033144),(1168,21542936632),(1169,3088705),(1170,544992184458739750),(1171,25703686200),(1172,175926021652497),(1173,572023679438274616),(1174,3449209),(1175,14765629641),(1176,140754200436937),(1177,3416421),(1179,572023680512278584),(1180,9150404808061968646292),(1181,17181909175),(1182,14093884488296753127486),(1183,140754200436967),(1184,113262516822174),(1185,1153061707843297487),(1186,2924841),(1187,1148521271623344282),(1188,1612358493171146790),(1189,1612358493171146822),(1190,2916357),(1191,140204712845502),(1192,139650460467263),(1193,1720444883556876367),(1194,1139543211775754400),(1195,209464347910182),(1196,131407344656581),(1197,208915598811195),(1198,1612349146651091017),(1199,8707723493685574607012),(1200,16712007833),(1201,17181909145),(1202,210015244501047),(1203,93700237360177263883894871),(1204,76776087821537072431087708),(1205,16712007737),(1206,4686036005156035461182),(1207,27918278712),(1208,14094393464882962882615),(1209,128651249950725),(1210,118211393167510),(1211,70730646706404276883505207),(1212,210021687222327),(1213,1720444884227678255),(1214,77380144830941916288123055),(1215,70126220762173494508462216),(1216,132507057873052),(1217,210015244501023),(1218,208915598762076),(1219,1657386792527724585),(1220,1720444883825385527),(1221,13135225826743652696132),(1222,38387453335714659312222246),(1223,208915598762044),(1224,1612345296145539113),(1225,14765162565),(1226,1396163717200535577),(1227,195721458982985),(1228,1612358492768493606),(1229,136901815623844),(1230,114852565035841494197010436),(1231,1396148323836420118),(1232,68726657941564),(1233,28253716516),(1234,1612358492768493638),(1235,59379131236388),(1236,1720444884228071518),(1237,69288544774621746732807429412794449924),(1238,8892393620597372223599),(1239,1657386792662171689),(1240,1657454962584191017),(1241,1116976278525124663),(1242,10920981429183024775176),(1243,11437553313642614931478),(1244,9298140867695691423831),(1245,1071984270166769703),(1246,27716632626),(1247,963880283903303738),(1248,14094393464882962882654),(1249,118210789105823),(1250,3449191),(1251,1080995317913796767),(1252,3137847),(1253,1612349146650828841),(1254,1657393389933035561),(1255,101165808427144),(1256,9187518998432739565704),(1257,1153061706769293471),(1258,15839600859),(1259,197370860912734),(1260,140754603065559),(1261,1212485),(1262,963870384338944063),(1263,17181909161),(1264,563016481458847800),(1265,1630372891680661578),(1266,77380661380308926557708457),(1267,1153061708514156719),(1268,855785096552456355),(1269,563016480049299512),(1270,563016481123303480),(1271,4686036005155968368732),(1272,4686036005156035477596),(1273,1153061707239317655),(1274,563012083210747952),(1275,3137905),(1276,113812272791734),(1277,1396148323836420134),(1278,1396172513293557801),(1279,1053944575775555645),(1280,140204444623049),(1281,140754200436905),(1282,1144036913717919918),(1283,16980353196),(1285,14429970591),(1286,140754602934487),(1287,770036487536820080452865171460),(1288,131957302050973),(1289,846777896626626708),(1290,11585127268431583174682),(1291,1040435979876753577),(1292,1630397080936497259),(1293,122060220735683),(1294,1058450378654703779),(1295,1720444883825385566),(1296,122059549647008),(1297,140202632265839),(1298,8634112146777865838632),(1299,122060219670551),(1300,1711436585461702716),(1301,8523364145387386757278),(1302,9372022453122037629098),(1303,12617810073),(1304,8892375589155761365145),(1305,93700606277036640299704379),(1306,107605171330660042675683368),(1307,1139543212715376828),(1308,2089281327771039405301756061679620),(1309,229254281846834),(1310,122060220588185),(1311,23891968036),(1312,569483248557709473859642834972),(1313,1720444882952609823),(1314,572023679438274601),(1315,1116992771199557683),(1316,14647124667723489001476),(1317,14899929111),(1318,14429184023),(1319,9298239977124264730678),(1320,6198790603742216781847),(1321,1333096278779002897),(1322,16979927193),(1323,1135009372893061174),(1324,125736217911864370571698226),(1325,9150639029325103300719),(1326,196271215050812),(1327,11474154070013546741786),(1328,9150665994297548857451),(1329,93700606493219322716291184),(1330,28110846062271158846357508),(1331,208915598368813),(1332,195721458720809),(1333,6369374852115496924540640952549399),(1334,873803341943267476),(1335,16980582636),(1336,14094366414690983952478),(1337,12765570287405265166362),(1338,767561210961707746907247755289),(1339,128106796474565),(1340,1212509),(1341,115158116990236365293019186),(1342,100616321048724),(1343,24764162104),(1344,13624737989),(1345,14765613256),(1346,1612349146650714147),(1347,767592345487607844760214749240),(1348,11584834534455803854867),(1349,136905372786872),(1350,9298199466722817179734),(1351,4464621033075992297528),(1352,1720444884228071486),(1353,17181941948),(1354,2072724),(1355,202317723713553),(1356,8633932013241286017178),(1357,31133049917338539434254361),(1358,1004420926081917090),(1359,1747441190875791432),(1360,14094366441079263076446),(1361,121509458256066),(1362,15637995668),(1363,563009331009085466),(1364,14056842373115293614154),(1365,14832074842),(1366,2072817),(1367,1135017065582632985),(1368,1802309),(1369,136353803739161),(1370,1035946125218586774),(1371,1720444883556851791),(1372,16980213949),(1373,14462675234789779685392),(1374,14094393464879741657182),(1375,100065961246871),(1376,20871528498),(1377,229272066170988),(1378,188180185631299740482142339076),(1379,8707921652069246017699),(1380,1513254010252492869),(1381,136901949841574),(1382,1004402782663532693),(1383,28253716548),(1384,25569361988),(1385,1144031961552592921),(1386,1085495067035615368),(1387,3025531771256398299158),(1388,92919739654292),(1389,2089303612203088261587729672962052),(1390,12617973913),(1391,16711647385),(1392,120960977592474),(1393,25569148978),(1394,111230030679463161708249146),(1395,136902688047273),(1396,1720444882751512631),(1397,11806479219253901189161),(1398,4612194955974358122532),(1399,140754199847065),(1400,767587508751158529750236323878),(1401,1085495067035598984),(1402,11437553313642615029798),(1403,14094366441083222614110),(1404,140204713033950),(1405,11342741657),(1406,118209782268057),(1407,563012082740985903),(1408,8560118013149324796040),(1409,93701049016916508178088039),(1410,1630372891680661546),(1411,7748194932568920649095976520384518),(1412,136904701313193),(1413,1148547110146531482),(1414,1144045709810909342),(1415,1612349146651156559),(1416,12685107385),(1417,878301993499820183),(1418,16712081639),(1419,139100771614868),(1420,140754603065551),(1421,13577312604388932247600),(1422,104465886789671),(1423,4612172439626495483952),(1424,4612172441276031369264),(1425,8486331036854419472534),(1426,131954214576300),(1427,9372081028507381710934),(1428,594281041112291349212685435016),(1429,1148557009375445182),(1430,1720444882751512638),(1431,1153061708312830135),(1432,8892402629997261094961),(1433,1720444883825385534),(1435,1148536114761744543),(1436,1720444882751307807),(1437,208915598630941),(1438,14093884491596361850967),(1439,117658147291287),(1440,25502392365),(1441,1148557009375183023),(1442,16712081577),(1443,968378385838825631),(1444,4464621033075925188664),(1445,1121499672852316308),(1446,17114833084),(1447,9371999915327724838936),(1448,1148520721666203814),(1449,16980517100),(1450,131954080358574),(1451,136353804779672),(1452,1720444884026613847),(1453,157),(1454,13691846853),(1455,1080981568514629744),(1456,119857371898005),(1457,544997684500004920),(1458,23891640325),(1459,118488824206697214043758598),(1460,1153054010657964233),(1461,140754468823260),(1462,878306942912757911),(1463,208915598516284),(1464,544997684701659177),(1465,3137883),(1466,16711622793),(1467,16711999657),(1468,1067465274155147428),(1469,13691756731),(1470,112162736898212),(1471,1630365194897940554),(1472,139100973129898),(1473,72846303932862655343345815),(1474,1802393),(1475,29230902579136943336392081341416150767514767376388),(1476,1715905546915610656),(1477,11437553315291949621286),(1478,1044962121103253699),(1479,1044948926493917320),(1480,999907981141917750),(1481,122060220588191),(1482,120960038019220),(1483,17114734799),(1484,8855513644349823500479),(1485,1153061708111470767),(1486,623978001639669809032153211028),(1487,1153061708111732943),(1488,842274297670394025),(1489,122060220391577),(1490,93701123002053386583736446),(1491,4612194985665668538409),(1492,1080966173539803194),(1493,1053944575775580218),(1494,563009333223899186),(1495,70730646913600100204798038),(1496,572025878461775931),(1497,572025879401316411),(1498,1139531665494220948),(1499,13208868674099338895463),(1500,572025879535648827),(1501,1630397080735154283),(1502,140204444467390),(1503,77380107892411725147373768),(1504,1153061708514443471),(1505,14093884491596093415511),(1506,25233924151),(1507,11806479219254102523949),(1508,229256563925051),(1509,1085489570752569504),(1510,122060220784841),(1511,14430101705),(1512,1121525515268055208),(1513,14094366441082954178654),(1514,963877533245440151),(1515,64685132308770366667554967),(1516,136904701190297),(1517,1810604),(1518,1157564209166885017),(1519,819742003801809045),(1520,8191322742713088147605),(1521,130304477339796),(1522,1135028614817333413),(1523,16712081609),(1524,15906480276),(1525,130304745775252),(1526,9371792768990950310058),(1527,140203907539134),(1528,544996034964029478),(1529,115461787854213491823665214),(1530,794822491847026943178259750962),(1531,1085494517682479270),(1532,145655974592827369775372087065332959723524),(1533,139651869827258),(1534,1153061707843092655),(1535,139099832082580),(1536,17114833132),(1537,1053925883809447993),(1538,122609372487854),(1539,103366442426531),(1540,229256563753019),(1541,572015983461122086),(1542,16980582569),(1543,100065759666233),(1544,136902688039081),(1545,14130485214428430385174),(1546,1040432681274646678),(1547,9372026955617991974970),(1548,1148548761762881719),(1549,102815747006615),(1550,1409172),(1551,15503384722),(1552,104465886994601),(1553,8560226109437932535960),(1554,127005875314838),(1556,103914654646424),(1557,119988322814695694584037380),(1558,3137899),(1559,12961514535936590303646308439838212100),(1560,127006345191593),(1561,495452587819458601),(1562,96724986320915936273833992),(1563,100616656683156),(1564,13135216819544397938756),(1565,76775645036626709998149700),(1566,113262516879511),(1567,127008022913175),(1568,127008023060663),(1569,1143997876692246601),(1570,140204713033935),(1571,17248805060),(1572,103366442459305),(1573,1802435),(1575,628949711139081986848438157438),(1576,1144042955796766823),(1577,104465886920857),(1578,1144031966519296126),(1579,136901815509156),(1580,136901815509155),(1581,4169459615997909983273),(1582,7896062248093947863195),(1583,1950092727270375456),(1584,1612358492499927119),(1585,11879686292),(1586,579412160151541565204149887030),(1587,1693493109143355513),(1588,206720401080441),(1589,138554573144173),(1590,5172638443255011396763294262165614),(1591,128108004597946),(1592,110513603698841),(1593,231455587131428),(1594,873799494055248023),(1595,9372081032906099441784),(1596,120960977461407),(1597,1117010368755073144),(1598,1134990677303287881),(1599,1135024764043100233),(1600,1135024767264555132),(1601,28253823031),(1602,1135024767264325753),(1603,25703686199),(1604,1711499815500619836),(1605,102265185853589),(1606,569517405213673166895515369621),(1607,13208377722364716572713),(1608,9372081028507381481530),(1609,9372081028500267327591),(1610,1144046255204180077),(1611,74962256307206961366515768),(1612,1080963973643755579),(1613,9298212981914779746415),(1614,981884782848458815),(1615,67103315912818014496735383),(1616,8191322743263917785246),(1617,1657386792662163497),(1618,9445881516151193452734),(1619,8191345281054807711931),(1620,837753101695508538),(1621,963872585040207930),(1622,623994323982904510295191683175),(1623,77380107892404028163219615),(1624,886441239089080152942978261116),(1625,6369414459848786694579663816376346),(1626,572015983460925502),(1627,1135035763588440154),(1628,1080992568865448047),(1629,103366375317668),(1630,1711496513744511068),(1631,1035930177400258623),(1633,136904768299161),(1634,11806335074928565813277),(1635,1135009369202589759),(1636,13758931092),(1637,16712007863),(1638,463915845555773481),(1639,16980582632),(1640,175925887434769),(1641,9297996782744386895935),(1642,1035927976698961979),(1643,136901479956628),(1645,76171182108804999719936124),(1646,113811936993429),(1648,1144050657008746559),(1649,4259929638372363518329334689455885696635027460),(1650,1693489815038001258),(1651,195724143591492),(1652,1153043564357468312),(1653,13577312604388932247593),(1654,8633923006041897058458),(1655,136901479096359),(1656,1794244),(1657,1153061707239088287),(1658,136902687924377),(1659,927846539149631651),(1660,1612349146651091011),(1661,14094393464882962882622),(1662,115461787800176897257627742),(1663,1794201),(1664,12961514535936590303655315639092953092),(1665,210568825774187),(1666,92369178271801),(1667,9298226468528164511908),(1668,1139543211775852745),(1669,10805797016),(1670,2072733),(1671,56221765983597650670051386),(1672,72846340749794557503545480),(1673,9372081028507381448758),(1674,115464222261395501860978719),(1675,9298240003514221715480),(1676,8633895951455629451327),(1677,76776087785534667852415100),(1678,72541747854912396427321399),(1679,1153043565162750104),(1680,17114800281),(1681,1085494517279801480),(1682,127008492937423),(1683,4685968450062046019646),(1684,572019282264277054),(1685,846779545894019226),(1686,8855491107653075984456),(1687,111230547431491606527459436),(1688,1135007170179334207),(1689,136904701452441),(1690,140754200109225),(1691,17181941979),(1692,136901748433065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476096,get4 s2476096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261a06dc07101b5 0x16b4697882507d6 0x15cc3b885ae83c7 0xd3655485e48643) (w 0x1a2d7c6290f69 0x8522c7c58f0b22 0x1a10ac6590d2a 0x9822c8c4b3096a)) (q (w 0x1a04fc09f0532 0x18d65cf8b9b13a6 0x2dac23f802b14dd 0x1a562448a368057) (w 0x20723b8c3311035 0x4845df49358a76 0x1c62090c3d900aa 0x45c00449a39346))) (q (q (w 0xb9458b82cb011e 0x217c24c886a8013 0x274e1528260822f 0x26ea016c0c10059) (w 0x164459540c186b6 0x24c00549bb9686 0x282617c883e8127 0x23344dd8539091d)) (q (w 0x7fc1028414919b 0x20b454d886a83ff 0x107442788191006 0x122431342058ba2) (w 0x189e225883c882b 0x1fea51bc2f300cd 0xfea54dc82b0896 0xe9c5fc43fb882a)))) (q (q (q (w 0x16742cf80069553 0x2cae25f8bc0962f 0xdf41fc807119d1 0xf64090815e966b) (w 0xf6668b880e8243 0x21f2090ccaf0241 0x18a457743398672 0x2d0e3148d3695df)) (q (w 0x1cca44dc2a51135 0x2a508c0551422 0x2c225b5c4db09ba 0x1e445b54b09853e) (w 0x297652e84ec8f23 0x287c4d284950561 0x2e1426589ce973f 0x2e460f44cb854e))) (q (q (w 0x1cb45b540b991da 0x2f644e7c2a70e5b 0x23fe47f888a96d7 0x1aec15a812b0651) (w 0x1a942c185850d5a 0xa0c0c8898d0d46 0x1edc4198a63049a 0xbe440f88790fd2)) (q (w 0xe444704bbf908a 0x6945028913088a 0x2bf413d89751646 0x3444b08bbf017e) (w 0xa9c2fe82d516d6 0x38a1c8c8ff108a 0x28c5ce842f072a 0xa9c24c8bb108da))))) (q (q (q (q (w 0x2114665839110c6 0x21ba1c8c8ff0bc2 0xa9c66583910756 0xb545b580d1177e) (w 0x22321c8c8ff108a 0x29f21c8c3911a42 0x2d427a43ab8146 0x94435289c504ea)) (q (w 0x2cb40678753049e 0xa9c6388adc816b 0x258a1c8ccf50722 0x227201dc03b0996) (w 0x3c04c8b8507ba 0x28402c4099801a 0x226c0c1800b06aa 0x28c1538afb15ba))) (q (q (w 0x38e07180588143 0xe4401d80990141 0x237a04cc0a30856 0x5cc59140a18552) (w 0x29cc1d6439184fa 0x27a400543ad88be 0x272419c44458e7a 0x277219cc87d1606)) (q (w 0x167c2c8445f8932 0x132e31186150c26 0x217c41e86a1102d 0x8f458f46a190ce) (w 0x218c350882a8e7b 0x2e6c18d85a68d43 0x169e67980068637 0x34c4449489b8dce)))) (q (q (q (w 0x238604c8808913b 0x288a47fc44b10cd 0x4a4e4cc93095e 0x20324eec59f0b3a) (w 0x340654a73955e 0x32600680c88197 0x40a006c00d0205 0x23c005400f801e)) (q (w 0x3fe07f800a811f 0x2a04bc0970015 0x3e400540c5818a 0x3d607a800a81f3) (w 0x1012005c09d0015 0x1224684409d803a 0x10161268a748207 0x33f223ec14908f9))) (q (q (w 0x17f440a4a758bfa 0x2abe1348bf4902b 0x2e1a024c04903e1 0x186c30941f1851e) (w 0xfe4256843e8c37 0x13dc03b435986b2 0x136c26e808c80ef 0x2c7e2c8861487f3)) (q (w 0x2c8e30f831b1736 0x2e1e2bc83010c01 0x338a475c30311d5 0x109c41f4b9d87e2) (w 0xdcc264843e884f 0xdc264c7ab13a2 0x113c3fe49d1923a 0x28f40cf8a9c977f)))))) (q (q (q (q (q (w 0x7fc23f4bc195fa 0x16343ee8a07091a 0x25520ffc01d0a9e 0x14444f2448d8282) (w 0x1f761678b4c8a9f 0x305a4aac6231a69 0x2bbc42440cd819a 0x28642080a1019a)) (q (w 0x204c62d829b104d 0x33642185690a6a 0x21042d780a11a1d 0x2104422857107f6) (w 0x2bbe3ad87c08143 0x305c42480a11095 0xa0c60940a19082 0x64442589510eda))) (q (q (w 0x1db25fac841104e 0xd6c27a88c70eaa 0x212c5fa80a70886 0x2fe642088270322) (w 0xa04354895104e9 0x18b427a85dd0e0e 0x10fc220835b014e 0x21040c88bf9092a)) (q (w 0x2d1440988270142 0x18b449d4bf98142 0x2fe60508bf9182f 0x2fd260fcc170141) (w 0x271427a8433086a 0x10ce42088270322 0x25443b68b2d084d 0x307c5fc883d1096)))) (q (q (q (w 0x1ff2213c0a10c5a 0x109c41d844b0076 0x2fe441e84330ea6 0x18b45018813183e) (w 0x109e69080a18142 0x15cc1788a0f15e1 0xe041c68c5b0996 0x211428c8ba9019a)) (q (w 0xa0401786230ed6 0x109c1fd884911be 0x204c41381910142 0x12bc50640cd9082) (w 0x20ea21ac6230867 0x332500ca010896 0x280405086231276 0x1ff40508435107a))) (q (q (w 0x28431189df084e 0x33618d84ca8143 0x1c841acc3d706b1 0x189c213c42516b6) (w 0x20ec284803b0ffa 0x2c5423687ab0bb6 0x138400546278142 0x210a501c6631403)) (q (w 0x21143f18a0f89b2 0x204c311884b12a2 0x2845bb8b150c4e 0xd241f28a0e8c4f) (w 0x2c54422846d084a 0x188c4258b091026 0xf96313893b0142 0x2a065c14b0195))))) (q (q (q (q (w 0x10ac313c4dd09b6 0x82578c0a1141f 0x2ddc00f80111992 0x98c13082090e52) (w 0x189c0508af10536 0x102c617401f8142 0x30d44c3832b021e 0x1d2c343871b0c92)) (q (w 0x15dc2bc87470e92 0x21245d4896d0e46 0x204c314823d0066 0x177442589510e8a) (w 0x1f4c3d088df16ee 0x1ff400f83e50ed6 0x1ca441d8a8b108a 0x554195440b8142))) (q (q (w 0x20ea46fc2fd0e47 0x188c3d584e5070e 0x1f22545c0a112a2 0x26d2578c3e5078e) (w 0x18dc01988a7031a 0x2a2c0428af101e2 0x261c04483eb11be 0x1a1c38d864915ca)) (q (w 0x1d1c3a4874b0dee 0x1f4c3d08ba91192 0x1ff441383e50ed6 0x21244098845047a) (w 0x102c1528281003e 0x2dac1fd80a1162a 0x18a43d5401f8142 0x28658a80a0831b)))) (q (q (q (w 0x260a1f2c2a10e51 0x160c478440b893e 0x254c2c18b0e91e3 0x173e12285ce9307) (w 0x2a2e0488145001d 0x51654581450019 0x2a2e28184110b8d 0x201a572c5910c2d)) (q (w 0xa3c4064af18a76 0xa3c5784b0f9046 0x258a587cb0f126a 0x2fd66358b6b8c5a) (w 0x7523dac62d0f69 0x24d4587829117ea 0xa445b581d497eb 0x2c3c6358bf51046))) (q (q (w 0x2fd629d8852961f 0x21da5fcc53b10c1 0x14ec2a687e5173a 0x309e5ed842e983f) (w 0x193a617c44917f1 0x1b0a61ac53b0a9a 0x13740624c4d849e 0x136c0624c7186ee)) (q (w 0x3306257843e995f 0x1722664c53b10ed 0x88c68881a1071e 0x30540a580070b2e) (w 0x68c5fb8503142e 0x90c20c85c8871f 0x2fdc28180070b2e 0x113457842438346))))))) (q (q (q (q (q (q (w 0xe3c14f81d5053a 0xa7e3b485e10a66 0x31c1b989c304fd 0x68c121829f17f2) (w 0xe72121c7690a66 0x2dc00380370822 0x165c27f84db0352 0x1da428184dd0486)) (q (w 0xdc6918768853f 0xa7e121829f0176 0x7521cec4dd016d 0x2bc44e1c44d162a) (w 0x1da414f836d073a 0xa7e6208bf90bc2 0x31045fc85e11385 0xdb65fa876915e2))) (q (q (w 0x25040ad809701b9 0xa7c13d827d034e 0x3765fa836d0532 0xa7e2cb894109fd) (w 0x2e321b6c2990e55 0x3743b485030832 0xf9461140dd97ea 0x10441b882430a06)) (q (w 0xdc63b480dd17ea 0x80c22683ab15e1 0x17241b881d5048e 0x37403985950822) (w 0x140c1218c4117f2 0x1da429985e117ea 0x3762f081d50892 0x3720ccc0330331)))) (q (q (q (w 0x1da206ec769162a 0x113c0ea4243962a 0x13746578442848f 0x12b4258800686e3) (w 0x2c5449581d4873b 0x125421e827d0502 0x1dec0d482f10ed2 0xf961b885e10632)) (q (w 0xdc41f28c710881 0x1c0a78b9287cb 0xf961b8837907ca 0x2bc2208c0c7120d) (w 0x31c413f4247848e 0xf941b884111456 0xdc406e8bf886e3 0xdc658785d681bb))) (q (q (w 0x2fe457884b11745 0x2fe21f2c449089e 0xf9422480131a4a 0x33fc65b40138baa) (w 0x11345968af107cb 0x4c5fa88ad17f2 0x1e2c4b284950422 0x4e06e8d190bc2)) (q (w 0x2fd42278cff15e1 0x127c5fc8cb7115a 0x152c0098c3511d6 0x1e2c4b284951236) (w 0x4e06e8d190bc2 0x4a108c23f0655 0x3742f0878b190e 0x241e29e8bc48027))))) (q (q (q (q (w 0x1e2c1438d190026 0x241a009c5e101ba 0x16443084907850e 0x2fe24e1c62513ce) (w 0x29c09680af120a 0x32f42f1899f0652 0x1cc43978909116a 0x13431b86750bae)) (q (w 0xa1c4b9854b1252 0x1da448389c31756 0x19d464186ba8ceb 0x1dec2c980dd0f16) (w 0xbcc3b485e10026 0x1dec2c989c31756 0x3743c587690026 0x90c0ea40138bc2))) (q (q (w 0x3324009c5e10026 0x90e5ed8b6881bb 0x3741f68973183d 0x18b43b446758026) (w 0x112c4b18af0920f 0x176a515c7690c5a 0x14cc4838cf100ea 0x241e60b876880eb)) (q (w 0x2cd25c9c62d0bb9 0x1c825d1c43f067a 0x2eae02a841707ba 0x1da2201c403113d) (w 0x2cac44d489f96d6 0x19a310c6210e9a 0x2592033c0a10952 0x193c24f80ab1826)))) (q (q (q (w 0x1fbc68c85850b06 0x153403386210ef6 0x2fe42a587690a76 0xa1403a8cb71456) (w 0x24d40c8889f15e2 0x1784483878b01ba 0x304e45d81b48953 0x1a9c3d987e50c8e)) (q (w 0x6442a58af50a76 0x17843c580dd126a 0x1bb41ad8cc0983f 0x307c3bd86210142) (w 0x1da42e8841f0842 0x32dc5158bf901ba 0x241c3c5828500ea 0x2bc449a80330bc2))) (q (q (w 0x2b3421f4c1f913e 0x10a42128c8d156a 0x308e009846d159b 0x34645c4cb890bd1) (w 0x55c03386210ef6 0x1da4254853b05ba 0x24d40c88af1050a 0x227c611878b01ba)) (q (w 0x28ac5fc85e1120e 0x29ec2f440678702 0x12a62f0878b1a32 0x27f417980e914bd) (w 0x12a43bd86210142 0x19c2e88c1f05ba 0x1da45a289351846 0x28ac5fc838101ba)))))) (q (q (q (q (q (w 0x2bc41428075196e 0x1784483878b113e 0x1d62f0824700cf 0x2bc451e84031131) (w 0x7541c080130526 0x2b72123c5e100ce 0x18944f942858532 0x752201c905095e)) (q (w 0x12a62f08067185e 0x13c229dc3031a29 0x2d7210fc4f5043e 0x189450643dd87ba) (w 0x75461784af0ed2 0x1d244fc5e100ce 0x128c2528bd3147a 0xb742f48471196e))) (q (q (w 0x10c42a58c35007a 0xfb439889090952 0x4c39b88c711e2 0x1dec39788f703ea) (w 0x1d606e85e1113e 0xc0c301849f07c9 0x1dec397807511ee 0x7542278af1113e)) (q (w 0x1e2a03ac5e100ce 0x1d42eb8bc5048e 0x178403381d50952 0xf045ed8b8480cf) (w 0xa4c2888af1006a 0x17842eb8281161e 0x1d60338bf50ed2 0xcf404b80b701bd)))) (q (q (q (w 0x2c0420c8a31073e 0xa1c3c580df806a 0x2fd43b485e10502 0x37c68c424780ce) (w 0xa8c0338bf50ed2 0x1a5c097821081bf 0x14f40268637186a 0x152c3b485ad1252)) (q (w 0x7d439d864912e6 0x37403a872f11ee 0xb740ab82148423 0x30d45788045007a) (w 0x260c108830301be 0x152c3b485ad07da 0x1cec3248737118e 0x1d439788f703ea))) (q (q (w 0x2bc206fc1ad01ba 0x37e06f8293048e 0xd6c2318959072d 0x159c49b84f1092a) (w 0x32dc19682330b92 0x17a423684710222 0x242406e853305ba 0x192439b88c70e62)) (q (w 0x1da420c80750e76 0x1784587806717ea 0x159c59841f581be 0xc0c09786010656) (w 0x2c3c0fa89830cea 0x37429985e101be 0x23dc39b88c70e62 0x1d439d86490e5e))))) (q (q (q (q (w 0x19c5fa87690832 0x102c59d867481bf 0x37c07b8983196e 0x1cbc48488c711ee) (w 0x178403a87310e6e 0x1d62ea80dd0026 0x173c06fc5910485 0x14cc20c862513ca)) (q (w 0x14442f080750ef6 0x3de3b4806717ea 0x7d63738bcd0fc1 0x172a108c28713d5) (w 0x6442b381b10466 0xa140bb878b1396 0x14cc4f582cf04ca 0x191c587893501ba))) (q (q (w 0x3dc1b88737118e 0x18940338bf50832 0x178403a877b0ed2 0x171430940dd8146) (w 0x11b426685910b36 0x2fd420c853301ba 0x1dec3b4862500ce 0x37657885e100ea)) (q (w 0x1da4226840317f1 0x3742f080750ef6 0x19c4988bf481bb 0x178406e81d50ed2) (w 0x7543b4862d00cf 0x20a206ec5e101ba 0x24cc56140f78896 0x8d40db8685042b)))) (q (q (q (w 0x15f4680418f831e 0x1c340fd812901aa 0x1d24589834f012a 0x21c1be89a10856) (w 0x295c053843f1746 0x12bc41680a10b86 0x20e400e8621120a 0x199437f8751173e)) (q (w 0xcc164818f042a 0x1784472850d1052 0x1fec3ce87670f9e 0x2c54417862d0502) (w 0x3745c98b451022 0x2cca0c7c83116d6 0x1bfc3a8899919de 0x27dc5ac41fb86ce))) (q (q (w 0x2fb2123c9af046b 0x2ff458f434f859e 0x188c3a68b1e86e3 0xe5e0c88a3686fb) (w 0x23021f2c4391051 0x155c2d44439849a 0x184409085f3031a 0x29bc20a8d210b22)) (q (w 0x6c311893b024a 0x184418a8590824b 0xfec433418d8c26 0x15f622588048953) (w 0x8f440884390ff1 0x1a943248a63064e 0x10e616a87470e96 0x207c43c841d072d)))))))) (q (q (q (q (q (q (q (w 0x10e44ad886f1066 0x319221cc5e10d42 0x335464c84cb05e6 0x7400f843905e2) (w 0x188c0c6838c8873 0x323c1fd8884871b 0x93413786a7118e 0x10741b445a9803e)) (q (w 0x20643fc88170ccb 0x93400e85a90ceb 0x7433a4697803e 0x177415282811a42) (w 0xe4c21246a18c46 0x28041324393898a 0xb3c1c9875b098b 0x26d40bb80d3064a))) (q (q (w 0xac406823d00d6 0x231c35d84f506b6 0x9bc35386a50c8e 0x2dd434b86a10322) (w 0xa0421c861105e2 0x24c42838d21071a 0x24ec01785dd054a 0x188c0c6801f049a)) (q (w 0x2384332886280d7 0xe3400e806b10de 0xbc2ee82811262 0x7c12682f11276) (w 0x2b02035c623031a 0x21ac42f8967083a 0x7c00e824d00d6 0xbc2838d21071a)))) (q (q (q (w 0x1ae311818d1276 0x10e403583fb106d 0x141c690838d0502 0xbc2ee82a51262) (w 0x1ae311818d1276 0x222c41b82f30b51 0x132c30d887d1046 0x141c1c6843900d6)) (q (w 0x34840c6801f1262 0xa94140802f1276 0x304a035c6230bba 0x107c210803301d2) (w 0x1ea44008997056a 0x191c42e884d0fb6 0x1a9c10289330d5a 0x64413783970d46))) (q (q (w 0xb5417984ef049a 0x105417986f10cea 0x7c12684ef0a32 0xbcc12683688067) (w 0x1b0c35c8aea81a7 0x93406987f911c2 0x205c39e886281a7 0x21bc39e8818840b)) (q (w 0x4c10280d3083a 0x10dc58a84d9003e 0xa9400e82810066 0x1ac690802f0bba) (w 0x4e311818d1276 0x1ac1fd8c7d10b1 0x4c2548d210026 0x1ac07b40139a42))))) (q (q (q (q (w 0x4c4158d210ff6 0x188c4ec86231276 0x1ae1178c3c8027 0x34e5cc893b13f1) (w 0x20dc43e8c331045 0x3dc4b1843881ef 0x159c00f80d3019a 0x24c40098bbd086a)) (q (w 0x177414089550f56 0x258c67440cd8c46 0x3346368317081e 0x24c45de80130ace) (w 0x4944aa86230f56 0x3360098bbd045e 0xb8c5ed83930e41 0xbc69082c505c2))) (q (q (w 0x1644114860f0c46 0x3da069c013019a 0x348449d843907f6 0x168c2cd84350ace) (w 0x255400980cd0b22 0x7c31185dd0502 0xcc21b40cd81a6 0x5041be86f1031e)) (q (w 0x16f42c8800709aa 0x10542cd85990b1a 0x10d4009801d0a32 0xbc49d8d21019a) (w 0x188c2ee82a50502 0x16440908614805f 0xbc58a85a30b42 0x188c00980cd1a42)))) (q (q (q (w 0xbe22588068027 0x10fa019c2e71781 0x2264263848714ee 0x3364b18961170a) (w 0x2d6c220813f099d 0x34c256807681a7 0x33453b848707ae 0x2f84038807681a7)) (q (w 0x67c0ce8ca080ef 0x146207bcc4909a6 0x1dc20880f70c4e 0x311c215842517b6) (w 0x33401c85d901a6 0x34e26e800a80ef 0x136c24380210856 0x3dc069842881ef))) (q (q (w 0x10a207bc4db01a7 0x2962090c425191a 0x313c19c824d1812 0x496689801f12a2) (w 0x25c409fc2150ea1 0x31ac68d846b040b 0x332c3148d1311fa 0x2dec00a42e78026)) (q (w 0x11b4243812505ce 0x23f414080f70242 0x4c03b8ccb0bbe 0x31203bc629019a) (w 0x60c0bf805906aa 0x67c6108223037a 0x4841fc85188243 0x10a45ef829b1996)))))) (q (q (q (q (q (w 0x12c42638c47000e 0x1dc21f8443095a 0x1de5ad80cd0072 0x2f7c58980210855) (w 0x48621f84430962 0xa94243851909ee 0x176c2ee84271276 0x221203bc0cd00ee)) (q (w 0x31a2092c88b160a 0x1fca173c753125a 0x169a18bc6a90e76 0x29c48243258b22) (w 0x329c0474339933e 0x11d4678890309ba 0x127449b437d8cc6 0x126c32e438d8aee))) (q (q (w 0x112c4314393892e 0x142c4bf442780ee 0x1c63c8460886b 0x3fc093846915c2) (w 0x21f2040c4e10102 0xee400544379926 0x10e633184e10d8a 0x10e2040c4df0101)) (q (w 0xb84165443988ea 0x137c24080ff03ba 0x10e627084390102 0x335a0fdc29b03f5) (w 0x27542ef44438c4e 0x11ae2ae89d488c3 0x2212240cad310b5 0x12a643e888b0ad2)))) (q (q (q (w 0x15a4265c01310fd 0x221a27bc5071972 0x141c65c84f70026 0x169e009888c89ef) (w 0x13de2838cb909ee 0x31422d3ccb90b4d 0x32e426545a98026 0x21fa265c5a70b52)) (q (w 0xe1c4c345a798a2 0x1d2437b871b09ca 0xe1c42945a98e8e 0x183e205864e8b7b) (w 0x1c6c4c385bd09c9 0x22043a387490dee 0xa3c0aa8c5e8b7b 0x2b7c4758b4f0eb2))) (q (q (w 0x1dc32788610606 0x2d04238846f059e 0x15e42de85e50bce 0x21b4443823d0aee) (w 0x31ac4408885103a 0x1dc37245bd8026 0x216c4c782cf15be 0x16a442d46158026)) (q (w 0x15ac41286150026 0x13dc28485bd18d6 0x23822d4c4cb0026 0x185642a8427884e) (w 0x16f437184f70b52 0x132c28484f70026 0xec62144f788d6 0x216c284807710d2))))) (q (q (q (q (w 0x169e44685a70a0e 0x169a076c0ad01d9 0x15ac43645a78026 0x101441845a990de) (w 0xa9c49d86a5100e 0x6c00f87830ea6 0x177443082810932 0x16a4283862900ee)) (q (w 0x169c65c84f71686 0x13dc2b5842689ef 0x169c65c85071a5a 0x198a27bcccf084f) (w 0x11bc43685a78c4e 0x2f1c04488df0c9e 0x21b41be89fe8b7b 0xdf62a3846f0bce))) (q (q (w 0x1f943be860f14c9 0x186e16e8c888c1f 0xdf430d838b0c1d 0x242447b8a71092a) (w 0x8f42de86b90d6e 0xa9441886e9103a 0x22142bb85790536 0xa042fe8b4f09ee)) (q (w 0x109c65c856b0bbe 0x2c4ed87c886fb 0x13dc44284db09ba 0xdf61be8cb90ad6) (w 0xdf61be842712c1 0x10ea1c5c5a71971 0x1a9437082750182 0x107424c8b2d0ea6)))) (q (q (q (w 0x159c057838b0b52 0x32e42ef828111c2 0x109c66586b51066 0x1da060c37d0bfa) (w 0x32e4060886313a2 0x22b204cc37d0132 0x131c21440c18982 0x23b445683f906fb)) (q (w 0x132c21385db00ee 0x1306551842a8717 0x30c227bc00b04c1 0x333c449456b8b7e) (w 0x15de04c8013084e 0x26441c84271995 0x198c2d845798026 0x21a426e84db0016))) (q (q (w 0x29e44c245b18026 0x16f626e84db0016 0x221c2bb85b10e8e 0x26400984cb0716) (w 0x1d1c0bb8c728717 0x2c442de800b04ca 0x93400f84dd09b6 0x15dc2bc85df0716)) (q (w 0x4c21384cb110e 0x2a445440998132 0x258c1fd40a9815a 0x94433940ad8c52) (w 0xea422a88390c62 0xa6c0bc88a514ca 0xd9c03286d111ae 0x1c6438b86f70e16))))))) (q (q (q (q (q (q (w 0x1f0c04c88251a5e 0x179408987f50f1a 0x221c51482db0a6a 0xe2e0568893111a) (w 0x21fc43486ff12b9 0x2ddc42d807706ce 0x2641c5891d054a 0x2b60568893110e)) (q (w 0x21fc46a891d10b5 0x1d1c4e28b7710d2 0xe2e44380ad111a 0xa941c58ae700ed) (w 0x109e4d7888c8717 0x2641c588250a6a 0x1d2438d8887111a 0x1422d40ad815a))) (q (q (w 0xc4418780068717 0x8d42db44cb858a 0x2f9c26c80ac846b 0x2c4400582648af3) (w 0x16f626f85b189c2 0x5dc62780ad0bba 0x644446828315da 0x209443f893b1072)) (q (w 0x121c39045bf9126 0xac2bc85be8c1f 0x16fe2ed850d015a 0x74417b80e7056d) (w 0x1b6c34686590c6e 0x5e41e3840d0db2 0x246453484e50b72 0x15cc37b871b0d56)))) (q (q (q (w 0x2bfc3a387490e82 0x7c16a8087174e 0x203a073c23d0a82 0xa0414782630146) (w 0x18dc0a982dd065a 0x103436c86db0cb2 0x16e40f18575078e 0x1d2c38d8649084e)) (q (w 0x1fd43c687c30e92 0x8f4449854110fe 0x1420a9c825111a 0x2dd45c7839b002a) (w 0xb3c12f85d9054e 0x5dc1a481530bce 0x150448c8a6909ca 0x2234056851d01ce))) (q (q (w 0x1fd441283811126 0x18b431487c30f1a 0x1462bc887f0b7e 0x1d2438b81e30e1d) (w 0x1e3402886f91266 0x224c2a088250702 0x16fc316888d0c52 0x14401d8c5480a3)) (q (w 0x39e02885ad00ee 0x183a0a9c6290055 0x37410a41e3882e 0x96437f80a1002a) (w 0xd6c55287610dda 0x17745ad81e30242 0xec4078ad30bb6 0x2c5443f893b1072))))) (q (q (q (q (w 0x223420a862d1126 0x2094028885b01ce 0x28606b8ab480a3 0x327200acb110029) (w 0x265443140d788be 0x21ca073c8091066 0x2c9c08b84990662 0x16141808700865b)) (q (w 0x35c300439b8dae 0x48c02c44278bfe 0x15bc0e741238412 0x18e41998b7f0a46) (w 0x73e32a86510d22 0x16e2199c2531379 0x534064445f91e6 0x27aa064c8ad11da))) (q (q (w 0x137c005414d85aa 0x15d623689ec8a47 0x1b0a2bcc47113d5 0x11243eb4335866a) (w 0x16fe19887f48b73 0x22a22ecc0130fe9 0x111a307c7bb0f0a 0xaa4621461b8122)) (q (w 0xb3c62b42a980a2 0x1d0427385e702ee 0x2d1402846238de6 0x1dc15488688ceb) (w 0xaa633a885b0bba 0x120633a80770901 0x316426f800b13a5 0x2b402885e7059e)))) (q (q (q (w 0x2b633a888d0a82 0x2464051817715b1 0x1d1c24086f7101e 0x19d44468051015a) (w 0x247415486291126 0x2f6c497405180a2 0x152c32a40ad80b2 0xaa62f485e505ba)) (q (w 0xaa4238846f0ca9 0x12060ee82ca8553 0x45233ac00b0851 0x1f1a34bc8931936) (w 0x1ad622686a18146 0x1ade2eb892319a1 0x11fa362c265059e 0x23bc529447f8c52))) (q (q (w 0x113c35046d78bae 0x1ce433480d48db7 0x1f1c47687f3014e 0x254051807900f6) (w 0x1b6c3eb86b50fb6 0x16d2334c2910d8a 0x1f403f85b58a6a 0x16c32785ad0132)) (q (w 0x17c020805d007a 0x9b40db46c5807e 0x24a4167899b0f9e 0x1ec14780d519a2) (w 0x1a1c333807d00f2 0x1b1438f86490e32 0x1f1c26c8b150fd2 0x19a43f680950146)))))) (q (q (q (q (q (w 0x2c5436287e884db 0xb3c66886bd0e36 0x9b413182650502 0x9b626c86690fda) (w 0x26429a89a30b65 0x1fc4b585010fd2 0x193c136817700fa 0x17401e805b09b2)) (q (w 0x140601f805f0082 0x10543f480990b69 0x24cc38c80650fe2 0x1fc52986850d0e) (w 0xf402d864f00fa 0xfc02f804100ba 0x136413681770a02 0x5dc14886d68a03))) (q (q (w 0x9b628087ed04da 0x29c04a80d50d41 0x1f3c14d88e704c6 0x6dc0bb81870322) (w 0x1f403c807b14a6 0xf4020826d1482 0x16c02e803f00be 0x140635d86870cce)) (q (w 0x61403982250995 0x16ce4cd8acb02da 0x16cc3e782ff0bb1 0xb3c16a82f10fa6) (w 0x6b42808cd11252 0x1ed43e7450184da 0x140414782830f8e 0x290400985be8a03)))) (q (q (q (w 0x17c01e804104da 0x1fa402d805d007e 0x191456545018a02 0x25244e581870f9e) (w 0x1c5447b8719138a 0x10543f48571152e 0x9b452085010fe2 0xfc02f803d0082)) (q (w 0x14062ec805b00ba 0xb3c38d89b10be9 0xa443f986b70e6e 0x14043f6807f0c3e) (w 0x1c6c4e645b38fea 0x1fc14885d70e6e 0x14043f685b30fe2 0xa645f78b3e8b67))) (q (q (w 0x1f4c13c827f128e 0xcac16782d505e2 0x61c0c887cf19a2 0x1f403c807b036e) (w 0xf4020826d1482 0x16c02e803f00be 0x191c2d987e90fea 0x16d639d86490e6e)) (q (w 0x16d22dfc1770755 0x1fcc28087ed0522 0x1fc22dac5010fda 0x16cc3f485b5155a) (w 0x15c453f8a968b67 0x290428087ed0fd2 0x17c01e804104da 0x16cc02d805d007e))))) (q (q (q (q (w 0x10fc1ad84f08b6b 0x1cdc49b8495118e 0x14043f685b30bae 0xf4020826d1482) (w 0x16c02e803f00be 0x14043f6844d0fb6 0x1f1c1788c528bb3 0x1cbc47b86010bb2)) (q (w 0x6dc0c887cf030e 0x16cc2eb87370c8e 0x1f403c85010fda 0xf4020826d1482) (w 0x16c02e803f00be 0x9fc26f80908bb3 0xbc43e982c709c2 0x334419582cf05aa))) (q (q (w 0x1f3c2ec857b0fca 0x19240db81870322 0x175c39b873b0c8e 0x1ec2da8aad0fe2) (w 0x14043f6807d00f2 0xf4020826d1482 0x16c02e803f00be 0x14043f682910b66)) (q (w 0x2bec0c18c1c8123 0x9b63ed86b5036f 0xa1c3e387cf0066 0xa0404887cb0526) (w 0x6de05181b68a03 0xca2d9c5370c9d 0x9b404887cb052e 0x982136c0910f96)))) (q (q (q (w 0x10a454a826317ca 0x1aec33380d5012a 0xbc448080a71252 0x1c5d08c21033e) (w 0x1f5c3ed8411179e 0x9b43e3844f089a 0xa5c280807900f6 0x117a03cc0910f96)) (q (w 0x328204ac5d70a82 0x24a206ac19f153a 0x1f3c2808bc51246 0x159c0c6426d80f2) (w 0x1fd438d861f0b6e 0xbcc17f87370fa6 0x1f403f826d0bae 0x63603c87cf0a02))) (q (q (w 0x1fa40c680950fe1 0x256280807d00fe 0x1fd431289e7163d 0x1e4c17882ff0fa6) (w 0x140403e807b0656 0xc9203dc0790f9e 0x18944e189e70b32 0x1404490807a80fb)) (q (w 0xc742c8848c80f7 0x1e44dd89e500fa 0x106403d87f10c56 0x25404887cb0a22) (w 0x1fd417f826c80f7 0x1ee03c87cf00f6 0x1f43e940958b72 0x63617f82f30fea))))))))) (q (q (q (q (q (q (q (q (w 0x159c4ee85b3151d 0x253c30c80bd0fe2 0xbfc3fa84af120a 0x10401e807f007e) (w 0x175402f805d00b6 0x6343f482f10a02 0x2543ed80790f9e 0x1ec3eb844f0f8e)) (q (w 0x1ee209800680f3 0x184a03cc07904d9 0x2ddc3f6407f8c3e 0x25604887cb00f2) (w 0x2f63f483310fe1 0x63603c85dd0fd9 0x18a431680bd0fe9 0x10404a8a410026))) (q (q (w 0x17401f805f007a 0x63403c87ed00b6 0x1f2c03c87ed054a 0x2474428403d8122) (w 0x26e4433403f80a2 0x21bc20a88708083 0x1c42658bec80b7 0xfe4130405d80de)) (q (w 0x243a02fc297184a 0x1e6281897d0446 0x1e62048c24f1855 0x231c39b81b70fe6) (w 0xa4226879509ea 0x4c0284095804e 0x9420e843b0932 0x9c27a87050d36)))) (q (q (q (w 0x25604a87bb0052 0x24cc04a830d0f59 0x9c01484f50dfe 0x2d0c19887be817b) (w 0x1f0c05e88e50f6e 0x2e143ca40bd803a 0x11d405e87bb089a 0x2f404a87ac817b)) (q (w 0xcc431487be812b 0x4c3e1862d0f6e 0x1e64019879c817b 0xa4c14882870f2a) (w 0x1e52019c7bb0502 0xcc492418d889e 0x2543d480270052 0xce05e80298f76))) (q (q (w 0xbfc3db86210f85 0x9d4126801f136a 0x8c012828904e6 0x1e54354868b004e) (w 0x2543d4802912c6 0x24ec3ce40958066 0x1c1c0198799012a 0xcc4ef802907da)) (q (w 0xfdc34140298052 0x1cfc3ce89b505fe 0x8c01289611996 0x2ddc3d74033804e) (w 0x141c03b40958052 0x1edc04a87990066 0x1ebc009862d0f86 0x24fc03b40338052))))) (q (q (q (q (w 0xa43d780330f56 0x1ebc58a87b68067 0x26d43cc40958052 0x26a426c87b2817b) (w 0x4c3e180290f5e 0x1eb2136c8f7012a 0x1f0c13684990802 0x1ea422587950026)) (q (w 0xeac3ce426d8066 0x26d40d9828302ee 0x1e6411e826d0d06 0x254225879517b2) (w 0xa43d780270046 0x332a019c0330f52 0x1ebc01987a50a0e 0x2f43db40958052))) (q (q (w 0x34cc58a891d0e8a 0xcc3d280270046 0x25434180290f5e 0x332c4db879c812b) (w 0x4c3e187290502 0x1e942838027004a 0x22d401487af0066 0x12bc4564033812a)) (q (w 0xa462087ae812b 0x6ce2268794817b 0x9b601987bb016e 0x9b460a829d0365) (w 0xcc3dd84dd09b6 0x2f43d480290f5e 0x2fc22487a88367 0x1e940c680330f76)))) (q (q (q (w 0x63601987bb0366 0x30920d9c44f0f49 0x63601487af031a 0x1cdc32385bf0369) (w 0x1eec01380230bae 0x11343ca81b58066 0x1eec0c687990522 0x6d43cc426d8066)) (q (w 0x1e5405e81b2836b 0xa4413687a9036a 0xcc3dd818d0f32 0x1aa439d8c68817b) (w 0xcc3dd80bd031b 0x137407c8b608367 0x2dec29582c709b6 0x15244cf82f10f42))) (q (q (w 0x121c5ed81830366 0xa43d78027004a 0x2f43ce8287036e 0x6ce22880330f76) (w 0x1edc005899316c5 0x1f43d984db09ba 0xbfc3d087c309b2 0x9c0128549133e)) (q (w 0x1e7414380290f5e 0x63401987bb017a 0x1eec05e81b70366 0x1e920c6c7990066) (w 0x125422787a9115a 0x1a943a98965089a 0x743e182ff0a92 0x9c012818d0f5a)))))) (q (q (q (q (q (w 0x2f43ce80290f5e 0x6dc3ca80330f76 0xb945a640298f32 0x9c01189b4831b) (w 0x1eec05e879d050e 0x175c47780290066 0x1eec05e879d050e 0x1f43e140238066)) (q (w 0x15244cf82ff0f42 0x1e741438027004a 0x1edc01987bb017a 0xcc3dd83170046) (w 0xe8429840238052 0x42c09940258a66 0x20d2013c2b30576 0xa644888470d9e))) (q (q (w 0x20d2019ca47108d 0x2f64238821199a 0x82085c44b11c1 0x8667f8cf11756) (w 0x16345cd831b15c9 0x2f6c46c84288267 0x9f406582788367 0x2f605e887a8197)) (q (w 0x5320dac59b0fbd 0x8c12b426d912e 0x206c198881e84af 0xa9601e88aa84e7) (w 0x2292163c03d1471 0xf431b430d807a 0xc6e01e8650862f 0x1952025c03d0095)))) (q (q (q (w 0xf431f431d807a 0x8c01e8062864b 0x8c01e865280c7 0x8c01e864087db) (w 0xf4011865887ef 0x8c01e865c8827 0x8c01e88a688bf 0x14060118630891b)) (q (w 0x1ef22ccc0230c71 0x18f22d9c023007a 0xf453245b58046 0xf401182d08b73) (w 0x18601e806085a3 0x2aea2ecc03d15b5 0xf445d45f5807a 0x8c5b346318046))) (q (q (w 0x18e60118a488c6f 0x1ec216fc03d05bd 0x128a31ec023007a 0x2ca251c03d0046) (w 0xdfa059c03d0046 0x2b121bfc023007a 0xf4095463f807a 0xf40f8412b8046)) (q (w 0x8c2c441f18046 0xf44d54589807a 0x8c0eb46418046 0x8c08641d7807a) (w 0xf4024410d807a 0x2d601e80b48093 0x191601e80231739 0x193e01e80231551))))) (q (q (q (q (w 0x1946011803d160d 0x2a6011803d0151 0xe4e011803d0725 0x73e01e8023039d) (w 0xaa2307c03d0c1d 0x8c048403d807a 0x120c4eb81148047 0x24643e8041086e)) (q (w 0x2c9c24c832d10dd 0xbfc1cd80b4822b 0x24cc4a6844b1006 0x1d141af89910dfe) (w 0x140418640b58322 0x194e01989bc8553 0x179232aca611105 0x44c2dc465981ba))) (q (q (w 0x1972333c1f70cbb 0x2dec1134669879a 0x1de42bd877c8d07 0x26432a46858f1a) (w 0x1a1e5c0883e8cab 0x1a2e22788991019 0xe4a095c12b0651 0xc6424745998b32)) (q (w 0x18c34c823e891f 0x1a6e369848c847f 0x284a350c2971891 0x5fc61b46b58546) (w 0x12fe25f8bcc8d6f 0x1ad2362c571048d 0x17c60518a070be2 0x38a35acbdd12c5)))) (q (q (q (w 0xa9c2ef8357072a 0x72c0e4864e81c7 0x124e2498694872b 0x1c840af83450c5d) (w 0x117c33f8196868b 0x20b464e87ea8cff 0x21ac2b888190d2b 0xcc45bb886a8d9f)) (q (w 0x18b4314886f10e6 0x1b5e009805113be 0x20642bd81fb0d29 0x1b4432e41fb8dae) (w 0x1bdc48485e50d2b 0x27d438c871705b6 0x21bc04c823d135e 0x1ddc0fd886b162a))) (q (q (w 0x21cc02886d71032 0x7ee436801b196e 0xcc436dc4d910d5 0x1442ee862d10de) (w 0x1b960fd801b10e6 0x14443784d90d9d 0x1b9436b81fb0536 0x21ac05a884e8d9f)) (q (w 0x1b5c40c8b1517ce 0x2d642e8051105a 0x1b5c0fd80150d9e 0x7ee372829b054e) (w 0x1b3e2a0823d1641 0x1b3c14780a31005 0x20641318c1710de 0x21cc0fd8a090dae))))))) (q (q (q (q (q (q (w 0x2e9a372c29b00a2 0x15942a085310132 0x21cc36b881910de 0x239c1dd806b182e) (w 0x82439587f70022 0xa6c372817b04ba 0xb3c00f86d7122e 0x328a008c1fb17f6)) (q (w 0x1c6c015886d0aee 0x200c14783270d7a 0x105431485af047a 0x20642ea85e100b6) (w 0x7ec0288a090dae 0x2b2c10487f68057 0x1b5c01580110dca 0x25e421f4011859e))) (q (q (w 0x1bb4352835b0ea6 0x258c43580b5117e 0x1b3c437862d162a 0x14450482cf10e6) (w 0xa0c0fd801f049a 0x1b5c40c8011105a 0x1f8c0a9886c8023 0x1754504801100b6)) (q (w 0x7ec02886d71032 0x21cc16a86ce8023 0xcc44e7886a8057 0x1f8c436847f10e6) (w 0x14436b88191412 0xaa02dc01103f6 0xa3c3f1886d08fe 0x14436b88191412)))) (q (q (q (w 0x200c00881fb003e 0x121c090401180b6 0x2d43768acd06b6 0x2c544358c17105a) (w 0x7ec00f881912c6 0x444378be70c5a 0xae00980118dae 0x140c2c980790b99)) (q (w 0x70410181c280b7 0x2d618e869880d7 0x54e2eb88cb09d9 0x113440341c382ee) (w 0x1e1c5af8b6310c2 0x7ee1a48a930c56 0x10940fd8b5b0aa9 0x2d8c44641fb8912))) (q (q (w 0x12242fd4203910e 0x116433941fb83f6 0xc760438aa70e8e 0x51223fc46d0cb1) (w 0x5b40c244ed8232 0xec2868cda8aef 0x273c4b080131126 0x1934283803a8b5f)) (q (w 0x38c61345078b5e 0x1d4c370843b0906 0x29c178841d17e6 0x239c56588670082) (w 0x1cac0c0816d15fa 0x100405183ab0022 0x4c2d782a11126 0x33c2020c50710fa))))) (q (q (q (q (w 0x1bfa0b6c4610c76 0x2444ae8cf10336 0x216444980cd10ce 0x330c287843719ea) (w 0x1045ec887d0026 0xe0403b88fe8083 0x3360208091901a 0x214467883531405)) (q (w 0x66e0098893019a 0x1574230829b19b5 0x334428891d0336 0x3202066c0131126) (w 0xfa0cdc04100ee 0x4c0cd803f8702 0x31ac2048aee8337 0x1d5438d89af0b6e))) (q (q (w 0xd6c21f84950bfe 0x8f466d8037086e 0x1040cd88231116 0xa86009889310a2) (w 0x16dc2098543153d 0x1c6455b840b135e 0x10dc46389c50eaa 0x21f41cd888b047a)) (q (w 0x55409d44019126 0x1b64209850101d6 0x1d641e580a9081a 0x8d43628c6119f2) (w 0xa84433832d1786 0x1e2420084f1150a 0x4421b8041101a 0x3341cd888b047a)))) (q (q (q (w 0x208c009889310fa 0x4602080910336 0x112c42c409196ee 0x4426c8d1a8153) (w 0x2a2048c0910026 0x2034048829b0e52 0x24643380110082 0x1da054c3ed0ced)) (q (w 0x10401b80cd8992 0xdf209dc0910022 0x32445688ed011a 0x2c242ed84db00ee) (w 0x44048813b0a12 0x23658a80118082 0x31fa048cc170021 0x231c36f413b8082))) (q (q (w 0x2bd424386a70242 0x4ec56680131126 0x104406828910b2 0x20dc046887d0322) (w 0x292c13a419b8122 0x1c1c30286a9092a 0x212400a89911936 0xa240c8819b049a)) (q (w 0x20dc40688931046 0x18b42ee889d10fa 0x2b34243812106b6 0x4c0488011011a) (w 0x143c42c813b0082 0x42020c01111ca 0x562008c04117ce 0xfec00840418152)))))) (q (q (q (q (q (w 0x236008862912c6 0x2461bc8c3f088d 0x382054c7970dcd 0x33a205dc15b0176) (w 0x1b3a070c007095a 0x20ac40b82d50506 0x136c04b84f28243 0x2adc209413b89ba)) (q (w 0xc0c24241598816 0x8cc3ba415b82aa 0x5742ad85cb0bf2 0x106431584d702a2) (w 0x8d62a383c88337 0x1522144c2dd1989 0xa440c885d7116e 0x2cac4f3889a8543))) (q (q (w 0x17ac0e38024865b 0x1a743a382b308b6 0x174c34986730d3e 0xd243e48836804b) (w 0x2e14215846d0be2 0x258c4b0850f1066 0x4c68941c78146 0x273c01d850d0d6a)) (q (w 0x344a0e3c961038e 0x2340098b450bc2 0x169c015437996ee 0x20ac030851306fb) (w 0x20443b383810992 0x20cc0e38379006e 0x18604680131072 0x18441481c71535)))) (q (q (q (w 0x18658a806100ee 0xb221e4ca010851 0x1fec5d8801f002a 0x24c441485dd031e) (w 0x178452781c70c5a 0x561bc8061105e 0x125424c8b351721 0x24c4010882d002a)) (q (w 0x178452781c70c5a 0x63c26f8061105e 0x18441785e1149e 0x11b456682c8802b) (w 0x20a40e387fb002a 0x1784527862d1262 0x560468061105e 0x5600a80131071))) (q (q (w 0x10a41ab809b00b1 0xa242dc4021884a 0x1c6c32482d7046a 0x1cc439b873b1212) (w 0x8f414889eb0bae 0xb5401588710eee 0x26e0db880280c3 0x1cc40c7c5d70526)) (q (w 0x7401588711792 0xac0c78870838f 0x8d627682c4831f 0xb1416682e90289) (w 0x1ddc34a89e08513 0x175c398893303ee 0x1d0c273802b10e2 0x1cc449982870a82))))) (q (q (q (q (w 0xb260158871178a 0x1cdc3f9818f1031 0xcb216bc02b10e2 0x213a174c8750c4a) (w 0x260c322432d8892 0xf2e04d881886f3 0xac43882910526 0x100612e842887f7)) (q (w 0x19da204c9110ce9 0x175c4384325864a 0x12c45ef440d8056 0x111e45688ed0852) (w 0x11860fb86d10b71 0x1943688667131d 0x24cc3bb886d0cb2 0xfec2eb87311212))) (q (q (w 0xc5a241c02b10e2 0x113c40144858a96 0x141e224885c8963 0x19644c7866700c9) (w 0x265c484877710da 0xfec2eb87311266 0x1942284c02b10e2 0xfec206450f8892)) (q (w 0x151e4c184a28a27 0x24da117c22f1809 0x1254015887107f6 0x2f1443845498ace) (w 0x169e3a9892d0056 0xf9c1b188b50165 0x2f142e08b490e5e 0x1ddc610882d050e)))) (q (q (q (w 0x21c429a8b711032 0x21bc42e86870056 0x11241b285d68167 0x2cc43983fb0a6e) (w 0x167c437886b10da 0x21742cd85a30452 0x152443a84af0b22 0x159c01588710eee)) (q (w 0x63a059c407045e 0x63e43a849511f2 0x21d40c78a451031 0x125401588710b22) (w 0x14fc401418f85e2 0x1e0c3a98afd125a 0x21c4115830f107e 0x24ac438422f8056))) (q (q (w 0x20b414383658056 0x21d4178822f845e 0x1254261802b10e2 0xf9e0c78073029e) (w 0x21c41f384af0a0d 0x22e443544078056 0x10642a780791032 0x20fc1268407109e)) (q (w 0x183418c8315105a 0xbc4015887107ce 0x1f743d143e7831e 0x21cc2eb873b0c92) (w 0x21c4437828700c2 0x265404d44078056 0x21742eb872f116a 0xac438883f050e)))))))) (q (q (q (q (q (q (w 0x20b441f84071032 0xbc42578319062a 0x180a18ac3e7031e 0x8bc26143e78b4e) (w 0x63c039831510ea 0xac43882f1029e 0x12541f3414f892a 0x63e257887505fe)) (q (w 0x24da117c2251701 0xa0414481e10b52 0x20b4117827904fe 0xe740a78495031e) (w 0xac43884af10ea 0x30843f98818831f 0x20b20f0c02b10e2 0x24b40f0822f978a))) (q (q (w 0x63c41f87830ea6 0x21d41ce814f092a 0x2ab40158871095e 0x3104284884e831f) (w 0x786436857b10d6 0x10f40f084df0f81 0x125449b8365193a 0x21c40c7887307f6)) (q (w 0x63e25788750056 0x9ec1128b110995 0x12b40c781e184fe 0x12541b28c9d1412) (w 0xe74257887507f6 0x13b4166418f829e 0x15c436d42898996 0x23dc4d485ff10da)))) (q (q (q (w 0x175c43784950e5e 0xc56015887107f6 0x21d40a780b300fd 0xb24439407f862a) (w 0x20b4437807f06cb 0x71c030881880ff 0xa1410488d080c3 0x30840518a7d0532)) (q (w 0x164403f844d1006 0xac438831510ea 0x1fe0c7885d029e 0x24240a7c0dd010d) (w 0xac43885d70e62 0x4cc439883f07f6 0x12d425988cd0bde 0x20fa0e3c07f0c4a))) (q (q (w 0x71c117431580fa 0xc52117c02b10e2 0x8bc39788b513f6 0x1e440c886b0322) (w 0x18942c884190a9e 0xac438828700fe 0x21c419681c7105a 0x1e60c7885d0056)) (q (w 0x1d6432483fb0335 0x4d4555883f0f06 0x1124226884f1006 0x63c42e80b3092a) (w 0x21c403c887500fe 0x217203fc8730056 0xac438818f065a 0x4d638986748167))))) (q (q (q (q (w 0xb742f4819b88da 0x2cc3bb8b410c82 0x21b427087311212 0x217447585ab143e) (w 0x144c39788f712a6 0x1fc03c8875031e 0x1d42a840b3892a 0xac43884d910da)) (q (w 0x2cc43581c78e62 0x1e603c887500fe 0x1e422687f30795 0xac438818f10ba) (w 0x1fe226809a80f3 0x16e20c862500b5 0x11b404dc4dd0269 0x21cc1fd89e10167))) (q (q (w 0x63e015887110de 0x63e0c784890135 0x19644c7866909c9 0x21c43bb886d00ea) (w 0x71c43a40758056 0xac438805b0bae 0x1e4081887307f6 0x2d0403a418f831e)) (q (w 0x175c39889331212 0x1d61fd802b10e2 0x22b442e807f031d 0x63e03c802b10e2) (w 0x1c8a0e3c3530b61 0x260c0d786410606 0xd6c43a84f5043e 0x71c1cf83990b76)))) (q (q (q (w 0x97c65d8819006e 0x1cc420c877702ee 0x1cbc47b8737118e 0xfec2eb873b0c92) (w 0x21c403c810310e6 0x71e14288030056 0x4001865f0669 0x1b240e384e906a2)) (q (w 0x27b42a5830d0096 0xb7416d883f0d2a 0xe043bb82cf05aa 0x175c398893304d2) (w 0x63c435848307f6 0x1e4081887310e2 0x138409a40018056 0x44f5846d0097))) (q (q (w 0xfec01588710906 0x603c810310e6 0x21d403086ef107d 0x8be1fd88fa838f) (w 0x1d7c43a80091412 0xac43882010416 0x2449785608013 0x26437855d0912)) (q (w 0x82105c0a50d6d 0x2dc440c40218e26 0x21d42b880210416 0xac43885551646) (w 0xb32010cbdb0a66 0xc4c58b8527027a 0x21d4030883f1832 0x21cc2b283311442)))))) (q (q (q (q (w 0x2443780790042 0x21cc19881c68043 0x842ab820d0402 0x2fc2004c86f0012) (w 0x159c2ce8289163a 0x20fc60c831303ba 0xfec198887500c2 0x86015887100f2)) (q (w 0x844398aab0e65 0xbe4117402180ae 0x20fa09ec02b10e2 0x300443a813d0d66) (w 0x240108bdb027b 0x19fa010c86b10de 0x2dc45f8812902c6 0x20fc60c8567162e))) (q (q (w 0x6ec43a832100c2 0xcc437c871b118e 0x21cc1fd854105ae 0x21bc13480790042) (w 0x86015887110d6 0x4f2094c48310e5 0x2401081290912 0x63c435800110de)) (q (w 0xa1c64e88fa8003 0x260158871105a 0x206403f843f10b9 0x1e42e089cb06b6) (w 0xa1c2eb8737118e 0xd9203fc02b10e2 0x1fc2b3807915f2 0x26416800910ea)))) (q (q (q (w 0x28c63186d50b95 0x135430b814119d2 0x27b203fc0790c4a 0x11b403f858d00ce) (w 0x21c43128b690486 0x40c439802b0832 0x137c034406780f2 0x20fc0ee8bed0a62)) (q (w 0x17a43448553059e 0x12c236848717b6 0x2624300886d0ace 0x1cc4397890911ee) (w 0x19c43a8c9d0a26 0x24437810310e6 0x21ac000882d050e 0x1e40158871031e))) (w 0x3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14631379034),(2,30830375736082308503060484),(3,13825851550),(5,13020446869),(6,981874339568910491),(7,981891931754954907),(8,16913473660),(9,2089209),(10,16711598134),(13,16980582587),(14,2089179),(15,16711630906),(16,72544220182540168524652634),(17,1787965339641208836),(18,323987861916643560113395157979671007027250),(19,777511577262194832877031866391),(20,76775939968359106834317394),(21,16711893082),(22,873798943896756375),(23,1053925882802659401),(24,130306893250715),(25,1116994974384062515),(27,11275534473),(28,13423018121),(29,136902620807321),(30,14943574136288721600516),(31,76776087826070366255128745),(32,2877899259225504448536),(36,911231467481445165681302798340),(37,15772385481),(38,1441211808303480877),(39,11806195463340117188633),(40,17047691390),(44,13691617436),(45,1148550411634417832),(46,1144017671995867295),(47,127006210973865),(48,9408821331037698867259),(49,222656339492894),(50,195721459228708),(53,8560118007651766681736),(54,16979951764),(58,1053962168095973466),(59,136905305546952),(60,14967062618),(61,132505178325150),(62,17114734779),(64,1058466873409495223),(65,11437553330685045260313),(66,11806479191216153272361),(67,208915598770235),(68,11806479187917081387033),(70,2039932),(71,106663500800149),(72,1040453574143369399),(73,873787398487720084),(74,140203236450505),(75,106663500783765),(76,136905305702511),(77,15503950025),(78,140202162479287),(79,103366375219353),(80,69521167628621112438628501),(84,1148544913539522743),(86,13490290844),(89,15503794269),(90,1373639670742876164),(91,873798943896707223),(92,127008023060633),(93,828762947421675656),(94,74961887156150512749838418),(96,9408911461311208562857),(97,968380583385489559),(98,968380584794800279),(100,8523364146486831243416),(101,7896035226495579611288),(102,1121528264114495624),(103,572007186294095922),(105,15503786178),(106,7932924203346857050270),(107,8043744286521703522367),(108,1148518522038804630),(109,139651869827254),(110,15704498285),(111,9445881516148911358124),(112,9445701354020062609560),(113,1121506821355700377),(115,93700606421159527641382971),(118,1072084487135599528868707557401),(120,881445951957044213214049804316),(121,6369374840931900075437192479227932),(122,873801142919995547),(123,1892552),(124,873801142920011931),(125,9298240003518382465110),(127,986394983572717723),(128,594280738806981887224770838584),(133,1121528256127492169),(134,36267367550848847772746870389987736727366463242244),(135,1441185969377509405),(138,628949711139082004442771349599),(139,8486484176281428344927),(141,995399983804268701),(143,14020561426196525269084),(144,529893349137604244132283793467),(145,112162870960277),(146,109417084915129651878133802),(147,1058448729051619482),(149,792305201483792373111385710616),(150,1297054836503805975),(151,210015244001311),(153,1153061708514549943),(154,14765596834),(155,115463853326510728799469599),(157,127005942415513),(159,25703719020),(162,119857237680279),(166,563016480049291320),(167,208922913775675),(169,544994933103591460),(172,14353287334229588009006),(173,38387342839900000867311641),(175,88521290514584),(181,1085496716369977517),(182,136903896137912),(189,11476992165),(190,1315075283132653602),(194,1035923583082487970),(196,1396185707164540963),(198,17114833083),(203,10846928735012546469922),(204,49187399125027193865249601810824765465),(205,13490208861),(208,8781690621113876734121),(213,631421964144838831098360520840),(217,1671340),(218,1148550410560585903),(219,1384601),(221,1914091971288031279),(225,743160466217926712),(231,4036588706510639401915147547395314026906009604),(234,1135043461243666541),(235,118779507625996565514174468),(239,104466155413652),(240,7600914345114155212950),(241,1153054009516589208),(247,114859537981652103437107245),(248,53170702047531346281834648604441255940),(249,11216124833512066236456),(250,1148536115969769625),(252,563010433741979690),(253,1139528366086365240),(254,1053937981793280162),(255,1153061709319905515),(257,76775645036595923336593464),(258,72544183289001988225597495),(264,563016480049299511),(265,563016480049291319),(266,27985420396),(268,1342104577746755623),(270,1720571878760570927),(271,196819494158383),(275,103366643802266),(278,77380661222659848177696918),(282,8043636202882311872663),(283,1657386792662171695),(284,968380583385440407),(285,1657386792662163501),(287,33852800861986789043535902),(288,72846562137747238805676198),(291,38387564232380473401860137),(292,140203236450487),(293,1878061525001658410),(299,19949416089176351397003268),(309,124834799207883084621340695),(310,6715371516295272693819),(311,51512250320768887432064321741725777961),(313,8855473075662380572712),(322,12617965721),(324,65894058083342404176658583),(325,122608030015637),(326,8855256894083771007033),(330,1139539913106489500),(335,72846340961476385917362334),(336,4464575970687882436630),(338,255039224581488759049782706180),(340,22972025741072761161400324),(343,1486240109874995269),(344,14899929159),(353,855786745148760218),(355,255039224581425708654999519236),(356,981853445827543095),(360,314460346836157933512206548996),(367,37479504587904174327562244),(371,210568691777657),(372,8892312546456821022810),(387,1720444883556589615),(390,1747438439814627332),(395,1769956437951479812),(397,1783467236833591300),(398,37782916787569079311851570),(400,13578415989046484197455),(402,1301582076704948228),(408,69827377897575),(409,227054654545955),(412,11438129861806361346103),(413,15827675751098868072515),(415,119860593516741),(417,1612350795918204966),(418,5111781310923373208109519673196696),(422,37782916783066031587999818),(423,9371788262642006966333),(428,1080982122096296133),(430,572013783833763913),(435,229260523446379),(436,26297162121900239830269977),(438,824251101658423444),(440,140754603008190),(444,69293758047160790948467845551450456068),(445,631420149132809441467375648930),(446,16711999578),(447,34155032438489284604035076),(449,15348519832271620759655),(450,14056927950305380589641),(453,470967745382299402327263496606319045132292),(454,4686017992405652463672),(455,72846488535426225875116201),(456,1035929081647267990),(457,1783477685348655150),(458,264946674236744958718098243588),(459,3800398606792963579945),(461,69825900961833),(462,14967038126),(469,12282265753),(470,7018530795329408935213364194852890),(471,1720477324451766382),(478,128656686538949),(480,8892375579808234807432),(482,896368328881499156793367478314),(484,15772385474),(492,9372081028507381202968),(494,14832697541),(498,15385485377460301791291),(500,23892557932),(502,220457316237342),(504,27985420365),(507,224855362748446),(508,15503384725),(509,14630469689),(512,14765498533),(513,17114734807),(514,93696436884974090198638617),(516,14765629602),(517,210015244476447),(518,206722816491576),(520,14429905055),(521,213860246470686),(522,16980582641),(525,1035941177416278213),(531,14094294374692823228526),(537,17181958359),(538,69822882502625414641688712),(539,9372081028507380973679),(540,15772377271),(545,136904701305000),(546,7932973754488771240105),(547,8523386672182824714392),(559,217708537167902),(560,107597829445457210576699396),(563,752167665607172152),(565,1135039063198081243),(569,102816686645417),(574,9408920470160737034395),(575,208922914562173),(576,1058449279075852442),(578,14499703851815465615364),(582,215509513912350),(583,140201558532279),(585,16980517052),(593,3505286745255513014302),(596,9298240005718479437935),(600,981868289771389001),(605,104465886863513),(606,140202631618623),(607,140202162643145),(608,121509458231444),(610,129205636923556),(612,1121523315238314120),(613,927844889882189994),(617,6973698017312745242760),(633,127005942415508),(635,106665245868194),(638,140203705950367),(640,1751936541212688388),(643,981902374631850057),(647,945824577873320724439738204190),(653,1085496715363328169),(657,15771910293),(660,6491123774565774360724352868352029),(661,112162736734356),(662,1076489516310028442),(668,1153061708514123951),(669,14094753694017871347743),(670,1697925783156621341),(671,25233924121),(675,7748766872050261664159786623942686),(679,77380661380295731948413097),(682,139104127639708),(685,139104396091548),(686,138554573168874),(687,1035927978377003071),(693,9408884439712504668329),(698,995364245246672952),(699,1035923583082487973),(700,4612231004014105788445),(702,1035911484024741961),(708,38085258972482823352860702),(711,132507192090782),(712,17114587310),(715,132507192058014),(716,235236113736649216736475889668),(722,1144046262788374758),(729,225330175238654026754770034692),(730,1823994135250616324),(732,3431499763460834820100),(734,129205167136932),(735,12282175525),(737,77380661380303428932550838),(738,9445818463005819003055),(743,77380144848943669944098985),(745,28991701042),(748,255041944849009797557095907332),(758,208915598639149),(761,1153060608935706796),(762,1765463285496799278),(771,76171477256712379035877500),(772,109416420715180136038219818),(775,614054530138126393590352691218),(778,136905305423984),(781,8191322751511597170843),(782,17114833137),(784,1148554810352132283),(785,1855619947016724588),(787,1892501),(792,2804202359321729925138),(793,819738703186198596),(794,1153061708111732919),(795,14463967798669093511201),(796,1787979085415464964),(797,15906439365),(798,225328059175747842285173432324),(799,22971214066320769101824004),(801,4612194985665668808784),(802,567654465922341199449848743887566182514692),(803,3481897),(804,3547457),(805,1116996073896083620),(807,264946674236686412472698241028),(808,115457101651563058035015710),(809,15238127599858473697362),(810,1080992561953177711),(811,129660762420795607546544150),(812,208922913775708),(813,8892402627247341117593),(814,3431499763461975801860),(816,93700901641122298884218921),(817,1794196),(818,27506272408955606100492313),(821,8744810636617775857818),(822,3219739),(824,24361189426),(825,28253503538),(826,14765539490),(828,2449701),(829,3252517),(833,112162736824474),(834,1144042963648503813),(836,208915598639163),(837,1135014866559377481),(838,3186987),(839,3219755),(842,13134500664728663457796),(843,108208232936534519982293062),(845,181974409265182),(847,3547451),(848,103366375350441),(850,3449143),(853,3383611),(854,3416379),(856,3383643),(857,139104060407995),(859,100616656674964),(863,15906603213),(864,3416411),(865,27985068082),(867,3318085),(869,178125917454405),(870,8855491066420986871864),(871,4612194959274168221737),(872,23891517517),(873,3219787),(874,130306960367764),(880,3449175),(881,9372081028500267327595),(883,140202699579566),(884,1053942376886517823),(885,88521290481813),(890,66527701696548),(891,3449189),(892,3481957),(894,111230473644515311555035244),(897,3121463),(900,23892369573),(901,3416427),(902,3481963),(903,7708226811039650114531746854019076),(909,3481969),(910,1139540460647669929),(912,1153042464845824152),(914,195720317870121),(915,11806186455591039664169),(916,136904701452472),(917,101166345371796),(918,15503655080),(921,139104060408012),(922,8458651263486426340319734364782633),(930,100066833662009),(935,12617973923),(942,1657393389933281360),(943,17114833069),(946,1720444882952609847),(950,1720477324451766366),(951,574473699359187614264108327065),(952,8486258948471169884200),(959,8117553790714981597333),(961,210015244501051),(963,2072729),(967,1058464122952671383),(968,15503687864),(973,981888635099136155),(975,11437260581316170539046),(977,11806461204855593074729),(979,195720250761257),(988,11437553315291949621270),(992,1058464123221196983),(994,968378385838825625),(996,68727060791364),(998,69827109437495),(1000,13209017307186599542887),(1002,9445800439811014885528),(1004,210015244632123),(1007,1148550412104294590),(1009,572019282264178729),(1011,572017632728301606),(1015,572017632728244265),(1034,70730646850549705421611080),(1064,9298240003517442941000),(1098,963880283634868278),(1099,100066833408057),(1100,1605785),(1102,1144052856032034879),(1104,66525956866098),(1105,8388976681),(1110,127008492937417),(1111,14093884491596361588791),(1112,1657439569421631529),(1113,23892107372),(1114,3383607),(1116,4464575970687882510377),(1118,1612350796187099174),(1121,140201558532283),(1122,1148548761293119647),(1123,3481959),(1124,1711499812279394396),(1127,128657827389637),(1129,918837139931873428),(1131,1630371791967707210),(1133,1630365194897940522),(1134,1004423677545218199),(1136,136905304703000),(1137,1612347497383649359),(1140,1153039716066787487),(1141,210015244443679),(1142,127008023060630),(1146,1148547112495407279),(1147,3383679),(1149,4686017992406457630776),(1154,17114521750),(1156,3416445),(1157,118210252169369),(1158,1040453574143271062),(1159,1153061708514517182),(1161,1121509569195131030),(1162,963872587053187123),(1163,138552223965370),(1164,195721459277860),(1165,210015244378174),(1166,16711753897),(1167,563016481123033144),(1170,544992184458739750),(1171,25703686200),(1174,3449209),(1175,14765629641),(1176,140754200436937),(1177,3416421),(1179,572023680512278584),(1180,9150404808061968646292),(1182,14093884488296753127486),(1184,113262516822174),(1185,1153061707843297487),(1186,2924841),(1187,1148521271623344282),(1188,1612358493171146790),(1189,1612358493171146822),(1190,2916357),(1192,139650460467263),(1195,209464347910182),(1197,208915598811195),(1198,1612349146651091017),(1199,8707723493685574607012),(1201,17181909145),(1202,210015244501047),(1204,76776087821537072431087708),(1206,4686036005156035461182),(1207,27918278712),(1208,14094393464882962882615),(1210,118211393167510),(1211,70730646706404276883505207),(1213,1720444884227678255),(1216,132507057873052),(1217,1720571878760570959),(1218,208915598762076),(1219,1657386792527724585),(1221,13135225826743652696132),(1222,38387453335714659312222246),(1223,208915598762044),(1226,1396163717200535577),(1227,195721458982985),(1230,114852565035841494197010436),(1231,1396148323836420118),(1234,1612358492768493638),(1235,59379131236388),(1236,1720444884228071518),(1238,8892393620597372223599),(1239,1657386792662171689),(1241,1116976278525124663),(1246,27716632626),(1247,963880283903303738),(1248,14094393464882962882654),(1250,3449191),(1251,1080995317913796767),(1252,76171182041255400402968679),(1253,1612349146650828841),(1255,136904701182105),(1256,1121523315238314136),(1260,140754603065559),(1264,563016481458847800),(1265,1630372891680661578),(1268,855785096552456355),(1269,563016480049299512),(1270,563016481123303480),(1271,4686036005155968368732),(1272,4686036005156035477596),(1274,563012083210747952),(1280,15772172437),(1282,1144036913717919918),(1283,16980353196),(1285,14429970591),(1287,1892548),(1288,1139542662825345181),(1290,11585127268431583174682),(1291,1040435979876753577),(1292,1630397080936497259),(1293,122060220735683),(1294,1058450378654703779),(1295,1720444883825385566),(1297,140202632265839),(1298,8634112146777865838632),(1299,122060219670551),(1302,9372022453122037629098),(1303,12617810073),(1305,93700606277036640299704379),(1306,107605171330660042675683368),(1309,229254281846834),(1310,122060220588185),(1311,23891968036),(1313,1720444882952609823),(1318,14429184023),(1320,6198790603742216781847),(1322,16979927193),(1323,1135009372893061174),(1324,125736217911864370571698226),(1325,9150639029325103300719),(1326,563009331613106212),(1331,208915598368813),(1332,195721458720809),(1333,6369374852115496924540640952549399),(1334,873803341943267476),(1336,14094366414690983952478),(1337,1135017067461705849),(1338,14094393462680718401630),(1342,100616321048724),(1344,13624737989),(1345,14765613256),(1346,1612349146650714147),(1347,767592345487607844760214749240),(1348,11584834534455803854867),(1349,77380144857966264375173321),(1350,9298199466722817179734),(1352,1720444884228071486),(1354,2072724),(1356,8633932013241286017178),(1360,14094366441079263076446),(1361,121509458256066),(1363,563009331009085466),(1365,14832074842),(1366,2072817),(1367,97024229961765039815188530),(1368,1802309),(1369,136353803739161),(1372,16980213949),(1374,14094393464879741657182),(1375,100065961246871),(1379,8707921652069246017699),(1380,1513254010252492869),(1381,136901949841574),(1382,8486493184035338502296),(1383,28253716548),(1384,25569361988),(1386,1085495067035615368),(1387,3025531771256398299158),(1393,25569148978),(1396,1720444882751512631),(1397,11806479219253901189161),(1401,1085495067035598984),(1403,14094366441083222614110),(1406,118209782268057),(1407,563012082740985903),(1408,8560118013149324796040),(1409,93701049016916508178088039),(1412,136904701305001),(1413,1148547110146531482),(1414,1144045709810909342),(1417,878301993499820183),(1418,16712081639),(1419,140203773485214),(1420,140754603065551),(1421,13577312604388932247600),(1423,140754602672302),(1426,131954214576300),(1427,9372081028507381710934),(1428,594281041112291349212685435016),(1429,1153061708514386127),(1430,1720444882751512638),(1431,1153061708312830135),(1433,1720444883825385534),(1434,77379738957519255370219672),(1435,1148536114761744543),(1436,1720444882751307807),(1438,14093884491596361850967),(1440,25502392365),(1441,16980582619),(1442,16712081577),(1443,968378385838825631),(1445,1121499672852316308),(1446,17114833084),(1448,1148520721666203814),(1449,16980517100),(1450,131954080358574),(1451,136353804779672),(1452,1720444884026613847),(1453,157),(1454,13691846853),(1455,1080981568514629744),(1457,544997684500004920),(1458,23891640325),(1460,1153054010657964233),(1462,878306942912757911),(1463,208915598516284),(1465,3137883),(1466,16711622793),(1467,16711999657),(1468,1067465274155147428),(1469,13691756731),(1470,112162736898212),(1471,1630365194897940554),(1472,139100973129898),(1473,72846303932862655343345815),(1474,1802393),(1475,210015244656687),(1476,4612100383681993441312),(1477,11437553315291949621286),(1478,1044962121103253699),(1482,120960038019220),(1483,17114734799),(1488,842274297670394025),(1490,93701123002053386583736446),(1491,4612194985665668538409),(1492,1080966173539803194),(1494,563009333223899186),(1495,70730646913600100204798038),(1496,572025878461775931),(1497,572025879401316411),(1498,1139531665494220948),(1499,13208868674099338895463),(1500,572025879535648827),(1501,1630397080735154283),(1503,837753101695393850),(1506,25233924151),(1509,1085489570752569504),(1511,14430101705),(1512,1121525515268055208),(1513,14094366441082954178654),(1514,963877533245440151),(1515,64685132308770366667554967),(1517,1810604),(1520,8191322742713088147605),(1521,130304477339796),(1522,1135028614817333413),(1523,16712081609),(1524,15906480276),(1525,130304745775252),(1526,9371792768990950310058),(1527,140203907539134),(1528,544996034964029478),(1531,1085494517682479270),(1533,139651869827258),(1535,139099832082580),(1536,17114833132),(1537,1053925883809447993),(1539,103366442426531),(1541,572015983461122086),(1542,16980582569),(1543,100065759666233),(1544,136902688039081),(1546,1040432681274646678),(1547,16712081591),(1548,1148548761762881719),(1549,102815747006615),(1550,1409172),(1552,104465886994601),(1554,127005875314838),(1555,13154746516),(1556,103914654646424),(1558,3137899),(1560,127006345191593),(1563,100616656683156),(1564,13135216819544397938756),(1565,76775645036626709998149700),(1568,127008023060663),(1570,140204713033935),(1571,17248805060),(1572,103366442459305),(1573,1802435),(1574,229253677768739),(1581,4169459615997909983273),(1582,7896062248093947863195),(1584,1612358492499927119),(1585,11879686292),(1587,1693493109143355513),(1588,206720401080441),(1589,138554573144173),(1591,128108004597946),(1594,873799494055248023),(1595,9372081032906099441784),(1597,1117010368755073144),(1602,1135024767264325753),(1604,1711499815500619836),(1605,102265185853589),(1606,569517405213673166895515369621),(1608,9372081028507381481530),(1610,1144046255204180077),(1611,74962256307206961366515768),(1613,9298212981914779746415),(1615,67103315912818014496735383),(1616,8191322743263917785246),(1617,1657386792662163497),(1618,9445881516151193452734),(1620,837753101695508538),(1621,963872585040207930),(1622,623994323982904510295191683175),(1624,886441239089080152942978261116),(1625,6369414459848786694579663816376346),(1626,572015983460925502),(1627,1135035763588440154),(1629,103366375317668),(1631,1035930177400258623),(1635,1135009369202589759),(1638,463915845555773481),(1641,9297996782744386895935),(1646,113811936993429),(1648,1144050657008746559),(1650,1693489815038001258),(1651,195724143591492),(1652,1153043564357468312),(1653,13577312604388932247593),(1654,8633923006041897058458),(1656,1794244),(1659,927846539149631651),(1660,1612349146651091011),(1661,14094393464882962882622),(1665,210568825774187),(1666,92369178271801),(1667,9298226468528164511908),(1669,10805797016),(1670,2072733),(1672,72846340749794557503545480),(1678,72541747854912396427321399),(1679,1153043565162750104),(1682,127008492937423),(1683,4685968450062046019646),(1684,572019282264277054),(1685,846779545894019226),(1692,136901748433065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec039834f13d5 0x15c0ee853109be 0x53441f40098aa6 0x19e0158871050e) (w 0x1a6015821110e1 0x1d400481dd1459 0x17f40338069059e 0xac438828704d2)) (q (w 0x1cc449989968013 0x213c3bb865d0bae 0xac43882870002 0x16e2033c00903ce) (w 0x1cc429e890916de 0xa1c3bb85d700ff 0x79c015887105fe 0x179a004c0670012))) (q (q (w 0x1fc4848649009a 0x1a4033c7310e76 0x21c417f82870eee 0x339c13240698056) (w 0xefc1e68059014a 0xb3c3bb85e30cba 0xd041f1407f85b6 0x138420b800b0766)) (q (w 0x10a45ed80a500b2 0x1fc2f2853300ea 0x1cc4484893300d2 0x21bc0048bdb081a) (w 0x260158871050e 0x21bc0048aad10e5 0xb2468688728013 0x4241bf40698012)))) (q (q (q (w 0x2854126891b026e 0x20fc1df8329064e 0xa543598733059e 0x2a4443680690aaa) (w 0x1ab447b88b50c92 0x1cbc39d88731556 0x242eb82c90e62 0x21c43bb828705fe)) (q (w 0x85c28740098056 0x192419483270262 0x23dc3c187d90e76 0x1a617c85d70e5e) (w 0xb3c03fc2850961 0x2441683fb00d2 0x4427802b10e2 0x21c4172807e80d3))) (q (q (w 0x20b4000884f0056 0x1a441f88730012 0xac03f88708207 0x44278009105a) (w 0x1fe20480588013 0xfc42dc810708da 0x1cc448485e91682 0x175c3bb8009059e)) (q (w 0xac438810307f6 0x20fc00482e109c2 0x26081807500d2 0x213c00482e90a0d) (w 0x601588710002 0x19c65b82f11949 0x20fc16a8689010e 0x175c39889090002))))) (q (q (q (q (w 0x21d431280790eee 0x21c443983fb0012 0x1a52000caad0056 0x15044f085e705b6) (w 0x21d43bb818d10e6 0x24cc01588710012 0x21bc20687311212 0x17ca015c3fb0002)) (q (w 0x184439875f0c3e 0x4437802b107e 0x6004887500f2 0x4b2004c41919d1) (w 0x464006402b864a 0xff430d82ca80c3 0x138426f852f07fe 0x1a650d823880cf))) (q (q (w 0x27c4a3814504f5 0x3ca03ac2990626 0xc8c336831703d2 0xf1203cc2f90c6e) (w 0xe0cb81690006 0xaa204fc56f046d 0x2242079c3a90746 0x7c423410380a2)) (q (w 0x244c11282888213 0x2f3c003830f1596 0x4a660b841100ee 0x1dc41238bd10ca9) (w 0x42ea844310be 0x14419885ad0252 0x137c1e4412d8a82 0x2a8447b86228263)))) (q (q (q (w 0x45c69c8bdb0262 0xcc42a0812d1612 0x3ea08bc12900a2 0x2c245a288550216) (w 0x270207dc0511822 0x4545e888811a06 0x3ec028829b182e 0x110c09485e1022e)) (q (w 0x1784094811701f6 0x42e15f809281f7 0x23208bc4df0f1d 0xdea07dc01301f6) (w 0x32ea094c0530232 0x5b407d412d9166 0x177c286846a827b 0xa6c07d8b43027a))) (q (q (w 0x4f423a8080827b 0xf44216408181f6 0x14bc1658b7b07a6 0x4f658b8b0c81f7) (w 0xb2c2988be916f5 0x77415e8b4a82c7 0x52c07d813d02c6 0x2042708a010126)) (q (w 0xf4c21640fb89be 0x1620b1c3bb067e 0x58c2988be917d6 0x3d40a3813d057e) (w 0x137c27080ff011e 0x3d604080fb0582 0x20407a801301b5 0x3d40ef805881eb)))))) (q (q (q (q (q (w 0x3ee07a84290236 0x3ec1f083d30a61 0x23c16640fb8852 0x3d427080fb09be) (w 0x46e047842881f7 0x19d407d81dd17b5 0x1afa07dc4e109be 0x14b407d416387c2)) (q (w 0x137c08d40fb81ea 0x2f6a08dc4e101f6 0x137c047811b03be 0x3d607a84e101f6) (w 0x1da07dc1d70919 0x334213411b962a 0x2645bb89cf006e 0x4c0288b1501ea))) (q (q (w 0x26bc43140cd8102 0x2645bb811b102e 0x218a08dcb1501ea 0x35c43088170fc6) (w 0x1d5438d811b13a2 0x273c07a8499019a 0x14458a808116ee 0x10a2066c4510026)) (q (w 0x46e23680d78c4e 0x2c5404c80cd13e2 0x14407a801b0022 0x4406e837d0026) (w 0x1da00dc0f50036 0x30340098b45007e 0x374102403f8036 0x54009808d00a2)))) (q (q (q (w 0x26600d80f50102 0x1442af813f0c01 0x37400d80810c42 0x26420a801101ea) (w 0x44c0b2863e819b 0x179c5a0852109d6 0x1bdc484870b0692 0x1d4c3a883c3084a)) (q (w 0x1804693876308da 0xbfc3f7897712da 0x1884028803f002a 0x3d406e801b0102) (w 0x33404c84150022 0x9d45268a70819b 0x85414186a30ea2 0x542bd81910dd2))) (q (q (w 0x105400880dd0102 0x14400d80cd144a 0xfc07a80990c42 0x43c09780fa827f) (w 0x139c27281af0656 0x282c161805881f7 0x2f8455f8357026a 0x10945c280a5191a)) (q (w 0x1d242f2846d0852 0x29c13a80fb0df2 0x94424a8441087e 0x29640c4808517a6) (w 0x85435186b90ea2 0x1054342801101ba 0x21dc2bf85810abe 0x20400a813f0506))))) (q (q (q (q (w 0x14400d80cd144a 0xfc07a80990c42 0x258c2be88148023 0x18b45a280511262) (w 0x217c07a80810026 0x206a01fc0110036 0xbfc47b87e30c46 0x4c046805112e2)) (q (w 0x21e429a8081002a 0x3d400d8877007e 0x23468e8050807f 0x258c01740cd8026) (w 0xbfc5d7835f196a 0x2d145f38051102a 0x20400a80130c5a 0xfc008801b01ea))) (q (q (w 0x5bc0fe40118132 0x10940508acc8037 0x1a2400f402f8852 0xbc484846d0022) (w 0x9a4126830514b2 0x7c046801300a2 0x17745f38b150022 0x1c0c4ad402f8c5a)) (q (w 0xfe36787f9080a 0x13245578aeb0ee1 0x2dd4046801300a2 0x7c14d8015049a) (w 0xfc09040818022 0x7c04680510102 0xa6c4a88015054e 0x1e201fc0130022)))) (q (q (q (w 0x23ac59683cf0222 0x21c46487270652 0x242435686bb0ea6 0x218c07386a30d4a) (w 0x4c028801512a2 0x7c04682d50f02 0xf3c0f840798022 0x55404388c90b06)) (q (w 0xca40428909019a 0x13245578a5910f2 0x1e0440f82d500f2 0xa9c046805111c2) (w 0x934009895116ea 0x4400f829b002a 0x1e416a803e80f3 0xfe008801f011a))) (q (q (w 0xb5417c86cf0ee1 0xadc1b0863c80f3 0x5842c181d109e2 0xf409a81f10d22) (w 0x841e7846d02aa 0x21c46483290872 0x1924519898f1912 0x1a944e289090d5a)) (q (w 0xbe43a987510eb2 0xe6c3c088e105aa 0x1e440f88791146 0xfc3948011003e) (w 0x86046801300a2 0x11041b584e118e9 0x12546378115087e 0xbe40108cfb0c06))))))) (q (q (q (q (q (q (w 0x14401f87290bbe 0x7c04685e10026 0xa3c40f40218022 0x38c217403f91c2) (w 0xa140518be50412 0xa3c00a83d90756 0x1ca401f87710506 0x14400880210502)) (q (w 0x8604685e10026 0x146401d84430e89 0xee01082810bbe 0x33c201fc0210c29) (w 0x8433184750efe 0x15045d940798022 0x1b3c40b40818932 0xb5403c80010102))) (q (q (w 0x234009805105f2 0x8403b8011003e 0xf62010c03f0076 0x2474428844b036e) (w 0x4c028802116ee 0x2c9a01dc08d0bc2 0x4c5bb891d00ee 0x8401d808d0bc2)) (q (w 0x1ee45288a868043 0x7c00a824d04de 0xb540f8403b8022 0x1dcc4268801132e) (w 0x126424f8a67102e 0x246c24a8c6f0002 0x242435d87530f06 0xec35186a51266)))) (q (q (q (w 0xa9c00a8951005e 0x17744988281182e 0x2c543168b450bb6 0x23400980510042) (w 0x256a008c011003e 0x102c020401395c6 0x1d4c087832b1236 0xe5428f40158d76)) (q (w 0x74000401f8a42 0xbe0088ab28043 0x9fa01dc24d15ad 0x78201fc17319ee) (w 0x24c07c8007061e 0x314155403f807e 0xd040b881830472 0x44215826104ca))) (q (q (w 0x223438d8cea80a3 0x221c633855b0e6e 0x14cc43f8893104a 0x1dc4938af680ef) (w 0x12540298a0512be 0x3bc07480f280ef 0x443c288471106 0x206149880e80f3)) (q (w 0x119a042c5910c31 0x223c13d827f0502 0xb32046c0110ace 0x18660d82c500c2) (w 0x2a640f280530289 0x13ec2c88c1880a7 0xc4c13f8173030a 0x236046887c8133))))) (q (q (q (q (w 0x11f42718129001d 0x68c0ce8a9900fa 0xc4c00e827f0132 0x2a6402982348133) (w 0x223c0fc888280a7 0x5d403040a18022 0xc4c04c801d00a6 0x8b4114828880a7)) (q (w 0x1cc189801d165e 0xa6446e406180de 0x184263822516a2 0xc4c14482291832) (w 0x12bc029801d00e6 0x7414482291832 0x18602980730626 0xb342718119001d))) (q (q (w 0x36411281a9058a 0x14c037806104fe 0x4ca029c313003a 0x189458c40618c4a) (w 0x445ab40738b1a 0x303c4d988348133 0x125430840cd8022 0x38e48a88a081b3)) (q (w 0x112441d83e512dd 0x2e1404c40e381c6 0xca40f7802a81df 0x3a4186402b85aa) (w 0x17ac15a84130a9a 0x125c24d821f132e 0x1bfc37987410d5e 0x1b0c4de8673004a)))) (q (q (q (w 0x223c20e835f05aa 0xcc4328857108e 0x219a074c0110f0a 0x1d0434440f58426) (w 0x93422489bd10b2 0xa1c07140f9883a 0x3e607c80f481c7 0x3e441e841d01c5)) (q (w 0x3bc23680e9112a 0x38e4ec801d0002 0x334074c5110edd 0x20dc52b89eb04da) (w 0x3a440640ef8832 0x5341cb83691046 0x93420c84ef050e 0x1712077c4ef01de))) (q (q (w 0x13340ae85911302 0x3e620c862509ae 0x1cc449988b304cd 0x171415585330bae) (w 0x30a42c8811d0a9e 0x135c26687210286 0x4406684190c4a 0x3bc07cc46d01f2)) (q (w 0x276400e8001083a 0x1cc46181ff01c6 0x1634030862505e2 0x2da42a7859081df) (w 0x3d445c846d102e 0x2764077882b122a 0x230c0ff80e30832 0x18431282f100e6)))))) (q (q (q (q (q (w 0x3e407140ef8b1a 0x163431281ff00c2 0x3d617880731186 0xd8c409826b0541) (w 0xc342e385010a22 0x17942f685330a96 0x231c127825101ea 0x1cdc39789090d86)) (q (w 0xa1c5e2853d0e62 0x212441e8827083a 0x7400080ef0ed6 0x7fc071841913b2) (w 0x189417880731186 0x202a077c58d00c2 0x2f4351899501d2 0x2194423841d0d86))) (q (q (w 0x106407788350066 0x1cc46181ff01c6 0x18400e800109de 0xbc42c6862513b2) (w 0x11bc01540738022 0x1ae434f874108e2 0x26f4012803b06d2 0x1de417886c30ba6)) (q (w 0x276442f841d049a 0x21f416a801d0002 0x21ec41782871082 0x1634312806109b2) (w 0x189406c801100e6 0x7fa012c07d0b1a 0x94309402b8c4a 0x962c686250056)))) (q (q (q (w 0x9ec13081470f35 0x137c0628a010126 0xae270801d052e 0x18600584c10ce9) (w 0x1452039c0110a2d 0x4443d40bd8022 0x38e008880a81b3 0x215a074c01110c9)) (q (w 0x4444740ef8022 0x3e6008888881eb 0x220a07dc0111069 0x443c241118022) (w 0x4760088820822b 0xaaa090c0110c5d 0x4432541298022 0x4fe0088ce48267))) (q (q (w 0x325a0a1c01118f5 0x4430341458022 0x5b60088c7682bb 0x19820b7c01119c1) (w 0x440ea41718022 0x5d6008896882e7 0x183a014c0110051 0x4401941858022)) (q (w 0x62600883448067 0x194a0c6c0111271 0x4452d418f8022 0x1ac5928a168023) (w 0x2e0a035c1a3086a 0x142c60a806b1a22 0x65e05f8c1480d7 0x2ec0d1803500d5))))) (q (q (q (q (w 0x300c088406b806a 0x71e248892e8177 0x2c020cbc29d032d 0x165454541d5852e) (w 0x796285856a83c3 0x234a0f4c39d1941 0x5c31f41ef80ae 0x75e00c81d6802f)) (q (w 0x1d20fcc68b01e9 0x30ec081401d803a 0x78e02a81e280eb 0x3e2076c49b01d9) (w 0x10c02441018202 0x1262e8810c8087 0x2086c3b50001 0x12dc00041fd8772))) (q (q (w 0x8061db800083ff 0x2102c4750001 0x11e4000420b88ee 0x84623d8000841b) (w 0x2109c4a50001 0x12ac0004215894e 0x89625c8000843f 0x2114c3b10001)) (q (w 0x3fc00040fd81fa 0x8b6232800081ff 0x2117c4630001 0x1144082400188d2) (w 0x8d622883ba820b 0x32007c451001d 0x12b4692400d88a2 0x3b60aa80ec846f)))) (q (q (q (w 0x10a121c4dd0b49 0x9340244043808a 0x91e102822e8093 0x8ae57e822b1215) (w 0x1642b182ed00bd 0xa5c26c838f17c6 0x9942ac891684cb 0x31d4130830f071e)) (q (w 0x52c26d83f9000e 0x137413e827917ee 0x3ec141811c84cb 0x31c64f4267912e) (w 0x1894635426b8dce 0x305409d426d89b2 0x137426d8299016e 0x3740f08c848277))) (q (q (w 0x250c299817318d6 0x243c63541e1891e 0x78626c826d03c2 0x3e2136c61f06e1) (w 0x782137c1110a6a 0x2a4048426d84da 0x16846224091891e 0x2a60f0826d091e)) (q (w 0x1c30c80c70119 0x2caa046c6e7091e 0x123c5f741e18c4a 0x13840f441e183c2) (w 0x31ac046807103d3 0x3002038c0a903c2 0x2fc443c408d8a66 0x61c140854101f2)))))))) (q (q (q (q (q (q (q (w 0x182c59b80c704f6 0x31ac31a8567162e 0x13f40f4426d811a 0x1c40468c6b04da) (w 0x1c60f080a9011a 0x300463584af11e9 0x1c60f0853300e2 0x10a2046c2e50509)) (q (w 0x337411641e1841a 0x20f4c8cf077a 0x1092136c22f0516 0x4120f4c26d03d2) (w 0x7fc00341058292 0xcdc4d24149844a 0x12343698525078a 0x1bc00d805c83ff))) (q (q (w 0x1be1d0822e8037 0x9ba034c0690881 0x5ce299817316a6 0x48e1048123184d) (w 0x133a112c20d0d65 0x112c077426f842a 0x84402c427981c6 0x6d2144c20b0507)) (q (w 0x123c58f41b5891e 0xa2e3128b970a72 0x8561008215045d 0xc2c2c281950fcd) (w 0x137c27080fe832b 0x138426f84f68537 0xaa6603800a854f 0x6f40df85110071)))) (q (q (q (w 0xb4c5448184837f 0x45400f83a700f2 0x5cc29081cb0a3e 0x8ba00fc1090222) (w 0x55c1bf40798402 0x8060d380ca8397 0xaae008895d01b1 0x1aca15ac7870199)) (q (w 0x9b400084730062 0xc610684251502 0xf541aa8c47045d 0x8942fb82a900b2) (w 0x29410682e508e6 0xa3c018811c844b 0xa040f080a301c6 0x4fc32a8ca28063))) (q (q (w 0x138407c892d0e36 0x1e0c55687530eaa 0x234395811d0212 0x126404c81b70146) (w 0xad414084310062 0x82403640318206 0x1b6140826304c2 0x6f40a58223063d)) (q (w 0x11140ce808d84fa 0x27a209fc3550812 0x1092046c19d011a 0xa0455c825d027e) (w 0x28c071828f023a 0x1fa09fc2b500da 0x4fc12f86a102fe 0xa3c08e80a50502))))) (q (q (q (q (w 0xad403680a301c6 0x6f617586a0827f 0xaa4335801b001d 0x1c743a7825f052a) (w 0x6f4503813f05ca 0x38c01c828f023a 0xa0403680a50146 0x312c154413f856a)) (q (w 0x2a0f0c28104c2 0x974136808d0452 0x9f40cf81488447 0x2a041aa80c5045e) (w 0x2ae4111842d0d6e 0x295401c81e105ca 0x78610682b50502 0xe4414780bf01c5))) (q (q (w 0x4fc0f0811d0e5a 0xad4140803101d2 0x10bc1ef8c008063 0xa141048ab9140e) (w 0xa3c07183ab0146 0x674065413f856a 0x2940d5807e8197 0x264124806d017a)) (q (w 0x281c30e82810072 0xc409f811d037a 0x4fc08e81b7056a 0x2ed413040318062) (w 0x1b405280ac80db 0xad401881bd140e 0x281c5ca406d8502 0x28c14282091572)))) (q (q (q (w 0x47414780e30756 0xc615a803100da 0x1b601c80bd0389 0x78a09fc17f0811) (w 0x60c68241ab8c56 0x98412f80a500b2 0xad41408ab9050a 0x4fc68241c58062)) (q (w 0xad4140828504be 0x4fe24481c50062 0x1b40e0819f16a9 0x2ab45948039017a) (w 0x34140568039027e 0x15c14082b50062 0x122420081c500aa 0x1ffa018c787027e))) (q (q (w 0x5fc04640578526 0x146313805080db 0x1bdc244817307d1 0x2ab407c8a910ea6) (w 0x4fe08880fb05fe 0x10ba028c05111d9 0xf7c1ed87210146 0x2d3430f8a111572)) (q (w 0x40c30e84891802 0x137c262413f827e 0x7062708408833f 0x2a5405282951572) (w 0x4fe09f81c58912 0x1d4c08e86f70259 0x6c0078224825b 0x5fc13082a919da)))))) (q (q (q (q (q (w 0x2d3414b81bd1976 0x1c2c50c8b808037 0x328c3f1871705e2 0x3e4508801b023a) (w 0x2d3408186550222 0x1f643f1812c8037 0x44400d810905f2 0x40c32a80f902e6)) (q (w 0x1f8c08e401b969a 0x3004081808d05f2 0x97412c840902c6 0x42455c80f9152a) (w 0x3002046c03905ca 0x442096c61f0faa 0x4fc556801b011a 0x6c17582ed015a))) (q (q (w 0x12245c2813f155a 0x24c08284408037 0x1f04062836f007e 0xa5201fc4df1402) (w 0x28c5ca408d96b6 0x6e0e2801a8127 0x4162fd863b0849 0x4fe0a289270f05)) (q (w 0x51626784950406 0x9ba082c4890209 0x132c685800d081e 0x58e0ec8d2b00ba) (w 0x6f600d803103f5 0x8bc55f89750779 0x84c0f481631a56 0x122421281c700b2)))) (q (q (q (w 0x34ac02e800c82c7 0xb9c67d400d83b2 0xd24101844712a2 0x6c0828489084a) (w 0x11020ecc4930062 0x81c118827700ee 0x6940e980510bf6 0x10443508bcf000e)) (q (w 0x90c0b1800d03b2 0x124c09a818104be 0x6c01885e10912 0x4140de81c700b2) (w 0x15842fd400d814a 0x10bc5ff8357155a 0x8b2028c489026a 0x14203bc001119e))) (q (q (w 0x142006c105001a 0x36082800d0146 0x116c210841f0b69 0x5f433e86c70d96) (w 0x32028c4e709ca 0x36244808d169a 0x2a52046c4910851 0x54419440a58c4e)) (q (w 0x12543ac84cf0c92 0xf5c03a813f19f6 0xc405284250692 0x2ae424882cf0036) (w 0x6ac00682e512a2 0x70203ac00d1572 0x3403a8ab90922 0x1244176812c80eb))))) (q (q (q (q (w 0x1d400680a59572 0xca40aa81ca80eb 0x57c0a24105864e 0x1094208834907ae) (w 0xb9400d8031038a 0x2ae4248807505da 0x2ae40d58099001a 0xbb417580ad001a)) (q (w 0x6e00680a5001a 0x2ae400d80a30119 0x1dc216400d801a 0x84c541822e8037) (w 0x43414d80008063 0xd841d2833a80eb 0x236011845e80ef 0xdcc0d0839d1159))) (q (q (w 0x22c36983ac814b 0xca2045c5d9091a 0x8b2096c32b03e6 0x8b209fc0fd043e) (w 0x5bc30041459a16 0x8643d3800282a3 0x7fc34786d30d02 0x2312001c5f500c6)) (q (w 0x2c6c0884163938e 0x19c429041a182e6 0x8b407e8006834b 0x2bf203cc14900f2) (w 0x128a07ec22b0aee 0x147a0a4c45f0c72 0x15fc1d3893d185a 0x1ae14e806a8357)))) (q (q (q (w 0x84c20c8145099d 0x44c23084e6828b 0x7161c480f0837b 0x30e47680c30b2d) (w 0x2920e3c50315e5 0x10645c684dd0186 0x125454640a58a0a 0x30e00689a9167a)) (q (w 0xfbc15781390d35 0x278c4d48a910436 0x16b44428c39024a 0x10cc43341cb801a) (w 0x15e20e9c00d0c4a 0x23dc0ac830d05ba 0x2ce20ecc5d70e5e 0x260c1f8864505a2))) (q (q (w 0x15e20f0c90914ce 0x231c39881e105b2 0x175c39788f70e6e 0x179c0fb84e683c3) (w 0x2efc41d41e98a9a 0x1a6429489ea83e7 0x8741bc806305ba 0x2d409641f79306)) (q (w 0x7dc09783030a7a 0x24240f4873b0c92 0x87439883f11266 0x1cbc47b8737118e) (w 0x317458540b58bae 0x82c03a412d8626 0x7de2a6848480eb 0x302c3a882190495))))))) (q (q (q (q (q (q (w 0x3442441fb943e 0x80e006882283ff 0xbba103c00d0ab9 0x34433420d801a) (w 0x87e00688588437 0x21f2111c00d1125 0x344454225801a 0x8be006880c8453)) (q (w 0x20da07ac00d01e9 0x344424231801a 0x48600681208487 0x245a124c00d0f11) (w 0x34663424b801a 0x9760068cd284b3 0x31aa0aec00d02b9 0x3461c4263801a))) (q (q (w 0x9be0068cb084db 0x326a0b6c00d02d9 0x346834277801a 0xa560068cac84fb) (w 0x1bf214ec00d1605 0x3459342a9801a 0x5d60068174855f 0x272215ac00d1139)) (q (w 0x341ec42b7801a 0xafe00684a8857b 0x1b8a160c00d086d 0x345f242c3801a) (w 0x49600681248593 0x622166c00d0d2d 0x340fc4189801a 0xb460068a7283f3)))) (q (q (q (w 0x3242050c00d0141 0x1ec070400d801a 0x38626f823480f7 0x179428f846d00dd) (w 0x2d1a037c9090e16 0x2cb410d42d38622 0x5045f742d784b2 0x2620c800911d2)) (q (w 0x1a0a0c4a11485 0x2ce210ac13f042a 0x112410d42d98612 0xb9e3468cb285cb) (w 0xba625784111941 0x11c4186863d05cd 0x16b405a42e788de 0x34420876b1096))) (q (q (w 0x3f607e83aa801b 0x84c2088c8b0459 0xbb606e84e485d7 0xc9c1fa82170945) (w 0x1e0c29d87d905f2 0x2a02177c43105aa 0x1504123888d028a 0x23dc32482ef09ca)) (q (w 0x1cc4397873b1266 0xd245c282130bae 0x6b40068205084a 0x360d6800c85df) (w 0x11bc02683170c6d 0xbe4193832908e2 0x13616a8689010e 0xccc0b284570571))))) (q (q (q (q (w 0xd24274801704a6 0x11b4238846f084a 0x1ab40f482d50d12 0x1cc439789331212) (w 0x3417781ad0bae 0xae623683e8801b 0x1fa177c9e10a82 0x1fe0c1817f17b6)) (q (w 0x23ec19381e7047d 0xb3c12c820d0a76 0x2d6c03f81ad1976 0x7fc183873b0c92) (w 0x231c39788f71306 0x5220bfc5d70e6e 0x2e2c09b86c30326 0x5fc118824d0eca))) (q (q (w 0x23dc45a83071306 0x1cc439b872f118e 0x7fc12484310bae 0x3600682250446) (w 0x52610282eb0851 0xfc410e8a6903b1 0x1cdc46388411026 0x24cc4a6872f11ee)) (q (w 0x2424026817f8e62 0x1cec324872f11ee 0x175c3988933129a 0x14c2026c149001a) (w 0xd5c5e781db046a 0x2c227885b015a 0x1b0c12a8631065e 0xd2427481790c72)))) (q (q (q (w 0x163c21484250636 0x11b4238846f0a66 0x22340a68087029e 0x209440782ef14d2) (w 0x3f40a4804d1096 0x25344848b5b0822 0x342eb87311266 0x91c0258a80809b)) (q (w 0x814212834905da 0x28520c1c76d092a 0x20bc08f82d508a6 0x1db40c1817f03c2) (w 0x1cbc47b86ad1212 0x175c3988933129a 0x1345d2804d001a 0x342eb872f116a))) (q (q (w 0x47e227821e809b 0x954163832f0f1d 0x13d40c586390d86 0x9dc21f844106b6) (w 0x117c3c187d9092a 0x23dc10e898305b2 0x1cc439b872f118e 0x89411182490bae)) (q (w 0x52610181ff0292 0x8c412e824d1171 0x7fc11182030292 0x36006804d044a) (w 0x32a2026c65d0bcd 0xb744f5846d170a 0x3441e88eb06f2 0x24cc48481e9129a)))))) (q (q (q (q (q (w 0x23dc39b88c70e62 0x19420a4c5d70e5e 0x5fe16a82f90a76 0xde40c1c2f90a79) (w 0x5240f0817f0282 0x7a44a6873b0c92 0x87439889331212 0x1cbc47b8737118e)) (q (w 0x152c2dc41418bae 0x23dc5338087165a 0x1cc439781831212 0x32fc42f85d7029a) (w 0x340a087791082 0x10bc3848a7c8283 0x203c0db80a3174a 0x14020a4c869089a))) (q (q (w 0x340a4417f84aa 0x53439788b508da 0x175c39889331096 0x7f41e441418282) (w 0x125413b8205048e 0x23dc3c187d905ae 0x7fc11185d70e5e 0x13a006c00d0282)) (q (w 0x15d45c2404f85ee 0x16442ba8b688283 0x52631284190a9e 0xdd458981b500f5) (w 0x10fc3e88b350296 0x1ee31284af120a 0x52403d8087137d 0x1cc439b8909118e)))) (q (q (q (w 0x3401280dd0282 0x1b542e2407b8bae 0x2e140fa8c1d0fa2 0x50620c80a30c4a) (w 0x263c0bb82cf0265 0x24cc06e884309ce 0x1ec06e80871212 0x242400680250516)) (q (w 0x170c20d407b8e62 0x18942578899087e 0x1ec2eb41498516 0x12bc312800880f7) (w 0x1ec48f88408013 0x1ee006802501ba 0x1e7c13880ab0549 0xf0406f40ab849a))) (q (q (w 0x106428880350a9e 0x86a01ac2a30c4a 0xd410f84490292 0x86a01ac07b001a) (w 0x53611780df889a 0xd40a6800905a1 0x52201ac07b001a 0x1074463821b0282)) (q (w 0x8c414e8ccd0d4e 0x340ff80210516 0x1ec11280350406 0x8bc00480de806b) (w 0xd4117800d023e 0x1c45af400980f6 0x5a01ac845010e 0xc8448c81e90e1e))))) (q (q (q (q (w 0x1ee4a688411752 0x1ea0a0c2970195 0x2e1401a807b92b6 0x24cc39b88c70e36) (w 0x34010847108de 0x11b409a81610702 0x175c39889091192 0x11b45c241498012)) (q (w 0x20ca0c1c8c9029b 0x39e42280e70672 0x5840a4818300f6 0x231c38d8381026a) (w 0x24cc39788b50e6e 0x2324238846f08da 0x242eb87311212 0x3203dc00d0042))) (q (q (w 0x175c3988909006a 0x256c0f940358012 0x23242368b85006a 0x242eb87311212) (w 0x2ac4319403580f6 0xd45c280e70a82 0x242445a88c908da 0x342eb87310e5e)) (q (w 0xd640c440098012 0x2414063842516b6 0x1ee0db815c806b 0x2e1421f833d1545) (w 0x48a063c4af1132 0x92c49984e90692 0xeac142873102ee 0x1ee004807b0bae)))) (q (q (q (w 0x267c511848f0461 0x1cbc46388b509e2 0x29c1ad853f0e6e 0x12bc48284bf087e) (w 0x8bc0ff8225001a 0x8bc08f800900f6 0xd0a006c00900f6 0x29e1b185d9058e)) (q (w 0x1ec117800d01bd 0xa6427940098012 0x4a4396400d8146 0x36035800c80f7) (w 0x1ae0d1829704c9 0x318c36a84f90b91 0x2b5404d8bdb0846 0x140c0068037038e))) (q (q (w 0x35a006c06b0832 0x2f6c04d40e7840a 0x2f6c04980588247 0x52626c80088127) (w 0x30dc02f82c90801 0x15045af405f8c4e 0x250404b8a6c82bb 0x25e4858afd034e)) (q (w 0xb9a0c1c54116c9 0x11c4237830d02fe 0x62626d806082ff 0x1cc449982b913d9) (w 0x3740d3c5d70317 0x39c00441498292 0x2e4064818c81cf 0x86a05cc627014a))))))))) (q (q (q (q (q (q (q (q (w 0x8c412680b9019e 0x9640ff8009001a 0x3607381490446 0x2e14064c44f045d) (w 0x52410f8149040a 0x10fc1bb80d2819f 0x125400480cf05ae 0x175c39788f70f06)) (q (w 0x5240ff8223001a 0x24cc26c81ca801b 0x1c2c111872f11ee 0x2411485d70e62) (w 0x90a067c149001a 0x23dc11180c309b2 0x3411485d70e5e 0x30e00480cf0292))) (q (q (w 0x136c01c806d0189 0x1b614b8c25032e 0x80c117823d0331 0x1e0c24a806d147a) (w 0xb64031868105ae 0x13bc13480cf071a 0x25ec39b86470012 0x87c2eb872f11ee)) (q (w 0x7fc00682290186 0x29aa061c1490446 0x5a40e881ed008a 0xaea013c24d004e) (w 0x1b0c22c863902d2 0x117c3378691004e 0x4dc48d83ed00c6 0x22bc3b28b8b0f72)))) (q (q (q (w 0x30c118825d049a 0x1ab447b88b512f6 0x9242eb87310e5e 0x34114822303fe) (w 0x79402d400d8292 0x1b745648b62804f 0xbdc17a83f70b12 0xa14117404587d6)) (q (w 0xc9c167821b089a 0xaa411e8987008a 0x192404a80270452 0x175c39b873b0e36) (w 0x13bc1c081e50406 0x322013c0a90bfa 0xb9410f80911216 0x1ea013c027043e))) (q (q (w 0x107410d865b0182 0x11645085930042 0x11410f844903a5 0x340138231049a) (w 0x1160a481ff0012 0x16e00480950019 0x16c10d841d0d85 0x9c118824d0042)) (q (w 0x175c39881ff0012 0x9b2006c00d0292 0x87c0fc834909b2 0x175c39889330012) (w 0x260a4800d008a 0x352006c2910405 0x83412281bf033a 0x10445ad807f04be))))) (q (q (q (q (w 0x9140df4027836e 0x4d4056807f033a 0x16e04c804596b6 0x6dc022407b836e) (w 0x2461498804808b 0x17a40c3856712ad 0x91416781bf0b92 0x2b4236825f04fa)) (q (w 0x1ec03f85110832 0x9c0db809916b6 0x6dc04880090502 0x6dc11740a98012) (w 0x2a600480a90526 0xa141d582091839 0x30e68280c18146 0x8c2054c0090152))) (q (q (w 0x6dc44b40c5850e 0x2405480c9819a 0x1b6035806c8153 0x281405f890d012d) (w 0x34143e2822b17f6 0x2a4004828100da 0xa7c09d8bd680db 0x30c46128bfb0296)) (q (w 0x1b4061850500d6 0x2406480090152 0x17c14982bc80db 0x240db80cd00da) (w 0xa141648b8480bf 0x25e44b806d8756 0x17e004805f1a0a 0x2a6006829104e5)))) (q (q (q (w 0x25e0db80970011 0x27a4610826b04f5 0x173a05fc4bf091e 0x78c03f80ad16f2) (w 0x17c5ad86250832 0x2404b80cd1a0a 0x30c01380988187 0x25c0668d050502)) (q (w 0xa4c11740c38012 0x142064c0970012 0x2eb419982550b32 0x1ac41498801083a) (w 0x6419786f70376 0x2c3a387490e82 0x30dc0f388c90f92 0x4d403f80ad08da))) (q (q (w 0x2d6c655815d16be 0x79405f80910196 0x17c0d680210702 0x341414080c90186) (w 0x660048097019a 0x97c26981a30121 0x1fc05d8bdb070a 0xd43fe880912b6)) (q (w 0x113c5ad80710056 0x6401c80570132 0xa0406480c300be 0x2404b80cd1a0a) (w 0x660c187808013 0x410a810d0d05 0x146c000c29b0512 0xd620b84ce8057)))))) (q (q (q (q (q (w 0x14ac0c080ff03dd 0x844105835300b2 0x17e0518b850856 0xb8c04940978012) (w 0x30e1d582850412 0x3c11a40c98012 0x17416580db02d6 0xb840ee82c517da)) (q (w 0x2f6c24584870cb2 0x1cc4484842908da 0x28c44b80090bae 0x1760db80c9012e) (w 0xd2427080dd14b9 0x8241678bdb085e 0xeac142872b02ee 0x6dc04bc2990146))) (q (q (w 0x32e1028b848193 0x2fb4030834702d5 0x1b5463181dd158e 0x11b45ed865905c2) (w 0x242400480a3170a 0x32444b85d70e62 0x1a202ec1b700ba 0x125405c826f09c2)) (q (w 0xad459686030436 0x88c004805f0186 0x1cbc47b8737118e 0x1740db800d0bae) (w 0x10a41ee889880bb 0x2202ec0a300ba 0x11fa02ec05d00fa 0x17e051842909b2)))) (q (q (q (w 0x8d2034c89713d9 0x4f41a9853100ce 0x7bc0ef8b5d028e 0xa140bd806904c6) (w 0x121c17086d50a56 0x10a42158c1d08da 0x2405181b70196 0xdb453a406780ba)) (q (w 0x28c39788f709c2 0x325424c80a90bae 0x1741318067055e 0xc6a054c0cb036e) (w 0x8c10b8221021e 0x13d41f983630b0e 0xf439a81910e22 0x218c080854d0a96))) (q (q (w 0x147440f88791066 0x24cc00c890904c6 0x231c45a86490a82 0x1cc439b872f0e76) (w 0x19c02e88970bae 0x2a42fe80cb036e 0x138426f80b68047 0x8c14c831304f6)) (q (w 0x17400482630152 0xb3c0e18a2e8047 0x1cc41a489090bce 0x225c23685d7085e) (w 0x8c04b806780d2 0x3a011c0a3036e 0x2dc093801d0232 0x12ec58b84e1010a))))) (q (q (q (q (w 0xa64029831304f6 0x17426c8262801f 0x6dc033401d8046 0x76064801d0146) (w 0x28c0db84e10e55 0x8e02e82630532 0x6dc0bb800d0de9 0x3600e80230756)) (q (w 0xab43d1810f05bd 0x8a411e82490012 0x272a011c01d00ba 0x23439a4067856e) (w 0x13d410d857306c6 0x8940c880671396 0xbc417d82fd09b2 0x98c2a185450046))) (q (q (w 0x1cc411882290492 0x1cbc45a8737118e 0x3142eb873b0c92 0x6dc101805d001a) (w 0x4bc2514067803a 0xad45c389650656 0x1a611880210446 0x88c15a8b870029)) (q (w 0x13941e38022802b 0x186417880238e4a 0x10c40348015095e 0x8a411e80c501a2) (w 0xcaa00ac01d00ba 0x2e1c475810f0082 0x29a020c223056a 0x13d40bc82fd04a2)))) (q (q (q (w 0x64427380230e6a 0x22d446382310492 0x159c1f580150436 0x1cdc38d89870552) (w 0x6dc10180670452 0x1cbc47b873b0c92 0x175c49687311266 0x74006805d018a)) (q (w 0x125402489bc8047 0xbf430c858908be 0x17f42b382f105f6 0xf1c0e240498042) (w 0x28bc0bb81530372 0x1e8c167810f0c8e 0x8420e80230092 0x159c00a821b0082))) (q (q (w 0x23dc11e892d1266 0xaa44c383eb01a2 0x1b0439b871b00ce 0x924118872f0e62) (w 0x3142eb873b0c92 0x8a40db8203001a 0x22006c05d003a 0x280408540158056)) (q (w 0x45c26f82a704f6 0x67a00ec29709c2 0x307403f825f04b6 0x702011c9eb059e) (w 0x15401180dd08da 0x2406e851b0366 0xae5ed80448047 0x34004801d0199))))))) (q (q (q (q (q (q (w 0x112401580568083 0x10406682931002 0x2428d80230502 0x2d2011c0dd001a) (w 0x6b4004801d051a 0x32545af8781001a 0x374006802310f2 0xae55f81ee8047)) (q (w 0x137c5008c1d120a 0x2400680710083 0x34011802516be 0x62a011c54101ba) (w 0x7402acc69019a 0x8c00ec00d0012 0x2441b3838280af 0x340d380810176))) (q (q (w 0x3402b8055052e 0x58c5f040578046 0x11b4257807d0852 0x2402980cd13da) (w 0x8c02b801d001a 0x15e5ed807a803b 0x17615e844d055d 0x2414b847300ad)) (q (w 0x3402a4057803a 0x19c02b805c80cf 0x15e00e8023001a 0x9ec042802d162d) (w 0x1384189812d09be 0x8c0048067052e 0x1822016c057003a 0x5944de841d08aa)))) (q (q (q (w 0x139c0f4801702ce 0x2424385847108de 0x27b4398872f1266 0x14c02ec0cd18d2) (w 0x6b40068009005a 0x15c010801d0046 0x1e40ee8282803b 0xa6c5bd82270596)) (q (w 0xb3c153402380ea 0x340948d0513d6 0x137c030402d803a 0x4c201fc4e1007e) (w 0x2d6c01f802d08da 0x67a011c0090046 0xa6c5bd82cb02f6 0x12c04c402d80ea))) (q (q (w 0x8c236800d00af 0x1a6006809880cf 0x16f40478177147d 0xb2c26f84e1054e) (w 0x1a40258bdb03ba 0x24cc03389eb059e 0x3468285d70e62 0x8e0048023003a)) (q (w 0x10a4268813f0dd5 0xc60a2803080cf 0x34034cd05034d 0x8c06e801d00e3) (w 0x2400a802c803b 0x8e26c801c802b 0x1ac06680b313d9 0x37400e80f7001a))))) (q (q (q (q (w 0x3fc00d40758046 0x6e26e862709b6 0x374006807500d1 0x82c5bd40698046) (w 0x1d614b801b0f22 0x2af424a8d1f0459 0x37406689ed08da 0x34634872f11ee)) (q (w 0xb6c1e685b880f3 0x24cc00c80791316 0x27b436687310226 0x1d409080cd18d2) (w 0x1a406e800d0012 0x15d200cc01d0046 0x74006801b1a0a 0x8c00c800901ba))) (q (q (w 0xb4c11b80068033 0x24034c2971742 0x3740068055003a 0xb8c03f40558046) (w 0x2f540058c3704c2 0x309461881410622 0x1740068009052e 0x7400681ad00aa)) (q (w 0x6600c802301ba 0x1c202ac11b13d9 0x6600c802301ba 0x14c00680cd00a9) (w 0x7400c84d901ba 0x2f6c09840198012 0x8e004801d8a36 0xa8424a8a271249)))) (q (q (q (w 0x8c415a89650322 0xa4c1118b5b007e 0x80c06f800d045e 0x175c39788f70046) (w 0x3411782250526 0x136400a8019004a 0x2ccc09c8002802b 0x23dc10e82cd1306)) (q (w 0x1cbc499870b118e 0x24dc5f887310e6e 0x9dc14987cd0bae 0x2415680210446) (w 0x54121800d045e 0xb32001c019044a 0x1264463821b0562 0x175c49b8737092a))) (q (q (w 0x8bc149822304ee 0xc03e800d0032 0xad2001c0150012 0x90200ac2f11862) (w 0x1c5ed81a9061e 0x2420880d70b2e 0x2e408f4007846e 0x341178003000e)) (q (w 0x6411780df0032 0x45c13f4003801a 0x241028066800f 0x1c10d8499001a) (w 0x12543478219024a 0xad42fa81870086 0x252c4a485ff05e2 0xb040908b8711f6)))))) (q (q (q (q (q (w 0x24cc00482ad0446 0x231c38d87310e16 0x175c39788f70e6e 0x8a4006822f0526) (w 0x2740204007844a 0x8bc06f8009001a 0x640018007001a 0x86433c817c8047)) (q (w 0x236c27382310326 0xafc029823b117a 0x6b4011824304c6 0x1c2c4998009055a) (w 0x1cdc463871b0e62 0x3411782930bae 0xc00382250452 0x14c14a40418032))) (q (q (w 0x1c020802304c6 0xc00c8009044a 0xaa2004c4d9000f 0x98c1618a91002a) (w 0x1c6c11180090486 0x175c39788f70e6e 0x8a4006822f0526 0xe00380190006)) (q (w 0xc06f809501ed 0x64006822f000e 0xa6c24080008007 0x3d2000c00105c2) (w 0xc08a40078006 0x44400889ee8013 0x3600180070206 0x40c0b980111771)))) (q (q (q (w 0xc200ac003000e 0x12c04c8019840a 0x540db8023840a 0x9a018c0030212) (w 0x28ec0bf4027852e 0x26343a881930d5a 0x17242b38175075e 0x144405681e7048a)) (q (w 0x42417c82d50832 0x1c01980fb0206 0x2aa020c0030012 0x1d4c210841f0d4a) (w 0xbe43b6802906ba 0x36407d81030212 0x2e22021c0030012 0x12340fb847102ae))) (q (q (w 0x10c18e849f093a 0x33402080ef032a 0x260401380fb0066 0xbe416a80d916b6) (w 0x6dc071851d0206 0x1c0188109002a 0x16a013c0030012 0x2ec4014846d052e)) (q (w 0x9c074841d0932 0x42408181b70062 0x2852013c0070006 0x160c35686bb0256) (w 0x5c43f786a30d4a 0xbe416a80fb04ce 0xc06c811d0736 0x40c06880c1000e))))) (q (q (q (q (w 0xa600180270212 0x7c431c807702fd 0x1924274804f02f2 0x1d5c3ac86f70d5a) (w 0xd240ac87530ea2 0x11bc212830d0636 0xbe416a846d08e2 0x1c147839b1146)) (q (w 0x6bc27a40318012 0x7dc1ad832709ce 0x123437b89c50c92 0x1d1c3a58157087e) (w 0x2e242c18495093e 0xc40ba8bb10d12 0x42417c82d50032 0xa3c081839b0a3a))) (q (q (w 0xc003800901c6 0x1c56880868033 0x42400c80148063 0xa406c8027023a) (w 0x8c00a40198006 0x5600180290212 0x3b418b8c610919 0x1d642a58471138a)) (q (w 0x2cb45d98bb10ea6 0x6407480150932 0x228c1cd802901c6 0x42417c8027023a) (w 0x1c00480d90206 0x1bc3a840158006 0x4440b980111666 0x1c06c82130002)))) (q (q (q (w 0x36c07040198006 0x4416280238a62 0x14ac3f7817b0ace 0x121c07d82e10daa) (w 0x28c5c280fd183a 0x47408180d90196 0x9e00a81b70006 0x1bfc3a88547143d)) (q (w 0x44181830100de 0x400c811102e6 0x5406c81030426 0x6600380030862) (w 0x57c5ed839d0069 0x10442398ba116fa 0xa65ad807f052e 0x31341288b4101e5))) (q (q (w 0x11c422a86731212 0x349c01ac7530ea2 0x5cc0088b3312da 0x3ec0b7801d0222) (w 0x5406c81030052 0x1c0048019004e 0x12740fd401d8006 0xc5c186848d0d1a)) (q (w 0x1c004847108de 0x12544e28bb68053 0x36432c800d0e8e 0xc00381110206) (w 0x127c34681fa8083 0x11c42378029061a 0x4440b980110082 0xab406c8103007e)))))))) (q (q (q (q (q (w 0xa600180070012 0x4427085230319 0x2d6c01480fb0fde 0x228c00c8027002a) (w 0x36400e811d0736 0x6600380030206 0x3bc4ae83670dfd 0xc0038297008a)) (q (w 0x24245a0804c803b 0x25b469387510786 0x4400e816f02a2 0x4102811102e6) (w 0x3a400a80d90206 0xc00380090032 0x271447180628003 0x287c0fd87530d22))) (q (q (w 0xaac5e580ee803b 0x1bc11686ff1a16 0x81400881730222 0x32013c0070006) (w 0x1d4c0ad86f7037a 0x9c24a8a1f003a 0xa3c08881730022 0x47401688a30736)) (q (w 0x40c06580e30002 0x6407482ad01b2 0x1c0018009002a 0x6dc5ed80568003) (w 0xa14011400d8a36 0xb8436a81dd03be 0x28c5c28bdb090e 0x11745b98b2c803b)))) (q (q (q (w 0xb2c16280e505e2 0x11b45ed82e103ba 0x10742b3801d00ae 0xc07481030932) (w 0x38c0aa8656803b 0x30c07580b10606 0x318407782570116 0x25745428cf909e2)) (q (w 0x3ec4e286730d82 0x1fbc3a987510eae 0x4741cd801d16b2 0x1074156851d001a) (w 0xc07481030932 0x1a440fd400d8012 0x1d444848b41007a 0x4440b98011143e))) (q (q (w 0x5415680d9001a 0x3a408180010932 0xc00380090032 0x363868bba8003) (w 0x2008c297017d 0x5342f540158806 0x63c084874105aa 0x940b9828b00fa)) (q (w 0x8400a80e9083a 0x6600180070002 0x200ec28b0001 0x2bc01d810900fa) (w 0x38c00e80fb019a 0x54074841d0032 0x600180010042 0xd243a38173159d))))) (q (q (q (q (w 0x444c805f09b2 0x3da00ac0070006 0x283a00cc001014a 0x13640b980310692) (w 0x7600180010212 0x84407f81ef00b1 0x6c31384db0416 0x400dc4d909ba)) (q (w 0x1b544d6401d803a 0x2f6c21189ef18c6 0x44424c809b08da 0x136401b80e9073e) (w 0x140c0358c410832 0x7408180150002 0x2011c003000e 0x622011c02301ee))) (q (q (w 0x9601180010172 0x11b4128824f0715 0x1b0409a80830876 0x26401786a50dc2) (w 0x2bc57487530ea2 0x940748499083a 0x54071800109de 0x8c07d801d0206)) (q (w 0x1bea012c0030012 0xd2c1ad84e50676 0x12540c2843f0752 0x102c2e882510b02) (w 0x1d4452c815112ca 0x4440b981ab06ce 0x6426c80ef0252 0x7408180010172)))) (q (q (q (w 0x5bc00a80cd01f6 0xc01281610046 0x235c0884019800e 0x1427f85670b16) (w 0x10ec128818706b6 0x1c2c281808304ea 0x26401786a50dc2 0x2bc57487530ea2)) (q (w 0x640748499083a 0x3340b7802502c2 0x40c00e802301f6 0x54071800109de) (w 0x1600480070006 0x2db403040198516 0x3a404a89050fbe 0x42401982f30cca))) (q (w 0x5407180cd00fa 0x1400085930042 0x1374001801901f6 0x2b8c0a740018002) (w 0xc00381090066 0xb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,241),(1,121),(2,128655344189522),(3,124),(4,5),(5,13020446869),(6,1914123857259495531),(7,1148520721598849115),(8,1148536115969843369),(9,563012081331691570),(11,2804103279580172009500),(13,15503679578),(15,4036862314470587189362001745126859791847931934),(16,2089050),(21,6899902033817511321748),(24,7248314427),(25,102266796179507),(26,948299852972486364306440904708),(27,11275534473),(28,13423018121),(30,14943574136288721600516),(36,68628413627502116907169100485443903492),(40,484619581796967067313766070757430500016132),(41,140203437547703),(50,195721459228708),(52,1040449723973427369),(54,12483747993),(57,131957033582760),(63,11342749852),(68,11806479187917081387033),(73,110512462594201),(74,140203236450505),(76,14362935448),(78,140202162479287),(79,1657386792527945775),(80,1053908290884829226),(86,13490290844),(89,15503794269),(94,131957033582792),(99,140202162585753),(102,12215058489),(108,15436021862),(113,10201530392),(116,14362280022),(118,15975290243231277899801),(119,13422755912),(120,881445951957044213214049804316),(121,264946674236677399775751061508),(123,1892552),(124,16107110512),(125,12214796342),(129,17046683768),(130,6490650871194270698445886376321028),(132,12483231802),(136,15704457322),(142,11275272232),(145,15503794348),(152,1925340),(153,103366308200612),(154,14765596834),(157,15503646873),(160,963870936913961112),(161,117661167190136),(168,14094456486683531477102),(177,77077876491556761544122527),(182,139654084739192),(183,139650191523903),(190,1315075283132653602),(194,36270652577777240387076114),(205,13490208861),(207,15772123300),(208,13577857546541316497456),(210,4058770143805232791594),(219,1384601),(231,4036588706510639401915147547395314026906009604),(234,1044935730206630024),(235,14499451614501533876242),(242,1148544912062865577),(247,102815948292244),(256,8523359633541422145688),(259,16108069098),(284,968380583385440407),(285,1657386792662163501),(307,12215189561),(316,109961364308055),(372,1148536114761810082),(395,1769956437951479812),(400,13578415989046484197455),(422,37782916783066031587999818),(457,1783477685348655150),(469,12282265753),(569,102816686645417),(582,215509513912350),(606,140202631618623),(729,225330175238654026754770034692),(735,12282175525),(801,4612194985665668808784),(804,3547457),(807,264946674236686412472698241028),(810,1080992561953177711),(812,208922913775708),(825,28253503538),(829,3252517),(853,3383611),(856,3383643),(865,27985068082),(871,4612194959274168221737),(872,23891517517),(891,3449189),(901,3416427),(902,3481963),(909,3481969),(942,1657393389933281360),(979,195720250761257),(996,68727060791364),(1009,572019282264178729),(1112,1657439569421631529),(1154,17114521750),(1156,3416445),(1177,3416421),(1186,2924841),(1197,208915598811195),(1206,4686036005156035461182),(1218,208915598762076),(1219,1657386792527724585),(1230,114852565035841494197010436),(1235,59379131236388),(1239,1657386792662171689),(1250,3449191),(1274,563012083210747952),(1280,15772172437),(1294,1058450378654703779),(1303,12617810073),(1306,107605171330660042675683368),(1363,563009331009085466),(1375,100065961246871),(1407,563012082740985903),(1453,157),(1469,13691756731),(1471,1630365194897940554),(1474,1802393),(1491,4612194985665668538409),(1494,563009333223899186),(1500,572025879535648827),(1517,1810604),(1520,8191322742713088147605),(1550,1409172),(1552,104465886994601),(1560,127006345191593),(1563,100616656683156),(1572,103366442459305),(1581,4169459615997909983273),(1617,1657386792662163497),(1684,572019282264277054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x56000800301f1 0x61200cc3191841 0xcbc4e2871b0642 0x9541298aff01da) (w 0x2c3a387490e96 0x17945d682cf0212 0x11b46248473186e 0x2d6c09a80ad00fe)) (q (w 0x107414b80d90a82 0x504071802101d2 0x540b68011036e 0x2e00080070006) (w 0xd2438d88b1073d 0x16fc27340118e92 0x4244ad87470dee 0x5b40108541001e))) (q (q (w 0x400380150006 0x256c0088030803b 0x4600380150a82 0xb3c2368a1d0269) (w 0x1c2a085e70bca 0xf1c0784023802a 0x139419089870112 0x1bdc4e2871b0c92)) (q (w 0x8c3a387490e96 0x4408480530626 0xe0406c854102da 0xa3c01b823d00e6) (w 0x2c08e801d01c6 0x40018015000e 0x75417480988017 0x2c05e81b70072)))) (q (q (q (w 0x4001816d0032 0xa3c25e86ce8023 0x42407182d5174e 0x1504257809d018e) (w 0x5b40058011023a 0x400380150006 0x84007806c8023 0x2c0088099001f)) (q (w 0x2e000800302da 0xc8415981650b65 0x271438d86ab09ce 0x1d243a08aff0dee) (w 0xbcc55380130e8e 0x424019895b05aa 0x150400580fb01b2 0x54004816d0042))) (q (q (w 0x460008003000e 0x2f6c50082390055 0x4c426f84e1120a 0x40b680110016) (w 0xb840cf40138006 0x445ad80ad00fe 0x6600981b70132 0x150427389450361)) (q (w 0x9e200ec007002a 0xb8c24380ad170a 0x5dc0998b7b05c2 0x99c11e8191003a) (w 0x4c0748019023a 0x4406c800b01f6 0x3072009c0150006 0x24145f08abf03de))))) (q (q (q (q (w 0x440b181b7095e 0x15a462d811d02da 0x3ec06c80130222 0xc00085410016) (w 0x1d2200cc007002a 0x8cc4ce820f001a 0x1c5c19081a10eba 0x4442b482070dfe)) (q (w 0xb842a080d90026 0x5400380090022 0x19f2006c0010006 0x24243618a35007a) (w 0x2b40f3800d1266 0x3a420e8b5b00fe 0x641c0816d0042 0x4442b48c5b023a))) (q (q (w 0x2c07d80d90026 0xc00380090a82 0x6dc0a18001002a 0x15a462d811d0032) (w 0x3ec06c80130222 0x5400385410016 0x36277800b8006 0x4600a8541000d)) (q (w 0x262009c4d90015 0xc0884019836e 0x19545dc401d8026 0xc00981090206) (w 0x8e00880070002 0x2a00dc00b0036 0x193c5bf402580d2 0xc0c16d82dd0e16)))) (q (q (q (w 0x1f8c4fa87170602 0x195408e823d1946 0x2400e80150206 0x4c0018001000e) (w 0x25b40cd8098804f 0x195409d80250402 0xbc414b80230206 0x1c00d80271862)) (q (w 0x4c00580030022 0xd469440238002 0x19540b7815112da 0x6c01180fb0206) (w 0x540038009003a 0x400980030022 0x2a00dc0210003 0x2612010c001012a))) (q (q (w 0x1c00e800b0166 0x2241e383168047 0x1e9c11e8987091a 0x38c08e828f01da) (w 0x42400283ab03ca 0x3a420e856f0ada 0x1d2c32487490e36 0x1bdc032817709ca)) (q (w 0x2401080230e8e 0x740088015000e 0x400580030036 0x126c1a640258026) (w 0x75c0e7848d0da2 0x10742b7856d01e6 0x1c008801b09ca 0x9e00a801d0012)))))) (q (q (q (q (q (w 0xa651782e10125 0xa407180cd0209 0x14c023810705ba 0x1c00180150012) (w 0x48a014c0010026 0x944014802703ce 0xab402980fb0092 0x1940bb8167004a)) (q (w 0x19cc38686b10c92 0x1d243a0874b0dee 0x3a420e80230e8e 0xc005856d0042) (w 0x4c004800d0002 0x5400d801d000e 0x3407b800a801b 0x2c01080f6801b))) (q (q (w 0x4740f280048043 0x10740068109174e 0x2c009802101d2 0x5400380030002) (w 0x1392011c01b0022 0x1bdc38582db039e 0x8f438c871713ea 0x93c156800d135e)) (q (w 0x11c402980fb04a2 0x5400e800908de 0xc00d80070022 0x2a012c0010026) (w 0x19ec1c940278166 0x8ec04f805102fa 0x1c6c35880651946 0x1d1c3a487410dee)))) (q (q (q (w 0x3412780270cb2 0x14c07d838101d2 0x4400d80210046 0x1c00e80150012) (w 0x2600080030026 0x5e0b28ca3002d 0x7ac38c847108de 0x6943398bad134e)) (q (w 0x3a420e800d0012 0x1c00e80150042 0x2600180110036 0x1aac07682f1003d) (w 0x30c40e481cd0e1a 0x1d243a0874b0696 0xc4071811d0142 0x3c5d382d512b6))) (q (q (w 0x8407780e9001a 0x6c00981090012 0x44005801d0006 0x140008015000e) (w 0x6c01080e9083a 0x472000c0130006 0x2401080250032 0x5a000c0030002)) (q (w 0x19cc4d381eb0e32 0x11c42378001034a 0x84074841d001a 0x1c008801d002a) (w 0x1f22000c0030036 0x3bc0008643070e 0x4400a800d0012 0x3000e))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h89 h90 h96 h105 h106 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2476096 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),(R u71 Z2000 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4158,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1375,(R u106 Z2362 106),Z3505⟩,⟨(R Z627 u69 69),(R u32 Z1543 32),Z2678,Z3787⟩,⟨(R u90 Z876 90),Z1799,Z2821,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4045,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),(R u57 Z2083 57),Z3295⟩,⟨(R u106 Z460 106),Z1411,Z2401,Z3572⟩,⟨(R u70 Z674 70),(R Z1585 u96 96),(R (R Z2722 u49 49) u61 61),Z3833⟩,⟨Z931,Z1852,Z2849,Z3951⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4084,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1193,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3328⟩,⟨Z512,Z1468,Z2427,Z3620⟩,⟨(R u71 Z720 71),(R u113 (R u65 Z1676 65) 113),(R u50 Z2764 50),Z3873⟩,⟨Z1001,(R u6 Z1912 6),Z2897,Z3976⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4127,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2317,Z3388⟩,⟨(R Z578 u108 108),(R u90 Z1512 90),(R u121 (R u113 Z2532 113) 121),Z3719⟩,⟨Z792,Z1758,(R Z2802 u114 114),Z3904⟩,⟨Z1045,(R u70 Z1951 70),Z3158,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),Z2011,Z3245⟩,⟨⟨(R u1 Z379 1),Z4162,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1383,(R u112 (R u106 Z2367 106) 112),Z3512⟩,⟨(R u6 Z635 6),Z1550,Z2682,Z3801⟩,⟨Z900,Z1812,Z2832,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1152 71),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u112 Z3302 112)⟩,⟨Z478,Z1421,(R u112 Z2411 112),Z3579⟩,⟨Z686,(R (R u32 Z1610 32) u64 64),Z2736,Z3840⟩,⟨Z942,Z1869,Z2855,Z3959⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4088,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1213 u96 96),(R u44 Z2231 44),Z3339⟩,⟨Z521,(R Z1478 u125 125),(R u112 Z2469 112),Z3641⟩,⟨(R u71 Z727 71),Z1693,Z2768,Z3877⟩,⟨Z1013,(R u6 Z1920 6),Z2908,Z3980⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4131,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1322,(R (R Z2327 u105 105) u125 125),Z3437⟩,⟨Z590,Z1517,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3739⟩,⟨(R u1 Z804 1),Z1769,Z2807,Z3910⟩,⟨(R u6 Z1060 6),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4033,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z2043,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4166,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1393 32),(R u106 Z2372 106),Z3524⟩,⟨(R u6 Z648 6),Z1572,Z2692,Z3824⟩,⟨Z907,Z1835,Z2836,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,Z2170,Z3317⟩,⟨Z487,Z1440,(R u112 Z2415 112),Z3596⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R Z2750 u125 125),Z3859⟩,⟨(R Z973 u52 52),Z1883,(R (R Z2881 u52 52) u64 64),Z3968⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4107,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1232 57),Z2276,Z3375⟩,⟨Z527,(R u32 Z1483 32),(R u112 (R Z2484 u108 108) 112),Z3661⟩,⟨Z739,(R Z1715 u42 42),Z2782,Z3882⟩,⟨(R Z1027 u5 5),(R u70 Z1938 70),(R u57 Z2928 57),Z3986⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4137,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1345 u59 59),Z2339,Z3465⟩,⟨(R Z601 u5 5),Z1534,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3763⟩,⟨(R u113 (R u65 Z828 65) 113),Z1778,Z2811,Z3916⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),Z3200,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4039,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R u112 Z2054 112),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u106 Z451 106),(R u90 Z1404 90),Z2394,Z3550⟩,⟨(R u70 Z667 70),Z1578,(R Z2696 u114 114),Z3828⟩,⟨Z924,(R Z1847 u108 108),Z2840,Z3945⟩⟩,⟨⟨⟨Z189,Z4076,Z189,Z189⟩,(R u32 Z1174 32),Z2185,Z3321⟩,⟨Z504,(R Z1453 u61 61),Z2421,Z3615⟩,⟨(R u7 Z706 7),(R u1 Z1655 1),Z2757,Z3863⟩,⟨(R Z977 u52 52),Z1895,(R (R Z2885 u52 52) u64 64),Z3972⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4111,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u90 Z1307 90),Z2289,Z3382⟩,⟨Z564,Z1491,(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨(R Z761 u48 48),(R Z1742 u114 114),Z2793,Z3886⟩,⟨Z1035,(R u70 Z1946 70),Z3096,Z3992⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4154,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2358 112),Z3488⟩,⟨Z618,(R u32 Z1538 32),(R u113 Z2632 113),Z3780⟩,⟨(R u50 Z849 50),Z1789,Z2815,Z3927⟩,⟨(R u6 Z1077 6),(R u71 Z1991 71),(R Z3208 u125 125),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1095 70),(R u71 Z2002 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4159,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1380 32),Z2363,Z3508⟩,⟨(R Z628 u69 69),(R u32 Z1544 32),Z2679,Z3789⟩,⟨(R u90 Z882 90),Z1800,Z2823,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u106 Z2161 106),(R u112 Z3296 112)⟩,⟨(R u106 (R u90 Z463 90) 106),(R u90 Z1415 90),(R Z2404 u48 48),Z3574⟩,⟨(R u70 Z676 70),(R u32 Z1601 32),(R (R Z2725 u49 49) u61 61),Z3835⟩,⟨Z933,Z1860,Z2850,Z3952⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4085,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1196,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3331⟩,⟨Z513,(R Z1475 u89 89),Z2434,Z3629⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),(R u50 Z2765 50),Z3874⟩,⟨Z1002,(R u6 Z1914 6),Z2902,Z3977⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4128,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨(R Z579 u108 108),(R u90 Z1513 90),(R (R u113 Z2537 113) u114 114),Z3722⟩,⟨(R u1 Z795 1),Z1760,(R Z2804 u114 114),Z3905⟩,⟨Z1048,Z1952,Z3178,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1102 70),Z2023,Z3246⟩,⟨⟨(R u1 Z385 1),Z4163,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1384,(R u112 (R u106 Z2368 106) 112),Z3515⟩,⟨(R u6 Z641 6),Z1552,Z2683,Z3803⟩,⟨Z902,Z1828,Z2833,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1153 71),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u112 Z3304 112)⟩,⟨Z480,(R Z1426 u96 96),(R u112 Z2412 112),Z3589⟩,⟨(R u7 Z688 7),(R (R u32 Z1612 32) u64 64),(R u113 Z2738 113),Z3841⟩,⟨Z947,(R Z1874 u5 5),Z2856,Z3960⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4089,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1214 u96 96),(R u44 Z2232 44),Z3341⟩,⟨Z522,(R (R Z1479 u89 89) u125 125),(R u112 Z2477 112),Z3644⟩,⟨(R u71 Z729 71),(R u50 Z1696 50),(R u50 Z2770 50),Z3879⟩,⟨Z1019,(R u6 Z1921 6),Z2909,Z3981⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4134,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1336,(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨Z593,(R u90 Z1525 90),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3746⟩,⟨(R u1 Z806 1),Z1774,Z2808,Z3911⟩,⟨(R u6 Z1063 6),(R u7 Z1968 7),(R (R Z3183 u58 58) u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1116 7),(R u112 Z2045 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4167,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1394 32),(R u106 Z2374 106),Z3531⟩,⟨(R u6 Z653 6),Z1573,Z2693,Z3825⟩,⟨Z913,Z1837,Z2837,Z3942⟩⟩,⟨⟨⟨Z161,Z4073,Z161,Z161⟩,Z1163,(R u44 Z2175 44),Z3318⟩,⟨Z490,(R Z1450 u61 61),(R u112 Z2416 112),Z3602⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),Z2753,Z3860⟩,⟨(R Z974 u52 52),Z1884,(R Z2882 u52 52),Z3969⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4108,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),Z2280,Z3376⟩,⟨(R u44 Z545 44),(R u32 Z1484 32),(R u112 Z2485 112),Z3663⟩,⟨(R u32 Z742 32),(R u106 Z1721 106),Z2783,Z3883⟩,⟨Z1031,(R u70 Z1940 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4138,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1346 u59 59),(R (R Z2351 u42 42) u48 48),Z3467⟩,⟨(R Z602 u5 5),(R u32 Z1535 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3775⟩,⟨(R u113 (R u65 Z834 65) 113),Z1780,Z2812,Z3919⟩,⟨(R u6 Z1071 6),(R u7 Z1977 7),(R (R Z3205 u122 122) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4042,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),Z2060,Z3291⟩,⟨(R u106 Z454 106),(R u90 Z1405 90),Z2395,Z3553⟩,⟨(R u70 Z668 70),Z1579,(R Z2697 u114 114),Z3829⟩,⟨Z925,(R Z1849 u108 108),Z2841,Z3946⟩⟩,⟨⟨⟨Z190,Z4078,Z190,Z190⟩,(R u32 Z1178 32),(R Z2196 u59 59),Z3323⟩,⟨Z506,(R Z1454 u61 61),Z2422,Z3616⟩,⟨Z709,(R Z1661 u49 49),(R u50 Z2758 50),Z3864⟩,⟨Z993,(R Z1900 u69 69),Z2890,Z3973⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4112,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u90 Z1309 90),(R Z2297 u61 61),Z3384⟩,⟨Z565,(R u32 Z1496 32),(R u121 (R u113 Z2528 113) 121),Z3690⟩,⟨(R u112 Z772 112),Z1746,Z2794,Z3896⟩,⟨Z1037,(R u70 Z1947 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4155,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2359 112),Z3491⟩,⟨Z619,(R u32 Z1539 32),(R u113 Z2633 113),Z3782⟩,⟨(R u50 Z858 50),Z1794,Z2817,Z3928⟩,⟨Z1079,(R u71 Z1993 71),(R (R Z3209 u122 122) u125 125),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1097 70),(R u71 Z2003 71),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4160,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1381 32),Z2365,Z3509⟩,⟨(R Z630 u69 69),Z1547,Z2680,Z3791⟩,⟨(R Z894 u114 114),(R u44 Z1804 44),Z2824,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u112 Z3298 112)⟩,⟨(R u106 (R u90 Z466 90) 106),(R u90 Z1416 90),(R u112 Z2409 112),Z3575⟩,⟨(R u70 Z677 70),(R u32 Z1608 32),(R (R Z2726 u49 49) u61 61),Z3837⟩,⟨Z935,Z1863,Z2853,Z3955⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4086,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1202,(R (R Z2221 u108 108) u123 123),Z3333⟩,⟨Z516,(R (R Z1476 u89 89) u125 125),(R u112 Z2463 112),Z3633⟩,⟨(R u71 Z723 71),(R u113 (R u65 Z1682 65) 113),(R u50 Z2766 50),Z3875⟩,⟨Z1003,(R u6 Z1915 6),Z2903,Z3978⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4129,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨Z580,(R u90 Z1514 90),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨(R u1 Z798 1),Z1763,(R Z2805 u114 114),Z3906⟩,⟨(R Z1053 u69 69),(R u7 Z1962 7),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R Z2033 u48 48),Z3247⟩,⟨⟨(R u65 Z396 65),Z4164,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1385,(R u112 Z2369 112),Z3517⟩,⟨(R u6 Z642 6),Z1553,Z2690,Z3806⟩,⟨Z903,Z1831,Z2834,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1155 71),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u112 Z3307 112)⟩,⟨Z481,Z1428,(R u112 Z2413 112),Z3591⟩,⟨(R u7 Z691 7),(R (R u32 Z1613 32) u64 64),(R u113 Z2739 113),Z3854⟩,⟨Z951,(R Z1875 u5 5),Z2859,Z3961⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4103,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1229 57),(R u44 Z2233 44),Z3372⟩,⟨Z525,(R (R Z1480 u89 89) u125 125),(R u112 (R Z2482 u108 108) 112),Z3645⟩,⟨(R u71 Z730 71),(R u50 Z1699 50),(R u50 Z2771 50),Z3880⟩,⟨Z1022,(R u6 Z1923 6),Z2910,Z3982⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4135,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1339,Z2329,Z3443⟩,⟨Z596,(R u90 Z1526 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨(R u65 Z821 65),Z1775,Z2809,Z3912⟩,⟨(R u6 Z1065 6),(R u7 Z1971 7),(R (R Z3184 u58 58) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u7 Z1118 7),(R u112 Z2048 112),(R (R Z3260 u123 123) u125 125)⟩,⟨Z421,Z1395,Z2382,Z3545⟩,⟨(R u70 Z661 70),Z1575,(R Z2694 u114 114),Z3826⟩,⟨Z916,Z1841,Z2838,Z3943⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,(R u32 Z1168 32),(R u44 Z2179 44),Z3319⟩,⟨Z493,(R Z1451 u61 61),(R u112 Z2418 112),Z3613⟩,⟨(R u7 Z700 7),(R u1 Z1649 1),(R u50 Z2754 50),Z3861⟩,⟨(R Z975 u52 52),Z1886,(R Z2883 u64 64),Z3970⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4109,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),Z2281,Z3378⟩,⟨Z548,(R u32 Z1485 32),(R u112 (R Z2486 u108 108) 112),Z3668⟩,⟨(R u32 Z745 32),(R u106 Z1724 106),Z2787,Z3884⟩,⟨Z1032,(R u70 Z1941 70),Z3052,Z3988⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4139,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1347 u59 59),(R u112 (R u106 Z2356 106) 112),Z3470⟩,⟨Z612,(R u32 Z1536 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3776⟩,⟨(R u113 (R u65 Z837 65) 113),Z1783,Z2813,Z3920⟩,⟨(R u6 Z1073 6),(R u7 Z1978 7),(R (R Z3206 u122 122) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4043,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),(R u57 Z2076 57),Z3292⟩,⟨(R u106 (R u90 Z457 90) 106),Z1409,Z2396,Z3555⟩,⟨(R u70 Z670 70),(R Z1581 u96 96),Z2700,Z3830⟩,⟨Z926,(R Z1850 u108 108),Z2846,Z3949⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4080,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1181 32),Z2214,Z3325⟩,⟨Z507,Z1456,Z2424,Z3617⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),(R u50 Z2759 50),Z3866⟩,⟨Z998,(R Z1901 u69 69),Z2891,Z3974⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4123,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u90 Z1312 90),(R Z2299 u61 61),Z3385⟩,⟨(R Z576 u108 108),(R u32 Z1497 32),(R u121 (R u113 Z2529 113) 121),Z3696⟩,⟨(R u112 Z778 112),Z1752,(R Z2800 u114 114),Z3900⟩,⟨Z1039,(R u70 Z1949 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4156,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1372 u89 89) u123 123),(R u106 Z2360 106),Z3495⟩,⟨Z622,(R u32 Z1540 32),Z2639,Z3784⟩,⟨(R Z866 u26 26),Z1795,Z2818,Z3929⟩,⟨(R u70 Z1089 70),(R u71 Z1997 71),Z3211,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R u71 Z2004 71),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4161,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1382 32),(R u112 (R u106 Z2366 106) 112),Z3510⟩,⟨Z633,Z1549,Z2681,Z3792⟩,⟨Z898,(R u44 Z1810 44),Z2830,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3301⟩,⟨Z474,(R u90 Z1417 90),(R u112 Z2410 112),Z3577⟩,⟨(R u70 Z679 70),(R (R u32 Z1609 32) u64 64),Z2730,Z3839⟩,⟨Z939,Z1866,Z2854,Z3956⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4087,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1210 u96 96),(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨Z519,(R (R Z1477 u89 89) u125 125),(R u112 Z2464 112),Z3639⟩,⟨(R u71 Z726 71),(R u113 (R u65 Z1685 65) 113),Z2767,Z3876⟩,⟨Z1004,(R u6 Z1918 6),Z2906,Z3979⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4130,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u90 Z1321 90) u122 122),(R Z2326 u125 125),Z3434⟩,⟨Z583,Z1516,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u1 Z800 1),Z1768,Z2806,Z3909⟩,⟨Z1057,(R u7 Z1965 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u112 Z2042 112),Z3257⟩,⟨⟨(R u65 Z399 65),Z4165,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1392 32),(R u112 Z2371 112),Z3519⟩,⟨(R u6 Z647 6),Z1571,Z2691,Z3823⟩,⟨Z905,Z1832,Z2835,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3312 u96 96)⟩,⟨Z484,Z1429,(R u112 Z2414 112),Z3593⟩,⟨(R u7 Z694 7),Z1640,(R u113 Z2745 113),Z3858⟩,⟨Z952,Z1880,(R (R Z2880 u52 52) u64 64),Z3967⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4104,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1231 57),(R u44 Z2243 44),Z3373⟩,⟨Z526,Z1481,(R u112 (R Z2483 u108 108) 112),Z3651⟩,⟨(R u71 Z732 71),(R u50 Z1705 50),Z2781,Z3881⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),Z2911,Z3985⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4136,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1344 u59 59),Z2337,Z3446⟩,⟨Z599,(R Z1531 u96 96),Z2594,Z3757⟩,⟨(R u65 Z824 65),Z1777,Z2810,Z3915⟩,⟨(R u6 Z1067 6),(R u7 Z1973 7),Z3199,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4038,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),(R u112 Z2051 112),(R Z3262 u123 123)⟩,⟨(R u90 Z450 90),(R u90 Z1403 90),Z2393,Z3546⟩,⟨(R u70 Z664 70),Z1576,(R Z2695 u114 114),Z3827⟩,⟨Z919,(R Z1846 u108 108),Z2839,Z3944⟩⟩,⟨⟨⟨Z188,Z4075,Z188,Z188⟩,(R u32 Z1172 32),Z2181,Z3320⟩,⟨Z503,(R Z1452 u61 61),Z2419,Z3614⟩,⟨(R u7 Z704 7),(R u1 Z1653 1),Z2755,Z3862⟩,⟨(R Z976 u52 52),Z1892,(R (R Z2884 u52 52) u64 64),Z3971⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4110,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1237 u26 26),Z2283,Z3380⟩,⟨Z556,Z1490,(R u112 (R Z2487 u108 108) 112),Z3670⟩,⟨(R u32 Z751 32),(R u106 Z1730 106),Z2788,Z3885⟩,⟨Z1034,(R u70 Z1944 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3991⟩⟩,⟨⟨⟨Z315,Z4153,Z315,Z315⟩,Z1354,(R u112 Z2357 112),Z3472⟩,⟨Z616,(R u32 Z1537 32),(R u113 Z2623 113),Z3778⟩,⟨Z845,Z1786,Z2814,Z3921⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),(R (R Z3207 u122 122) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4044,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),(R u57 Z2081 57),(R u112 Z3293 112)⟩,⟨(R u90 Z459 90),Z1410,Z2398,Z3559⟩,⟨(R u70 Z673 70),(R Z1584 u96 96),(R (R Z2721 u49 49) u61 61),Z3832⟩,⟨Z929,(R Z1851 u108 108),Z2847,Z3950⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4081,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1186,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3327⟩,⟨Z510,Z1457,Z2425,Z3619⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),(R u50 Z2760 50),Z3868⟩,⟨Z999,Z1905,Z2896,Z3975⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4126,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2302 u61 61),Z3386⟩,⟨(R Z577 u108 108),(R Z1506 u26 26),(R u121 (R u113 Z2531 113) 121),Z3716⟩,⟨(R Z786 u96 96),Z1754,(R Z2801 u114 114),Z3902⟩,⟨Z1041,(R u70 Z1950 70),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4157,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1374 u89 89) u123 123),(R u106 Z2361 106),Z3501⟩,⟨Z625,(R u32 Z1541 32),(R Z2645 u123 123),Z3786⟩,⟨(R u90 Z873 90),Z1798,Z2820,Z3930⟩,⟨(R u70 Z1091 70),(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
