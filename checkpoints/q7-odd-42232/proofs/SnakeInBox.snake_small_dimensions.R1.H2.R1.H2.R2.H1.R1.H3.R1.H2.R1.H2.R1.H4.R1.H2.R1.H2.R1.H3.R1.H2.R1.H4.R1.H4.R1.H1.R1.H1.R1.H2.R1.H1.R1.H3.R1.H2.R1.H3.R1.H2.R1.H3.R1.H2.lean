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
private def s2476097 : Store4 := (node (node (node (node (node (lf 548883) (lf 3691405347) (lf 7181492323) (lf 3359067)) (node (lf 10537345173) (lf 68723570860077) (lf 1080994218401956012) (lf 704517)) (node (lf 12819095707) (lf 56630687948871) (lf 17181909224) (lf 17046683665)) (node (lf 8560118009301034107016) (lf 16040714443) (lf 3260687) (lf 17046683738))) (node (node (lf 581639) (lf 34638307581975) (lf 130857387475110) (lf 3457387)) (node (lf 18143619768329) (lf 4228341791) (lf 69826438291535) (lf 1187975)) (node (lf 2885984291) (lf 114912455598217) (lf 2089087) (lf 109962437656616)) (node (lf 3288703019) (lf 14832672917) (lf 3326247) (lf 3288703019))) (node (node (lf 1286277) (lf 66524279136281) (lf 13355938164705535475754) (lf 3375481)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 131407411994799) (lf 15436144742)) (node (lf 1368103) (lf 5167996997) (lf 141304359002353) (lf 136351656640566)) (node (lf 15906218149) (lf 68725718605853) (lf 3424567) (lf 15906218149))) (node (node (lf 1433759) (lf 1531963) (lf 8389533805) (lf 3408255)) (node (lf 14832607389) (lf 5033730115) (lf 1657386792527724592) (lf 12482723857)) (node (lf 127005875298467) (lf 15906611405) (lf 3326211) (lf 131954818023496)) (node (lf 16040452267) (lf 69825364418591) (lf 3195205) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 11289668611578869858322) (lf 195720318304324) (lf 3514795)) (node (lf 30238247673875) (lf 11658900734477227884572) (lf 62129856929895) (lf 15435874309)) (node (lf 14966841503) (lf 113263121064070) (lf 68726792364093) (lf 102264782405656)) (node (lf 58827831861283) (lf 1712209) (lf 3162395) (lf 138553901154406))) (node (node (lf 1630343) (lf 11437260579666835849238) (lf 136904835915945) (lf 3342703)) (node (lf 101715631349909) (lf 8523341879) (lf 110621361574202983892762670) (lf 11275395112)) (node (lf 11476967587) (lf 1044949476249747592) (lf 210015244501054) (lf 128654135607336)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3457321) (lf 4094042157))) (node (node (lf 918828892453732484) (lf 66524279021593) (lf 130857723322538) (lf 3473785)) (node (lf 6241361947) (lf 1144019321196298414) (lf 140203773452463) (lf 16107233392)) (node (lf 56628003282983) (lf 7315529805) (lf 17249067249) (lf 12482953274)) (node (lf 3288719399) (lf 1810589) (lf 3391803) (lf 3288719399))) (node (node (lf 139273) (lf 11584834534455803985946) (lf 68727060930605) (lf 3539327)) (node (lf 2214846487) (lf 1613893) (lf 132507057856721) (lf 1187926)) (node (lf 8486322024707362447494) (lf 5436465223) (lf 3482023) (lf 737366)) (node (lf 1450033) (lf 17248805085) (lf 3211591) (lf 1450033)))) (node (node (node (lf 565253) (lf 12617973924) (lf 1892455) (lf 3457381)) (node (lf 30238650327059) (lf 139100906021037) (lf 69826572574823) (lf 16107044869)) (node (lf 2214830105) (lf 4899528773) (lf 1711436585126035516) (lf 126454038577176)) (node (lf 129205167038635) (lf 14027448521) (lf 3178785) (lf 138554169589866))) (node (node (lf 7379454313395251101828) (lf 101167352037526) (lf 132506789159081) (lf 3457393)) (node (lf 828750302635262088) (lf 69823216705583) (lf 132507192090799) (lf 12483354682)) (node (lf 2751766563) (lf 58829979639883) (lf 141304358756543) (lf 139649252048936)) (node (lf 11879686315) (lf 8120770585) (lf 3309867) (lf 11879686315))) (node (node (lf 385055) (lf 101717107875993) (lf 1941613) (lf 3375485)) (node (lf 10805813403) (lf 4228358193) (lf 1974385) (lf 17046683655)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 17249018097) (lf 131953878499386)) (node (lf 4228243499) (lf 16980353181) (lf 3350935) (lf 4228243499))) (node (node (lf 1187977) (lf 104466222637210) (lf 132507057873101) (lf 10201636888)) (node (lf 6375596055) (lf 11953832472922519257092) (lf 9445818464107209818288) (lf 15704342545)) (node (lf 10920688686960707141640) (lf 6375989319) (lf 3195149) (lf 16643981398)) (node (lf 7583703085) (lf 122060556337312) (lf 3342667) (lf 7583703085)))) (node (node (node (lf 1613957) (lf 103366442385556) (lf 130857454854342) (lf 3457383)) (node (lf 100615985504407) (lf 1135011022429847708) (lf 69826572574767) (lf 16912449541)) (node (lf 10805813401) (lf 110514274869385) (lf 140754468831452) (lf 138548666662936)) (node (lf 129205167022243) (lf 8855378520966094717072) (lf 3227941) (lf 139654083887216))) (node (node (lf 630813) (lf 3825655833) (lf 1117024664621220008) (lf 3391859)) (node (lf 50029859659795) (lf 105015911309487) (lf 140203907735759) (lf 1106006)) (node (lf 11342749859) (lf 129206509478091) (lf 140754602934462) (lf 12214550582)) (node (lf 11879686309) (lf 1558296054712582170) (lf 3277107) (lf 11879686309))) (node (node (lf 1695889) (lf 16711622825) (lf 8389501035) (lf 3473789)) (node (lf 10805813397) (lf 1441185969646010400) (lf 1657386792662171696) (lf 11274616849)) (node (lf 100617059377319) (lf 14027432133) (lf 3195139) (lf 13422477384)) (node (lf 11879702699) (lf 52232909938719) (lf 3473729) (lf 11879702699))) (node (node (lf 1812127763) (lf 1548349) (lf 139104396091597) (lf 12214902838)) (node (lf 10805829783) (lf 47833655337027) (lf 24831082546) (lf 16643981329)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 3326221) (lf 15704342618)) (node (lf 132503030833321) (lf 843875) (lf 3359063) (lf 132503030833321))))) (node (node (node (node (lf 548899) (lf 3691405331) (lf 6913024067) (lf 3391835)) (node (lf 1253525) (lf 68723570860061) (lf 1135037413930401964) (lf 1089622)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 17181909176) (lf 17046839422)) (node (lf 1400875) (lf 14966972615) (lf 3293455) (lf 128658296356966))) (node (node (lf 1122439) (lf 11437260579666835947558) (lf 136905372803303) (lf 3211631)) (node (lf 2214797335) (lf 8523341883) (lf 69826438291503) (lf 10200743943)) (node (lf 3422855203) (lf 128106595131529) (lf 69826438225983) (lf 11274993704)) (node (lf 3020251173) (lf 14765555860) (lf 3375401) (lf 3020251173))) (node (node (lf 1417373) (lf 3825541145) (lf 13355929156955920744490) (lf 3408249)) (node (lf 10604478619) (lf 140200551833775) (lf 140203773485263) (lf 15704342535)) (node (lf 30239321546787) (lf 6241755211) (lf 17249067261) (lf 138550679928886)) (node (lf 15906349229) (lf 1567303803656044572) (lf 3473719) (lf 15906349229))) (node (node (lf 1695903) (lf 34638576115739) (lf 7584194637) (lf 3441023)) (node (lf 8117414157133615939732) (lf 6644342851) (lf 141303419363565) (lf 12483436602)) (node (lf 127005875364007) (lf 8707854109071898132676) (lf 3350935) (lf 136352864600136)) (node (lf 12819226791) (lf 17114587343) (lf 3227973) (lf 12819226791)))) (node (node (node (lf 10872733828) (lf 12685090981) (lf 195720318304292) (lf 3375461)) (node (lf 47830433718291) (lf 12685107373) (lf 69826572574827) (lf 15436128358)) (node (lf 1318945) (lf 126457663250566) (lf 208915598770268) (lf 109961363914776)) (node (lf 10994520702001000833058) (lf 62127843434569) (lf 3195163) (lf 139653412798566))) (node (node (lf 110512261243017) (lf 105015642742935) (lf 128108608430249) (lf 3375473)) (node (lf 720660063086346376) (lf 8523341871) (lf 132507192090855) (lf 12214255623)) (node (lf 11476983971) (lf 1044949476249731208) (lf 1720444884026638398) (lf 131952670539816)) (node (lf 7315267629) (lf 8120885321) (lf 3162411) (lf 7315267629))) (node (node (lf 253969) (lf 12416639145) (lf 1071986469458493610) (lf 3539321)) (node (lf 4093911069) (lf 1144019321196298398) (lf 8855513644349823500462) (lf 16643981319)) (node (lf 56628540153895) (lf 6241755205) (lf 141304224751857) (lf 12482986042)) (node (lf 4228259887) (lf 16980353229) (lf 3440955) (lf 4228259887))) (node (node (lf 270353) (lf 11584825526706189451290) (lf 8389501005) (lf 1105925)) (node (lf 4228128799) (lf 4899512387) (lf 141303419347153) (lf 1187930)) (node (lf 1384489) (lf 6376005711) (lf 3547567) (lf 15435874390)) (node (lf 3288719401) (lf 14832771233) (lf 3342663) (lf 3288719401)))) (node (node (node (lf 1122437) (lf 12617973908) (lf 1612349146651181126) (lf 3359079)) (node (lf 47830836371475) (lf 139100906021021) (lf 62129856897103) (lf 16107217008)) (node (lf 10625473221738958618640) (lf 5436416071) (lf 1711436585126035516) (lf 128653061865496)) (node (lf 102816082649251) (lf 132505178595529) (lf 3211553) (lf 139653681234026))) (node (node (lf 237585) (lf 104465886920854) (lf 136904835670185) (lf 3482023)) (node (lf 1269787) (lf 69823216705567) (lf 140203907735783) (lf 13422362631)) (node (lf 3020202019) (lf 58829979607107) (lf 140203773386943) (lf 102266795671606)) (node (lf 11611234469) (lf 52233044189259) (lf 3309873) (lf 11611234469))) (node (node (lf 647199) (lf 136901614297257) (lf 7584194667) (lf 3391869)) (node (lf 10537361557) (lf 4094042145) (lf 62129856946257) (lf 17046757502)) (node (lf 88859811084653856798556166) (lf 13758980293) (lf 1157564759124410608) (lf 136351925076026)) (node (lf 4228243495) (lf 1826911) (lf 3375425) (lf 4228243495))) (node (node (lf 1319057) (lf 855787295844155546) (lf 132507057873069) (lf 11274616837)) (node (lf 6375858207) (lf 13758963909) (lf 9445818464106941382832) (lf 15704662122)) (node (lf 10920724715757726105608) (lf 7449731143) (lf 3244301) (lf 16912449622)) (node (lf 7583703081) (lf 140752388325536) (lf 3178833) (lf 7583703081)))) (node (node (node (lf 73735) (lf 1499191) (lf 130857454854310) (lf 3506535)) (node (lf 86871620378758) (lf 1564735) (lf 69826438324327) (lf 16912523388)) (node (lf 725166411895472272) (lf 128107132035271) (lf 140754468831420) (lf 139648178307096)) (node (lf 837765199746654370) (lf 1810629) (lf 3309861) (lf 138555109113976))) (node (node (lf 9887797121271134814212) (lf 8120639543) (lf 1925227) (lf 3424627)) (node (lf 50031738740763) (lf 105015911309471) (lf 140203907735727) (lf 737287)) (node (lf 11611185315) (lf 13826097355) (lf 1153061708313116862) (lf 126456051843126)) (node (lf 12685025453) (lf 1558297154224209946) (lf 3309875) (lf 12685025453))) (node (node (lf 1302663) (lf 16711622809) (lf 7315742765) (lf 3539325)) (node (lf 12684894365) (lf 1441185969377509408) (lf 13577312605488510795824) (lf 11275477032)) (node (lf 127005875314855) (lf 14832771277) (lf 3219847) (lf 13422510152)) (node (lf 12819243183) (lf 69825364451407) (lf 3522881) (lf 12819243183))) (node (node (lf 3422773267) (lf 4094124077) (lf 139104396091565) (lf 12482723845)) (node (lf 12819112095) (lf 56630687899719) (lf 2039929) (lf 16644186232)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 3162383) (lf 16107044954)) (node (lf 797232803100295312) (lf 876643) (lf 3408215) (lf 797232803100295312))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959840803) (lf 6913024035) (lf 3277149)) (node (lf 1286293) (lf 8389107757) (lf 1135039063399170220) (lf 737285)) (node (lf 12819095703) (lf 98531217785703672605851654) (lf 16712007864) (lf 92369177608216)) (node (lf 58827831877675) (lf 16040714439) (lf 3326223) (lf 131956831289446))) (node (node (lf 1237127) (lf 11437260579666835947542) (lf 132506789404873) (lf 3285391)) (node (lf 84626873552489231146975240) (lf 4228309039) (lf 110620845065368920025317422) (lf 10201653272)) (node (lf 2886000675) (lf 936859236700815496) (lf 210015244632158) (lf 11275026472)) (node (lf 4094009387) (lf 6376054855) (lf 3408169) (lf 4094009387))) (node (node (lf 1679517) (lf 8120639529) (lf 131407546245291) (lf 3424633)) (node (lf 1286173) (lf 140200551833759) (lf 140203773485231) (lf 15704580202)) (node (lf 56627600613411) (lf 5436448837) (lf 141304358969585) (lf 139650191573046)) (node (lf 1433647) (lf 1810637) (lf 3522871) (lf 1433647))) (node (node (lf 1695919) (lf 11584834534455804051498) (lf 7584194605) (lf 3473791)) (node (lf 1302559) (lf 5033746499) (lf 141303419363561) (lf 13422960712)) (node (lf 6715398561535624495238) (lf 1695823) (lf 3416479) (lf 138551887888456)) (node (lf 16040452263) (lf 17114587295) (lf 3293509) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 12685090965) (lf 195719646969892) (lf 3391845)) (node (lf 47830836387863) (lf 12685107357) (lf 62129856929871) (lf 15704342533)) (node (lf 2214846493) (lf 1646665) (lf 208915598770236) (lf 10201251864)) (node (lf 10994736874783114616866) (lf 62127843418185) (lf 3490079) (lf 131957099724906))) (node (node (lf 6198790635083801870468) (lf 104465954168998) (lf 136905372803273) (lf 3408241)) (node (lf 828746454143238280) (lf 8523341855) (lf 140203907735787) (lf 12214919222)) (node (lf 93469629776035) (lf 1663051) (lf 1720444884026638398) (lf 136350717116456)) (node (lf 4094009381) (lf 5839069209) (lf 3195179) (lf 4094009381))) (node (node (lf 385041) (lf 12416639129) (lf 129758144315562) (lf 3187075)) (node (lf 6241394717) (lf 1144019321196232862) (lf 9372026984762365821102) (lf 16644104312)) (node (lf 56628540137507) (lf 7315497029) (lf 17249050873) (lf 126456320278586)) (node (lf 7449485359) (lf 16980353181) (lf 3522875) (lf 7449485359))) (node (node (lf 401425) (lf 105015911211163) (lf 8389500973) (lf 1106053)) (node (lf 6375612447) (lf 5167947843) (lf 9445818464107210014928) (lf 15435874321)) (node (lf 26940786663461) (lf 7449747535) (lf 3383707) (lf 15704342614)) (node (lf 7583703087) (lf 17248788641) (lf 3162443) (lf 7583703087)))) (node (node (node (lf 1220741) (lf 12349374612) (lf 1612349146651181094) (lf 3408231)) (node (lf 47832446984211) (lf 16980091053) (lf 62129856897071) (lf 16643981317)) (node (lf 10805829789) (lf 5436416069) (lf 141304224653501) (lf 131951596797976)) (node (lf 129204361715875) (lf 14027432137) (lf 3244321) (lf 136355548954736))) (node (node (lf 368657) (lf 1515577) (lf 1117024664621465768) (lf 3539313)) (node (lf 50029725442067) (lf 69823216672815) (lf 132507192058063) (lf 13422878792)) (node (lf 3020234789) (lf 12175256455500821782594) (lf 140754603065566) (lf 109963377180726)) (node (lf 12684992683) (lf 1558297154291458122) (lf 3162419) (lf 12684992683))) (node (node (lf 9961593105864873607174) (lf 136901614297241) (lf 68727060930667) (lf 3416479)) (node (lf 12684861595) (lf 11806195463340117327904) (lf 62129856946225) (lf 10200743953)) (node (lf 100616656707747) (lf 14832738507) (lf 3162371) (lf 138550948364346)) (node (lf 7449468967) (lf 52232909938767) (lf 3408193) (lf 7449468967))) (node (node (lf 1450129) (lf 103366643761306) (lf 139104127639757) (lf 11275378728)) (node (lf 86441664369572614550798358) (lf 112163609419908) (lf 9445818463007429755056) (lf 16107044881)) (node (lf 10920724719606218145800) (lf 7449862223) (lf 3260685) (lf 17046683734)) (node (lf 91882494582086001678942224) (lf 140752388227232) (lf 3211601) (lf 91882494582086001678942224)))) (node (node (node (lf 188423) (lf 31339772698647) (lf 127558852591782) (lf 3359083)) (node (lf 100066162565254) (lf 4228341815) (lf 69826438324303) (lf 17046683653)) (node (lf 1335331) (lf 114912455614601) (lf 140754468700348) (lf 100066832859176)) (node (lf 1053937981860438178) (lf 1810581) (lf 3211559) (lf 139654620758136))) (node (node (lf 1417361) (lf 31339772715033) (lf 61030076801099) (lf 3473779)) (node (lf 50031738707987) (lf 140200551866551) (lf 140203773485287) (lf 1106010)) (node (lf 11611218085) (lf 15705161931) (lf 140203706269886) (lf 128655075131446)) (node (lf 15906250925) (lf 1810525) (lf 3359031) (lf 15906250925))) (node (node (lf 1433735) (lf 136901614182553) (lf 68726792478797) (lf 3359103)) (node (lf 14832378013) (lf 1441184869865881632) (lf 13577312605488510795824) (lf 12214255633)) (node (lf 100617059360931) (lf 15906513101) (lf 3227907) (lf 126457259802696)) (node (lf 11745452199) (lf 69825364451359) (lf 3547567) (lf 11745452199))) (node (node (lf 1220629) (lf 4094124061) (lf 1135039063399416012) (lf 12483338298)) (node (lf 14966595743) (lf 56630151012419) (lf 25233924152) (lf 16912449553)) (node (lf 8560118005452542083208) (lf 13893198023) (lf 3211535) (lf 16643981402)) (node (lf 1080961229026328720) (lf 811075) (lf 3424599) (lf 1080961229026328720))))) (node (node (node (node (lf 1335429) (lf 3959840787) (lf 7181459491) (lf 3318163)) (node (lf 1237015) (lf 8389107741) (lf 1957999) (lf 1089626)) (node (lf 14966579351) (lf 127007486189767) (lf 2072701) (lf 100065759117336)) (node (lf 58827831894059) (lf 16040845519) (lf 3424537) (lf 136354877866086))) (node (node (lf 1368199) (lf 11437233557518980268054) (lf 136904835915977) (lf 3309935)) (node (lf 88520954929301) (lf 4228309023) (lf 110621361578709332567638062) (lf 11274616839)) (node (lf 11208532131) (lf 1044945627757707400) (lf 210015244632126) (lf 126455112319016)) (node (lf 7315234859) (lf 5839052823) (lf 3424553) (lf 7315234859))) (node (node (lf 1679533) (lf 8120639513) (lf 130857723322570) (lf 3449251)) (node (lf 2214830107) (lf 860289795624386718) (lf 140203773452495) (lf 16107044871)) (node (lf 30239724216359) (lf 6241787981) (lf 17249067257) (lf 109963645616186)) (node (lf 3288719403) (lf 2072797) (lf 3359035) (lf 3288719403))) (node (node (lf 927837191354318982) (lf 11584834534455804051482) (lf 68727060930637) (lf 3506559)) (node (lf 2214846491) (lf 11880144576919061954627) (lf 132507192074449) (lf 704529)) (node (lf 8486285992611741450374) (lf 5436465227) (lf 3449251) (lf 139651399532616)) (node (lf 16040583343) (lf 139652943691934) (lf 3342661) (lf 16040583343)))) (node (node (node (lf 303109) (lf 12684927125) (lf 195720318058532) (lf 3424613)) (node (lf 47832447000599) (lf 16980091067) (lf 62129856929839) (lf 15704563818)) (node (lf 2214846489) (lf 44535120453701) (lf 208915598639164) (lf 10201284632)) (node (lf 102815948431523) (lf 12396576851988690042896) (lf 3522847) (lf 136355146301546))) (node (node (lf 7379382255801213173892) (lf 104465954168982) (lf 136905372803241) (lf 3441009)) (node (lf 828750302635278472) (lf 69823216705591) (lf 132507192090831) (lf 12482723847)) (node (lf 1351717) (lf 58829979623499) (lf 141304358887647) (lf 138549740404776)) (node (lf 7315365933) (lf 8120885273) (lf 3244331) (lf 7315365933))) (node (node (lf 647185) (lf 16711622839) (lf 130857655943338) (lf 3219847)) (node (lf 6241624093) (lf 1144019320927797406) (lf 9372026984762097385646) (lf 16912539772)) (node (lf 56628540203047) (lf 7315628109) (lf 17249050865) (lf 128655343566906)) (node (lf 3154468903) (lf 16980353229) (lf 3277117) (lf 3154468903))) (node (node (lf 663569) (lf 104466222637226) (lf 139104396091627) (lf 1187973)) (node (lf 4228112411) (lf 5167980613) (lf 8892402629997261095088) (lf 15436226662)) (node (lf 10920724719606218145828) (lf 5302214727) (lf 3178765) (lf 16107044950)) (node (lf 62125695672361) (lf 140752388325584) (lf 3195211) (lf 62125695672361)))) (node (node (node (lf 1351813) (lf 12617810068) (lf 1612345298024710182) (lf 3424615)) (node (lf 47832447049751) (lf 16980091037) (lf 69826572574799) (lf 16644087928)) (node (lf 10805829785) (lf 44535120437257) (lf 141304224522429) (lf 136349643374616)) (node (lf 129205167055019) (lf 16174948553) (lf 3277089) (lf 138554572243056))) (node (node (lf 630801) (lf 3825655849) (lf 1080992019110232232) (lf 3359091)) (node (lf 50031738724379) (lf 69823216672799) (lf 132507192058031) (lf 704519)) (node (lf 10773096719422698307588) (lf 12175328513094859710530) (lf 140754603065534) (lf 12214517814)) (node (lf 15906218155) (lf 1558297154291458074) (lf 3227955) (lf 15906218155))) (node (node (lf 1302673) (lf 12416524441) (lf 62129722712109) (lf 3441021)) (node (lf 14832345243) (lf 1441185969646010416) (lf 1657386792662171728) (lf 10201735192)) (node (lf 127004935774371) (lf 15906480331) (lf 3187075) (lf 139650460008506)) (node (lf 7449600047) (lf 69825364451415) (lf 3440961) (lf 7449600047))) (node (node (lf 1712273) (lf 104466155389082) (lf 139104127639725) (lf 12214255621)) (node (lf 10805829787) (lf 1630279) (lf 811059) (lf 16107315312)) (node (lf 10920724719606218129416) (lf 14027448519) (lf 3293453) (lf 15435874394)) (node (lf 132503030849705) (lf 140752254009504) (lf 3342673) (lf 132503030849705)))) (node (node (node (lf 319495) (lf 30239992635415) (lf 1071984270166769830) (lf 3391851)) (node (lf 1253401) (lf 4228341807) (lf 69826438324271) (lf 17046741118)) (node (lf 2617548835) (lf 128107132035269) (lf 139104060407996) (lf 102265856147496)) (node (lf 1053944579064430763) (lf 1613973) (lf 3227943) (lf 139654889193596))) (node (node (lf 1679505) (lf 66524279136297) (lf 13355938164705535475786) (lf 3252619)) (node (lf 10404224882845128286226) (lf 140200551866543) (lf 131407411994831) (lf 15435874311)) (node (lf 774711505958748292) (lf 1679437) (lf 141304359002361) (lf 131953610063926)) (node (lf 12684992677) (lf 68725718605901) (lf 3408183) (lf 12684992677))) (node (node (lf 1695879) (lf 1116994424628641944) (lf 68726792478765) (lf 3383707)) (node (lf 12684861589) (lf 4765294659) (lf 1657386792661942320) (lf 12215001142)) (node (lf 127005338427555) (lf 15906480325) (lf 3260675) (lf 128656283091016)) (node (lf 12819226795) (lf 69825364418639) (lf 3424579) (lf 12819226795))) (node (node (lf 10537345173) (lf 8389107771) (lf 1135039063399415980) (lf 13422862408)) (node (lf 10671579287) (lf 56630687883331) (lf 141303956185273) (lf 16912621692)) (node (lf 8560118009301034123400) (lf 14966972619) (lf 3244303) (lf 16912449626)) (node (lf 3959873587) (lf 811043) (lf 3490135) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8639a83ab0e6d 0x8523d1c2450e39 0x197c32047a58272 0x1e9e27c84fd0c6e) (w 0x142c3d4c5670cad 0x1eb62be80548f57 0x1542ac864f0af9 0x5340a787af800a)) (q (w 0x1ece15785268f63 0x1ed623b84750091 0x16f23dbc12f0815 0x1eee32087b98cbe) (w 0x19342b747bd8446 0x1efe002803b0aaa 0x10522aac5550009 0x156c2b847c18912))) (q (q (w 0x15f62be85718076 0x113c0e183570091 0xa4c3da47c38892 0x1f1e04782248f8b) (w 0x1862308c5690c21 0x1f262e186198c66 0x1ec604b80950f61 0x1f2e30686550c85)) (q (w 0x1f3625c85410a69 0x19a3e7c5450a69 0x197c30e47d183ce 0x116421f461d8ca2) (w 0x114c22047d387f6 0x66422747d587f6 0x1f461c287d08faf 0x123ecc1c70315)))) (q (q (q (w 0x156e2ad855907fa 0x102a3edc5470a05 0x197c30947dd87f2 0x1f862a885008fbf) (w 0x198a3f1c24f0461 0x15b42e347e58c8e 0x167e31f859e8b8f 0x10323f3c6330c91)) (q (w 0x191c31747e987f2 0x1f7c32047eb8c8a 0x1fbe32f865c8fdb 0x1fce29387f18c82) (w 0x140a3fac2590a09 0x121c20d47f78a9a 0x1f9e3f385a88ff3 0x194a3fdc39707e9))) (q (q (w 0x1ffe32187fd8caa 0x16a2400c4b30a6d 0x9fc28745698ad2 0x200e127822e8b53) (w 0x20162b6865d0a51 0x14a2403c4970a49 0x11843ee47f18fe2 0x162e327858a9013)) (q (w 0x202e29483750a4d 0x1fd2406c109059d 0x191427e480f8866 0x191c2eb48118ace) (w 0x190427e48138c8a 0x162240ac65d0ada 0x205429445898c9a 0x20662b38644902f))))) (q (q (q (q (w 0x16f62de865f0ba5 0x149a40dc42d0a01 0x12443f947e58fca 0x11ec02447f389fa) (w 0x207632a860c88f7 0x149240fc8150a49 0x93c281482186da 0x209621185009047)) (q (w 0x14d2413c1e300cd 0x20742d24829898e 0xfe424884149057 0x20be1fc8416905b) (w 0x1244418c3f90825 0x11ee23c847a9067 0x20d6008800f0fd1 0x14922d3c6470b4d))) (q (q (w 0x20d434448378942 0x1542b185849073 0x16161b588208ac7 0x9fc410c4610a19) (w 0x20f617d84129077 0x96c3fb483f8802 0x210e3ef860a9083 0x140a422c25b0a09)) (q (w 0x197c2fc484784b6 0x17f632385fc9093 0x1f3a425c2a90a51 0x20c05647cf895a) (w 0x213e3f78650909b 0x142a428c2350a09 0x190c27e4853909e 0x215e0a0841a90ab)))) (q (q (q (w 0x1a3242cc2a90a4d 0xfac1d1485b88b2 0x2176183841887d7 0xfc03b848309e9) (w 0x1dc1fa485f807a 0x12dc279486180e6 0x1241e6848290c7 0x57c20d486586c2)) (q (w 0x56c0bf4867896e 0x146c1e8847a90d3 0x19342f6486b8a3a 0x160c30386268bdb) (w 0x183a436c055094a 0x142a437c4090f56 0x1594329887188b2 0x155c2aa48738c86))) (q (q (w 0x155e3d586448aab 0x10622b7c56f0075 0x11443ee47ab8856 0x126c42c4875825e) (w 0x15f62be805490ef 0x10222acc64f0ab1 0x170243cc3fb08a6 0x143243dc2230fca)) (q (w 0x52c20b487d88b2 0x23c14e822490ff 0x220e17784089103 0x1052442c1610259) (w 0x93c10848878936 0x1ea63d4860e9113 0x892445c16d09b1 0x183c205488d83fe)))))) (q (q (q (q (q (w 0x126c209488f8ace 0x224e305840a9123 0xb642b5c56b0bb5 0x183420545db8cd2) (w 0x1072306c6430aca 0x584210489582c2 0x22661298230912f 0x13ba44dc48b0a49)) (q (w 0x7cc26c489d890e 0x27412680b0913f 0x1c402b86a10136 0xbdc19246a180e6) (w 0x7cc0ba48a185d2 0x91c05786d69147 0x22960398071046a 0x229e2b6863709f1))) (q (q (w 0x22a61fc814d0829 0x22ae24384470de5 0x13e4292832d087a 0x180431b865d076a) (w 0x18de3238616887b 0x191c2e048ad8cc6 0x1052457c6630b83 0x198c29248b18296)) (q (w 0x1b8a459c6170ace 0x20c12f46e384e2 0x13642438536916b 0x100420948b78536) (w 0x204432b48b98912 0x13f245dc50f1023 0x213c29248bd8aae 0x2c2460c50b117f)))) (q (q (q (w 0x231636b88c38106 0x1974463c65f0c55 0x21fa465c4d71193 0x11842ab48cd87f2) (w 0x15c1f348cf89fa 0x194c28548d180b2 0x100437945658aca 0x234e25984ad0dde)) (q (w 0x235637284310db5 0x235e27e83ab047e 0x23662b686510a15 0xbec20b88db8c26) (w 0x1b6c372814b07f2 0x10bc21684510dde 0x1d427984f10846 0x236246ec6ff00ee))) (q (q (w 0x52c20a861308b2 0x237e217850091b3 0x1bbc37988d90db6 0x121c25984ad11a6) (w 0x217a36dc6ff11ba 0x21cc46b48d380ea 0x1bfc25686f311a6 0x235c228855691a7)) (q (w 0x1bec46984f309e2 0x1bfc03b80750db6 0xef437488d1078e 0xeac12288d48db7) (w 0x11442ab88d389fa 0x1dc03a84f309e2 0x217c43988d28aaf 0x1d42ab84ad0de6))))) (q (q (q (q (w 0x208c37d45578dfe 0x1b6c36f855710bf 0xf1c46886e9077a 0x20c350455787d2) (w 0x1a8612388a50dae 0x155c37b83bd119e 0x102236dc3c70dfe 0x17e430783a91142)) (q (w 0x194432b856d0ace 0x1bbc23083f90a16 0x23c1d686e5084e 0xf4c1de807700e2) (w 0x155c37b83c70dfe 0x155e37486db0df6 0x14042ab88470dad 0x155e1f486db0df6))) (q (q (w 0x155c36f86db10bd 0x118420443e987d2 0x159e30e84408aaf 0x10322b6c4550a15) (w 0x1522fcc2e9025e 0x1ec4111457f8afe 0xbec418461d844a 0x1bbe15185268db7)) (q (w 0x1b8a318c6330c61 0x14a4059829b04c6 0x180c331843d076e 0x190432a86470cbe) (w 0x98e1eb86430c8a 0x22aa21ec1570835 0xed4292889b065a 0x194432f86010cba)))) (q (q (q (w 0x1c0c23083d70a16 0x15442a386f7090a 0xf637f803d007e 0x143c228827904c5) (w 0x152432987030a16 0x233c32186f70caa 0x1ba401e86fb09fa 0xfd437586ff077a)) (q (w 0x98e1f4807700e6 0x8d403883af1189 0x98e374807304c6 0x98c37d803d0dd1) (w 0x1dc03983bd07ea 0xf61e386eb07d2 0x135a131c29b0a4d 0x17742e2464588c2))) (q (q (w 0x118446d88328b8b 0x161e32385868cbb 0x18b2307c6470c1d 0x14d22b2c4d70aca) (w 0xfe42ab46e3897a 0x1bfe0f984e08aaf 0x8ca3d8c12f0fb9 0x210c2044833857a)) (q (w 0x19342bd48438826 0xfe41fd87828af7 0x7dc25d84f290bf 0x12ec15f853690e7) (w 0x209e01388269143 0x88a31cc63909f1 0x8dc452c1ff053a 0x231613f874e9157))))))) (q (q (q (q (q (q (w 0xb32469c5450a01 0xf3402448d58212 0xaec06143cb8796 0x185a46bc26f04ea) (w 0xf8429447e58fca 0xb2246cc2b707c3 0x1202164c2cb00c2 0x8ca165c0450086)) (q (w 0xabc13348db82c2 0x185c20a48dd83fe 0x56c11646178c8e 0x103c1fe82f091c3) (w 0x11c23f48e38816 0x3543e1447d88fa 0x18b223fc27704de 0x239626c850d0ffa))) (q (q (w 0x184a473c3f90829 0x11844724613918e 0x23a613c850c918f 0x9ba475c1830fa9) (w 0x126c29248ed8332 0x23c61ca83f091df 0x9ba479c84f0a19 0x193c2f048f58256)) (q (w 0x23de13c826e8bc3 0x178a47cc19704dd 0x181c2f245e38c7e 0x15662ac80048bcb) (w 0x208247dc4550a19 0x194e32186550ca6 0x15de01d86070aed 0x20860eb81d50445)))) (q (q (q (w 0x1222bdc57b00a9 0x187a47ec47108e6 0x18cc310461f8caa 0xc3e18784d68c43) (w 0x7f2319c8c90a4d 0x5c09f48ff8362 0xbd600c82f4827f 0x7f20b3c02702cd)) (q (w 0x9404e41fd80ea 0x5960138164813b 0x26a0b4c02702d1 0xa43e8409b804a) (w 0x1f660d087d88fa3 0xb2017c023005d 0x1cc08d402d8046 0x7ee03a81fa8237))) (q (q (w 0xc21ccc0770731 0xa418440318046 0xc2e014830a8613 0xe3a03ac07511fd) (w 0x44178438f80de 0xc16010830485e3 0x542181c0210605 0x7c0a94151803e)) (q (w 0x4de007813682a7 0x7d2089c06b0225 0x122441f41f580da 0x210e1fc8842907f) (w 0x122aec55d0009 0x1584002455f8abe 0x15862ba803a800b 0xea2b9c5730075))))) (q (q (q (q (w 0x160402a403b8af2 0x1562c180548aeb 0x3d22bcc58d01e9 0x16ec10440f58b1e) (w 0x160e2db82088b03 0x8222c6c5b50411 0x177c17342098b72 0x163e31e84f885cf)) (q (w 0x17fa27cc63b09f1 0x18242bc45b58c12 0x16de2ee85cc8af3 0x180207ac5dd01e9) (w 0x19542e445b98cbe 0x172632a86028b77 0xb9a2e6c6550c71 0x191c27c42e78c8e))) (q (q (w 0x16ae32685aa89f3 0x16b22c6c64d0b19 0x193c2f745ad8c9e 0x166631f85988bbb) (w 0x160a2aec63f0ab9 0x18942af45838c7e 0x158631285608abf 0x1522bac6250ae9)) (q (w 0x17442d040558c0e 0x162e880048b43 0x2a01dc5d10075 0x17c0054025804a) (w 0x1746335800a80bf 0x2a011c0230015 0xa40054027804e 0x16e02d800a8053)))) (q (q (q (w 0x2a02ec05d0015 0x1ac400545df8d7a 0x17fe354800a8bdf 0x2a300c6c10015) (w 0x1ad400546038d4a 0x1826362800a8c0f 0x2a312c6d30015 0x1b3c00546398d9a)) (q (w 0x18f6356800a8c77 0x2a31fc6b90015 0x24033400b8d92 0x19e33680668013) (w 0xb2017c013005d 0x4c018402d8026 0x1d60ec80748063 0x8a006c00d0ba1))) (q (q (w 0x19bc03340238026 0x76634385de80cf 0x17fa2e8c67d0bdd 0x1a2c30045df8cea) (w 0x17fe33886028bdf 0x1822300c67f0c0d 0x1a7c31246038d1e 0x182634b86388c0f)) (q (w 0x18f2312c69b0c75 0x1a0c31f46398cf2 0x2e349800a8c77 0xb5a31ec1350fb9) (w 0x8dc0a582230b7a 0x113a2dec1ff053a 0xb5a31fc447036e 0x1412323c29d046e)))))) (q (q (q (q (q (w 0x6fc09f464d884e 0x1212327c2150426 0x173232ac4470c7e 0x9c210465f87f2) (w 0x8dc383466b8052 0x8e4382466d8486 0xc2336c66d0e3a 0xbcc192403180e2)) (q (w 0x19d6083809a8cdf 0x19f600b80150429 0x1cc43c588cd0e89 0x1a1e15785288cff) (w 0x1a3e23084590f19 0x1cca34dc3fb0811 0x1a6c3c946a59096 0x1cfc44d873c8d53))) (q (q (w 0x11643c946ad8d0e 0x14a2354c6a90d63 0x1a9635286b58546 0x106235cc401110d) (w 0x23f422446bd884a 0x57c21046c18332 0x7840f2812c82bf 0x1b2608180c28d8b)) (q (w 0x1c12366c4590e79 0x1c1a120c241047e 0x906120871d0492 0x1dbc3b584890881) (w 0x66423f42498eda 0xa7413f82d68d9f 0x221e0ff82228da7 0x17aa466c58b0f59)))) (q (q (q (w 0x841b78305000a 0xc162e68660800b 0x233405f436f8d0e 0x1ddc25e87788bd7) (w 0x16f2466c3f907f6 0x240ec45bd83e6 0x109c28041d98dd6 0x23fe03c83ba8dd7)) (q (w 0x140a480c0bd0f7d 0xac42be490384aa 0xe1418449058566 0x24261578224920f) (w 0xb5a485c1f309bd 0x5143d7490d83e6 0x1afc2be490f8292 0x91440b46ed8dda))) (q (q (w 0x146a488c2a3102f 0x23c38249138f6a 0x245e1fd876c922b 0x5ba171c2e30b99) (w 0x1e3a48cc1cd03aa 0x1b40bb491b87f6 0x229c449491d80d2 0x247e14e87449127)) (q (w 0x156a490c12b0335 0x126c3c3455b87fe 0x24963d4850c9247 0x177a493c0090c11) (w 0x158430249298012 0x1ef427e492b8786 0x11b428647bd8296 0x81c060492d8502))))) (q (q (q (q (w 0x2422060c26504d2 0x11b431e490983fe 0x14340d38264925f 0x60c22441a78502) (w 0x13f43dd88869263 0x57411649338296 0x24de0b18420926b 0xeea49cc5750b2d)) (q (w 0x1f1a1a1c3b70686 0x16ac0c6493b855e 0x24fe2fe83a8927b 0x44a4a0c7fd0b7d) (w 0x4d447149399272 0xbd2471c5e10ae2 0x51420a494386a6 0x52c4434145880a))) (q (q (w 0x81e1038266880b 0x25160e681d502e9 0x20b4230888b0fb9 0x11a6234850c9117) (w 0xec2fb42818502 0x10042e64947871e 0x252e24585269293 0x229a4a6c3c70a39)) (q (w 0xfa41fb494f87f6 0xfa6430807300ee 0xac615884990a4d 0x2186037806d09bd) (w 0xe3a4a8c6110b1d 0x12443c149538be6 0xc224aac5251136 0xc7c1cc495786fa)))) (q (q (q (w 0xfcc1bc83590a02 0x15341e383a307ee 0xde60f682d686b3 0xed24acc5b70cb5) (w 0x24124adc6510b72 0x1382482c3bf0782 0x68c0c6495d88c2 0xf1c3bf495f8242)) (q (w 0x258e2a7851c92c3 0x1dc24b2c3db0a49 0xe8a4b3c3b1075a 0x106a00cc0150032) (w 0xf6c41b49698956 0x25b6004802492d7 0x89a3e0c4010f81 0x1eb24b7c22503a6))) (q (q (w 0x14f24b8c37101e6 0x184c26c4973898e 0x11840e981cb105a 0x15c44b849758922) (w 0x6b417780cf12ea 0x20d4285850d0a4e 0x1ff43f787dd0812 0x18bc316862b0c1e)) (q (w 0x8424883f908c2 0xbbc18984d685df 0xbec373849108c2 0x18c4187840885df) (w 0x149433186650c1e 0x12441fc846105de 0x15dc2cd813685df 0x47c1a580cf061f)))))))) (q (q (q (q (q (q (q (w 0x142c2868861035a 0x102441a882d1116 0x18dc3fe86310fba 0x198c33086650c1e) (w 0xc4e24883f908c2 0xdc4445c345071d 0x142c1a3838e92e3 0x25c420486110cb2)) (q (w 0x218426b857b0be6 0x25d407983f908c2 0xdc417780210a4e 0x25c624883130a4a) (w 0xbc24bac24f0459 0xc0a2f0c34b0bc2 0xb7c2f085e9074a 0x183c3fe84090a16))) (q (q (w 0xdc44b8862f0c5a 0x14941fc846105de 0xe3a16fc4910626 0xec2c285f7062a) (w 0x218426b80cf035a 0x1ff431787dd0a1a 0x18dc008834b103a 0x104c421865d0c2a)) (q (w 0xfe4248831305be 0x254420442df88c2 0xc0e1a082f085df 0xd62189c2bd04dd) (w 0x46a1acc0db01be 0x17861f783f701fa 0xd6402485e986ba 0xf1c28c851d0386)))) (q (q (q (w 0xa141a3894686b3 0x1976286850b050e 0xeec05f80790751 0x18bc31685fd0b92) (w 0x24ac2b7889f0b12 0xd9c1b4836d06d6 0x142c32e834700a6 0x1434142828704fe)) (q (w 0xa9c2bd405388c2 0xb7203cc22512de 0x17d205fc2870222 0x13821b3c38f11c6) (w 0x19943fe863100a6 0x14e23081f30cc2 0xdae0e781250315 0x162626b87eb09f9))) (q (q (w 0x9da421c27f0b79 0x16fa471c271036a 0x183c20449478b9a 0xe5c19449518cae) (w 0x1241af851892df 0x251c11249718796 0xa4c4b84977853a 0xa5c02449718522)) (q (w 0xc043d74979852a 0xddc185497b85fe 0x114021848286ef 0x25fe041821292fb) (w 0xa14289498184b6 0x229c328451388da 0x2616230800a9307 0x191a4c3c3d71095))))) (q (q (q (q (w 0x42c1f8498983e6 0x26360f9816e9317 0x1f324c7c25d0a05 0x40c13947cd87c6) (w 0x183630684fc84e7 0x18224c8c3970655 0xaa4111499389fa 0x28c0558670932b)) (q (w 0x42c04380150026 0x28e0cb84488027 0x19c615a88210a4d 0x20860f6882109b1) (w 0x14d24cbc5430a71 0x32c16b49998a86 0x4c16c40cb85b6 0xcd617083348027))) (q (q (w 0x173a00cc3bd0031 0xd2c28545cf8ac2 0x89407885289337 0x12742bd40f1856e) (w 0x267624587d4856f 0x1b2403381e104ed 0x1b26214850480cf 0x19a04ec0f90139)) (q (w 0x14dc2e883e307ca 0x1c14d829d0a72 0xb3a020c6790082 0x167c0a9406783ce) (w 0x26860ee8448933f 0x15fa1b8c3710825 0x154441249a3933e 0x7cc3458693134b)))) (q (q (q (w 0x9e42ef82d70296 0x5c10a821704b2 0x1a2e33c8015000e 0x5c10b82790025) (w 0x269e33c8225002a 0x96c2ff808f0c75 0x540038017042a 0x20644c98679044a)) (q (w 0x264e00389a70bae 0xbec280842d0c01 0x1c41285ef0d06 0x20942f783f9082e) (w 0x7cc349868b0aa2 0x96413c85df05ae 0x13f434b8215042e 0x171430c85d70c96))) (q (q (w 0x5c4c985c30b82 0x19f22efc015000e 0x177e2ef8683846a 0xaa434f85470081) (w 0x10434f46938cf2 0x1062ef86790552 0x5400b88e9042d 0x1a0c27e86430ffa)) (q (w 0x118400386930c12 0x150c2a486250016 0xaa434f80070082 0x8a2020c6790bbe) (w 0x85c34582790026 0x15ac27e86970d26 0x195c32d85c11032 0x1a0c33c8015002e)))))) (q (q (q (q (q (w 0x143c13c82168027 0x4e00a80170026 0x85a2efc08f0451 0x5400b8683851e) (w 0x189400c8012802b 0x1040ff85d1002a 0x14d2009c0070cf2 0x72416b401587c6)) (q (w 0x504119401783a6 0x1063fe85d48033 0x59a33cc2d70a1a 0x139429c468b83c6) (w 0x76c0fe46938a7a 0x3ac076852883fb 0x23840fe817881d7 0x150429c40ed82b6))) (q (q (w 0x1a5e1eb852882f3 0x1a7e17583fd0819 0x26824c9c49b0a4d 0x2a4d0c16703ca) (w 0xf0428749a785be 0xa8407a49a9850e 0xf5c44d49ab8176 0x26be07f809a935b)) (q (w 0x26c623682850a19 0x28a4d9c5410a6d 0x10bc3f040a38982 0x17fc1d7863a936b) (w 0x19f4127824d0c12 0x1052003c013000e 0x1462009c1491232 0x19ac2f746098a86)))) (q (q (q (w 0x147233ec4870922 0x35c06149b78a86 0x19f6003867c81af 0x14620cdc1b30335) (w 0x26ee1e389b98a9e 0x18024dec3d70a49 0xd7c17a49bf8756 0x1f1600387c49383)) (q (w 0x1f0a3dac0070f69 0x1c02447c3800e 0x11ee003847a8093 0x21aa432c00710c9) (w 0x1c47e486b800e 0x11fe003847e91fb 0x19aa1e5c0070795 0x1c014466b800e))) (q (q (w 0x9e00380268053 0x9202fc00700bd 0x1c02d4025800e 0x176003805c80b7) (w 0x1b02367c0070d9d 0x1c1ac46c1800e 0x244e003891286b3 0x25e24b6c00712d9)) (q (w 0x1c4b84979800e 0x25c60f8857c800f 0x10163b584050e91 0x8940a5808f0e21) (w 0x8ca4e1c4050446 0xc9a4e2c5390cea 0x26a193c32b06ee 0x8b41188377820a))))) (q (q (q (q (w 0x1b5c00485fe938f 0x272604280c28bff 0x272e27e87cb10f1 0x2736008800f081d) (w 0x202c07581cd0f59 0x2431c49cf8a4e 0x11ac44146df8dbe 0x27461cb83ee9107)) (q (w 0x274e3da82970a39 0x147428c829308f5 0x3bc06485ea93ab 0x146a077c3bb076a) (w 0xf341e5847b0522 0x34406145eb93aa 0xd84070804893ab 0x13f43f584d886c3))) (q (q (w 0x96c01647eb83e6 0xa0c2b749d784b2 0xa0e285850f08ce 0x18a24ecc4290fe9) (w 0x70c02449db8ac6 0xa2c146804893bb 0x27724f0c21113bf 0x277610a821101be)) (q (w 0x8ba4f1c1990899 0x10fa345c2310d16 0xa3c13749e588a6 0x27a613f873293cf) (w 0xfc2185c30b0651 0x1cc02b805907ce 0x27ae01e852100ee 0x1a5a104c55f0411)))) (q (q (q (w 0x16fc3e34305860a 0x1184437455f8b9a 0x27b61df850a90df 0xb624f7c4590815) (w 0x9e416b49f1821e 0x135622884d50a3e 0x1c0a0d5c1ab05ad 0x22dc16b49f393d6)) (q (w 0x27d615187f0916f 0x27ca4fbc2a90f8d 0x1bba4f9c3e90a86 0x9fc28649f98916) (w 0x27f615680f493f7 0xad624c82b50a4d 0x11a24b8c1ed12e1 0x8ec1144469850a))) (q (q (w 0x280612a850493ff 0x280e1e083bf0ae1 0x151c37d83ab0dd1 0x1c0e1f489eb0e06) (w 0x1bca4f5c0cd05b1 0xba419d86551396 0x1c402c803f064a 0x1b941f8852f13e6)) (q (w 0x1cc01e80770e06 0xfa435085490dee 0x1b5c04180aa807f 0x21241d483af010e) (w 0xfc17b84fd0c82 0xf4c03886e90d42 0x1cc01e807707e2 0xfc402b805907ce))))))) (q (q (q (q (q (q (w 0xfe039803d00ee 0xfc37d854711a1 0xf403b83f107d2 0x11bc28c403d80e6) (w 0x122c319889e807f 0x52c3f2841480af 0x13f202cc2a907f2 0x49c09f4071848a)) (q (w 0x84203bc22d00e7 0x21f42058279025e 0x14a21f4c45907f6 0x6a40fa446f855a) (w 0x18ce17a83a28a5f 0x128c29381d311cd 0x12a2350c57b03a7 0x47c20546d793b6))) (q (q (w 0x964281411f87fe 0xb740e581f48dcb 0xa7444641f585b2 0x1bce0aa822c8dd3) (w 0x85a37bc3fd0f7d 0x66422446fb8106 0xa262e782888e07 0x4fa2e7c28f0a3d)) (q (w 0x1044c447bf8252 0x1fe2446c27f13f6 0x95c10a48d18282 0x26224f9c08313b7) (w 0xaf41164a0584fe 0x9e414d82d6940f 0x9a504c213045a 0xf44134a0b8012)))) (q (q (q (w 0xf4004866a904f 0x17ba42ec85d141b 0x66a2f7c03d0012 0x774490419b8252) (w 0xc0e17083029243 0x2242507c4bd0841 0xb9400248918802 0xb961fd89e4800b)) (q (w 0x243a376c6890dd9 0x844bd490f803e 0xd9e037836692f7 0x1dba4f2c23913ed) (w 0x1164230876d095a 0x282e01e8a0a93ef 0x4143e84a1183ca 0xf400486249427))) (q (q (w 0x28560f384ca8c4b 0x14d250bc4c50a6d 0xb0c50b4a198986 0x286e0ac822c942f) (w 0xc6618c831d06c5 0x25b218ec3f90811 0x11843a8496d807a 0x287e4c1850a943b)) (q (w 0x1ad2510c49b00b1 0x28964fd8a23909e 0x14b2513c8bf10e1 0x27ea296c5cd0cc2) (w 0x28ae3778a29909e 0x212a0d8c1b103f5 0x14e2427c50b109e 0xe641f74a2d8a8e))))) (q (q (q (q (w 0x13d621884f4945f 0x28c61f184b90a69 0x24f2519c5490a69 0x11542b78017024a) (w 0x99c132834f0192 0x16a44fd8281110e 0x16ec3fe827f03fe 0x15ac32087b90c86)) (q (w 0x8ec27e40178c96 0xa140f882d68193 0x24f63fe883a824b 0x1a5a51ac81113f5) (w 0xf741e14a378fde 0x15842b886050f5a 0x102c44180cf035a 0x21f422c8871093e))) (q (q (w 0x13ac1f843c387f6 0xdf419d44eb87e6 0xf44e985188c0b 0xa7411d861c93a7) (w 0x14ac45688e68c3b 0xf141e480488a57 0x284c20d4a39807a 0x284e01e8231083a)) (q (w 0x268a494c03d1251 0xabc0ff888701e2 0x1244158868706ea 0x1044fd43758f66) (w 0x38607082988083 0x25fc10a8687837e 0x268e01e89de8f67 0x13f24efc5511035)))) (q (q (q (w 0xd6c1cc4017802e 0x5a1adc3f307ea 0xaa43cc40178476 0x14dc50882328733) (w 0x249e01e89269477 0x27ba51ec1c1042d 0x20c3d949ef87f6 0x36c4bf47b3849a)) (q (w 0x85409c8024947f 0x1dfc34b879e9483 0x2916183841e9487 0x35a523c425096a) (w 0x35e13a826f0202 0x1ed23e2c03d0f89 0xf43e147b5807a 0x12601e80488f87))) (q (q (w 0xba3e8c03d0fa1 0xf4016402f807a 0x11ee01e847a805b 0x21aa432c03d10c9) (w 0xf447e486b807a 0x11fe01e847e91fb 0x221e5c03d0795 0xf43674009807a)) (q (w 0x1b0601e86c08d9f 0x244a1acc03d06b1 0xf44bc4913807a 0x1e01e800692f3) (w 0x27822f5c03d0bd5 0xf44ee49e1807a 0x275e01e89d693bb 0x265201ec03d06c1)))))) (q (q (q (q (q (w 0xd8611b82010286 0x21b20d5c1af0355 0x1c8a0d7c5271016 0x29260aa886d848a) (w 0x271c0418a4110d9 0x8d431d8a490462 0x292411d87369493 0x25ce1f189729493)) (q (w 0x159a525ca4909f9 0x159e1fd887d08b2 0x1dcc2f5c54f0bd5 0x11043b78459149b) (w 0x1db41fd81830faa 0x85a527c63b0332 0x14a414d82711392 0x1a0443e83c304f2))) (q (q (w 0x127409486e70d6e 0x109418480630eb2 0x1084245876f0836 0x6643b6849b0ed6) (w 0x2934243863b0256 0x2074527848b0ede 0x1fbc321861f0ffa 0x6643b68a4b0c82)) (q (w 0x22d410b43c38c76 0xa3c4db449d8422 0x63c1e583c30eea 0x24403c48b58c76) (w 0x25cc15e87370406 0x15ec2aa80e50012 0x123c20581ad0ade 0x1adc340876f0492)))) (q (q (q (w 0x187c40e811d0dce 0xfec32087b90c86 0x22048c76d08b2 0x14dc29a82c107c6) (w 0xcc419980910a92 0x110c1e083bf090e 0x21f422c88710882 0xf0c3ba88b50ee6)) (q (w 0x64c0cc876d07f6 0x292431d87690306 0x292c321861f0ffa 0x152400a80088123) (w 0x9d41378101057e 0x28ca124c87d04f2 0x11c43eb833b06fe 0x926124876d0892))) (q (q (w 0x2428682c111ed 0x92425c84bb13ee 0xf0e17483a28493 0x34c10b812f081e) (w 0x9d413781010186 0x14342858279077a 0x18ec124876f08c2 0x292c32187fd103a)) (q (w 0x35c4db42498122 0x2441248773051e 0x22d614883ca8493 0x1dac07983db0d41) (w 0x121c25585270a4a 0x11ac1e084490ade 0x143c3b6845108da 0x1adc340887d0a1a))))) (q (q (q (q (w 0x13ac22440f38dce 0x110c0d2856e89d7 0x127c1df83b30af6 0x1db41fd845910e2) (w 0x121c1e983dd09d6 0x149c4058529018a 0x40414d80c313aa 0x9e406b827504de)) (q (w 0x1a042f5877301e6 0x187c3fe86e70d6e 0x1fbc32486190c86 0x1da40488a4b0c82) (w 0xb3a079c2490eea 0x1814210815f02c2 0x12443b6876b0fae 0x149c02284870916))) (q (q (w 0x9bc080829b0186 0x1dbc3ba863b04ea 0x70c1ab8484834b 0xece3eb84490f8a) (w 0x71c3d685ad0fb1 0x11041ee83db09b2 0xfec229889b0916 0x13ae1548736838f)) (q (w 0x18407f84cf11b6 0x9dc06a80c300c6 0xecc24385270536 0x1dbc0d281c70eda) (w 0x244124877501e6 0x4743b486e70d6e 0x190c30f82610c76 0x19043f786490c62)))) (q (q (q (w 0xcbc2be40919496 0xa4c148804881e7 0x71e0428216834b 0x9d4124c1010185) (w 0x67c44284ca8523 0x14dc29c86c5070e 0xa8c14e87750e6e 0x14da0cfc7490536)) (q (w 0x20c38642938992 0xece11a8247042a 0x16b609d8295042d 0x258a2f5c5cb04c9) (w 0x11e423d83d112f2 0xd1420743d19376 0x135413d856f09c2 0x149c16b80cb0af6))) (q (q (w 0x18c43f7856b0562 0x192c1ee83db103a 0x244432186490c82 0x9140f982a309fa) (w 0x2624504873684f7 0x7cc13c820b041e 0x1dd4325856b136e 0x1a04122827b09fa)) (q (w 0x1d243b486e70d6e 0x4bc1e8876f0122 0x1c8c09d83cb024e 0x2712107c63b0272) (w 0x1cdc116824d0a86 0x271a13dc29b053a 0x1c8c12582150106 0xb5c0ff81f30e6e))))))))) (q (q (q (q (q (q (q (q (w 0x4b40c1827b04ca 0xe744db427b8c76 0x9ec13c847b842e 0x83c23d427b8e92) (w 0x1cdc0aa872288f7 0x67c45b888703e6 0x150c30489d308a2 0xf2c0a0876f0e92)) (q (w 0x9ec23d8279052a 0x16ec31887b90ad6 0x190c32486410c96 0x1dbc107863b09fa) (w 0x83c1d9809107a2 0x1ed4106851e833f 0x9ee0418085138e 0x92c16b81f30e45))) (q (q (w 0x9ec10b821504f2 0x44a13dc63b02c2 0x156c16d80cb0112 0xdd411285cd03e6) (w 0x164413d873703fe 0x1eb41e3876d0ed6 0xf7424584910af6 0x1ad437782b11016)) (q (w 0x192c3f787b90ad6 0xecc27e86430c82 0x47437386b70d02 0xf443b787690c76) (w 0x67c3ba82a3041e 0x4b2044c0910e92 0xf1c304419f8306 0xf940ca8008841f)))) (q (q (q (w 0x89629a844907c6 0xa6c16280170e6d 0x243b783e50a72 0x89426284ad0986) (w 0xfca112c6e70d02 0xdec1f7427b81f6 0x14d40f3827b0012 0x4e439143758a72)) (q (w 0x77c39b812d1312 0xece00488270586 0x1b1409c886d09f9 0xf9400483b30a6e) (w 0x20642b5837507c6 0x9fc47d86570cb6 0x190c4a4876a86eb 0x7fc18484fd02be))) (q (q (w 0x13c439b83970476 0x12ec29b81db0586 0x57e1f183e50012 0x79c25c827b0011) (w 0x1dbc0af85390a6a 0x57e112876d06ea 0x9ee39b81ff129d 0xdec1fa87b30235)) (q (w 0x14d40f382c50012 0x194413d83c90a72 0x57c13f83bd0a1e 0x1dcc31d82250eda) (w 0x9ee04887490112 0xcc419981c50f5d 0xed400480bb017a 0xf4c1f183e5076e))))) (q (q (q (q (w 0x143c32885b904f6 0x8943b6815f077a 0x47437386b70d02 0x1d2413f87690c76) (w 0x57e04487730122 0x11440e2c8110a19 0x2443a4827f02be 0x57e52480890ee6)) (q (w 0x1dcc048883b0e91 0x57c2a4876f0112 0x5e14e801682bf 0x57e524881102bd) (w 0xf741df83c10af9 0xac429482810a1e 0x16ec2db86610cb6 0x1eb45018282844b))) (q (q (w 0x14a440583dd0af6 0xac432187fd0502 0xa0a13dc6410fde 0xacc14089050af6) (w 0xa0c24b89648507 0x1ff43f782b104f6 0x273a13dc6430c82 0xefc1e081ab0ae2)) (q (w 0x16a44fd82d905ae 0x1adc340827f0546 0x2443a487690dce 0x57c3ba80890ee6) (w 0x19043f786430ffa 0x2924525864b0ad6 0x106c483841c8113 0x57e23c89788123)))) (q (q (q (w 0xd64141c51d0a32 0x1dc42a683c704b6 0x4e410842b38112 0x2243fb877086eb) (w 0x2f437b42b38566 0x1a0413384f9034e 0x1ff433186e70d6e 0xf041df86610b76)) (q (w 0x11843b741a78ed2 0x7fc39b88230aa2 0x1ff4514850f034e 0x1dc431d811d0cc2) (w 0xacc3b9827f0112 0x19344ab8420834f 0x1db43b5844702c2 0x15443b7848b0922))) (q (q (w 0x7fc39b824f1046 0x121c04487710c76 0x1db449882648767 0x1adc340848b044a) (w 0x17aa1dbc4870dce 0xfe422484f90306 0x20943b589930eda 0x202c1db876f0aa2)) (q (w 0x1dc41d98527090e 0xacc3b9827f0112 0xece3b481a70a4e 0x99c27c80bd0ab5) (w 0x1eb428682250cae 0x1b9c35b86810562 0x1da429483dd1016 0xf2447e422588a2)))))) (q (q (q (q (q (w 0x13a44c983ef0eda 0x154441285010ed6 0xe8a158c0890ee2 0x20c4e081c3007a) (w 0x93c4e3864d1302 0x1dac0ff873702c2 0xac43b78491044a 0x149c29483d30766)) (q (w 0xacc3b9827f034e 0x69e04487710c76 0x89624d88b30d71 0x25e20d3c2a3034d) (w 0x146c28c82b1879e 0xece21688d28567 0x57e435815f0565 0xede123823b0e0d))) (q (q (w 0x24821e4c3c7136d 0x8c223cc44f0c7e 0x12e44b6447b82b6 0xada26ac8a10a6e) (w 0xaf429e42b7893e 0x13a6161822c893f 0x1ffc2d445b782c6 0x18fe1258a1a8bd7)) (q (w 0x18ea350c24b08f5 0x36c08d463b8012 0x1bde0f988e48d8b 0x7ea3fbc24b11c1) (w 0x1ffe27984ed037a 0x130626084bf12d9 0xe1c08481e70011 0x20960ed84f09023)))) (q (q (q (w 0x2662435c4c71489 0x12ec4d9486d87c6 0x22de4ac8266910b 0x234e16283e50a79) (w 0x24320afc54102bd 0x2dc4804541848a 0x240625e853c91ef 0x13f2303c0090c0d)) (q (w 0x9da482c8e70fda 0xfba483c10501fe 0xeb438d431f863e 0x24463ba8767121b) (w 0xdd2498c2590421 0x248c3c7494984b2 0x253e16f87509247 0x256616282c30011))) (q (q (w 0x7cc244827f118d 0x79c0ef844892c7 0x25ce038873092cb 0x1e5a4c4c3b709f9) (w 0x26ce347879108a6 0x26de15f82c10011 0x1dd24e2c1930259 0x1c5a4fbc7670756)) (q (w 0x280e3b18771075a 0x1ccc39e89630e39 0x28261d6871892c7 0x28a63b28a1b8ee6) (w 0x28ce3b283ab0ee5 0x2052522c8190191 0x11c14c4a498476 0xb7c3ca4a4b808a))))) (q (q (q (q (w 0x293e347850c949b 0x21e63c988790f31 0xb1a528c14b0f81 0xebc3844a5380ca) (w 0x11543cc4a558e92 0x10143914a578f26 0x22b44c944058e6e 0x1e6c5268786915b)) (q (w 0xebc38d4a4d8f3a 0x268c10b4a598eea 0x20960f3882494b7 0x1e243cd89330e5d) (w 0x852499c7550e86 0x23c3844a5d849a 0x92c10a4a5f8e92 0x1ef611f87bc94c3))) (q (q (w 0x1e32531c10512d9 0x1e0a532c7850936 0x299653284910916 0x299e28788711189) (w 0x1d0c11f829d1265 0x8fe3aa879b0e5e 0x1d52499c2a30e9d 0x2740564a698546)) (q (w 0xeac385409d8162 0x93433a470b8e1a 0x29b6119822d14d7 0x2412537c29d0e85) (w 0xaa43994a718296 0x29d616f873e94e7 0x2a53bc061099d 0x18942f780090aae)))) (q (q (q (w 0x244d386068aaf 0x11324d3c6250bde 0x173253cc44703c2 0x7fc3a04a7b83fe) (w 0x29fe14e873e94fb 0x10120aec15d0465 0x10163a48737053a 0x9ac13381d10319)) (q (w 0x9ae125821083a3 0x27ea540c89b0ea1 0x295e3ab879f14ae 0x1d5a541c2a30e99) (w 0x2a043a7491f923e 0x33416e46ad8d5a 0x259c1d787589503 0x2644b6470b8e16))) (q (q (w 0x22ae0a588aa950b 0x1cea511ca230b51 0x11844464a87853a 0x1cc44218744911b) (w 0x2a263ab878b0f32 0x1e6439885bd0e89 0x8b22dec7570f16 0x2a243cf416382c6)) (q (w 0x2a2e24880589513 0x1e243cb872f0e86 0x17c02d89a6951b 0x1e843a04a8f80ba) (w 0x111c53c84ce8f43 0x1d741d5876a9523 0x27164e280089527 0x1cda54ac2a90e81))))))) (q (q (q (q (q (q (w 0x1dac391876d1442 0x2a5e0e9857c9443 0x2a663c780710e51 0x293a54dc12f081d) (w 0x66413b4a9d8ffa 0x2a8630f8440953f 0x1cfa551c2a90e75 0x122c3cf43998732)) (q (w 0x24343ba4aa58f2e 0x63e0c7812c954f 0x1492554c2a90e79 0x15144504aab94ca) (w 0x2ab6425873c8a8b 0xe623d1c23b0f45 0x2abe2948aad1136 0x1e42558c4590e9d))) (q (q (w 0x126c5564ab387f6 0x227c3974ab58a4a 0x1d744558734956f 0x22aa55cc7470e42) (w 0x29bc3aa47c98f92 0x2aee151891e94df 0x23e255ec24d0459 0x26fc31d48f992ca)) (q (w 0x214c29349bf8012 0xaec15c800890a7 0x1d9417d8772957f 0x2a5654a879c9583) (w 0x14941cc84911545 0x4442be4ac38a52 0x100e2018412958b 0x199237bc27f0ded)))) (q (q (q (w 0x91c3824ac78c42 0x153c4e84ac9848a 0x20743fe83e89597 0x1efe0d987be87d3) (w 0x2b36010801f082d 0x2074235899b0639 0x27ac287499b8ffa 0x15ac32187fd050e)) (q (w 0x64402449eb8c96 0x2b461a78408959f 0x5260a484a311cd 0x104a569c9790a3d) (w 0x1b416d4ad586d2 0x1ea44d84ad780d6 0xc0420947a9925e 0x3340fa4ad98942))) (q (q (w 0x2b760ef827095b7 0x1dca56fc1411209 0x84a570c76f05be 0x4b2571c0d901b6) (w 0xebc3b54ae58332 0x2040714ae78e22 0x2ba63da851e81c7 0x2bae37788590e65)) (q (w 0x1dd2074c0e90225 0x72426c4aed875e 0x1864318849511ce 0x17ae2f580c88393) (w 0x229a577c2c30a6d 0x1a4a10fc417043e 0x25c4bd4693857a 0xaf426a8a3a95e3))))) (q (q (q (q (w 0x1e1c455874089ab 0x2bce4fd87509477 0x261257ac1010a79 0x9fc50e49858012) (w 0xa6257bc50b0a1e 0x187257cc7c3036a 0xeac3a4461d83fe 0x1842654afb8e8e)) (q (w 0xd2c5684afd80c6 0xc0618088b895a3 0x1caa45cc06314a5 0x1e14529c73f1156) (w 0x27ec14e88b695ff 0x89a45bc1ff04fe 0x1d9a11ec08f047a 0x8a2580c75f0936))) (q (q (w 0x96c04e4b03915e 0x2594166409d8106 0x253c3ab4b05820a 0x227c30988b0929f) (w 0x1f263e488b08c27 0x6ee0dc81bb042d 0x1e4a583c0090015 0x29da584ca650912)) (q (w 0x12443cf4a7780c6 0xe244c54b0b8f2e 0x2c3607d835a9317 0x227a02bc45300ad) (w 0x9742824b0f88a6 0x2c4e12785049623 0x2c560ff89471155 0x22060ff82391101)))) (q (q (q (w 0x66e53c819b0899 0x140253cc85f0b99 0x124c3d64b178a9a 0x1ac03682dc9633) (w 0xf60e1803c9637 0xcd24eac0f713a9 0x13ec38543358682 0x1c2e1308aba8683)) (q (w 0x273a55dc4111611 0x148455749cf80da 0x1976037865c955f 0x18121b3c9cd06cd) (w 0x77c227896506ae 0x4244138421141a 0x151c29a83e30a6e 0x134455d4605897a))) (q (q (w 0xd662a68358941b 0x163a3f5c2450fd5 0x25640ae458f8c42 0x243004abb8012) (w 0x2c2623087988c03 0xdba58ec14112e9 0x1d0a1b7c3f903fe 0x121c3674a7594ea)) (q (w 0x14a4292829b163f 0x2c8e2198b109643 0xb6a0f6c1ed09b1 0xb0429c4b258ad6) (w 0x100e17f8402964f 0x1b7a471c8e30339 0x20ce505896d1066 0x157255bcab70f2d)))))) (q (q (q (q (q (w 0xfa43304b298406 0x9401382309657 0x22464568890965b 0x22b63f188271005) (w 0x2cbe38f80590e65 0x14a257fcaff0ea1 0x1cd2551cab51546 0x1d74580872100b2)) (q (w 0x2ad656e82748e43 0x5fa56ec42f1621 0x15f20acc1f702b2 0x7de34686c30de2) (w 0x15f602280430909 0x2c063a28a750e75 0x1c5242cca6510b1 0x1daa598c71105be))) (q (q (w 0x10dc2804ae195c2 0x11645544b33931e 0x26be4d78276966b 0x21ea479c8f30a51) (w 0xfc259bc14b0922 0x15c3c84b398722 0x2cee3cf87970e5e 0x1caa59ec4010881)) (q (w 0x1c6259fc2df00b2 0x96c3ed4b319662 0xfe423086129683 0x17bc31289290016) (w 0xb0415f89b71066 0x106c1c2841c9067 0xe041be84189687 0x10745088418968b)))) (q (q (q (w 0x9c014841c968f 0x10fc5638526804f 0x122c22983fb158f 0x209c3e8841a9693) (w 0xdf444b47d1968e 0x122c563437d8702 0xaa459d482787f6 0x1d84245875e958f)) (q (w 0x1e7c5638742968f 0x6442398448958f 0x1e6444f873088e7 0x7740f0841a9697) (w 0x238e4718276969b 0x2d3e1c183870831 0x225a8c2a90e85 0x96c3264b5390ce))) (q (q (w 0x2d5e219850096ab 0x1cda5acc943089d 0xeb43b04b5b875a 0x2d7e1d6875e96bb) (w 0x1c443b583ad0eb9 0xa2c0d9827496c3 0x151c2804b6394b6 0x1e3c22c879a96cb)) (q (w 0x1e003851c96cf 0x240c989b704dd 0x7e409e81808327 0x26de57e8af48303) (w 0x1e2257ac24d045d 0xf451e4afd9062 0x2da6015830a947b 0x21aa0aec2c302b9))))) (q (q (q (q (w 0xa142b7486b82b6 0x12544734b6b8af6 0x2dbe0ab8b4296db 0x2bd25b8c18b0885) (w 0x115c26c4af58132 0x6cc0ce41f183e2 0x115e09581648367 0x1972577c4bb15dd)) (q (w 0x16243fe86190602 0x322180c6430c92 0x190a3f6c4130fda 0x1bfa54ec4fd153a) (w 0x24301465d8cba 0x2dce1c486fe8c07 0x31e07380c71271 0x107a073c2390e2d))) (q (q (w 0x70402442398282 0x24e610989e1010a 0x1dd2159c54d0565 0x28fc05849e1875a) (w 0xfda51fc08504b6 0x1dd25bac51906ba 0x1f043c74b7795c2 0x2b123e0c7950f0e)) (q (w 0x7ae16b82d903d6 0x25e4562c2f30745 0x2de64c080830a2e 0x1462203c4070b99) (w 0xf2a45ac51b116a 0x1ce25bdc51d08ee 0x11643bc4b7d8552 0x1ac43cf4b7f8efe)))) (q (q (q (w 0x221c52f82288d63 0x1b36366874294bf 0x1c2e48f870b14e5 0x9d4137810100cd) (w 0x27a64f48742923f 0xa0a539c4510a19 0x291c4b642838a96 0x121c367866a8a97)) (q (w 0x14943528aad0536 0x51c187466b8a52 0x1e415282010452 0x37408d40798ade) (w 0x1b4a0a3c3ef07ea 0xa6c58e40418082 0x23c61e288f08da7 0x26fc1cb84250651))) (q (q (w 0x291e00480290046 0x24014802312dd 0x174258ec927137e 0x9345b186df1156) (w 0x13f400486410f72 0x275411a89290092 0x2b421882f30232 0x25b41cf89bf0156)) (q (w 0x17462f780090046 0x17442ff83af0c75 0x27561cb83248ba3 0xa401185d1137e) (w 0x291c58e89270012 0xe5433745d1924e 0x155c3da86088cdf 0x190c301881d141e)))))))) (q (q (q (q (q (q (q (w 0x2b411a84fd1396 0x282c174839b073e 0x2c014802312da 0x70c30445578012) (w 0x2aa301c3c9078e 0x155c192808307d6 0x8c01489bf12da 0x174431d83af0bfe)) (q (w 0x2aa192c9270012 0x2132055c0810232 0x198c40c84fd046a 0x181c1eb867d0a4a) (w 0x17fc0ec80ab064a 0x8c4b6863b075e 0x242e8800b124e 0x766216896e8157))) (q (q (w 0x181a192c7db0155 0x10cc49483251516 0x2ac32685ef0a0a 0xc943f18638864b) (w 0x24055896d1416 0xe8c0548358864b 0xf9c1e383f3063e 0x2ac26883250a02)) (q (w 0x19bc4bc83c88153 0x2401480230152 0xc7e12d80aa8153 0x18c432e43eb864a) (w 0x10ce2df85c30ffa 0x124c29b829b0452 0x52c0478613090e 0xc3400688ad0dbe)))) (q (q (q (w 0xfe45ab8929046a 0x26144b6863b0bde 0x2ac00486eb151e 0x2a431284d1064a) (w 0x269a006c3eb0bfe 0x13fc58b8547004e 0x2ac0048325001a 0xc7c2ff400d89a2)) (q (w 0x34300863b075a 0x2a612d85fe804f 0x24011896d1099 0x9c1d6831f8bfe) (w 0x3631d800d0c02 0x8c1d681d90c01 0x24055863b0052 0xc7c004c00d160e))) (q (q (w 0x8e1e3803e801b 0x2ac00680090151 0x22d43e28b7a8013 0xa3c14889e6801b) (w 0x17402d8008804f 0x1b243df402980be 0x35c0db83ca80bb 0x1534147851b0a3a)) (q (w 0x7cc121816e80bf 0x2ae03282ce8153 0x22e429b83870a71 0x14741e6891281af) (w 0xa46162800883b3 0xc7e1eb89ad0cd5 0xc9600483e31431 0xfae29281d70a51))))) (q (q (q (q (w 0xb0c162886b0011 0x59609381648a37 0x80c2ae833301dd 0x22bc34b40ef8402) (w 0x1d240ff87368a3b 0x1cfc538872a8aaf 0x220438845d18f0a 0x1c422f7c74d0e76)) (q (w 0xfec1fc87130c0a 0x18061a386fe8bff 0x11ac4cd84a50a16 0x1eb42b185710c52) (w 0xc1c35e44a58ffa 0x18961d787188c0f 0x2231cc3d70efd 0x1dca25bc4b7096a))) (q (q (w 0x1ff43f7850b1486 0x21e231dc6430c82 0x190440e87ef0d5a 0x122c3ca466b8c86) (w 0x106c5a184cc8cdf 0x28c19c8008899b 0x120219cc4c1088e 0xfbc4e9851906ba)) (q (w 0x114c2c444c18796 0x1c6c24587128a33 0x1ab607c83f08cfb 0x1dba36fc3411405) (w 0x28c2435c715075e 0x66413a48798a92 0x193c09d8298915b 0x1d5a457ca5d0426)))) (q (q (q (w 0x1e2c3a287311156 0x2aac5908b2c9157 0xafc00448b58aa2 0x12444de49138582) (w 0x24a612e86c8924f 0x9d41378101059d 0x1d9416f875c92db 0x194166475d8ec2)) (q (w 0x96c426496f80c6 0xc5c0a088a2909b 0x13841df841b06ce 0x1a6c4388487091a) (w 0x261622a81f3113e 0x20ae404882b1319 0xcea4d3c1090011 0x26fe224844f06ae))) (q (q (w 0x280e22483810899 0x221e0ff8947110d 0xbb62ac82ed0ae1 0x1bfa055c0630155) (w 0x13445a5873106da 0xfe41ff81528ab3 0x124c56a84d6928f 0x256e4ad850a89af)) (q (w 0x3e607d80f90465 0x22505c54d1205 0xfba257c4af0962 0x139c27283f701fa) (w 0xe0c08380088963 0xf8c1f280088707 0x1fc126821289cb 0x76401e82b280ff)))))) (q (q (q (q (q (w 0x121c3e14a1993a6 0x291e1eb86b49463 0x1ca2538c2df0e4d 0x3745174a8b88b2) (w 0x18ba06ec35b008a 0x34c013488f911e 0x9e147868304ea 0x1a0e3b583d70eed)) (q (w 0x5e211cc2f70471 0x1d2a0bcc88509ca 0x2bbc14848858546 0x1f0a0bcc7cd02f2) (w 0xf1c14141b5836a 0x1f361d687488507 0x1c1a517c29d110d 0xd62547c737075a))) (q (q (w 0xc2449b43598506 0x3ce19880f2926f 0x2b5626184c50011 0x3761ad80dd0235) (w 0x3721adcb310e35 0x15344c740dd961a 0x5a60f18168931f 0x2b4a3d2c2590f49)) (q (w 0x1b22583c0450596 0x2494207425384a6 0x1f4608487d08d93 0x270419c89b30d91) (w 0xe8c319827905d2 0x22bc1f6812f1302 0x28fc4618a5d0132 0x96c041809d109a)))) (q (q (q (w 0x141c4948b550062 0x15343cb4339908e 0x24d2492c8470672 0x280c22484cf157e) (w 0x1e5a267c0290332 0x31c16c48419082 0x128c2dd85d704ce 0x21ec2df85c10942)) (q (w 0x2bfc0ff82370296 0x1e1437a86c70e7e 0x21ee3a882a30e56 0x22bc1d18323147d) (w 0xf5c51183bd0106 0x1d44589876f04b6 0x21ec3bd88410a0e 0x1d4413f8925013e))) (q (q (w 0x2d043cc487b9082 0x20c52e487b90f6 0x8c43458127115f 0x21d4096493584aa) (w 0xfa43c68199099e 0x1e1433186610c1e 0x8ac58f88e6899f 0x18dc3c284cf0282)) (q (w 0x19841f4878d0cc6 0x1e641eb88b50016 0x1dec42389351682 0x210443d876f04aa) (w 0x2bc4417422b924a 0x80c2e086370452 0x1a5c18286630402 0x1dec57084cf87f2))))) (q (q (q (q (w 0x1bd434880590946 0x1e1439f814b046e 0x141c3cc872b124a 0x2d0411583991082) (w 0x2704223422b9646 0x24fc33148419286 0xa6c44c8697010e 0xf5c00586f302aa)) (q (w 0x1e143bd876f05f6 0x2ccc2a387990ec2 0x2494500843704aa 0xc404e400b8456) (w 0x20c3d28028813b 0x1e9651f80488de7 0x8ac00586f30139 0x8ae12e87da8017))) (q (q (w 0xd0e1dd8343066d 0xeee00484bf10b9 0x1392275c3d709d5 0x151c29c8537098a) (w 0x1d24421872290bb 0x102421c7730ed6 0x210c39b404183e6 0xb1419248438ede)) (q (w 0x2c9c00442c5942e 0x21d65a8879e864b 0x21ee3928b370eed 0x22b244cc00b0e29) (w 0xb6a068c0db01a2 0x12f422348b59316 0x24d61e38aca924b 0x26da49dc1ff1275)))) (q (q (q (w 0xfe4309493f8206 0x135e1fc84d68c27 0x1c824c5c5211585 0x90c0f547218a42) (w 0x26de0b0802883d7 0x14e2561c53f0a6d 0xb1450b8acb89ca 0xaac2934ae18a86)) (q (w 0xab41f04af18932 0x2a5e4cd8a9687c3 0x7621d8c3b10e11 0xfc1e683cb036a) (w 0x10c4439403f895a 0xf3613c83c8836b 0x253a586c54716ad 0x263c3aa4add95ba))) (q (q (w 0x8ae3a6822b15ba 0x1cca158c2b113a5 0x114c38f8613049e 0x2cba4c7c74f0912) (w 0xd643a68a0b0456 0x1d5c3a687510922 0x8ae3a6894f0eaa 0x1c2c35282371605)) (q (w 0x1d34399814b0eae 0x253e2a888228d4b 0xe9c35249d38456 0x52c31b882f074a) (w 0x1d2a1d2c74d0e66 0x1d243ab870b0d2e 0x27438443a793a6 0xe9a352c747075a))))))) (q (q (q (q (q (q (w 0x274c3a483a50cc6 0x8ac2a888df0e3e 0xac615881d88457 0x297a1d2cb410455) (w 0x2174249829b0866 0x28744c7830d0c26 0x2d9433d8751086e 0xd643aa87db046a)) (q (w 0x1ccc0a5822b074a 0x1d1a1d3c74d0e3e 0xe9a1d9c3b3075a 0xecc11585471046) (w 0xe94384822b0e92 0x8ae11585470dca 0x201a1d2c2c510b9 0x1f3438443a787be))) (q (q (w 0x14043a38429013a 0x1a921d9c22b0dd6 0xf7e3a4822b13b2 0xc34029831f0e95) (w 0x19ec370874907be 0x15343aa89a50ea2 0x1c7c1d985470eae 0xddc3f143b393b2)) (q (w 0x93c4db8377845a 0x145c09d80e087bf 0xa41ce8213042a 0xe761ef822a81c3) (w 0xdde127816106ed 0x240c04180e10745 0x292a070c24f073a 0x6fc51f80490a9a)))) (q (q (q (w 0x240c45789810062 0xe76127864d1252 0x6fc4ec8377027d 0xe7412782150426) (w 0x386070839f0456 0xa9c09fc10f05b5 0x10ce5aa809c86ef 0x38611580e10765)) (q (w 0x11ba115c54d0dd5 0x284c11643b387ba 0x8e2a7802288df 0xdc641b84a106e1) (w 0x30a0fcc1f909e9 0xe4c27640ff81fe 0x139429d44f5884a 0x1f3622c87128d4b))) (q (q (w 0x1f6e39782430e31 0x1f6c54582430f99 0x201e2a888468fb7 0x154448148379366) (w 0x91441b8b6691bf 0x2d9a41bca8b0fb6 0x20dc3978245100e 0x1d7a3edc7db1366)) (q (w 0x11643b6483788b2 0x1bc454b8782931f 0xe8a4e9c45908da 0xeac4c74a5f9472) (w 0x101e100840695bb 0xca2581c4590f05 0x225401243938726 0x9244ac68f084a))))) (q (q (q (q (w 0x2d9a58ec09916a6 0x1f3458fc3af134a 0x109444a8307163a 0x22564c785070d1e) (w 0x1f344c78507163d 0x26dc1184b1d8d1e 0x20dc58e824d112a 0x2c76126864e912b)) (q (w 0x141c5b383ab1129 0x1a3a44ac68f134a 0x22544c74b1f934a 0x2c9e3ed84fc912b) (w 0x141c4c7869716fd 0x1b345248895166a 0x322524c8950a0e 0x14d2596c23b13d6))) (q (q (w 0x2cbe2a488a109ca 0xb64074808f131d 0x1ee453385090dd2 0x13f432186410ffa) (w 0x2b5c0d585710b26 0x2ac411d885b08d6 0x3a63478b2d165e 0x1b340748a450bad)) (q (w 0x292435884b3112a 0x2ac414e868f0a0e 0x292435884b3165e 0x141c44a86cd0d1e) (w 0x3a458f8b6681d3 0x6ae58180e98a0e 0x274a2c9ca3913a1 0x217c0d58acd10b6)))) (q (q (q (w 0x211c3e6485b81d2 0x263c3478551075a 0x25fe126897e912b 0x141c44a8add16cd) (w 0x105c0ea8412912b 0x2b652080ac83ab 0x91c3e6802b0106 0x141c27e82350fb6)) (q (w 0x216a4e9c895106e 0xdc45bf83b31352 0x19043fe86190fde 0x141c4e986430c92) (w 0x216e0d580e910be 0x7e44d4c4e50b25 0x11441cb854910e6 0x10c4283885b0d62))) (q (q (w 0x7e63478895106e 0x121c0b781e909e1 0x4bc36688b10296 0x22ec13c821712fe) (w 0x2a2c0d5885f08a2 0x192430c85690fb6 0xe5c07481f9164e 0x1a3c2a48895106e)) (q (w 0x20c283885b0d62 0x12ec412853682df 0x5bc1de83ef09ca 0x225441b839708a2) (w 0x216c358868f0a92 0x263a0b7c7cd0a0e 0x20da0b7c16f075e 0x2d9c34788951036)))))) (q (q (q (q (q (w 0x15440d5c50702de 0x141c0b78b670d1e 0x7e61d6873482df 0x1f842168b5b0e69) (w 0x264a347c8070e0e 0x185433086b90da6 0x23244de46b187d2 0x2b2a366c89f0d73)) (q (w 0x151456542938526 0x52c51745458a8e 0x1f3653d87348da7 0x132a3e3c1ff0f8d) (w 0x374260822b08ee 0xa0c5a084e50a6a 0x151c41180d70566 0xfec5af40d780be))) (q (q (w 0x14d415f84e48457 0xd643b942b38a6e 0x132e1d687108983 0x7cc38e87c70e09) (w 0x17042b58aff05ae 0x1c4613f86570cb6 0x1e143e3c3f90da5 0x1c4441d873f0e56)) (q (w 0x258a388c5071086 0x2a1c53f885d053a 0x1c4607087110536 0x186452883590f21) (w 0x3840ff89c30b86 0x1c142af87228fb7 0x3840ff87db0fc3 0x8d45a087e0900f)))) (q (q (q (w 0x20de2a3850304b2 0x4bc421c12d0051 0x15a450c87190152 0x20dc0a589c30b86) (w 0x77c0b4829b100e 0x8d4388853509ca 0x96440d84271682 0x7fc4118b650a06)) (q (w 0xfe42a382b301c2 0x22642af876e8153 0x8d440d83f90152 0x3840ff829b0a06) (w 0x29e2054c5470566 0x17bc3c485bf1432 0x3840ff80a90ed6 0x109c5a082350e22))) (q (q (w 0x2d9428182591036 0x2a62a382b31046 0x1c4405483590e85 0x206c2138b41046a) (w 0x208c5b2850304b2 0x1f6a054c5470566 0x1cbc3cb8743053a 0x2a442e8ac30f12)) (q (w 0x38440d84270e22 0x2d944118b410566 0x151c2818259046a 0xa743e387e08153) (w 0x17be07081ff07f2 0xa740ff822b0abd 0x17342ea8a048457 0x8ac2ff87051132))))) (q (q (q (q (w 0x1043b7422b83fe 0x384074822b0e46 0x17bc5b089a50c0a 0x2d042818259046a) (w 0x1062a382b30152 0x2a41ac8a090ec9 0x1042608b410082 0x2a40fc40419682)) (q (w 0x10439b8b410e0e 0x298a020c5471046 0x208c45c40a983ce 0xfe43e440e9942a) (w 0x7e63a187890e5e 0xe940fc88470e21 0x28b424380e101d2 0x2c34375881b0082))) (q (q (w 0x3a62a38503046a 0xb041c88847028d 0x10424380e91066 0x151c375881b145a) (w 0x28b40f380d7161a 0x82c42140d78082 0x14cc2a3850304de 0x35c27281e103ca)) (q (w 0xd640fc40e98082 0x121c5a088230e22 0x35c27284c90976 0x140c11a8b0d0082) (w 0x35e07480e10a8e 0x151434785ef16c1 0x139400483f501f6 0x10dc25d84b909ce)))) (q (q (q (w 0x208c5a080d70082 0x140c12c823516ca 0x37429c40e98a8e 0x269426484c709ca) (w 0x10406b8b4101d2 0x125458c40418a8e 0x3a61d6871281af 0x1e7c3a2888d0e61)) (q (w 0x1c20fcc79903cb 0xc92115c5c50c96 0x6c427742b389ca 0x4bc3f441b1969a) (w 0x125c1ed881e864b 0xf541ec857e874b 0xf6e1d6876e87ab 0x21a2260c16f0d35))) (q (q (w 0x2c2c3c444e78856 0x151612786b08a67 0x1e2a2a3c9e10ecd 0x299424485ef8082) (w 0x1043c945ff884e 0x17fe2138a650bfe 0x17fc302c0410f31 0x18122ffc42714ca)) (q (w 0x10450646b194ca 0x1bac53285ee8dd7 0x28343c545ef8d62 0x102418a86fe8d63) (w 0x195c32c860f0c62 0xc543af46eb87f6 0xcdc05a83b88e0f 0x158c3d685f10ab6)))))))))) (q (q (q (q (q (w 0x1a3436183b303ee 0x7da05ac3fd0de2 0x2d41e083b98766 0x1c1c204840f026a) (w 0x1fbc2dc86ff071a 0x1964328860f0c62 0x1043c9875f0cae 0x43c59240b58f1a)) (q (w 0xf8433e86690486 0x7dc3b682ad1302 0x26c41e083bf04f2 0x126405a850b0a1a) (w 0x1de43c981f3092e 0x26cc3c687910e52 0x260455340b58082 0x1043b3887d04f2))) (q (q (w 0x1043758766871b 0x26cc2458731071a 0x1042ff8429016a 0xf6c44c438d8bde) (w 0xe342f8c76107b7 0x10405a8aa50bfe 0x2d62f784290bfe 0xe363ba809d1219)) (q (w 0x1ac421387670852 0x282c1ac45ff8f32 0x26aa2ffc0b50bfe 0x1042ff46b1811a) (w 0x1dec24587788bff 0x1c4c49d873c8d87 0x198c12d88230b82 0xf5c02f80e10d6a)))) (q (q (q (w 0x1534281876d046a 0x2d62ff80b50d86 0x2d1c05a848b07b5 0x2d62ff8a65084e) (w 0xefc3bc43db962e 0x2fc1bb81f70bff 0xee44954125824a 0x293a1dcc6f10d1a)) (q (w 0x11a41dc468d850e 0x1ff43f785ff0d1a 0x7cc09285d50ba6 0x96439e8aa90e52) (w 0x1e4424b8499049e 0x8d4290867d07b6 0x49605a848b0a0a 0x228c11480a105b5))) (q (q (w 0x196c2d385c10ad6 0x5044d9850b0cae 0xf6c3c884870836 0x49411a85210cfa) (w 0x7cc127873d1552 0x122c28282590e52 0x2112092c0b514ca 0xea2092c125016a)) (q (w 0x17042fe82290472 0x1b0c1eb86970cc6 0x8d444c8487011e 0xe6439f8a650a0a) (w 0x49429080b51626 0x1814092c1250ede 0x1dd411e87448473 0xe6628d87f6847b))))) (q (q (q (q (w 0x195c1bb8b6b0a19 0x2c5c3cf43b98bae 0xf6e0928041016a 0x4943a280b51625) (w 0x215c11e44698082 0x1c6c3fa87310b82 0x122e020850504b6 0x261228dc0410f01)) (q (w 0x16fc2e1881d0ad2 0x146c20d8141047a 0x175c3178657017e 0x7cc11a821b0916) (w 0x96c38d87f50e62 0x1e4c1ed84690a0a 0x121c05a82390bde 0xea211ec1250082))) (q (q (w 0x15c42fe87ad07b2 0xf041df82850772 0x23c22a856d0a1a 0xbb40d1898c8773) (w 0x157419982e70886 0xddc05f83d50f5a 0x17f4310856b0752 0x195c32c865b0b4e)) (q (w 0x106c17b81410772 0x1c0434e86d10832 0x1cc40f9823508aa 0x96c38d808f0fea) (w 0x80c27b87750a0a 0x11a411e851b0402 0x1e4c247848d07b6 0x121c05a82390082)))) (w 0x5ac1250bde 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,1153060607593324731),(4,13825851550),(5,136905305038960),(6,140754468823227),(9,886454532439454422123831173156),(10,140754603065551),(11,37783396483962196598063108),(12,104465886789671),(17,16980517099),(18,1327255),(19,139100771664036),(20,162),(22,11275534473),(23,13423018121),(24,13423149193),(29,15089778950057228369924),(30,15906611389),(31,1153061709319905515),(32,2089209),(36,13691617436),(41,948299853193820261145548816388),(42,14942214005766452543494),(43,572019282264178729),(44,572017632728244265),(45,1327263),(46,1121523313157693605),(47,16980582587),(51,1144045709810909342),(56,25233924137),(57,94569275646117),(58,16107577515),(59,7010591510957923827877),(60,28317464055804131990083608694950724098811960016900),(63,103366375219353),(68,991318),(72,127558852608166),(77,10604445847),(78,1121506270593220761),(81,1062978720179380399),(84,131405465510039),(85,139651869827254),(86,828755250437587080),(90,136905305702511),(95,11806479187917081387033),(96,6369374840931900075437192479227932),(99,23575750731573682906464262),(100,25233924151),(101,1441185969377509405),(104,1058448727709327517),(107,118478899786350502980222982),(110,77380107892404028163219608),(112,16711630906),(113,8117414157133615939737),(115,1116976278525124663),(116,1053925882802659401),(117,210015244001311),(118,594281041112291349212685435016),(119,297102274976553760954261195456652486054482152874098692),(120,115463853326510728799469599),(121,17780270328602092265278209970992627716),(122,130869688240410236721250326),(124,100616455331999),(127,10470252695),(137,1297054836638056472),(141,88521290514584),(143,195720317820963),(155,1315075283132653602),(159,11806195461140557062169),(162,1612349146650714147),(163,1153043564357468312),(164,1612358492499599401),(168,10846928735012546469922),(169,10847144907794660253730),(172,72846340749794557503545480),(174,1148518522038804630),(175,17114833137),(177,1040435979876753583),(178,819750800968704165),(179,1035923583082487970),(180,1035932929870856359),(183,15704498285),(188,1153061709319905463),(192,8892375579808234807432),(199,842268249215500451),(201,9408767322481753350302),(205,1062978718233215141),(207,91270472294443),(210,139101912670395),(211,8523530299),(213,140753192853613),(215,63473212942080005790860637184259653638),(216,596759038729728527849284264104),(217,1053937981793280162),(218,77380661380295731948413097),(221,11879686292),(226,563016481123041336),(227,12617810077),(228,1914091971288031279),(232,6369414459848786694579663816376346),(233,1720571878760570927),(234,1612345298024710191),(236,140754468823228),(242,76776087524289601822662715),(245,3568225412492302653364547103683238041672007684),(246,1657386792662171695),(248,1657386792662163501),(250,792373507637275007030577659936),(251,579387977797812130688010534940),(252,76776087785506079610224699),(253,97318457409704),(254,131954214576300),(259,11584834534455803854867),(260,163425616602532670644250787844),(263,17114833132),(271,124834799207891880714362903),(274,572015983461122086),(277,20871847977),(287,76171477256712379035877500),(288,819747501359702073),(292,12819071131),(297,136904701305001),(305,210019539738734),(309,103366375317668),(313,8228103644170304176287),(317,7646782895129759473395760938139652),(320,1711436585461309485),(321,16980582641),(324,307032101584110996091390001156),(328,1148531167496429742),(329,140754603008190),(344,17181941995),(345,1153061706165346478),(346,1720444884227645487),(347,117572721930475793989894150),(354,1153061708111536311),(356,139650796044470),(357,131957302050973),(367,69827377897575),(369,229252805451826),(370,1630365194897940554),(374,7971157823259966379557825250639876),(375,59380205125682),(376,1459208065542299714),(378,13691846853),(384,4203860631213348552322733386106325688694276100),(385,178125917454405),(386,4685914397519326462002),(388,13826064583),(389,8560325192478562525320),(391,188180185631299740482142339076),(393,1148521271623344298),(396,71334740848004541286244489),(398,195720318345284),(399,115460938988684098751127639),(402,195724143550532),(403,1044961570877636744),(410,1486237360290619461),(412,1121528264113987709),(416,13423018105),(417,856754247476734489161519087642),(428,16980582552),(429,9372081028507381202968),(432,1396185707164540963),(435,881445951957044213214049804316),(437,1342104577746755623),(439,572013783833600055),(440,14094924830806597451855),(442,103366442426531),(444,11806425148020893351983),(446,1040445327000658083),(449,122608902586519),(454,76775976924897652258095177),(455,1513254010252525640),(457,8892375592454497812616),(460,9408884439712504668329),(462,1121523313292009625),(466,4686017992405652463672),(467,1720444884227907663),(472,837753101695393850),(473,210015244476447),(475,100065759666233),(477,8671014676764122529950),(481,14765162565),(484,17114833084),(485,16980353196),(486,17114832957),(488,2072817),(490,119687161433097691044380678),(493,1121528264315076719),(495,136904701304984),(496,210015244443679),(500,229260523446379),(501,210015244501039),(513,1612349146651091011),(514,93700237360177264957505592),(515,229255355490339),(537,1121523313023451289),(542,1071984270166532259),(555,819750801170038951),(567,1044962119492493478),(569,1085498367852109997),(572,1071985917487956135),(573,1040432681274646678),(574,138554573168874),(575,1071985916682657962),(590,1116996073896083620),(591,1148548761762881719),(594,312070061508303385308208140302173352011689680510697476),(599,132507192090782),(600,1085498917473976479),(603,132507192058014),(608,1603410118593830980),(613,1035911484024741961),(614,76775645036654204835709094),(615,172880558052197164470812088924550176309252),(618,77380661380294631497326750),(619,13578415989046484197455),(626,17114587310),(627,69822882502625414641688712),(628,1148519072331587750),(629,819724957545881663),(634,77380144857966264375173321),(636,28253634610),(649,208915598639149),(652,4464621033075925188664),(654,1400689309208207422),(661,4685968447312394436646),(662,4685968444563615367218),(663,11216124833512066236456),(665,9372081028507380973679),(672,11806461204855593074729),(674,9187302777266543353959),(675,139651399532569),(677,72846303932862655343345815),(682,14351864145614343290884),(683,102266795900979),(684,111230547107209342740168783),(685,1769969080590188548),(686,14647012050793696116740),(687,29621892593281207156228121),(688,14794631044877875544068),(689,15089787958356128956422),(690,4612194985665668808784),(691,563010433741979690),(692,3481897),(693,3547457),(694,1711436585461702748),(695,14315015698961427202052),(696,14499483139698522718212),(697,14610163604140780027908),(698,14794640053176776130566),(699,14942204997467551956996),(700,129660762420795607546544150),(701,14351918195407746891782),(702,138554573168797),(703,14610172612439680614406),(704,14905230450025941975058),(705,14646976032994008252434),(706,210015244394575),(707,3449113),(708,4464621033075992297528),(709,3219739),(710,14351828127814655426578),(711,24361320498),(713,1153054010657808556),(716,3252517),(719,3252519),(720,3350823),(723,3449129),(724,208915598639163),(725,3186987),(726,139099832082580),(730,3514711),(731,1148544910922014895),(732,3383643),(733,3416379),(734,628946083992490100903155580988),(736,3449143),(738,3547447),(739,3383611),(740,3416411),(742,27985199154),(743,139104060407995),(744,594280738806981887224770838584),(749,1724912746170351648),(750,3219787),(751,93694961032856553415557145),(752,1153042464845824152),(753,3252549),(754,3318085),(756,9445800439811014885528),(757,563016480049291319),(758,3187019),(760,136905305423984),(764,195726291542114),(766,3449175),(768,13577312604387992510505),(769,17114833069),(771,1085498367583838409),(772,140204713017564),(774,544994935116857380),(775,3449189),(776,3481957),(777,4169459615997909983273),(779,1896075923175522342),(780,3481959),(782,421970241644703555866608611577192878489604),(783,3416427),(784,3481963),(786,1134990677303566423),(792,3481969),(793,120959970902164),(795,3449191),(796,1134976933408006231),(797,13909989084428067635262),(798,1603340847884378153),(799,104465886994601),(802,1657393389933281360),(803,11806186455591039664169),(806,136904701452472),(807,101166345371796),(809,207266331369532),(810,9298240007917838893258),(814,7708226811039650114531746854019076),(815,27985240114),(821,933483565266213356186718945348),(822,100066833662009),(823,9150665994297548857451),(824,115463853326510728799469615),(826,14966522007),(828,4612172441276031369264),(830,9371999915327724838936),(831,108208232837426736717086790),(833,126452360855647),(835,1135028614817333413),(837,8486331036854419472534),(839,136905372385334),(841,9408924973210071949495),(843,1720444882751512638),(845,195720318378052),(847,195717969240100),(848,127005875314838),(850,1153061708312854702),(852,13135225823437870047300),(854,999920077515251863),(856,1072084487135599528868707557401),(858,210015244501051),(860,1661898088870797399),(862,1085498367583789254),(864,8892402629444485013660),(865,1080992561953103962),(866,103914654646424),(868,563009331613106212),(870,38387564232380473401860137),(871,1071985916682657955),(873,3800470664387001507881),(875,2555858464789129534723152861593606),(877,1612349146651091017),(879,16644636824),(881,1153061708111864030),(882,17181909161),(884,1396148323836420118),(886,569483248557709473859642834972),(887,210015244632123),(889,16711491737),(891,4612194985665668538409),(893,12617810073),(895,1657386792527724585),(897,1071986469458370723),(901,139650460467263),(912,70730646850549705421611080),(942,9298240003517442941000),(976,136352865108022),(977,100066833408057),(978,1121508468945264776),(979,66527030607922),(980,68726389317673),(981,1071983718397690025),(982,14462598659850004201478),(983,1582191371073917402547305542893572),(984,195724143591527),(985,1135028614615982233),(986,139104127639708),(987,195724143591522),(988,3383607),(989,3088695),(990,4464575970687882510377),(991,11476992165),(992,108208011521562439939194918),(993,1071985916615409820),(994,1139541013624758459),(997,3088741),(998,15385485377461375533115),(999,1148554810352296158),(1000,1044962122109927615),(1001,1630371791967707210),(1002,1630365194897940522),(1003,1071985917487964323),(1004,1342104578082299938),(1006,195720318345252),(1007,3383655),(1009,136901479940246),(1010,197370860912702),(1011,3088681),(1012,195719982514212),(1013,544997684701659177),(1014,4464607518428148318263),(1015,3383679),(1016,207266465431614),(1017,4686017992406457630776),(1018,16712007849),(1019,127006345191593),(1020,127558852329583),(1021,1153054010657808544),(1022,3416445),(1023,77380144857964063808143528),(1024,1153061708514517182),(1025,136901949841558),(1026,227057674731582),(1028,1603350194404778020),(1029,210015244378174),(1030,1144036913717887150),(1031,16711753897),(1032,131406606360739),(1033,3088705),(1034,25703686200),(1035,572023679438274601),(1036,3449209),(1037,140754200436937),(1038,3416421),(1039,572023680512278584),(1040,911217564834510596294926811183),(1041,17181909175),(1042,9445818463005819003055),(1043,4685981960860928131134),(1044,1153061707843354831),(1045,37783101291019370764746788),(1046,1612358493171146790),(1047,196819494158374),(1048,196819964190790),(1050,23891599365),(1052,23892639749),(1053,208915598811195),(1054,13208364209366475923529),(1055,13208377722364716834889),(1056,130857655926981),(1058,16712007833),(1059,17181909145),(1060,3383639),(1061,210015244501047),(1062,136899466543240),(1063,4686036004055584309303),(1064,16712007737),(1065,4686036005156035461182),(1066,27918278712),(1068,14094393464882962882615),(1069,1053912140182659181),(1071,15705358435),(1072,202317723713553),(1073,77380144830941916288123055),(1074,130307833176236),(1075,1085495069048692899),(1077,131951596871792),(1078,140204713033935),(1079,563012082405703748),(1080,208915598762076),(1082,1144052856032034879),(1083,1720444883825385527),(1084,17114734799),(1085,4665370195080648227563423639461938),(1086,208915598762044),(1087,13208332681418425950249),(1088,1396163717200535577),(1089,1603350193397932105),(1090,102263104946239),(1091,3615841094063320653862),(1092,136901815623844),(1093,1513254010252492869),(1095,202867143884836),(1096,572015983460925502),(1097,59380204978212),(1099,1071983718196240547),(1100,136905304703000),(1101,1720444884228071518),(1102,8892393620597372223599),(1103,1657386792662171689),(1104,1153061708514156719),(1105,10920981429183024775176),(1106,1396148323836420134),(1107,27716763698),(1108,1612349146650828835),(1109,93701123002053386583736446),(1110,1058449279075770522),(1111,12282265753),(1112,13208364209366475661353),(1113,197370860912734),(1114,96722256914375513421054000),(1115,563009331009085466),(1116,113812272791734),(1117,563016480049299512),(1118,563016481123303480),(1119,209465488818270),(1120,4686036005156035477596),(1121,101165808427144),(1122,1053944575775555645),(1123,563012083210747952),(1125,1724940787072729168),(1126,140203772371034),(1127,563016481458847800),(1128,127558851878951),(1129,140203705950367),(1130,1144036913717919918),(1131,846779546565165212),(1132,1720444882482815007),(1133,1040435979809480854),(1134,11585127268431583174682),(1135,136905372393625),(1136,1040435979876753577),(1137,8633932013241286017178),(1138,4612194985665668546608),(1139,196819964190758),(1140,208919893876844),(1141,1630397080936497259),(1142,1058450378654703779),(1143,1720444883825385566),(1144,122059549647008),(1145,4686036004055584063548),(1146,855787295844130979),(1147,15121510078609214046209153087049875460),(1148,1062978717293699247),(1149,1711436585461702716),(1150,132507057873052),(1151,12765570287404727853075),(1152,1148547113099706558),(1153,140754199961753),(1154,544996034964029478),(1155,102815747006615),(1156,11437553315291949621270),(1157,1657386792661942313),(1158,1143997876692246601),(1159,2089281327771039405301756061679620),(1160,139651399745662),(1161,140201558532283),(1162,6198790603742216781847),(1163,15704285270),(1164,10920972421984172711972),(1165,136355146301539),(1166,1333096278779002897),(1167,9372022453122037629098),(1168,102266125508775),(1169,9150639029325103300719),(1170,1148547663124029642),(1171,14093884491596093415511),(1172,136904701190297),(1173,28110846062271158846357508),(1174,208915598368813),(1175,1603350193733214249),(1176,136901815509156),(1177,1053944575909773375),(1178,139104395968713),(1179,8781690623862790086831),(1180,1067465274490839224),(1181,93696436884974090198638617),(1182,229256563925051),(1183,9408920470160737034395),(1184,3121463),(1185,13624737989),(1186,10920972421984172711944),(1187,1324112719359836199),(1188,136901815509155),(1189,1720444884228071486),(1190,17181941948),(1191,16712081591),(1192,209464213651524),(1193,1747441190875791432),(1194,14094366441079263076446),(1195,13624737991),(1196,1148531167496429731),(1197,4612172458870365184074),(1198,1657393389933035568),(1199,1342130966160039973),(1200,14832074842),(1202,129758144225455),(1203,16643596313),(1204,1085496718383702182),(1205,1720444883556851791),(1206,9371792768990950310058),(1207,139651869827258),(1208,2292105426830165765949484571869188),(1209,1693493109143355513),(1210,136901949841574),(1211,3615827581615103950870),(1212,16980213949),(1213,2089303612203088261587729672962052),(1214,138554371817629),(1215,12617965721),(1217,25569280050),(1219,1720444882751512631),(1220,206720401080441),(1221,14094393462680718401630),(1224,1085495067035598984),(1226,11437553313642615029798),(1227,140204712902846),(1228,140204713033950),(1229,229256563843149),(1230,1630372891680661546),(1231,14647174186978827886626),(1232,8707921675158453280930),(1233,13691756731),(1234,16712081639),(1235,122609372487854),(1236,9445881516148911358124),(1238,14093884491596361850967),(1239,855786744947343511),(1240,25502392365),(1241,138554573144173),(1242,16712081577),(1243,15503646887),(1244,139104396083420),(1245,16980517100),(1246,1720444884026613847),(1247,130857655976106),(1248,15906439365),(1249,6288116485770747807882732737282089),(1250,7600900822769125843102),(1251,101167352037528),(1252,10604470421),(1253,544997684500004920),(1254,23891640325),(1255,118488824206697214043758598),(1256,1153054010657964233),(1258,1085478024404041864),(1259,16711622793),(1260,16711999657),(1261,92919739654292),(1262,130305819607204),(1263,16712081609),(1265,1062978718233223331),(1266,11437553330685045260313),(1267,139100973129898),(1268,1135009372893061174),(1269,1697925783156621341),(1270,1711436585126027341),(1271,195721459228708),(1272,11806195463340117188633),(1273,11342741657),(1274,207266465431611),(1275,139651399532665),(1276,1720444884228071483),(1277,208915598770235),(1278,130870905869634289627512854),(1279,11437526295343385591830),(1280,136904768413849),(1281,129758144356522),(1282,11806479219253901189161),(1283,1148520721666203814),(1285,139104932520089),(1287,1148547113099509926),(1288,131405465313438),(1289,8560329686730864517286),(1291,1153061708111470767),(1292,140754468937963),(1293,138548666662985),(1294,1080966173539803194),(1295,563009333626634290),(1296,8634112154477198827606),(1297,572025878461775931),(1298,572025879401316411),(1299,4686036005155968368732),(1300,138551888117884),(1301,572025879535648827),(1304,1058449827690676335),(1305,138551887888505),(1306,563016481123033144),(1307,1860056471199998014),(1308,1810604),(1309,93700901641122298884218921),(1310,130306960367764),(1311,136899735003272),(1313,14094456525166236852286),(1315,1720444882751512635),(1317,138552223965370),(1318,9372081032906099441784),(1319,1711499815500619836),(1321,93700606277036640299704379),(1322,102264782921786),(1323,114857324944418279247003774),(1324,139648178307193),(1325,112162736734356),(1326,100616321048724),(1327,13154746516),(1328,100616656683156),(1332,1135009369202589759),(1333,122607963136151),(1334,122608298680486),(1335,1135009372893577279),(1336,8486258948471169884200),(1337,208923115102268),(1338,9298239977124264730678),(1339,1144046262788341919),(1342,1116992771199557683),(1343,1080963973643755579),(1344,11806335074928565813277),(1345,1035930177400258623),(1346,927842140230459543),(1348,628949711139081986848438157438),(1350,76171182108804999719936124),(1351,100065759273014),(1352,76775645045663053291045066),(1353,126457259958374),(1354,1144050657008746559),(1355,38094646352575030115476774174121510233378448785412),(1356,1693489815038001258),(1357,195724143591492),(1358,8855491066420986871864),(1359,1058450378587398298),(1360,15385080012813586153514),(1361,14094366441082954178654),(1365,14094393464882962882654),(1366,14094366414690983952478),(1367,14094393464879741657182),(1369,138554169589859),(1370,103366643802266),(1371,111230473644515311555035244),(1372,93700237423229859704143944),(1373,9408767319731363627158),(1374,104465886920857),(1375,927846539149631651),(1376,1135017065582485575),(1378,120960038019220),(1379,76776087785534667852415100),(1380,92369178271801),(1381,140754602672302),(1383,1058458075168858268),(1384,195719647174733),(1385,139104060408012),(1386,140203773485214),(1387,175926021652497),(1388,13208440770560141221967),(1389,6491123774565774360724352868352029),(1391,752167665607172152),(1392,140204713009335),(1393,12349350045),(1394,1058448727910678691),(1395,126454038732902),(1396,1139539913106489500),(1397,1720477324451766382),(1398,139646433435673),(1399,1153061708514123951),(1400,210015244656687),(1401,14020606462192799055980),(1402,104465886863513),(1403,1711499812279394396),(1404,9298230999066229555356),(1405,109963646017594),(1406,13209003790334295916614),(1407,93700606493219322716291184),(1408,9372081028507381448758),(1410,9372008968161947238551),(1411,1139542662825345181),(1412,1144046255204180077),(1415,1657386792662163497),(1416,136904768299161),(1417,16712007863),(1418,463924641648795689),(1419,16980582632),(1421,175925887434769),(1422,824251101658423444),(1424,14094370921041806483550),(1425,136902687924377),(1428,119988322814695694584037380),(1429,210568825774187),(1431,140203907727547),(1436,999920077448487072),(1437,76776087785534666912530494),(1438,13355938164705535516714),(1439,72541747854912396427321399),(1441,127558852665510),(1442,127558852665547),(1444,572019282264277054),(1445,111230547431491606527459436),(1447,127558852796623),(1449,8892375605648972603550),(1450,136904701452441),(1452,1071985917353828522),(1454,1080973869248602137),(1459,1135043461243666541),(1460,70126183976784384207691929),(1462,1612350795918204966),(1463,1044962121035882659),(1464,60153611234756722313895573175625154594),(1465,1657439569421631529),(1466,1153060607593390240),(1467,1144052859925217366),(1468,1157564209166885017),(1470,100064081690687),(1471,138554169466970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476097,get4 s2476097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e046808b0f5d 0x4962a6884706b1 0x1d142aa820309f1 0x4c42b7892b0666) (w 0x27bc56887d3049e 0x18b4307861f07d2 0x2d43988b4b0c5e 0xfec380869d0da2)) (q (w 0xa14229850b019e 0x1e7c3cc879311f6 0x185441e4239824a 0x1d9c1f4878b0eea) (w 0x8e4407825913b2 0x1e7c3c983fb016a 0x203c3b34125824a 0x27643ba878b107e))) (q (q (w 0x4943cc86570c6e 0x227c3cc42398f26 0x8e43988453047b 0x18c43c98799016a) (w 0xf9a092c1250cb2 0x2211cc06500c2 0xae613782bb0572 0x247c4b681e30835)) (q (w 0x1ae426f41e384de 0x11341c0833a85cf 0x28c446343778892 0x6640f18279051a) (w 0x7940f980e10052 0x2c5c3cf81251626 0x277c3cc8731084e 0x6643e188ac83cb)))) (q (q (q (w 0x1b3c12483b98052 0x5a409643e98052 0x49401481990d9e 0x118430984871512) (w 0x1e6411b882b025e 0x1e2c41187450296 0x28640f2879f0e62 0x5a6280842d024a)) (q (w 0x90c10a80830e35 0x43414382dd046a 0x17cc2fa857b0ae2 0x156424a8345071e) (w 0x18c42b5823d09c2 0x1a7436886590cb6 0x1e7c230878b0e02 0x436398879903e6))) (q (q (w 0x84427f89d7064d 0xba4086850d04f2 0x20244978409025e 0x1e7c3cc846107f2) (w 0x15442a68731061a 0x4360f2878b02d2 0x196431685590cb9 0x1a740868611103a)) (q (w 0x1e7c2308731061a 0x5a42a887990a9a 0x5a60cc8028821b 0x231c13c82b9123d) (w 0x1cc4014819903e6 0x12fc24384d1024a 0x2c4c04e891083cb 0x4342688437021a))))) (q (q (q (q (w 0x6642428376847b 0xfa401480450086 0x8f40f281250a0e 0xf7a0f2c4d1024a) (w 0x7e45898437073a 0x38408684d10a0e 0x153450c41e583ca 0x4940f2879f03f3)) (q (w 0x1654089412589a2 0x1544411838c83cb 0x4343b381250f32 0x4960d88448821b) (w 0x1dba0d8c4eb16f9 0x8f638a873f1102 0x1a0c1eb82df0efd 0xaac3f242dd96ee))) (q (q (w 0x149a0a4c1490946 0x1220d8c5250362 0x8ba1c6c1bf01be 0x62a0b1c163150a) (w 0xb841728443091e 0x15dc2b985b10aba 0x81445342e187f6 0x9fc45d420587fe)) (q (w 0x11a61de88bc87d3 0x1442245c3c11175 0x1c021a6c34d0696 0x104380449585be) (w 0x14065a787d089d7 0x144636586950f5d 0x976086825d1219 0x143409782791261)))) (q (q (q (w 0x146e30586510816 0x1dd2292c9b50219 0x9763b3850304ba 0x143413c89490051) (w 0x14943cc8461021a 0x20c09789da8ab3 0x151c307871b1012 0x10a43c585590cae)) (q (w 0x1e7c2928799021a 0x4343fa825d0a9a 0x15da086c10d101e 0x143c285828708d6) (w 0xf041df857684bb 0x20c36a425d84ba 0x143e37383af0853 0x9e427e88131635))) (q (q (w 0x4bc287c50f042e 0x13f43248569123a 0x7662a681d88a4b 0x9e415488890db9) (w 0x247428682db025e 0x18d42d387fd0ad6 0x434270862f0c5a 0x7e437e84610082)) (q (w 0x149437c84230dea 0x1496036806b00de 0x222403f805d11ad 0x27ec36a86dd0dc2) (w 0x9e411a8243046e 0x138431687fd0a1a 0x1bc21186f508c2 0x1be202ec52500da)))))) (q (q (q (q (q (w 0x1bf4292805d048a 0x1fe122852480bb 0x1fc292c1f90df1 0x5044b4405d80ba) (w 0x13f4324856902ea 0x174036806900ff 0x151e14186f9048a 0x156643088d102e9)) (q (w 0x13f432486310ad2 0x1740368069048a 0x15622a3c5470dea 0x175c2ec85a70c62) (w 0x156602e806d00d2 0x2472292c5470a49 0xa22a3c4fd0fce 0xa6c370859591da))) (q (q (w 0x2c6c56b827904fe 0x1bd429286fd0ab2 0x156602e8851134a 0x914034805d00fd) (w 0x17603685590df2 0x18c402e895d0de9 0x1b403780710c92 0x156437c85250dfa)) (q (w 0x1fe122850e80bb 0x1bc287c45309b9 0x7dc26880b500da 0xdc02680330096) (w 0x5d2292c035009e 0x9e444486dd0442 0x90c0528b1b15ae 0x161c036806900d6)))) (q (q (q (w 0x18d42b5862f0b4e 0x1744d286f50a4a 0x1be403e80830daa 0x149437a422180fe) (w 0x2c6c2ec8631134a 0x85410b823504f2 0x17403f86f90442 0x114c44784da80ff)) (q (w 0x214421186f5016a 0x1fc097806d00de 0x12c02e81f707f6 0x13c01b804d0066) (w 0x2d42874221806a 0x27bc37e82830dea 0x16942d3881d0c5e 0x7dc036806f123a))) (q (q (w 0xdc02680330096 0x4bc1108035009e 0x151a02ec05d00fe 0x1be403f812f048a) (w 0x294214405d80ba 0x1f8c10a808700fa 0x5040a586dd049e 0x1ac48e8175025e)) (q (w 0x174376806d00d2 0xd40278033006e 0x169c2c3804b009a 0x77415c406f8bae) (w 0x25d4093816700ca 0xaa4275407d9112 0xa6c370807d0dba 0x2c6c56b827904fe))))) (q (q (q (q (w 0x1be02e816b00de 0x8dc36a88df0db9 0x1252037c06f0486 0xdc02e86ed0082) (w 0x13401a804f0066 0x1be03786f50096 0x50436e826312e9 0x18dc1fc882d1162)) (q (w 0x218431587ef0c5e 0x1bf414186f50922 0xdc02e86ed00de 0x13401a804f0066) (w 0x22ba037c4eb0096 0xebc373407d825e 0x50414d8abc80ff 0x15a40ba814b0dba))) (q (q (w 0x1bc37c84fd0c92 0x174376806d00d2 0xd40278033006e 0x1ac16d804b009a) (w 0x1be427e864b0ad6 0x1b5202ec06d00de 0x1bc37c805d075e 0x1bc37c82450dce)) (q (w 0x1a609c802880bb 0x17436c806b93e6 0x1b403f86d480db 0x228425c82b280db) (w 0x14da037c549165e 0x276437c407f8a86 0x29602e86d900da 0x5d637a82df0df9)))) (q (q (q (w 0x7de03685030df1 0x15342a881750e01 0xdc05286ed0082 0x13401a804f0066) (w 0x7dc03686f90096 0x1b6403686f904b2 0x203c3ae403380ba 0x18e43b94035821a)) (q (w 0x1dec141877c806f 0x18c15c896c8097 0x92c509404d80c2 0x24da027c15b0fee) (w 0x1764b782cd03ce 0x109443181db1001 0x1b61008b2880c3 0x192403580710d4d))) (q (q (w 0xebc351882f0c32 0x432052c01f0042 0x741d483d70082 0x7c417861b0b6a) (w 0x1aec05286cb0042 0x1f0c0cc8af8814b 0x29605286b682eb 0x29435f89a50d8d)) (q (w 0x7de45186a683b7 0x1adc00e80210751 0xf5c35d40219092 0x1adc02086d10042) (w 0x4bc45786aa8043 0x168c4518171046e 0x24a435381f30042 0x6c0ed83ad0d46))))))) (q (q (q (q (q (q (w 0x1adc05286bf003e 0x1acc2138b1282e3 0x76e05286bf02e2 0x203c33681f70d8d) (w 0x7c00d8b55134a 0x29435f81710d66 0x8601081db0b46 0x1afc215815b0839)) (q (w 0xebc3654171814a 0x58a0edc6b70042 0x76c35182511426 0x56c2158171060e) (w 0x1ada052c0a50d7e 0x1acc01086cb0756 0x1f40b940a5814a 0x6c27e86490ad2))) (q (q (w 0x1a8c01086cb003e 0x2943538245075e 0x29635b80210d96 0x58e2e2864b0191) (w 0x1a9c03581db0d45 0x7c00d88a282e3 0x1b2c05286ab0476 0x13f43f381710042)) (q (w 0x1b2c05286ab0476 0x1bc368401b8042 0x27fc37482a90d5e 0x1aac11d801f003a) (w 0x1b1c01086cb014a 0x84365822b0036 0xdfc4df401b82e2 0xdbc3a0401d889e)))) (q (q (q (w 0x7e3ce87530f0e 0x1d4a010c9590459 0x2c543a040a594fa 0x1a920b8c7530e5a) (w 0x5ce2568a17058a 0xfe40b8c1710f0d 0xd541bb41db8f0e 0x1e8c1f441f793c6)) (q (w 0x82600d82088443 0x8ae33186370db5 0x96639382df0e55 0x243a131c1c113b9) (w 0xcc2b742b38066 0xb360198570858b 0xea1aac0330ae5 0xcc2bb403b8066))) (q (q (w 0x10a6019856086df 0x15600d803300a9 0x125600d80330ae9 0x12e600d80330ac5) (w 0x136e019801b0af5 0x13ae00d80330afd 0x143e00d80330f59 0x1572292c01b0aa9)) (q (w 0xcc49545478036 0x156600d855a8aab 0x25ea029c03300a5 0x6c4e7455b8066) (w 0xa2601982888abb 0x9ee019801b04f5 0xada00bc033002d 0x23da15bc01b0066))))) (q (q (q (q (w 0x6ba2b0c01b0066 0x18720d7c0330036 0x25c22b1c0330036 0xc3a2b7c01b0066) (w 0xcc063430f8066 0xcc0f540c78036 0xcc03c41eb8036 0x6c36b40798036)) (q (w 0xcc25245718066 0x6c17644a58036 0x6c07742ed8066 0xcc26740ef8066) (w 0xcc00d8a96899f 0xcc00d80f28ae7 0x6c01980d681e7 0x6c019808a81af))) (q (q (w 0x6c01983d48117 0xcc00d82e087ab 0x1446019851085c3 0x1b2019c03304b9) (w 0x22cc57e401b8036 0x1e2401b85331582 0xf5c16e877a80db 0x13dc30b425d96ee)) (q (w 0x52426745758cc6 0x20d41d6870f0552 0xbec43f8615103a 0x133e1fc814b0cda) (w 0xb122bbc4db0589 0x1174162457b8a4a 0x94345445d88be 0x117e09d813d049a)))) (q (q (q (w 0x142a2bfc66f0f1d 0x33c2aa458782de 0x168a2d2c1ad0b47 0x2d42bf45a78696) (w 0x16d64f3874a8aff 0xa42063c0c705b1 0x58404842918586 0xac05645c38052)) (q (w 0x99a056c08304ae 0x6dc24045c58ac2 0x2a6a2f7c1e30332 0x12fc22745f588a2) (w 0x17fe09c8a60897f 0x211a302c4910d99 0xc8c3d2461796f2 0xc8e12d850505e6))) (q (q (w 0x3ca30dc9af1005 0x54230ec187030a 0x149a0a8c4eb0b3e 0x2df40a5887b0aea) (w 0x1ddc24887250e72 0xb7c4ec87768aeb 0x15442a6877b0efe 0x18ae020810d0dca)) (q (w 0x27231ac4970a1d 0x16439c439d873a 0x18ac392849b0a8a 0x151656885a28937) (w 0xa1430787fd0a16 0x227c463862f0c5a 0x26943bd80b503e6 0x1c94342849b0eee)))))) (q (q (q (q (q (w 0x2dfc3bf810d0c56 0x126e3bc83fb00be 0x9e41468a3111c9 0x9d402689c88c73) (w 0x7cc0b486390426 0x140c2a8877b08c2 0x126c02f877f0e4a 0x8e406e404d8c56)) (q (w 0x9bc27f842700ca 0x15d40b481e312da 0x93c11a810d0ef6 0x134315849b04b6) (w 0x1ddc267875a81bb 0x18ac39289a513be 0x133e3b4810d0e72 0x11840f981690c71))) (q (q (w 0x1c94267877b01ba 0x18ac24d805f0efe 0x136026824f04b6 0x37623081f30cf1) (w 0x37412180830e1d 0x1c9410a894f0ef6 0x1dfc02688850c56 0x1bda10ac24f021a)) (q (w 0x1214230844b016a 0x1dfc31587250ef6 0x1f8c19d80a9129e 0x8543df81bf00e6) (w 0x9e4070862b1496 0x2c3a054c04d12de 0x18c450c877907b6 0x1c3c12182d70bb2)))) (q (q (q (w 0xa0c2a68a0b03e6 0x1c9427d85070096 0x13408688850c56 0x25d40df80728507) (w 0x18ac14180a9042a 0x211c26740a984f2 0x1dfc06e877b0aa2 0x134086888504f2)) (q (w 0x1c940548739046e 0x7e43bc40a98c56 0x2214054804b00ae 0x434315872509f6) (w 0x9fc06e404b809a 0x2d541ce40a98efe 0x7643bf82df0eee 0x1c9444280570ef2))) (q (q (w 0x12c026810d0c56 0x1de40ec80a883f3 0x1c94442824300ae 0x134070810d0c56) (w 0x12e0fc870f0096 0x1544423894f099d 0x104025c04b0ef6 0x12cc03087fe809b)) (q (w 0x6e40bf40a9884a 0xc1c1c9417d82fa 0x6e61b785b282ff 0x76627e87cb081d) (w 0xebc38941f9825e 0xa0e33584fc842b 0x13f41eb89f50e11 0x34c387871b115a))))) (q (q (q (q (w 0xebc1e487b50102 0x19f41eb881e8103 0xebc435870f0e36 0x22401480810106) (w 0x2061e4894d0a9e 0xdbe3c989cb0f31 0x20604083c70a3d 0xfbc07e80830d89)) (q (w 0x70c0248b7506ba 0x37e28a83c701be 0x27ea1c9c2910a71 0x35407f43db9306) (w 0x126e15e86ce8897 0x26f222bc1dd08ad 0x10b454644cf8fde 0x2114020879f013a))) (q (q (w 0x280c59d44ff8866 0xe8c14d8abf1382 0x1efc07f83ed04ee 0x213451f88c30c9e) (w 0xc41ce8083115e 0x280402084270846 0xfb627f890304aa 0xea4560832314bd)) (q (w 0xa6c52186630bfa 0x25d43b98037010e 0x193c09d81270fc6 0x9543cf8083115e) (w 0xfb43c4804109fe 0x2c8c036879e810f 0x24a40208b11085e 0x21e514806d810e)))) (q (q (q (w 0x104043830d0069 0x136c231895284ab 0x25ac1d9889f09be 0x186431b86650c5e) (w 0x5243cb81f30a66 0x27f21f6c79f0f12 0x136c29280b9021e 0xd24045838f0be6)) (q (w 0x181456c84030cd2 0x1dcc16e892705ce 0x1c6434c83ed028a 0x12c1fc853300da) (w 0x1e240a4879703e6 0x95439780410f3e 0x2764025c06d1436 0x17043318a428117))) (q (q (w 0x1b438c80e11102 0x95602088750e86 0x201413c85d305ad 0x9540b4803703c6) (w 0x1cbc12187730f3e 0x10443a806d0e32 0x9561d68764806f 0x1c645638037084e)) (q (w 0x1043b9804b00da 0x22c397879703e6 0x93c3268254806f 0x12c0368719006e) (w 0x12542cb40378ee6 0x21c4ef80368097 0x12e0258112806f 0x143a036c15515c9)))))))) (q (q (q (q (q (q (q (w 0xda043c3b307d6 0xdc2a6884706b2 0x956199801a8117 0xb7605a88bf0b0d) (w 0x2ba173c8ef0e25 0x37204cc1170132 0x1cdc391827f046e 0xc265a28308815f)) (q (w 0xd261d9896b09b5 0x104086825d1555 0xe3e5908aa286b3 0x143426d82850589) (w 0x18021f5c4d306da 0xa1c54043ed88ce 0x13f43dd89fe8847 0x1df2217c2450296))) (q (q (w 0x716230804d038a 0x10b430b80411601 0x21143798433013a 0x26d42838b00813b) (w 0x10b64ec808b0082 0x1cdc029831f0099 0x10b438e8677061a 0x22c02087450e7e)) (q (w 0x1cd404e8a8e863f 0x29d204ec9a5063e 0x27439d85070d1e 0x1043a2409d8116) (w 0x5a4224409d813a 0x1ab2216c4ab063f 0xe045084107820e 0x1256226844914ee)))) (q (q (q (w 0xa041f684230aa9 0x192c3fe86310ad6 0x22ec27e86430c92 0x1df434281f3048a) (w 0x1c3a140c27f009a 0x13f412384d380d6 0x1df449e864309bf 0x137c3be44ff809a)) (q (w 0x112c13744df809a 0x13dc2a288ce8a67 0x190c40e81ad0d0a 0x14e6026877d09fa) (w 0x88c1f6811f02a5 0x18a415382cd0b42 0x208425485710c46 0x5ac24e43ed88c2))) (q (q (w 0x2b44254c30f025e 0xfb427b82010816 0x190c40e821b08c2 0x19043dc86490c62) (w 0x194c142828704f2 0x8ec467823b0192 0x110c090818a87db 0xb142d585ed066a)) (q (w 0x1a6c1fd848f0696 0x62e230856d13de 0xcd608f82010445 0x3c4252899f09d5) (w 0x102a221c23b0446 0x110c27b85398a72 0xfb45788b7d066a 0x194c14382850316))))) (q (q (q (q (w 0x5c11d821b08c2 0x187c3fe881d0d0a 0x1fbc32486310c86 0x1df406486410f72) (w 0x14e4286418b809a 0x207411d846109ee 0x1df406486430ffa 0xdb40c543ed809a)) (q (w 0x18c4230889f0dfe 0x1343be80c90c92 0x13641f584e08887 0x54c11182d1054e) (w 0x167425487dd0886 0x208440e821b059a 0x18c432087b907da 0x8ec46780cf0c92))) (q (q (w 0x1184286828504f2 0x1df406486430ffa 0xcea0a9c685009a 0x1de40c5865506ca) (w 0xfe41fd88cd0b12 0x54c19f8ad1068e 0x118428384d1119e 0x324321881d0476)) (q (w 0xcfe026877d0f02 0x65e23f819709c9 0x62e0c58497067d 0x62c1b2c11d0051) (w 0x12f40cb89008317 0x1e0443e8779032f 0xcd44ca829b05a2 0x207411d811f0402)))) (q (q (q (w 0x19043dc86430ffa 0xcd6026877d0192 0x8ec467834702a5 0x62c26c83350c8a) (w 0x1ddc06486490c62 0x118434280170e96 0xcfa0a9c04d0efa 0x1c920c5c15305be)) (q (w 0x1df4324807109be 0xd142704335809a 0x71414382d1059a 0x4cc11182a701ae) (w 0xc743ee88a90f72 0x18640a682010c82 0x62c27e86110c62 0x1a14230833502a6))) (q (q (w 0x35e026877d0476 0x15ca099c3ab0eb5 0x1c920c5c3f906e2 0x91412381c589a6) (w 0x1c92168c04d0efa 0x13f43be433f8272 0x169443e4347809a 0x1de42c389ef15a2)) (q (w 0x190c3fe881d0d0a 0x1343be82d109fa 0xfb61d5876887d7 0xdda1a3c2d1068d) (w 0x79c4d34443959e 0x1df4168881e83cf 0x11fe24383d3009a 0xda417f87b90ac5)))))) (q (q (q (q (q (w 0x3243f685190c82 0x1a1431f87390476 0x114c3f587250802 0x1da42da804d0efa) (w 0xc0427e43698ef6 0x1dfc16884550756 0x1dec3bb877906d2 0x12ec26481e1098a)) (q (w 0x11fc3c084e50ed2 0x121c026877d0d0a 0x137a0f3c38703ce 0xc063c083d30fe2) (w 0x1e0418088170e49 0xf4c026877d09ca 0x4241f343018536 0x1df21b4c30100ca))) (q (q (w 0x1dda1f6c04d07da 0x6d403087250f7a 0x7fc1f6875b072e 0xb0c15f87390e96) (w 0x1343be83690a62 0x15021b4c3010536 0x13f4325856b079a 0x1dec11d82810efe)) (q (w 0x134a1f6c04d0efa 0x13f432087b91102 0x1df43a5823b0ed2 0xfb43928455809a) (w 0xb0c15f87390e96 0xf9c1b483010536 0x426084830100ca 0x9da15fc0c90e71)))) (q (q (q (w 0xc0615c82c38896 0x1de41b4c6cf0051 0x1ad444d874b07db 0x79c1e986410fde) (w 0xb4427e877b0212 0x1fa225c04d0efa 0x112c3c0810903ce 0x11fe06b877e80ff)) (q (w 0x1fe39c877b00fe 0xa0627f82810e49 0x9344bf81bf00ed 0x1c3c31f808314ba) (w 0x1e04272807f075e 0x424026877d0896 0x5bc4fd40778ed2 0x13f432187fd00ff))) (q (q (w 0x1d2c168804d0efa 0x5e426a81730efe 0x1dc2a483e507c6 0xf8e037874a82f3) (w 0x1343be8179057d 0x1ee445283e2857f 0x1ddc0a582bf0c82 0xe5c0da80610e4a)) (q (w 0x8ec03b854909ca 0x5e439c804d0efa 0x1da4026877d0266 0x4ce099876882f3) (w 0xfb215fc04d0efa 0x1d2c0f3810911de 0xd1c32087ef0d6a 0xf8e1e981790f02))))) (q (q (q (q (w 0xe0c1f2c8db0051 0x1fbc42587390d7a 0x1ddc11c81090c82 0x5e43c082bf07c6) (w 0x1de1e981e700ee 0x1dc1d780710389 0x1c6026877d0ed2 0x1da403bc3af09a5)) (q (w 0x5e6026877d0213 0x147c1f8845116e5 0x150416d82790216 0x1ce411d807116fa) (w 0x7cc026877d078e 0x7144cb8780838b 0x192432586310ad6 0x1c449a877b09fa))) (q (q (w 0x1343be87390476 0xe5c2a480a883cf 0xd2c54d849c8153 0x18ec28685a304f2) (w 0x1ff44d88b7d103a 0x13f434287810c86 0x1df439c823b0efe 0x28403c42bf809a)) (q (w 0x24644a282db0226 0x10a40d781e90b2e 0x1144235845909de 0x27ac4058487057e) (w 0x2df446c85271362 0x1ee42b580a90f02 0xe5c3fe85690fde 0x190c32486410c96)))) (q (q (q (w 0x1dfc06b84fd0ef6 0x1a140bc872503ce 0x1ce411d87690822 0x5ba03cc04d0efa) (w 0xb2415f8451085a 0x1c449a877f0152 0xe8a050c07902f2 0x150c06f8455000e)) (q (w 0x25843bf87810792 0xa2003c41102a6 0x1de43e284750bde 0x1c290894b0592) (w 0x10440a9877f0536 0x1dec27e86410fde 0x1343be87390476 0xb3c07d88f0800f))) (q (q (w 0x1de428f80a3034a 0x18243c082c91296 0x1dfc4b0829b00e2 0x19043f7841102a6) (w 0x1df439c823b09fa 0xf343c040d7809a 0x1c940bcc1c50a82 0x18c42b580d7000e)) (q (w 0x13f43bf86490c96 0xa6c050877b02a6 0x1ce411d841100f2 0x5e2003c04d0efa) (w 0x79c318856b0536 0x13f43bf86490c96 0x10ac3bd872502a6 0x1ce411d8007084a))))))) (q (q (q (q (q (q (w 0x1e208804d0efa 0x1e62a188290725 0x121c44f87f70e49 0x1d2c318849f057a) (w 0x1dfc1408461066a 0x1e6038878100f2 0x197407c833f1389 0xe9c0b083910e96)) (q (w 0xa41f983ef1076 0x19041de87fd0fde 0x13f446786310c86 0x154c1688461066a) (w 0x1da418686850efe 0x1343be877b00e2 0x10ac02740a18a42 0x28c07c83ba809f))) (q (q (w 0xe243a5877907e2 0x242c377845108a6 0x18c403887f9113e 0x13f432087ef0c92) (w 0x1343be877b048a 0x10841838abe81af 0x136424386c306d2 0xa43bd85cf08a2)) (q (w 0x108418d83f082a7 0x1bbc16d84870216 0x35c0a9874b110a 0x18c43f7856b136e) (w 0x7cc32486410c96 0x13c392824509fa 0x1dec03c80a1078e 0x1c038804d0efa)))) (q (q (q (w 0x21f42d3869a80f3 0x1a143bc885b0b0e 0x25a2050c04d0efa 0x26c405080d7936e) (w 0x1e04321881d0ffa 0x1c3be80a909fa 0x1dfc1688425009a 0x1dc03c8071126a)) (q (w 0x1e026877d0ed2 0x4fa03bc2f30885 0xdc40b684a5055a 0x1e04418841703aa) (w 0xcac4ea869305ee 0x1c94016808500ee 0x1a14097826b042e 0x18c432183f9072e))) (q (q (w 0x19043f786490c32 0xb4427e864b0ad6 0x1df403889350efe 0x25fc387843b009a) (w 0xc2c682e280ef 0x1dc20682f10002 0x11ac162803b0bce 0x1d2c2a288bd08a2)) (q (w 0x9e413f8287050a 0x207410d830d0d0a 0xfac16884fd0c86 0x1df4003877707f2) (w 0x13403889350efe 0xc2c082e28077 0x207420682f10002 0xa42918b208007))))) (q (q (q (q (w 0x7d4001816d11ce 0x13ac02a85e30b66 0xdc415688850546 0x108c2a481cb0f02) (w 0x15544e889eb019a 0x22ec236846b077a 0x15ac1f5803b0a1a 0x192c3fe86190fde)) (q (w 0x13f432186490c82 0x1ddc186868507f2 0x1df4268821b000e 0x24d43bf82d1009a) (w 0xc4c3a5400380e2 0x1fca01dc7810502 0x9c442807785a2 0x6dc0e086030f02))) (q (q (w 0x8c2013c04d0efa 0x3e408d8251014e 0x1fac014872502aa 0x120447882f30746) (w 0xb2c24483c7004e 0x1dec038877908fa 0x9e228804d0efa 0x1c9203cc0850bfd)) (q (w 0x124401480790fd6 0x1df43da8ae10f02 0x9da03cc451009a 0xaf456a844501ee) (w 0x1e04140874b093e 0x1dfc24282df11e2 0x9c3bd807100f2 0x1dfc16f803a80f3)))) (q (q (q (w 0x1e423b81c3036e 0x2412013c77b004e 0x121c26183010032 0x1d2c24f82bd0322) (w 0xb4416f87810502 0x66026877d00e2 0x643bf896115a5 0xa8c03b4019808e)) (q (w 0x1d2a01dc04d0efa 0x83c3c0803b0b9e 0x9c00c8a390077 0x54200cc7770ef6) (w 0x1fac48280e5023e 0x1d2c24f848715aa 0x7243c084d70502 0xb7c30886310c32))) (q (q (w 0x1dfc1688461066a 0x1dec10d80710032 0x66026877d0eee 0xea03bc3eb0efd) (w 0x9c00c8077078e 0x1ddc001877b07f2 0x2df43f94003800e 0x1343be87390476)) (q (w 0x22c40848724804f 0x8ec27e86490c32 0xee1fc804d0efa 0x121c038899908fd) (w 0x1ce401387810076 0x6ec51e84f0804f 0x14ec07d81470106 0xee038854907ea)))))) (q (q (q (q (q (w 0xec25681ab1179 0x15244e88593077a 0x1dfc02683970efa 0x1b0201dc071126a) (w 0xb6413f874b01a2 0xe5c01483f10216 0x1de03889350efe 0x28e42d484730e95)) (q (w 0x1de42438077077a 0x1fbc2b588770a4e 0x190c320864b0ffa 0xec3c08b7d068e) (w 0x9c3bd89350efe 0x1ddc00187390476 0x1c4026877d000e 0xe026877d0266))) (q (q (w 0x2b7a003c37d097d 0x3540614027890e 0x23b454f81030077 0x1ed428a81c680e3) (w 0xb340d080c080ef 0xa8c2ae82d30b16 0x28624781ec80f3 0x11244b683810571)) (q (w 0x15ea053c8f9089a 0x1e72060c333065e 0x3843a940d1821a 0x1f6400d85ae8213) (w 0x102c19981210a5a 0x47e1fd88270faa 0x4bc3648a390785 0x22bc04182790516)))) (q (q (q (w 0x4ce23083df12fe 0xa418680531641 0x1b342bf8b13086e 0x1dac53886830d12) (w 0x134400184fb0266 0x4ce230810d05be 0xa4036c13900d9 0x25543f7851a827f)) (q (w 0x94c341813f10be 0x43416f84610266 0x15f451882108267 0x1254093829b0a56) (w 0x5a44e3861b0282 0x4fe127810d0052 0x4fc3c68b2b1555 0x253c005878504ba))) (q (q (w 0x141c099810d049e 0x269419c83de8017 0x268c49c400b8016 0x2e005808a8267) (w 0x4fe09582c311e9 0x9aa005c0410015 0x2b5403341478f6e 0x546539803680cf)) (q (w 0x7dc4f1835107e1 0x149c33087fd02a2 0x19c07d82c1021a 0xa341dc84871022) (w 0x5a445682791346 0x17c14d800b0052 0x3629f800c82a3 0xf60cc803d03ed))))) (q (q (q (q (w 0x2ac3e7800d0af9 0x2c03389bf003a 0x92402283770202 0xfc2006c15104da) (w 0x278a00ec38706f6 0xfc44d1835d06a2 0x30c07b803d00e2 0xa454f88ed01aa)) (q (w 0x2d40d8400d801a 0x10408689a5001a 0x227c3b7403d8016 0x3405a89d90e46) (w 0x19943188067934a 0x10408683d7007a 0x1c645a84dc807b 0x267401985b10fb1))) (q (q (w 0x1c40f986730e52 0x18c430f80b504c2 0x474334856b0cca 0xaa416e83bd0052) (w 0x10cc336850d050a 0x2abc33087fd13b2 0x434005809d007a 0xdc00689a50082)) (q (w 0x9543e940d580be 0x1dbc44c835513ca 0xa1406a878d0d22 0x187c33185c1016a) (w 0x2abc33087fd0a1a 0xf416e83c1077e 0x274020810d001a 0x17c01b89a50016)))) (q (q (q (w 0x2422b827281ab 0x8e42808b4f099a 0x109c286827901aa 0x19843fe89d9006e) (w 0x434005803d155e 0x3402f89a50082 0x30c022863281ab 0x203413881031392)) (q (w 0x23a400580410472 0x2abc33087fd006e 0x2694020810d0016 0x1ca207bc00d00be) (w 0x19b4038889f023e 0x19a42b5861f0866 0x3544e683bd01ee 0x230415486630c1e))) (q (q (w 0x2abc33086650c62 0xdc4d280b5007a 0x98400689d900be 0x2c04e8041021a) (w 0x1c45ae889880e3 0x2abc332863100ce 0x104086800b007a 0x13406a800d134a)) (q (w 0x3402f803702de 0x211c2658720806f 0x15444da810d1036 0x1dac006800b0082) (w 0x146c393403d806e 0x216415487ef00ae 0x274020808b021a 0x1e14229885f0016))))))))) (q (q (q (q (q (q (q (q (w 0x3401b8783007a 0x22c59f810c807b 0xf4005809d0082 0xd2026c00d016a) (w 0x17c1ac8b770456 0x3405a804d0082 0x3a201ac03d006e 0x288417d8891108e)) (q (w 0x277c08687210552 0x2740208551136a 0xf401b800d0016 0x4a40d9400b806a) (w 0x24ec4a0883a801b 0x43405780dd0e0a 0x27412d80e10116 0x104005824f0e16))) (q (q (w 0xd3c0668078806b 0x191c16c83e10d2e 0x175c33189fb15ee 0x16fc2e087fd0b76) (w 0x274385876f047a 0x9fc3488041021a 0x1cac00580e10116 0xd201bc24f04b6)) (q (w 0x384045803704fe 0x37453840358016 0x158201bc27f0546 0x634209826905fa) (w 0x7ac2d8811d0942 0xd3c08780330052 0x27ec57b82d90032 0x15ac529887d149e)))) (q (q (q (w 0x170431b87fd0b76 0xa8c33186610cd2 0xfe4348889904fe 0x1cac3c287a90292) (w 0x193400580e1006e 0x22c020810d006a 0x6412e85288033 0x43401a864d0546)) (q (w 0x38404585070082 0x90c39540198016 0xc8c1d140359132 0x25fc0418687037e) (w 0x90c04e835b115e 0x193401a8a71046e 0x4340058019046a 0x6604585070082))) (q (q (w 0x2c1ce83df0cd9 0x6411a8505086e 0x6600c85f0806b 0xde1eb84611449) (w 0xc01b80dd0e45 0x10408682a304fe 0xd400580e10116 0x1ac1ad40198032)) (q (w 0x2764407875d075a 0x141c020810d0032 0x27645bb40358116 0xd404585070082) (w 0x245420240198032 0x2740ff89c31212 0x7aa01ac00b01c2 0x1d64386888304fe))))) (q (q (q (q (w 0x24b41fc87230d02 0xc34183d707ba 0x175c33186b51016 0x16fc2e0881d0ffa) (w 0x253c12d870b006a 0x26d4281881b046a 0x43400c89a50aa2 0x2c070808b0082)) (q (w 0xfe44c1883a8017 0x110430e843e8033 0xde0058966806b 0x30201ec1ff12ed) (w 0x1d4c3c780bd016e 0x2402020c00b0d2a 0xec13b404d89ca 0x17e483803b84de))) (q (q (w 0x238c0ce804301fd 0x19e15e83e48087 0xec13b806f127d 0x8cc03381670256) (w 0x554014403b857a 0xee15e82330076 0x10e47180430a65 0x2c3cd85670f1d)) (q (w 0xebc2b3871280cf 0x296a038c0890c4a 0x4a407f804501a6 0xaf401d804300be) (w 0x127c243807080f3 0x17c0c1824d0cea 0x281c03c827104f2 0xaf401d8043027e)))) (q (q (q (w 0x121c536849e80e3 0x60c09f807100ce 0x9e401d804300be 0xee15e807904e2) (w 0x127c0ee8a6b140d 0x19415e830103c2 0x57401440438076 0x1f0201dc03b0086)) (q (w 0x2c31b881909fa 0x17e2a481728087 0x5625685490029 0x1d02038c00b0dbd) (w 0x1e600583b701ce 0xea4045c3d30a69 0x17ec30a882f043a 0x1d8c17d83f90b9a))) (q (q (w 0x8ec00580a50ee2 0x1e8204ec00b0f42 0x155c3d340af8016 0x1d1c3e68854816b) (w 0x2d61fc80b50756 0x16ac292895f0d3d 0x44c0d082d4819b 0x2dc0668591058a)) (q (w 0x172c441826504ce 0x25c04a85d50c16 0x229c27c814f029a 0xfe4443803d0b9a) (w 0x1d8c3a9879b04fe 0x2d434a80a50ee2 0x1c404f809d015e 0x1dca04ec00b0006)))))) (q (q (q (q (q (w 0x10ec04e40af8bd6 0x2d62188b68813b 0x27a445d822100f2 0x1c6205bc3970e86) (w 0x1b4c2af872f016a 0x104411d83e907f2 0x104405b81ff072e 0x139447e8824816f)) (q (w 0x15241fb83ef0232 0x1ec410c40cd872e 0x114427e8643103a 0x3640da882504be) (w 0x178407e86c509ca 0xe5c2a483f707de 0xef4066800b00f2 0xfc04e80b701a7))) (q (q (w 0x152414d80151226 0x139205bc4ad00be 0xef439189d1036a 0x1cdc2ab80af0f7a) (w 0xfc04e8397016e 0x152414d80151226 0x272057c4ad00be 0x152401f805f01a6)) (q (w 0xa6c00a8913095a 0x1c7c10f842e816f 0x13b4292843105fe 0x144c228846b058a) (w 0x80410180b70a16 0x19043fe85cd0c32 0x3244f586430c92 0x1d24399823b07f2)))) (q (q (q (w 0xe5c057867b0eaa 0x54489803f013a 0x12b402f85490536 0x220405a8716815f) (w 0xfe42e681710b7e 0x1d0405287710ea6 0xfc04e8397015e 0x17c20880151226)) (q (w 0x2c14d84ad0a92 0x13940ef89be802b 0xef4066409d8dc6 0xcb44ad8ae71526) (w 0x1e244b2844f08a2 0xc00a84ad0f0e 0x22e404e800b03be 0x22c256854900be))) (q (q (w 0x2a4a045c4ad0a92 0x3ec00587870ff6 0x27404584e50012 0x12b42a4805f1172) (w 0xfa00ac06f002a 0x5429b403f8a92 0x562568549007e 0x76a01fc3090831)) (q (w 0x2c21a405f8016 0x27600584388117 0x1c5a057c00b0f0d 0x2c3b840b58016) (w 0x3260058762816f 0x1e52066c00b0f35 0x2c3a040d38016 0x366005878e81ab))))) (q (q (q (q (w 0x1cb2070c00b0d29 0x2c2a940e78016 0x3de005825e81d3 0x2a6207ec00b0939) (w 0x2c11f40ff8016 0x4360058a4c8203 0x28ea089c00b1529 0x2c5b3411f8016)) (q (w 0x4fe005891a8253 0x144200fc00b003d 0x2c052414d8016 0x2e0058922814b) (w 0x139c0be81fd11c1 0x5642a5414f82b6 0xac215847b029e 0x266015809902b6))) (q (q (w 0x181a0a7cae7015d 0x12d427a4151896a 0x566215839882a7 0x3420aec42502fd) (w 0x3c187416792e6 0x4600882ec801f 0x3420b4c3d90d61 0x1744069416d93ee)) (q (w 0x37e06f83c882e3 0x83a0b4c10f02d1 0x7fc07740df81be 0x5ce0b0846e81df) (w 0x221a0bcc42508dd 0x5f606a8109027e 0x1e8c06a823701cd 0x241be802882ff)))) (q (q (q (w 0x114425e892511a6 0x6340ca8028831b 0x63622884bd0892 0x6560c685491365) (w 0x26cc0b781531465 0x54e14884510252 0x6540a988011365 0x150c1494153831a)) (q (w 0x36422980d2831b 0x6360c68152832b 0x63414884c710d9 0x1524352415382a6) (w 0x676147897e831b 0x3613a8ab50019 0x114409489bb0329 0x6fc1c68a5e8253))) (q (q (w 0xca41c2830a832b 0x2bbc1488aca8343 0xe9a0d2c54910f2 0x6ae1c584971196) (w 0x6c604b80950299 0xa20d9c4990c69 0x81c0a641b786ea 0xd4198804104fa)) (q (w 0x11040c3843f01c2 0xd608480d90252 0x1b043eb80450675 0x116088856e8083) (w 0x2ba088c161138d 0x5fa0a6c00b0db6 0x2c3a0c3c07900d6 0x206431880ff0afe))))))) (q (q (q (q (q (q (w 0x198c332844d01a6 0x250c35a835f07a2 0x39c3df810912f2 0x20c0ce897f0746) (w 0x1c41e3806b115e 0x3440c3800307ae 0xd7c10740ff816e 0x6fc4bc83cb0746)) (q (w 0x2d4457808312fe 0x271a0e2c1870486 0x556014806b02aa 0x726073806b00e1) (w 0x61a07fc0ff038a 0x2b120e2c23502aa 0x25fc0df89790796 0x90c05a88af0106))) (q (q (w 0x61c07f81c501ce 0x12409e8ac881ff 0x25fc1098211010a 0x3fc0c3823512f2) (w 0x8440348ac8827b 0x3fc0c3823512fe 0x3fc0aa8ac880d3 0x182a0e2c235030e)) (q (w 0x217c206816d146e 0xa6c107809d0b86 0xd4c1af82f30336 0xe8c001822d05d2) (w 0x1ac09780730112 0xa3c0e288af0106 0x8d41e383d100d2 0x4f402380ff030e)))) (q (q (q (w 0x156c08780f4808f 0x3841d48037000a 0xa034c0b7011e 0x73c059806907ae) (w 0x804114828f04ea 0x279404780a50406 0x35415480b5016e 0x187c3ea806b0306)) (q (w 0x19a407385c10bfa 0x2d2402b86630cc2 0xf44069857f1296 0x36406a80470552) (w 0x3d604183a280d3 0x25e41af835d0bc2 0x83c1e48543160e 0x1a4068815f078e))) (q (q (w 0x3da07fc02300d3 0x4f610b82130272 0x27920afcae9010a 0x4240d380030a3a) (w 0xa40af828f014a 0x3441e380d5016a 0x1a415885430226 0x147c2fa86fa82bf)) (q (w 0x183c2b582d704f2 0x1a5c0f986630cd2 0xc07380b705d2 0x57c041806b0746) (w 0xf1c2a180d10226 0x1a415880ff01a6 0x183c0a34069808e 0x6da07fc66301ce))))) (q (q (q (q (w 0x23ac4f341478496 0x15c316829b0c3e 0x34c0a380e7161e 0xf24068857f01b2) (w 0x1bbc02b80fe828f 0x3640a381090546 0x3442bf80d30252 0x3b207fc13f0792)) (q (w 0x92c205814d025e 0x198c073860f0c6e 0x15fc15186ef00ae 0x34c09480d901a2) (w 0x17a410740ed816e 0xbc07681478a86 0xa5c14a89790192 0x3fc09f828f0212))) (q (q (w 0x1b32017c06907a2 0x55406880e70afe 0x2dc001820d01be 0x25e401782f30746) (w 0x1a41e880d301fe 0x83c076402f8252 0xd7c1e880c90062 0x25e409f83a3158a)) (q (w 0x25fc03581bf0212 0xbc4578083033a 0xcea017c3c700d2 0x121c057844f06fa) (w 0x1efc05b86cd0c0a 0x17fc001807701ce 0xa42288475010a 0x147c57480d301a2)))) (q (q (q (w 0x1a41e3802315c2 0x66a06fc02f0562 0x22bc04183a31286 0x20c56240ed80e2) (w 0x24840b0849481ff 0xa41d1820d138e 0xa3c28a82950046 0xac428b80ff05e6)) (q (w 0x14540768ae112f2 0xac406f828f0a2e 0x1d42011c069005e 0x27041d1402f847a) (w 0x147c03880698106 0x24cc4d6875081bf 0x3b61eb86970d6a 0x1db43b789f90e91))) (q (q (w 0xf1c06f40ed81da 0x8c023808081bf 0xf44240851e8103 0xa41d185ad05e6) (w 0x20606f8081078e 0x166c2f283030769 0x37e2058409026e 0x7e209ec13d0051)) (q (w 0x11c1d1807705d2 0x147c22882b10046 0xf1c0408ae9010a 0x18c08d88f080ef) (w 0x14541b1833d06fe 0xa5c17983950bc2 0x1dd2031c979079e 0x1c6c3a287571102)))))) (q (q (q (q (q (w 0x46e40a86968103 0x46c3a281630101 0x8c02380030112 0x20603b828f0e16) (w 0x25e41e78297028d 0x20604080770237 0x51e3cc86970edd 0x1c6a022c10f0089)) (q (w 0xb620a6c70d0d2e 0x1c6a022c2d7008a 0x57e3868709148e 0x271c0b0812b0929) (w 0xe8c1e88475041a 0x1c417980630052 0x20403b8979079e 0xa0a031c0770236))) (q (q (w 0x176a040c36f07ae 0x16f400e8aeb0216 0x121c49080911522 0x1c2c0408447089a) (w 0x176c076401d813a 0x8b41b7810b0536 0x934093819b0162 0xba44a1801d115e)) (q (w 0xe8c04489b90062 0x1ac00180690052 0xa541478279008e 0x8c03180ff0106) (w 0x7603b8979079e 0x3fc00e8069041d 0x1dc4bc83cf00c6 0x8e4ab87d6803b)))) (q (q (q (w 0x13aa018c29f06f1 0x15640d940478036 0x1a84082805c80c7 0x151c0f2405d8fee) (w 0x1ec2ee834280d3 0xb6203bc55b0a1e 0x6ba03dc2db0a5e 0x44c29340818ce2)) (q (w 0x116c09a840a8123 0x163c22040b187f6 0x42e1d58760820b 0xfba04cc2510131) (w 0x13b427281bd10ca 0x10941cb806109e6 0x46e2a484b3002a 0x143c0d985850c89))) (q (q (w 0xe5c21284ec8257 0xe5c212812482c7 0xc5c1b341258956 0x103c270817702db) (w 0x190c40e81ad03de 0x13f432485690c62 0x2bc41d984da830f 0xe941df8187058a)) (q (w 0x143406786410fde 0x118427e86430ffa 0xb340954187919e 0x3c4040419b8766) (w 0x6c4ca4081855e 0x110421f836b0666 0x89c29188fe833b 0x167c19b89470446))))) (q (q (q (q (w 0x4ac27585dd0ab2 0x136427b83fd01e2 0x6b40d489ef0c1a 0x190c2e4881d08c2) (w 0xad43dc86490c62 0xefc27e86410fde 0xe941df819b119e 0x1fbc15a86490c62)) (q (w 0x1ff428680cf0c82 0x233c23084fd0c86 0x3c62128990819f 0x4ae23383bf1179) (w 0x2dc20cdc01d0ee5 0x69e16280c10b56 0xd2416282870915 0x6a627e86410fde))) (q (q (w 0x11b428681ad0815 0x6be1d88746835b 0xa1c2d98adb1175 0xdc40e9818b00aa) (w 0x6e403d405587f2 0x15407582ad13d6 0x1ff40d6864b0ad6 0x190c4cd83f9103a)) (q (w 0x1fbc324861903a6 0x2a8202ac4fd0c82 0x23bc112866106d6 0x3ae00e875480f7) (w 0x11f20c5c01d0e5d 0x7424241b3803a 0x6e600e8482836f 0x1d920e2c01d0531)))) (q (q (q (w 0x743cf41cb803a 0x75600e8788839f 0x1c620edc01d0f2d 0x7406641dd803a) (w 0x77e00e8742819b 0x3a20f0c01d0f21 0x7434c40e9803a 0x79e00e897c83cb)) (q (w 0x29a20f4c01d1495 0x7452b41eb803a 0x40600e810083db 0x4320f7c01d1365) (w 0x743d9410d803a 0x7de00e8ab683eb 0x2dda0fec01d1565 0x744f44207803a))) (q (q (w 0x83e00e8874841b 0x1a1a108c01d06b5 0x740ba4219803a 0x87600e857c82eb) (w 0xea033c01d00cd 0x74537403b803a 0x11744f682c4803b 0x88634b819a843f)) (q (w 0x4ac2bb41eb83d6 0x42c3b7412b874a 0x88e1d5819a8217 0xb142b085ab03a1) (w 0x1d5a0e8c3bf0782 0x6a40014017802e 0x1ff40d688391336 0x18640e98643103a)))))))) (q (q (q (q (q (q (w 0x19043f783f90c92 0xa8c4f541a989fa 0x1a5c235855483a7 0x1ff43f7892d13f6) (w 0xfa4321864103a6 0x1d34541876b09fa 0x29720d4c1a90d12 0x20c45583a30bf2)) (q (w 0x1dd41d7871b00d6 0x1ee41de878b07f2 0x20743ab83e90c82 0x6a60d484fd0c86) (w 0x19043f781eb0005 0x6a40e9c1cf09fa 0x19dc13d873e8353 0x89615089f083d7))) (q (q (w 0x6d4272846913a1 0x2bea113c549072e 0x190c3fe822713f6 0x13f40d4801502de) (w 0x4bc13c80fc844f 0x5bc3a787dd10fa 0x5bc4fd87fd103a 0x6a400a81a5044e)) (q (w 0x89e27e86430ffa 0x5bc1138a350e99 0x26a2113c1a9002a 0x10c401581b50302) (w 0xae12b8549072e 0xac0c0c2230395 0x66a015c2270352 0xac0dac1dd075e)))) (q (q (q (w 0x2c540ef402b844e 0x78420080eb034a 0xac0c581a9002a 0x2a72015c22703aa) (w 0x9e40db80211406 0x117c12687bf024e 0x22bc4bf80ad01fe 0x197400741cb8052)) (q (w 0xfe426b8809035a 0x20ec41c874d143a 0x18c40e5886b03c3 0xefc40e86490c32) (w 0xc340d480030782 0x2bdc1de8029023a 0xac27e86430ffa 0x2b40f08afe8353))) (q (q (w 0x78401740ad861a 0xa408e81a9015a 0x192430c8631061a 0xefc40e86410f72) (w 0x190c3fe8af70782 0x2b6001802b09fa 0x25fc1d181e905e9 0xac43541a98106)) (q (w 0x6be41d81ae8397 0x2bdc1de81a90396 0xac27e86430ffa 0xeac55c41cb815a) (w 0xba0f0c08900d6 0x2b40e581e1035e 0x190c32087fd0f72 0x402015c02b09fa))))) (q (q (q (q (w 0xba40ca402f80d6 0x4bc0f4881d0fd2 0x13f4457897f0c86 0xbe01581d5005e) (w 0xbfc2ad82b316d9 0xac01781b4815b 0x9340b9864e8057 0xbe21280990106)) (q (w 0x5e204cc42501ad 0xf9a06bc15b0496 0x27442f083f7022a 0x140446d4101872e) (w 0x2d4c07c810707e2 0xe5c212802902c2 0x3c40ae839b01f3 0xbe06b802f005a))) (q (q (w 0x10f401441078056 0x56e21284ab022b 0x5ce3fe89fb14a9 0x2bac57641798cc2) (w 0x6be2128114832b 0x5e40a68195090e 0x1ac0ad816f0006 0x53601581070e16)) (q (w 0x25a40a8833b08f1 0x494255842508e2 0x7ec4338028824b 0x54604184250376) (w 0x23cc32b881902cd 0x38c0b3c2790a1a 0xfc402483d30206 0x38e08b8a3901fe)))) (q (q (q (w 0x4ec1e981670df5 0x38c234802907e2 0x54427784b7022e 0x57a071c397084a) (w 0x14341d786510fde 0x2241cf813d04f2 0x1c2c071802d01e2 0x534092800302de)) (q (w 0x122071c02b020e 0x1bea081ca3901fe 0x45e08181c10386 0x3c417982630371) (w 0x79c08b802d01ee 0xac0a6812501c6 0x21941f940e3820e 0x6340de82c701f6))) (q (q (w 0x58c279815909ca 0x12cc2a480a900c2 0x10941cb80e3002a 0x12f408a40618056) (w 0x2c1411840e38856 0x21aa07dc24d045a 0x114407d810788c2 0xac030802902c2)) (q (w 0xebc13d877481f7 0x25fc0af8a5510d6 0x3ec4e6850d04f2 0xc32087ef103a) (w 0x18427e86430ffa 0x3ec07681ec81f7 0x190c32087fd0fde 0x3b6030800309fa)))))) (q (q (w 0x143434b80170419 0x51c2308089139a 0x190440e87fd0fde 0x18400184fd0c86) (w 0x2aea00bc0ed0e16 0x25fc44b809b060e 0x9e446984bd0052 0x13f432187fd0a1a)) (w 0xac00b84bd02a6 0x137 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,90),(2,30830375736082308503060484),(3,8671010159969147633827),(4,13825851550),(5,1053968765165699183),(6,1053945679448416410),(7,2804103279580172009500),(8,14499451614501533876242),(9,886454532439454422123831173156),(10,17114734827),(11,9371851315232524673080),(12,563012082740977714),(13,1787965339641208836),(14,102266796212287),(15,9371981919625543614558),(16,9408767320282461683875),(17,8781708634962697609379),(18,1327255),(19,1076452128283484216),(20,162),(21,126456320434232),(22,11275534473),(23,132506654941367),(24,11806425146921314615343),(25,14943574136288721600516),(26,33069976080143050255253520412621774968399576973342),(27,598041),(29,140203437547703),(30,441385202833874966),(31,1071984270166810824),(32,8892402629445760278691),(33,15533239502632307327014),(34,6490650871194270698445886376321028),(35,23576488700429018706722820),(36,13691617436),(37,2877899259225504448536),(38,1148547113099444398),(39,127007083389097),(41,115759259423073762346868740),(42,314474553374966072610671362052),(43,572019282264178729),(44,572017632728244265),(45,1327263),(46,9371986430922021331113),(47,1035930181091786872),(48,8892235969316076331064),(49,38387564236879121132699652),(51,1053908290884829226),(52,163418362272757152883094470660),(53,1384601),(54,1058448729051570339),(55,17114734779),(56,1638552),(57,94569275646117),(58,16107577515),(59,258917621653407770013474854377766181391975820183191556),(60,12215058489),(61,49516318981387233615791066179722231852),(62,12282175525),(63,208922913775675),(64,63476924660177488761593153445322743858),(67,14463967798671241338958),(68,991318),(69,131957033582760),(72,14094456486683531477102),(76,1085496718316347575),(77,71031808331247239648190520),(78,131957033337000),(80,1657386792527945775),(81,1062978720179380399),(82,102266796179507),(83,9372008968161745920170),(84,1148550411634417832),(85,139651869827254),(86,487303126865527955935888018761431965122564),(87,15436021862),(88,195720250761257),(90,10201530392),(91,983126),(95,11806479187917081387033),(96,264946674236677399775751061508),(99,792305201483792373111385710616),(100,13422755912),(101,1441185969377509405),(102,1015928),(103,2576175541247758906271572695515140),(104,17046683768),(105,16107110512),(106,12214796342),(107,1085494517279678633),(108,15704457322),(110,4612194959274168221737),(111,484619581796976971438580242678878050779170),(112,983045),(113,1148547113099534505),(115,11275272232),(116,17249059056),(117,12483264570),(119,540425889951718565415396725176370899304452),(120,1085494517279785096),(121,264946674236686412472698241028),(122,14765555865),(123,101717040758936),(124,8892371096002031591607),(126,103366308200612),(127,120960038019225),(128,77380624486814181934833816),(129,110512462594201),(130,4058770143806306533418),(131,1080947481842229357),(132,12483231802),(133,131954818097264),(134,139654084739192),(136,1040432681274597528),(137,139650191523903),(141,140203907670217),(143,11438017253677828890665),(148,15704457325),(149,172884214037722242745767678559243062181892),(153,130305819631800),(155,1315075283132653602),(159,15704457315),(162,1612349146650714147),(164,69825900961833),(167,15436284006),(168,8892371085554724700313),(169,140203236188269),(170,12349530281),(172,1148544912062865577),(173,1085496718316347561),(174,1085494517682479240),(178,819750800968704165),(180,15975290243231277899801),(182,7220805238432106194647846729515017),(183,15704498285),(184,72544035498899155551371320),(185,15385422310575730270316),(186,1071985916615352476),(190,70729023455972333713817638),(191,12215189561),(192,13422788729),(195,314474553374970569613228974084),(197,11275305000),(199,842268249215500451),(201,9408767322481753350302),(203,1148547113099444411),(205,1015894),(206,2433873827774418173146073197464776423721515253833870442500),(207,91270472294443),(208,8818588628804513112200),(210,17114734775),(211,33067678930509537109005498200155099373488052518916),(212,990901881668034713),(213,4685981960859585994825),(214,1711563579859943469),(215,1085498367583789225),(216,297131906443057227474093228055),(217,16108069098),(218,10201563257),(219,131957301805228),(221,11879686292),(226,103916332482716),(227,12617810077),(228,13422755880),(231,17046683772),(232,3501387154966925736021151017272259410556895236),(233,1144016568255979576),(234,15436054630),(236,544994933103591460),(237,16107143280),(238,10201563160),(239,12214829110),(241,76775349875214034392236202),(242,1015813),(244,13758865594),(245,933479331885540473732959002678),(247,16108044397),(248,1657386792662163501),(250,121508518617241),(251,13577884594528098041964),(252,743160466217926712),(254,15704490083),(258,27716444195),(259,139654084739158),(260,19949416089176351397003268),(263,139650191556671),(264,1144046262183723032),(266,1053925883809448023),(268,121508719968421),(270,16108069021),(271,960756323050486436711566114820),(272,1720444884966137918),(274,11806186455591106633753),(284,17047478447),(288,819747501359702073),(300,8855473075662380572712),(317,113945944534685603877838852),(324,37479504587904174327562244),(347,1751970081485447198),(348,927844889882189994),(354,1747438439814627332),(358,1769956437951479812),(368,4036588706510639401915147547395314026906009604),(370,1630365194897940554),(371,115461049534040551516258328),(375,59380205125682),(376,1459208065542299714),(386,4685914397519326462002),(396,71334740848004541286244489),(398,195720318345284),(399,130857723322555),(402,195724143550532),(403,1044961570877636744),(416,13423018105),(422,1711436583045472316),(426,1783467236833591300),(432,1396185707164540963),(434,35),(435,881445951957044213214049804316),(455,115460902117744189394378846),(473,210015244476447),(476,1071985916481077402),(490,1783477685348655150),(493,563009333626363954),(496,210015244443679),(500,563016480049291320),(513,1612349146651091011),(515,229255355490339),(542,1071984270166532259),(555,100067035119783),(569,1085498367852109997),(572,1071985917487956135),(589,9408911463508352622755),(599,132507192090782),(600,1085498917473976479),(603,132507192058014),(604,224855362748446),(608,1603410118593830980),(615,1860056472475099223),(619,13578415989046484197455),(621,213860246470686),(626,17114587310),(628,1148519072331587750),(629,217708537167902),(636,28253634610),(647,215509513912350),(672,11806461204855593074729),(687,29621892593281207156228121),(690,4612194985665668808784),(692,3481897),(693,3547457),(696,38085258972482823352860702),(700,129660762420795607546544150),(703,1080992561953177711),(705,14646976032994008252434),(707,208922913775708),(714,129205368488123),(716,3252517),(731,1148544910922014895),(732,3383643),(733,3416379),(736,3449143),(737,127558852608183),(738,427409774362777320231329489211355457404932),(739,3383611),(740,3416411),(742,27985199154),(751,93694961032856553415557145),(753,3252549),(766,3449175),(774,544994935116857380),(775,3449189),(777,4169459615997909983273),(780,3481959),(783,3416427),(784,3481963),(792,3481969),(795,3449191),(798,1603340847884378153),(807,101166345371796),(815,27985240114),(831,108208232837426736717086790),(843,1720444882751512638),(845,195720318378052),(852,13135225823437870047300),(868,563009331613106212),(870,38387564232380473401860137),(871,1071985916682657955),(884,1396148323836420118),(891,4612194985665668538409),(893,12617810073),(895,1657386792527724585),(897,1071986469458370723),(901,139650460467263),(977,100066833408057),(979,66527030607922),(980,68726389317673),(981,1071983718397690025),(987,195724143591522),(988,3383607),(991,11476992165),(1001,1630371791967707210),(1006,195720318345252),(1007,3383655),(1015,3383679),(1019,127006345191593),(1022,3416445),(1038,3416421),(1039,572023680512278584),(1047,196819494158374),(1052,23892639749),(1053,208915598811195),(1054,13208364209366475923529),(1056,130857655926981),(1060,3383639),(1063,4686036004055584309303),(1065,4686036005156035461182),(1071,15705358435),(1077,131951596871792),(1079,563012082405703748),(1080,208915598762076),(1088,1396163717200535577),(1093,1513254010252492869),(1097,59380204978212),(1099,1071983718196240547),(1102,8892393620597372223599),(1103,1657386792662171689),(1107,27716763698),(1110,1058449279075770522),(1111,12282265753),(1112,13208364209366475661353),(1115,563009331009085466),(1117,563016480049299512),(1118,563016481123303480),(1121,101165808427144),(1122,1053944575775555645),(1123,563012083210747952),(1129,140203705950367),(1130,1144036913717919918),(1134,11585127268431583174682),(1141,1630397080936497259),(1143,1720444883825385566),(1145,4686036004055584063548),(1148,1062978717293699247),(1161,140201558532283),(1163,15704285270),(1175,1603350193733214249),(1185,13624737989),(1192,209464213651524),(1197,4612172458870365184074),(1206,9371792768990950310058),(1215,12617965721),(1217,25569280050),(1219,1720444882751512631),(1220,206720401080441),(1221,14094393462680718401630),(1232,8707921675158453280930),(1233,13691756731),(1240,25502392365),(1246,1720444884026613847),(1248,15906439365),(1253,544997684500004920),(1254,23891640325),(1265,1062978718233223331),(1266,11437553330685045260313),(1271,195721459228708),(1275,139651399532665),(1277,208915598770235),(1282,11806479219253901189161),(1283,1148520721666203814),(1287,1148547113099509926),(1294,1080966173539803194),(1295,563009333626634290),(1297,572025878461775931),(1298,572025879401316411),(1299,4686036005155968368732),(1301,572025879535648827),(1308,1810604),(1310,130306960367764),(1319,1711499815500619836),(1324,139648178307193),(1325,112162736734356),(1343,1080963973643755579),(1358,8855491066420986871864),(1366,14094366414690983952478),(1380,92369178271801),(1384,195719647174733),(1386,140203773485214),(1388,13208440770560141221967),(1393,12349350045),(1394,1058448727910678691),(1400,210015244656687),(1401,14020606462192799055980),(1402,104465886863513),(1403,1711499812279394396),(1405,109963646017594),(1412,1144046255204180077),(1415,1657386792662163497),(1422,824251101658423444),(1424,14094370921041806483550),(1436,999920077448487072),(1438,13355938164705535516714),(1441,127558852665510),(1444,572019282264277054),(1452,1071985917353828522),(1463,1044962121035882659),(1465,1657439569421631529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cfc0c181ff04c9 0x1424230844914fe 0x6da076c451143a 0x4ec224844f06ae) (w 0x143413c80fd0f7e 0x16ec57b802901da 0x38c27e86430ffa 0x5c01584bd00c2)) (q (w 0x5cc32140178136 0x25fc00b816f09fa 0x5c0308a9d04f2 0x4b424388ea8137) (w 0xa40ab8139087a 0x187c5278af3118a 0x1ac4c486430ffa 0x5bc01580610856))) (q (q (w 0x3f207dc09b002e 0x231440e89ef025e 0x13f454e864304f2 0x26c00b806101f6) (w 0x1860ff8080802f 0x1cda040c83b0f31 0x33c399406180c2 0x1a5c340409b8cf6)) (q (w 0x26c0f5827b055e 0x26e27e86410fde 0x273207dc67b030d 0x1843a4411588c2) (w 0x10443f787b90d2e 0x6a403840618056 0x1c2c0304117877a 0x10ec57d83e9022e)))) (q (q (q (w 0xc27e864109a2 0x5c4fb8015002e 0x17404d4061802a 0x5c001810b02d6) (w 0x1c7a04dc02b00c2 0x45413d809b01f6 0x13f4321881d0216 0x26e00b80610006)) (q (w 0x1ff404d80810ead 0x20603084fd0c86 0x2bea04dc24b02a9 0x3b44fd40fb802e) (w 0x12f457b809b01f6 0x190c3fe85bb0102 0x3b6030802b09fa 0x27420d803f08f1))) (q (q (w 0x18400b80ed007f 0x5e040802b097a 0x190c3fe89fb01f5 0x5e00b816f09fa) (w 0x74a030c3b30255 0x5640544081802e 0x17dc44589ca8153 0xa8414f84b90ae2)) (q (w 0x25fc0ee40ed86da 0xb5c13c819b075e 0x7dc0f986ff01da 0x18c42b580a903b6) (w 0x62c27e86490c96 0x1484208830d02b2 0x1e9a054c18102a6 0x77c0ff801503fa))))) (q (q (q (q (w 0x3ac01580810152 0x1a416d40ed802e 0x7cc04b809504fa 0x62c00e86e90a82) (w 0x1ee40f283af01c6 0x1904102864b0ad6 0x66c2e681fd07fa 0xac05481df03fe)) (q (w 0x76c27e864301d6 0x604040801701da 0x9140c54017802e 0xae11a8154803b) (w 0x8e446a4069802e 0x4641cb822d07e2 0x86409380490352 0x22bc32781e9037e))) (q (q (w 0x2b24040c08312fe 0x1a600b823500d2 0x1e8a04ac23b03bd 0x5c034807900d6) (w 0x2a6123821080d3 0x1a4054804f00e1 0x2a600b806b00f2 0x230c1d1832107ed)) (q (w 0x20c03480e9046a 0x6fc0e280db0432 0x1e8c564897f115e 0x8640d480170152) (w 0x2b243d188af12fe 0x962034c0170152 0x1caa054c01d048a 0x139459c40db848a)))) (q (q (q (w 0x13a40108ae30352 0x4ec0398219038a 0x20c457897f0c9e 0x5c3d18069046a) (w 0xac564402180d6 0x5e00b802100f2 0x40a010c1150d21 0x22bc4bf81bf051a)) (q (w 0xe3a034c0170057 0x5c014808907ae 0x1e8c27e86410fde 0x296c3df81e280e7) (w 0x38e04180ff1346 0x13bc09d805b096d 0x28e41e28a3d14b6 0x5c212815101c6))) (q (q (w 0x20c0358069072e 0x296c174832480b7 0x38e04180ff0746 0x296c253812f0025) (w 0x38c1de83c510e2 0x19fc01983730c4e 0x18641fc892f1162 0x1e2c40e87fd0ad2)) (q (w 0x192434e87310e8a 0x16c27e80730c86 0xc26880170106 0x4e03580690f46) (w 0xd7c226816f0d91 0x28e41d182e91286 0x1efc0df82791346 0x20c457897f025e)))))) (q (q (q (q (q (w 0x4c035805b802e 0x278c2608aac80d3 0xba44a189c107ae 0x5c1d180890052) (w 0x29a039c0030106 0xa2c51e80a78322 0x38e1de8a390b0e 0x250c4e089e30d51)) (q (w 0xe8c039802905d2 0x207400b808301c6 0x19043f786430ffa 0x4c03487a309fa) (w 0x83c110401380d6 0x73c00b80030056 0x7427e86410fde 0x4c0c0801300d6))) (q (q (w 0x1a603780168027 0xaec57a40138026 0x38e3d188bc80e7 0x13f432087ef00c1) (w 0x1c0c58e898a80c3 0x207c32084870fde 0xf5c05484fd0106 0x114400b82071612)) (q (w 0xc035801303de 0x5c015805a8153 0x75c065835480b7 0xbfc253801b039a) (w 0x52c313841706e6 0x11ac019865f07f2 0x1cfc3b7817108da 0x7bc21d872b0f0a)))) (q (q (q (w 0x118440e80210ffa 0x192432586190ad6 0x4c3d184fd0c86 0x2a4290800300d6) (w 0x2b5438189a081d3 0x93450382bd15ea 0x7bc03580a901d2 0x2a62288013002e)) (q (w 0x143413c81f90df5 0xe8c32182e90ffa 0x38c3d183bd09fa 0x1ac054805b01c7) (w 0x126c01240a98106 0xaf41178af515aa 0x16a012c24d0076 0x12f418f405b80d6))) (q (q (w 0x261c3cc81ef01d3 0x19043f7805b0e7e 0x1dbc03580db09fa 0xc0548013002e) (w 0x38a054c46108a2 0x16c054808300d6 0x121c267819a80b7 0x193c27e81750c82)) (q (w 0x940e7806b003a 0x20c4bf828d0006 0x2a600b824d00b6 0x183206dc01303de) (w 0x1ac09781fd003a 0x16c06d88af0152 0x15040658288803b 0x7cc0f2801704c2))))) (q (q (q (q (w 0x2a602d801303b6 0x197a026c0a30099 0x66c24982ff008e 0xfe40a588b1105e) (w 0xa94153804d03aa 0x1194054829b041e 0x5c22881ef08c6 0x190c0ef81db03ca)) (q (w 0x192c2b586490c32 0x4c00e809509fa 0x11e02d806b0316 0x18f418e83450151) (w 0x32c02582da809b 0x73c1078af107c2 0xa9c10180ac8097 0x13432f882f0262))) (q (q (w 0x77c0f2814b0fba 0x7dc1b6819b0c32 0x76c32486310dfe 0x15ac035818b008e) (w 0x13f4321881d0c96 0x16c00e8013012a 0xfec07788a6809b 0x14f42b884eb07a6)) (q (w 0x121c14d82a5054e 0x5b2051c0030a42 0x4bc0ec8177068a 0x9e406585690df6) (w 0x12c02680a30a82 0x1fbc0f9881d0336 0x7dc37f836d013e 0x17243248631008e)))) (q (q (q (w 0x7940ef86410c86 0x25427e864b0ad6 0x76c035818b003a 0x53c009c01300b6) (w 0x7402a8a58803b 0x13f4321881d1072 0x1e2023c16b0026 0x4c023823502aa)) (q (w 0x11c00a886a808f 0x11e230816f0026 0x12e10883af040d 0x6b42058365001d) (w 0xc45e83c1077e 0x1341fc814e809b 0x190c40e80790ffa 0x5ac04d80131312))) (q (q (w 0x48c4534047808e 0xefc20581ad001e 0x1efc07e404d8782 0x114413c88f912da) (w 0x2b2400b88bd1176 0x2b9202ac0470026 0x11440978703004e 0x4178831d081a)) (q (w 0xd542f185cd0b06 0xa41fc811d035a 0x5c1308071061a 0xefc3fe881d0026) (w 0x12c40d040018782 0xe5c0148703095e 0x207441c8000804f 0x2b2427e801d0c86))))))) (q (q (q (q (q (q (w 0x86c02380030026 0x7600980708003 0x7401380a71471 0x22f445d845104f2) (w 0x4c564802d0002 0x4ca000c017008e 0x74013805b88e2 0x407b8055077a)) (q (w 0x5c0098047005a 0xb9a000c0130096 0x19041d783d70fde 0x1c6c00984fd0112) (w 0x2b24044814f075e 0xc00080470026 0x217c3db80fc8003 0x1ff42868279103a))) (q (q (w 0xec12084fd0c86 0x5bc0238013002e 0x41a000c001002a 0xba4193401d8026) (w 0x4c038814f063a 0x13f4321881d003a 0x22c009802d1592 0x1c2000c0470002)) (q (w 0x9e000801302b6 0x12ac014815d0081 0xa40118896808f 0x16c18f80168047) (w 0xb4023802301ee 0x42558013004e 0xe7c1b14027802e 0x63c27180850092)))) (q (q (q (w 0x9e4080833d042e 0x143425a813902ae 0xef43fe81af0052 0x1e44c488bd0c86) (w 0x4c00b80d7072e 0x5bc00080130682 0x7e407e4047804e 0x3c40ae82e901f2)) (q (w 0x22f41de802d0002 0x190c3fe850d04f2 0x4c0238ac909fa 0x4c038802702de) (w 0x18200ec01d004f 0xa1452c804795e2 0xf04010850d10d6 0x22f440e87fd0fde))) (q (q (w 0x262403c86430c82 0x9c009801d0136 0x33c38e401d8006 0x21ac0098241030e) (w 0x13f4321881d0042 0x12e01380130482 0x1c572820b0571 0xa40cc81610222)) (q (w 0x2962003c0170026 0xc00e80070096 0x21aa003c0010026 0x29643f78013008e) (w 0xf0440e8021050a 0x22f454e86430c82 0x9c0098ac909fa 0x74001800702de))))) (q (q (q (q (w 0x4e40ab8ae4800f 0x860348006803b 0xee4013c2c10185 0x12f4014821d0d9e) (w 0x85448b404781d2 0x1ff440e804d07f6 0xc4c486410c86 0xec0098079117a)) (q (w 0x1c010804702de 0x9ba025c0170002 0x1efc0068085004e 0x5ac07b80fd0426) (w 0x1e454e82790096 0x84023803b0026 0x6d400b80070002 0x1e06680018026))) (q (q (w 0x7a006c00101c1 0xc05b83d70136 0x2372009c00101a2 0x12842dd85d7018e) (w 0x47c02c85bf0b82 0xa8c13f80d502fe 0x405780e70292 0x9340404017800e)) (q (w 0x34404f8017003f 0x5e00080130212 0x86003895113f5 0x5a41668ad90a1d) (w 0x19a423583c10c6e 0x1a5c5128a230cc6 0x2d405b800307ae 0x39c3d48149002e)))) (q (q (q (w 0x34408482a30026 0x1c00680af07f2 0x26c406040138002 0x13e43fe84070406) (w 0x5e33186610782 0xa2013c451063d 0x15e413c80b3115a 0x43c046866711e6)) (q (w 0xf5c2878087055a 0x400380b5016e 0x13659080288097 0x2dc1eb86510fde) (w 0xb3402540558002 0x341e083bf004e 0x9c285404b800e 0x121c25084a30096))) (q (q (w 0x9e00380551362 0x1e408981410bbd 0x1b409c8ae501aa 0x26f433185c10052) (w 0x34403580b5004e 0x2aa02ac001016e 0x1b3c0208b590056 0x20c1d180290332)) (q (w 0x1042398a388083 0x34424380270083 0x43c2bc40278002 0x2e404982ad016a) (w 0x32410480770056 0x514201841315b2 0x18dc27c85c9107a 0x198c330866701aa)))))) (q (q (q (q (q (w 0x52401389bd00b2 0xfe421d805501ce 0x2dc06883d704c2 0x1ea013c00d0002) (w 0x1ff44d880330b62 0x4a400588ef0cc2 0x2bc1fc802701b2 0xc1eb801304c2)) (q (w 0x1c00680b701a2 0x1ac02f400b8002 0x400581a500de 0x9e0d2800a8027) (w 0xf4084806f0015 0x9c06a8079011e 0x3642008013016a 0x2c05b80af002a))) (q (q (w 0x1ac00f400b8002 0x11b42dd81d08027 0xfec1fe83ff0cc2 0xc144c38a23144a) (w 0x35405280b707ae 0x42413f82a30026 0x1c006800301a2 0xba436440138002)) (q (w 0xf1401183a30252 0x9e44d1812f096e 0xac4bf88af00e6 0x400380830016) (w 0x2c2558040803f 0x14415b40238026 0xd5416281a7033a 0xc141e083bf0406)))) (q (q (q (w 0x364094813f0b0e 0x26c401985b10046 0x17043fe861f06c2 0x2dc4c386630cc2) (w 0x7c06a811302fe 0x39c001801304c2 0x1c00680d100d6 0xbac2e240138002)) (q (w 0x4d42e58657069a 0x50c44984f905de 0x1ac073817f02fa 0x32406a80a5053a) (w 0x42413f811b034a 0x4fc09480030016 0x1c0068013002a 0x4e009806f0002))) (q (q (w 0x4c005802f00e1 0x6ec51e889c803f 0xef451c83a1144e 0xcac06c83d701f2) (w 0x26401680b702ba 0x2c21280d7072e 0x1c00180d10026 0x8e00980710002)) (q (w 0x121c25587d301b1 0x50417b8005083e 0x279411483a90406 0x17042fe861f084a) (w 0x198c3308071006e 0x2dc1eb808f130e 0x1e40898029023a 0x344001802301aa))))) (q (q (q (q (w 0x4c05a800b0822 0x1600680070002 0x29414e855f016d 0x2d403c806f0212) (w 0x1400a813f0026 0x16000801f01aa 0x424052898300fd 0x2e0008007027e)) (q (w 0x4e002800101a5 0xba43188b730655 0x1f43ee40158cb2 0x42441d86570c1e) (w 0x4340578461004a 0x1400380130002 0x20ec00a8020803f 0x56003801308c2))) (q (q (w 0x118428682790b29 0xd9a011c013000e 0x135c37f80bf068a 0x18dc318856b0812) (w 0x195c32c865b0c1e 0x42401d82bd0046 0xfe4230810d002a 0x7cc045830d015e)) (q (w 0x7c05a8243005a 0x4c003809b01ce 0x6a200ac0050002 0x1c400fc02503ea) (w 0x14000810d002a 0x4240528018802b 0x1c0098015015e 0x30c1dc40198002)))) (q (q (q (w 0x1b3c38182c1043a 0x8a012c0050052 0x105448986150ffa 0x50401284870986) (w 0x434014813915ca 0x400c80af07f2 0x121c0124023800a 0x35401180e70c26)) (q (w 0x2bc230810d002a 0x1c00980010032 0x1f7c2014019800a 0x102c449860b0036) (w 0xefc1428355001e 0xfe44388a4f0782 0x6406c84890c26 0x118400a80d5015e))) (q (q (w 0x1c0068003016e 0x8e0098001000a 0x18840a0819f1679 0x8c32b86590086) (w 0x1e4014811d0272 0x122430980e700d6 0x354057801901b2 0x4002801508c2)) (q (w 0x104400ac0070026 0x4c23080068033 0x54027805c8047 0x2f403183da804b) (w 0x3451588b70176 0x35405280070026 0xc0688023004a 0xa2012c0010212)))))))) (q (q (q (q (q (q (w 0x760128015003a 0x195c2e08881016d 0x35403580b51076 0x4c00380010136) (w 0x7402380010212 0x2da00ec005002a 0x20ec32887ef0d2e 0x42406880030546)) (q (w 0x9600980070002 0x2dc1eb80530099 0x94068801d01ce 0x1c0008003061a) (w 0x52013c00d0026 0x74013809d0b86 0x3d4025402b800a 0x12641de82851082))) (q (q (w 0x1b3442788f3090e 0x2dc1eb81ab0226 0x344230801d01ce 0xc01380c9004a) (w 0x4c003802b01aa 0x225c01440258002 0x9342db8009060e 0x2600a84bd11a6)) (q (w 0x90c11280310ae1 0xdb406a8009016a 0x18c42b586ff140a 0x9fc37b86590cb6) (w 0x74073843b1076 0x424012852108c2 0x1c00080130032 0x9425e801d007e)))) (q (q (q (w 0x65c004c005002a 0x30a013c015004a 0x115c2248275043a 0x37413c82c1097a) (w 0xa6c00482bd02fe 0x9400e80e7004e 0x4c00a8001000a 0xc1c04e402b800e)) (q (w 0x244c0158a0f1686 0x740128009004e 0x362004c015000a 0xb9200ec0090002) (w 0xa14143861f01e6 0x231c31682ab055a 0x39c0f98b0f00ae 0x7400980d10afe))) (q (q (w 0x40028007001a 0x44401440258012 0xc012824b00d6 0x5c5a44025802a) (w 0x4fc089809110a6 0x9406a80d10afe 0x1c006801d0006 0x2400080230026)) (q (w 0x59407e4017800a 0x19418387ab0842 0x87c26d80e50326 0x9e4142803b0052) (w 0x21c452781090782 0x123c24684871076 0xc00e8017002a 0x4004800d000e))))) (q (q (q (q (w 0xb32012c013000a 0x1bfc28780bf068a 0x90c0b480b103e6 0x22bc0ac80b501ce) (w 0x123c24681090016 0x15ac32c8631016e 0x27bc097869b0cb6 0x3401286570c1e)) (q (w 0x740118013000e 0x5c00a80010006 0xf644ad40278012 0x44170850f15a2) (w 0x123c246813f0182 0x1c01180030d36 0x4009801d001a 0xa2c08140118012))) (q (q (w 0x1e4022402b8df6 0x314143802b016a 0x4c006803b0072 0x5c00480070002) (w 0xa4215843c8057 0xac008813501ce 0xec06a80a30406 0x4bc091802704c2)) (q (w 0x18842dc856b13de 0x194432d860f09f2 0x2dc01286570cb2 0x542468487027e) (w 0x3400c80170002 0x4c00e80070012 0x4bc37d80708023 0x66003801d13de)))) (q (q (q (w 0x229c1d482f90035 0x25c00c860b1092 0xd5406a84db07b2 0x9e4142803b058a) (w 0x293c08483c1077e 0x123409f883b10e2 0x4405b80c9091e 0x5c0008003001a)) (q (w 0x7400280070012 0x22bc03840198026 0xea2012c0090016 0x6c0d883d50622) (w 0xbac012803b01aa 0x27bc34d812f0246 0x195c30785fd09f2 0x4406480b70032))) (q (q (w 0xc247848d027e 0x2400b800d0002 0x4c0038023003a 0x39c0ac800a8023) (w 0x2400881090dee 0x1c0008017002a 0x1a6a00cc0230026 0x183c30f828505c2)) (q (w 0x7cc317862d118e 0x8041308011113e 0xf0401d80d50406 0x4c00e800d077e) (w 0x400180070046 0x122006c0170012 0x5ec13c8319038e 0xcf40c1807500ce)))))) (q (q (q (q (w 0x2dbc096841d031e 0x39c21581570272 0x6cc1de8029001a 0x2400080190022) (w 0xf52002c015000a 0x28406f81370b32 0x16e44f78b0f03e2 0x1964328860f0c62)) (q (w 0x80400285870cae 0xc3405b8011027e 0xc00c803b01aa 0x1c00e80130046) (w 0x1600b80010012 0x3e0908b0f001d 0x68c31783c1077e 0x41427c8a1f1126))) (q (q (w 0x4c008813f000a 0x8c0018007003a 0xd2002c0090002 0x18842e381690536) (w 0xbac3fb81850312 0x19c32c86510cb6 0x20ec01080b501ce 0x4400f86f704fe)) (q (w 0x1409f80c9016e 0x400180090212 0x1c0118015003a 0x2400580170026) (w 0x1400681c88017 0x3a005c0010016 0x13e444981a30c5e 0xf041df800b020a)))) (q (w 0x740098011027e 0x400180070046 0xc5443740038012 0x1406480030aca) (w 0x8c009813f0022 0x48001000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z421 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2476097 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1231 57),(R u57 Z2499 57),Z3733⟩,⟨(R u106 Z460 106),Z1490,(R Z2802 u114 114),(R Z3919 u107 107)⟩,⟨(R u71 Z726 71),Z1763,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4013⟩,⟨Z1003,(R u71 Z2000 71),Z3386,(R Z4139 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1339,(R (R Z2646 u113 113) u123 123),Z3806⟩,⟨Z532,(R u32 Z1537 32),Z2823,Z3942⟩,⟨(R u1 Z798 1),Z1838,Z3211,Z4036⟩,⟨(R u6 Z1060 6),(R u106 Z2161 106),Z3506,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z274 70),Z1385,(R Z2722 u61 61),Z3858⟩,⟨(R Z602 u5 5),Z1576,Z2845,Z3968⟩,⟨Z898,(R u6 Z1912 6),Z3292,Z4074⟩,⟨(R u70 Z1102 70),Z2339,Z3575,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1428,(R u50 Z2764 50),Z3882⟩,⟨(R u70 Z679 70),(R u1 Z1647 1),(R (R Z2885 u52 52) u64 64),Z3987⟩,⟨Z939,(R u70 Z1951 70),Z3327,Z4109⟩,⟨(R u71 Z1152 71),Z2401,Z3633,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1237 u26 26),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩,⟨Z477,(R Z1506 u26 26),Z2807,Z3927⟩,⟨(R u71 Z732 71),(R (R Z1794 u97 97) u107 107),Z3178,Z4018⟩,⟨Z1022,Z2011,Z3441,Z4156⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1347 u59 59),Z2682,Z3825⟩,⟨Z565,(R u32 Z1541 32),Z2832,Z3946⟩,⟨(R u65 Z824 65),(R Z1850 u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4043⟩,⟨(R u6 Z1071 6),(R (R Z2196 u41 41) u59 59),Z3512,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1395,(R (R Z2748 u113 113) u125 125),Z3862⟩,⟨(R u6 Z642 6),(R Z1582 u96 96),Z2850,Z3972⟩,⟨Z905,(R u6 Z1921 6),(R u112 Z3298 112),(R Z4080 u107 107)⟩,⟨(R u7 Z1116 7),(R u112 (R u106 Z2368 106) 112),Z3591,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1452 u61 61),Z2768,Z3886⟩,⟨(R u7 Z691 7),Z1693,Z2897,(R Z3996 u107 107)⟩,⟨Z949,(R u7 Z1965 7),Z3335,(R (R Z4123 u107 107) u109 109)⟩,⟨Z1163,(R u112 Z2464 112),Z3644,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2594,Z3780⟩,⟨Z486,Z1516,Z2811,Z3931⟩,⟨(R u32 Z751 32),(R u44 Z1801 44),(R (R Z3183 u58 58) u61 61),Z4026⟩,⟨Z1039,(R u112 Z2042 112),Z3469,Z4160⟩⟩,⟨⟨Z190,(R (R Z1372 u89 89) u123 123),Z2692,Z3829⟩,⟨(R Z579 u108 108),Z1549,Z2836,Z3952⟩,⟨(R u50 Z849 50),Z1866,Z3247,Z4047⟩,⟨(R u70 Z1086 70),(R u44 Z2243 44),Z3524,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1409,Z2753,Z3873⟩,⟨(R u70 Z661 70),(R u32 Z1589 32),Z2859,Z3977⟩,⟨Z919,(R u70 Z1935 70),(R u112 Z3307 112),Z4086⟩,⟨(R u7 Z1124 7),(R u106 Z2374 106),Z3613,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1477 u89 89) u125 125),Z2782,Z3904⟩,⟨(R u7 Z704 7),(R Z1715 u42 42),Z2909,Z4005⟩,⟨(R Z974 u52 52),(R u7 Z1976 7),Z3373,(R Z4129 u107 107)⟩,⟨(R u32 Z1178 32),(R u112 (R Z2483 u108 108) 112),Z3670,(R u32 Z1178 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u90 Z1321 90) u122 122),(R (R Z2641 u113 113) u123 123),Z3789⟩,⟨Z506,(R Z1531 u96 96),Z2815,Z3935⟩,⟨(R u112 Z778 112),Z1829,(R (R Z3205 u122 122) u125 125),Z4030⟩,⟨Z1048,Z2060,Z3491,Z4164⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1381 32),(R Z2699 u114 114),Z3835⟩,⟨Z593,Z1571,Z2840,(R Z3960 u107 107)⟩,⟨(R u90 Z873 90),Z1881,(R (R Z3260 u123 123) u125 125),(R Z4068 u109 109)⟩,⟨(R u70 Z1095 70),(R (R Z2301 u41 41) u61 61),Z3559,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z303 71),(R u90 Z1416 90),(R u50 Z2758 50),Z3877⟩,⟨(R u70 Z670 70),(R (R u32 Z1610 32) u64 64),(R (R Z2881 u52 52) u64 64),Z3981⟩,⟨Z929,(R u70 Z1944 70),Z3319,(R Z4103 u107 107)⟩,⟨(R u71 Z1139 71),Z2395,Z3617,(R u71 Z1139 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1481,Z2793,Z3910⟩,⟨(R u71 Z717 71),Z1748,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4009⟩,⟨Z998,(R u71 Z1993 71),Z3380,(R Z4135 u109 109)⟩,⟨Z1202,(R u57 (R u50 Z2490 50) 57),Z3716,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1232 57),(R u57 Z2502 57),Z3735⟩,⟨(R u106 (R u90 Z463 90) 106),Z1491,(R Z2804 u114 114),(R Z3920 u107 107)⟩,⟨(R u71 Z727 71),Z1768,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4014⟩,⟨Z1004,(R u71 Z2002 71),Z3388,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1344 u59 59),Z2678,Z3820⟩,⟨(R u44 Z534 44),(R u32 Z1538 32),Z2824,Z3943⟩,⟨(R u1 Z800 1),Z1841,Z3231,(R Z4038 u107 107)⟩,⟨(R u6 Z1063 6),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3508,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1392 32),(R Z2725 u61 61),Z3859⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1578,Z2846,Z3969⟩,⟨Z900,(R u6 Z1914 6),(R u112 Z3293 112),Z4075⟩,⟨(R u70 Z1103 70),(R (R Z2351 u42 42) u48 48),Z3577,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1440,(R u50 Z2765 50),Z3883⟩,⟨Z682,(R u1 Z1650 1),Z2887,Z3988⟩,⟨Z942,Z1952,Z3328,Z4110⟩,⟨(R u71 Z1153 71),(R u112 Z2416 112),Z3635,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u90 Z1306 90),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3775⟩,⟨Z478,(R u90 Z1512 90),Z2808,Z3928⟩,⟨Z739,(R (R Z1798 u97 97) u107 107),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4020⟩,⟨(R Z1025 u5 5),Z2017,Z3443,Z4157⟩⟩,⟨⟨Z187,Z1365,Z2683,Z3826⟩,⟨(R Z575 u108 108),(R u32 Z1543 32),Z2833,Z3949⟩,⟨(R u65 Z830 65),(R Z1851 u108 108),(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨(R u6 Z1073 6),(R u44 Z2231 44),Z3517,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 Z285 7),(R u90 Z1403 90),(R Z2750 u125 125),Z3864⟩,⟨(R u6 Z647 6),(R Z1583 u96 96),Z2855,Z3973⟩,⟨Z907,(R u6 Z1923 6),Z3301,(R Z4081 u109 109)⟩,⟨(R u7 Z1118 7),(R u112 Z2369 112),Z3593,(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1453 u61 61),(R u50 Z2770 50),Z3896⟩,⟨(R u7 Z694 7),(R u50 Z1696 50),Z2899,(R Z3998 u109 109)⟩,⟨Z951,(R u7 Z1967 7),Z3339,(R Z4126 u107 107)⟩,⟨(R u32 Z1168 32),(R u112 Z2476 112),Z3651,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨Z487,Z1517,Z2812,Z3932⟩,⟨(R Z761 u48 48),(R u44 Z1804 44),(R (R Z3184 u58 58) u64 64),Z4027⟩,⟨Z1041,Z2043,Z3470,Z4161⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1374 u89 89) u123 123),Z2693,Z3830⟩,⟨Z580,Z1550,Z2837,Z3955⟩,⟨(R u50 Z852 50),Z1869,Z3257,Z4063⟩,⟨(R u70 Z1089 70),Z2278,Z3550,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1410,(R u50 Z2754 50),Z3874⟩,⟨(R u70 Z664 70),(R u32 Z1601 32),Z2862,Z3978⟩,⟨Z921,(R u70 Z1938 70),(R Z3312 u96 96),Z4087⟩,⟨(R u7 Z1127 7),Z2382,Z3614,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1478 u125 125),Z2783,Z3905⟩,⟨(R u7 Z706 7),(R u106 Z1730 106),Z2910,Z4006⟩,⟨(R Z975 u52 52),(R u7 Z1977 7),Z3375,(R Z4130 u107 107)⟩,⟨(R u32 Z1181 32),(R u112 (R Z2484 u108 108) 112),Z3689,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1322,(R (R Z2642 u113 113) u123 123),Z3791⟩,⟨(R (R Z522 u73 73) u107 107),Z1534,Z2817,Z3936⟩,⟨(R Z786 u96 96),Z1831,(R (R Z3206 u122 122) u125 125),Z4031⟩,⟨(R Z1051 u69 69),(R u106 (R u105 Z2148 105) 106),Z3495,Z4165⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1382 32),Z2700,Z3837⟩,⟨Z596,Z1572,Z2841,(R Z3961 u109 109)⟩,⟨(R u90 Z876 90),(R (R (R Z1900 u69 69) u97 97) u109 109),(R Z3262 u123 123),Z4071⟩,⟨(R u70 Z1097 70),(R (R Z2302 u41 41) u61 61),Z3560,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z308 71),(R u90 Z1417 90),(R u50 Z2760 50),Z3879⟩,⟨(R u70 Z673 70),(R (R u32 Z1612 32) u64 64),(R Z2882 u52 52),Z3982⟩,⟨Z933,(R u70 Z1946 70),Z3320,(R Z4104 u109 109)⟩,⟨(R u71 Z1144 71),Z2396,Z3619,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z385 1),(R u32 Z1483 32),Z2794,Z3911⟩,⟨(R u71 Z720 71),Z1754,Z3052,Z4010⟩,⟨Z1000,(R u71 Z1994 71),Z3382,(R Z4136 u109 109)⟩,⟨(R Z1210 u96 96),(R u57 (R u50 Z2493 50) 57),Z3718,(R Z1210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1234 57),(R u57 Z2503 57),Z3746⟩,⟨(R u106 (R u90 Z466 90) 106),(R u32 Z1496 32),(R Z2805 u114 114),(R Z3921 u109 109)⟩,⟨(R u71 Z729 71),Z1769,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4015⟩,⟨Z1013,(R u71 Z2003 71),Z3390,Z4154⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1345 u59 59),Z2679,Z3823⟩,⟨Z548,(R u32 Z1539 32),Z2829,Z3944⟩,⟨(R u1 Z804 1),(R Z1847 u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4039 u109 109)⟩,⟨(R u6 Z1065 6),(R u44 Z2175 44),Z3509,(R u6 Z1065 6)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1393 32),Z2730,Z3860⟩,⟨Z633,Z1579,Z2847,Z3970⟩,⟨Z902,(R u6 Z1918 6),Z3295,Z4076⟩,⟨Z1110,(R u112 (R u106 Z2366 106) 112),Z3579,Z1110⟩⟩,⟨⟨(R u71 Z313 71),(R Z1450 u61 61),(R u50 Z2766 50),Z3884⟩,⟨Z686,(R u1 Z1653 1),Z2890,Z3992⟩,⟨Z945,Z1958,Z3331,Z4111⟩,⟨(R u71 Z1155 71),(R u112 Z2418 112),Z3639,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z35,(R u90 Z1307 90),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3776⟩,⟨Z481,(R u90 Z1513 90),Z2809,Z3929⟩,⟨(R u32 Z742 32),Z1799,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4022 u107 107)⟩,⟨(R Z1027 u5 5),Z2023,Z3465,Z4158⟩⟩,⟨⟨Z188,(R (R Z1370 u89 89) u123 123),Z2690,Z3827⟩,⟨(R Z577 u108 108),(R u32 Z1544 32),Z2834,Z3950⟩,⟨(R (R Z840 u89 89) u113 113),Z1852,(R (R Z3237 u59 59) u61 61),Z4045⟩,⟨(R u6 Z1074 6),(R u44 Z2232 44),Z3519,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z286 7),(R u90 Z1404 90),(R (R Z2751 u113 113) u125 125),Z3866⟩,⟨(R u6 Z648 6),(R Z1584 u96 96),Z2856,Z3974⟩,⟨Z913,(R u6 Z1924 6),(R u112 Z3302 112),Z4084⟩,⟨(R u7 Z1120 7),(R u112 Z2371 112),Z3596,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1468,(R u50 Z2771 50),Z3898⟩,⟨(R u7 Z695 7),(R u50 Z1699 50),Z2906,Z4003⟩,⟨Z952,(R u7 Z1968 7),Z3341,(R Z4127 u107 107)⟩,⟨(R u32 Z1172 32),(R u112 Z2477 112),Z3661,(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨Z490,(R u90 Z1525 90),Z2813,Z3933⟩,⟨(R u112 Z769 112),(R u44 Z1810 44),Z3199,Z4028⟩,⟨Z1043,(R u112 Z2048 112),Z3471,Z4162⟩⟩,⟨⟨(R u6 Z256 6),Z1375,(R Z2695 u114 114),Z3832⟩,⟨Z587,Z1552,Z2838,Z3956⟩,⟨(R u50 Z858 50),(R Z1874 u5 5),(R (R Z3258 u123 123) u125 125),Z4065⟩,⟨(R u70 Z1091 70),(R (R Z2297 u41 41) u61 61),Z3553,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1411,Z2755,Z3875⟩,⟨(R u70 Z667 70),(R u32 Z1608 32),Z2863,Z3979⟩,⟨Z926,(R u70 Z1940 70),Z3317,Z4088⟩,⟨(R u7 Z1129 7),Z2393,Z3615,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1479 u89 89) u125 125),Z2787,Z3906⟩,⟨Z709,(R (R Z1742 u97 97) u114 114),Z2911,Z4007⟩,⟨(R Z976 u52 52),(R u7 Z1978 7),Z3376,(R Z4131 u107 107)⟩,⟨Z1186,(R u112 (R Z2486 u108 108) 112),Z3690,Z1186⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1330,(R (R Z2644 u113 113) u123 123),Z3801⟩,⟨(R (R Z526 u73 73) u107 107),(R u32 Z1535 32),Z2820,Z3937⟩,⟨Z792,Z1832,(R (R Z3207 u122 122) u125 125),Z4033⟩,⟨(R Z1053 u69 69),(R u106 (R u105 Z2150 105) 106),Z3500,Z4166⟩⟩,⟨⟨(R u70 Z272 70),Z1383,Z2712,Z3839⟩,⟨Z599,Z1573,Z2843,(R Z3962 u109 109)⟩,⟨(R u90 Z882 90),(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R Z3263 u123 123) u125 125),Z4072⟩,⟨(R u70 Z1099 70),Z2329,Z3572,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1421,Z2761,Z3880⟩,⟨(R u70 Z674 70),(R (R u32 Z1613 32) u64 64),(R Z2883 u64 64),Z3985⟩,⟨Z935,(R u70 Z1947 70),Z3321,Z4107⟩,⟨(R u71 Z1148 71),Z2398,Z3620,(R u71 Z1148 71)⟩⟩,⟨⟨Z421,(R u32 Z1484 32),(R Z2800 u114 114),Z3912⟩,⟨(R u71 Z721 71),Z1758,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4011⟩,⟨Z1001,(R u71 Z1997 71),Z3384,(R Z4137 u109 109)⟩,⟨(R Z1213 u96 96),(R u57 (R u50 Z2496 50) 57),Z3719,(R Z1213 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1235 57),(R u57 Z2506 57),Z3756⟩,⟨Z474,(R u32 Z1497 32),Z2806,(R Z3922 u109 109)⟩,⟨(R u71 Z730 71),Z1778,Z3158,Z4017⟩,⟨Z1019,(R u71 Z2004 71),Z3434,Z4155⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1346 u59 59),Z2681,Z3824⟩,⟨Z554,(R u32 Z1540 32),Z2830,Z3945⟩,⟨(R u65 Z821 65),(R Z1849 u108 108),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4042⟩,⟨(R u6 Z1067 6),(R u44 Z2179 44),Z3510,(R u6 Z1067 6)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1394 32),(R (R Z2747 u113 113) u125 125),Z3861⟩,⟨(R u6 Z635 6),(R Z1581 u96 96),Z2849,Z3971⟩,⟨Z903,(R u6 Z1920 6),(R u112 Z3296 112),Z4078⟩,⟨(R u7 Z1113 7),(R u112 (R u106 Z2367 106) 112),Z3589,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1451 u61 61),Z2767,Z3885⟩,⟨(R u7 Z688 7),(R Z1661 u41 41),Z2891,(R Z3995 u107 107)⟩,⟨Z947,(R u7 Z1962 7),Z3333,Z4112⟩,⟨(R u71 Z1156 71),(R (R Z2434 u107 107) u109 109),Z3641,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u90 Z1312 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨Z484,(R u90 Z1514 90),Z2810,Z3930⟩,⟨(R u32 Z745 32),Z1800,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4023 u109 109)⟩,⟨Z1035,(R Z2033 u48 48),Z3467,Z4159⟩⟩,⟨⟨Z189,(R (R Z1371 u89 89) u123 123),Z2691,Z3828⟩,⟨(R Z578 u108 108),Z1547,Z2835,Z3951⟩,⟨Z845,Z1860,Z3245,Z4046⟩,⟨(R u6 Z1077 6),(R u44 Z2233 44),Z3521,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 Z287 7),(R u90 Z1405 90),(R (R Z2752 u113 113) u125 125),Z3868⟩,⟨(R u6 Z653 6),(R Z1585 u96 96),Z2857,Z3976⟩,⟨Z916,(R u6 Z1925 6),(R u112 Z3304 112),Z4085⟩,⟨(R u7 Z1122 7),(R u106 Z2372 106),Z3602,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1476 u89 89) u125 125),Z2781,Z3902⟩,⟨(R u7 Z700 7),(R u50 Z1705 50),Z2908,Z4004⟩,⟨(R Z973 u52 52),(R u7 Z1971 7),Z3372,(R Z4128 u107 107)⟩,⟨Z1176,(R u112 (R Z2482 u108 108) 112),Z3663,Z1176⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨Z493,(R u90 Z1526 90),Z2814,Z3934⟩,⟨(R u112 Z772 112),Z1812,Z3200,Z4029⟩,⟨Z1045,(R u112 Z2054 112),Z3472,Z4163⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1380 32),(R Z2696 u114 114),Z3833⟩,⟨Z590,Z1553,Z2839,(R Z3959 u107 107)⟩,⟨(R Z866 u26 26),(R Z1875 u5 5),(R (R Z3259 u123 123) u125 125),(R Z4067 u107 107)⟩,⟨(R u70 Z1093 70),(R (R Z2299 u41 41) u61 61),Z3557,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1415 90),Z2757,Z3876⟩,⟨(R u70 Z668 70),(R (R u32 Z1609 32) u64 64),(R (R Z2880 u52 52) u64 64),Z3980⟩,⟨Z928,(R u70 Z1941 70),Z3318,Z4089⟩,⟨(R u7 Z1130 7),Z2394,Z3616,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1480 u89 89) u125 125),Z2788,Z3909⟩,⟨(R u71 Z714 71),Z1746,(R u57 Z2927 57),Z4008⟩,⟨(R Z977 u52 52),(R u71 Z1991 71),Z3378,(R Z4134 u109 109)⟩,⟨Z1196,(R u112 (R Z2487 u108 108) 112),Z3696,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1336,(R Z2645 u123 123),Z3803⟩,⟨Z527,(R u32 Z1536 32),Z2821,Z3938⟩,⟨(R u1 Z795 1),Z1837,(R (R Z3209 u122 122) u125 125),Z4034⟩,⟨(R Z1054 u69 69),(R u106 (R u105 Z2152 105) 106),Z3501,Z4167⟩⟩,⟨⟨(R u70 Z273 70),Z1384,(R Z2721 u61 61),Z3854⟩,⟨(R Z601 u5 5),Z1575,Z2844,Z3967⟩,⟨(R Z894 u114 114),Z1905,Z3291,Z4073⟩,⟨(R u70 Z1100 70),Z2337,Z3574,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1426 u96 96),Z2762,Z3881⟩,⟨(R u70 Z676 70),(R u1 Z1644 1),(R (R Z2884 u52 52) u64 64),Z3986⟩,⟨Z937,(R u70 Z1950 70),Z3323,Z4108⟩,⟨(R u71 Z1150 71),Z2399,Z3625,(R u71 Z1150 71)⟩⟩,⟨⟨(R u90 Z459 90),(R u32 Z1485 32),(R Z2801 u114 114),Z3916⟩,⟨(R u71 Z723 71),Z1760,Z3096,Z4012⟩,⟨Z1002,(R u71 Z1999 71),Z3385,(R Z4138 u109 109)⟩,⟨(R u57 Z1229 57),(R u57 (R u50 Z2497 50) 57),Z3722,(R u57 Z1229 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
