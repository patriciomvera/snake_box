import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2457609 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080021511) (lf 286739) (lf 286739)) (lf 1384489) (lf 7315497035) (lf 141303956185305)) (node (node (lf 1695879) (lf 98967321215016) (lf 1695879) (lf 1695879)) (lf 3691421747) (lf 2801734) (lf 3244303)) (node (node (lf 31338296188951) (lf 126458467762266) (lf 31338296188951) (lf 31338296188951)) (lf 855787295844155546) (lf 123710025195727) (lf 3277119)) (node (lf 12819095703) (lf 4899512387) (lf 61030211084331) (lf 3359091))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (lf 10994520702001000833058) (lf 15906611405) (lf 208915598770268)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 33538930286613) (lf 1117012018828214424) (lf 3522841)) (node (lf 972865490711134344) (lf 106115557138605) (lf 123709890961569) (lf 3342673)) (node (lf 8264866511433774596240) (lf 4899528771) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 12483436602) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 16040714439) (lf 17249050873)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 51133398294605) (lf 3506473)) (node (lf 4093878299) (lf 11732412989545260630046) (lf 7315677221) (lf 3490139)) (node (lf 29140078370853) (lf 44535120453641) (lf 7449927727) (lf 11275378728))) (node (node (node (lf 1679533) (lf 2031761) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 8265082710607389065360) (lf 3326211)) (node (node (lf 30238650343447) (lf 2031808) (lf 30238650343447) (lf 30238650343447)) (lf 1405154423445291032) (lf 139103322218715) (lf 3408183)) (node (lf 14832607389) (lf 869299194305052832) (lf 1071984270166769830) (lf 3359079)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 17248919785) (lf 15033475168)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 10920724715757726105608) (lf 6241755205) (lf 16712007896)) (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 123709622493385) (lf 3178773)) (node (node (lf 10330320810210796666888) (lf 126458870415456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 123160269275294) (lf 3375433)) (node (lf 1318945) (lf 5167980613) (lf 61030076801099) (lf 3506547))) (node (node (node (lf 1613957) (lf 2031751) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 5436465223) (lf 17249050861)) (node (node (lf 3422773267) (lf 128654940913716) (lf 3422773267) (lf 3422773267)) (lf 11363464594523139899412) (lf 190221686366234) (lf 3277083)) (node (lf 50031738740763) (lf 139101174472861) (lf 8302034753247350751392) (lf 3473749)) (node (lf 6644080675) (lf 6912794691) (lf 15906726093) (lf 3441023))) (node (node (node (lf 368657) (lf 13422960712) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 53331750412361) (lf 17249050817)) (node (node (lf 99516071190675) (lf 119859250413626) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835849238) (lf 53332555767885) (lf 3244331)) (node (lf 6241394717) (lf 106115691372719) (lf 195719646969892) (lf 3318163)) (node (lf 95119098552483) (lf 1477224663142154248) (lf 16040943791) (lf 12214902838))) (node (node (node (lf 647185) (lf 98966247473176) (lf 647185) (lf 647185)) (lf 16040452263) (lf 186922681532436) (lf 3482023)) (node (node (lf 3691241495) (lf 123158724870216) (lf 3691241495) (lf 3691241495)) (lf 34638710399003) (lf 121510733455517) (lf 3522871)) (node (lf 2214846487) (lf 1153027620231053472) (lf 15638257865) (lf 3506535)) (node (lf 100616656707747) (lf 58829979639883) (lf 17248919729) (lf 15704563818)))) (node (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 13758980293) (lf 2072795)) (node (node (lf 401425) (lf 126455112319016) (lf 401425) (lf 401425)) (lf 3959840787) (lf 119311307448473) (lf 3162391)) (node (node (lf 10330428900450345582600) (lf 128658296356966) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570810909) (lf 193520556802080) (lf 3490121)) (node (lf 10625756950164884652048) (lf 117111478853827) (lf 13355938164155175485482) (lf 3187075))) (node (node (node (lf 581639) (lf 10201735192) (lf 581639) (lf 581639)) (lf 7315234859) (lf 7449731143) (lf 16980353213)) (node (node (lf 84672462880915) (lf 12886392886) (lf 84672462880915) (lf 84672462880915)) (lf 12617949332) (lf 14967087323) (lf 3244321)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 9445746396616225063072) (lf 3408215)) (node (lf 11208532131) (lf 127007083520195) (lf 1135037413930401964) (lf 57349))) (node (node (node (lf 9887797121271134814212) (lf 14630920282) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 114912858317001) (lf 141303956119745)) (node (node (lf 117108525703317) (lf 16644522042) (lf 117108525703317) (lf 117108525703317)) (lf 12752183446) (lf 68725987057693) (lf 3211569)) (node (lf 10805813403) (lf 864796144299262110) (lf 61029808365639) (lf 3490145)) (node (lf 774711505958748292) (lf 119311039013061) (lf 1076488969238724782) (lf 1572997))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 26941189365801) (lf 119311307415701) (lf 3178765)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 34638576050203) (lf 139103322218701) (lf 3391803)) (node (lf 4228112407) (lf 5033746499) (lf 128108608430249) (lf 3441003)) (node (lf 127005875314855) (lf 120410416455883) (lf 1153052362330144976) (lf 16912523388)))) (node (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 14832771277) (lf 1794235)) (node (node (lf 1450129) (lf 100067638165556) (lf 1450129) (lf 1450129)) (lf 33538661834789) (lf 136904298930329) (lf 3375385)) (node (node (lf 119307817394325) (lf 138554169589866) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187757) (lf 141302345490649) (lf 3260747)) (node (lf 106113677893785) (lf 954873085387358340) (lf 8389501035) (lf 3416479))) (node (node (node (lf 1630343) (lf 12080783412) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 16040730831) (lf 3129454)) (node (node (lf 46732801122323) (lf 123157516910646) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 53332555817045) (lf 3375401)) (node (lf 981871590655615122) (lf 4228341807) (lf 811043) (lf 3539287)) (node (lf 1351717) (lf 1035937878814244998) (lf 61030076833839) (lf 1089553))) (node (node (node (lf 1286277) (lf 15436226662) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 123709085556937) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 14631305306) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813353) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 12684894365) (lf 141300197744829) (lf 13208364209366475784230) (lf 3424613)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 16040927441) (lf 14228168788))) (node (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 120960776315028) (lf 3293453)) (node (node (lf 1253401) (lf 128657088397396) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 8265136760400524181660) (lf 3522875)) (node (lf 12819112095) (lf 13624713411) (lf 136904835670185) (lf 3285391)) (node (lf 127005875364007) (lf 120410416439491) (lf 1153052362061512880) (lf 10200743943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080701492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 5436448837) (lf 140754200363224)) (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 2801686) (lf 3260687)) (node (node (lf 31337759301641) (lf 128657491050586) (lf 31337759301641) (lf 31337759301641)) (lf 1548349) (lf 123710025195679) (lf 3350935)) (node (lf 14966579351) (lf 46734412128323) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 1122437) (lf 15704342535) (lf 1122437) (lf 1122437)) (lf 10994736874783114616866) (lf 8707854109071898132676) (lf 208915598770236)) (node (node (lf 3422724115) (lf 119858847760436) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782372) (lf 1117015867454455960) (lf 3162395)) (node (lf 972865490711117960) (lf 106115557138589) (lf 123709890896033) (lf 3375445)) (node (lf 8265006124671624773776) (lf 5302198343) (lf 8389501005) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 1572881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 16040845519) (lf 141304224751841)) (node (node (lf 83417800140907063963435012) (lf 12886425658) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437260579666835947558) (lf 68725718605909) (lf 3522857)) (node (lf 6241361947) (lf 106115691405495) (lf 7315431461) (lf 3539291)) (node (lf 3020234789) (lf 1477224663142154308) (lf 13503516619794991923246) (lf 12080021509))) (node (node (node (lf 918828892453732484) (lf 16912449553) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 1744981) (lf 3350935)) (node (node (lf 2080579607) (lf 16913006716) (lf 2080579607) (lf 2080579607)) (lf 1405154423445192728) (lf 123709890977949) (lf 3424567)) (node (lf 8117414157133615939732) (lf 1153027620231151792) (lf 127558852591782) (lf 3408231)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 15906709713) (lf 15435874309)))) (node (node (node (node (lf 1204359) (lf 1572871) (lf 1204359) (lf 1204359)) (lf 10920724719606218145800) (lf 7315497029) (lf 140754200363224)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 136904298930389) (lf 3195157)) (node (node (lf 10330428900450345598996) (lf 128657893703776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570860077) (lf 122610177917086) (lf 3408201)) (node (lf 53328528793625) (lf 5704851525) (lf 13355938164705535475786) (lf 3539315))) (node (node (node (lf 73735) (lf 16912449543) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 7449747535) (lf 17249050845)) (node (node (lf 10134659219) (lf 16644472884) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 1558296054712582170) (lf 3522847)) (node (lf 50031738707987) (lf 139100905971885) (lf 9445746397716005191840) (lf 3490133)) (node (lf 2886000675) (lf 6912860231) (lf 15906726061) (lf 3473791))) (node (node (node (lf 630801) (lf 14227767313) (lf 630801) (lf 630801)) (lf 1433647) (lf 53331750395977) (lf 141304224555201)) (node (node (lf 99516339626131) (lf 123157785346106) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3309867)) (node (lf 4093878293) (lf 106115691372703) (lf 1603340847549022244) (lf 3375457)) (node (lf 99517145063587) (lf 1477224663142137864) (lf 16040911055) (lf 12482723845))) (node (node (node (lf 253959) (lf 100065759117336) (lf 253959) (lf 253959)) (lf 16040583343) (lf 1531274456545656852) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 126457259802696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064487963) (lf 123709890928845) (lf 3178809)) (node (lf 4228128799) (lf 1153027620096835744) (lf 15638257833) (lf 3539303)) (node (lf 127004935774371) (lf 58829979607107) (lf 15906513073) (lf 2031621)))) (node (node (node (node (lf 1597587) (lf 14227767303) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 14832738507) (lf 2072763)) (node (node (lf 663569) (lf 128654135607336) (lf 663569) (lf 663569)) (lf 1482805) (lf 136903762026649) (lf 3211543)) (node (node (lf 88520954929301) (lf 16644882534) (lf 88520954929301) (lf 88520954929301)) (lf 11658617006051033448476) (lf 1585320401323032608) (lf 3162443)) (node (lf 106113677910169) (lf 117111747289283) (lf 16040960235) (lf 3219847))) (node (node (node (lf 1122439) (lf 11274616849) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 14027448523) (lf 141304224653533)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 12148048020) (lf 14967070875) (lf 3277089)) (node (lf 120407194837147) (lf 9298010295745849426076) (lf 843875) (lf 3424599)) (node (lf 11476967587) (lf 127007486189767) (lf 1957999) (lf 1105925))) (node (node (node (lf 1286289) (lf 15033171985) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 14027448525) (lf 17248821441)) (node (node (lf 117110136316053) (lf 138550948364346) (lf 117110136316053) (lf 117110136316053)) (lf 12282282134) (lf 68725718556749) (lf 3375413)) (node (lf 10537361557) (lf 860289795624386718) (lf 1612349146651181126) (lf 3514795)) (node (lf 810740302977712260) (lf 128107132035269) (lf 17248936173) (lf 13422362629))) (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 1369121227842879504) (lf 121510330671253) (lf 3195149)) (node (node (lf 100615985488019) (lf 119860995244116) (lf 100615985488019) (lf 100615985488019)) (lf 32439015923739) (lf 139103322218653) (lf 3440955)) (node (lf 10551816850933027127318) (lf 6644359235) (lf 16712016073) (lf 3457387)) (node (lf 100617059360931) (lf 120410282221763) (lf 1153052362330144944) (lf 139271)))) (node (node (node (node (lf 73733) (lf 15033171975) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 15906513101) (lf 138554170359994)) (node (node (lf 1712273) (lf 102266661453876) (lf 1712273) (lf 1712273)) (lf 33538661834773) (lf 136903761928345) (lf 3408153)) (node (node (lf 720660063086346376) (lf 16913465468) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187741) (lf 123710025179297) (lf 3342667)) (node (lf 123708011454621) (lf 954875284410613892) (lf 7315742797) (lf 3441021))) (node (node (node (lf 1122313) (lf 12214255633) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 13893198023) (lf 25636487230)) (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 34638441930775) (lf 53332555817037) (lf 3408169)) (node (lf 1286173) (lf 4228341791) (lf 7181492323) (lf 3359067)) (node (lf 29139809902627) (lf 1035941177349128326) (lf 7449960527) (lf 10200743941))) (node (node (node (lf 1679493) (lf 15704342545) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 14027432137) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 15033958496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339772813337) (lf 105181121517887267174711324) (lf 3506485)) (node (lf 14832378013) (lf 106115691323553) (lf 131407143297191) (lf 3457381)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 16040927409) (lf 14630469637))) (node (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 11879686313) (lf 118761551593620) (lf 3326221)) (node (node (lf 18143619768341) (lf 16644735060) (lf 18143619768341) (lf 18143619768341)) (lf 11584825526706189451290) (lf 9298167940976811278492) (lf 3277117)) (node (lf 14966595743) (lf 13624729795) (lf 1117020816129196200) (lf 3309935)) (node (lf 6715398561535624495238) (lf 1053955576194228418) (lf 1153051262549885104) (lf 10201653272))))) (node (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 10920724719606218145828) (lf 6241787981) (lf 17181909224)) (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 22951804950) (lf 3293455)) (node (node (lf 18143619751945) (lf 16644784218) (lf 18143619751945) (lf 18143619751945)) (lf 33539064504365) (lf 123160269373646) (lf 3547567)) (node (lf 14966841503) (lf 5704818755) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 1220741) (lf 15704580202) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 1695823) (lf 208915598639164)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782356) (lf 1794139) (lf 3195163)) (node (lf 1269787) (lf 139101174472885) (lf 123709622460577) (lf 3391829)) (node (lf 1335331) (lf 56630151028807) (lf 8389500973) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 1573009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 8781650092566125297862) (lf 141304224751809)) (node (node (lf 83418980732527781374738436) (lf 109963645616186) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437260579666835947542) (lf 51133398294557) (lf 3162411)) (node (lf 2214830101) (lf 106115691405487) (lf 195720318304324) (lf 3277149)) (node (lf 3557105701) (lf 12101424440460528091144) (lf 16040943847) (lf 12080685108))) (node (node (node (lf 253969) (lf 16912621692) (lf 253969) (lf 253969)) (lf 16040452267) (lf 186923151433796) (lf 3416479)) (node (node (lf 3691192343) (lf 116561655005256) (lf 3691192343) (lf 3691192343)) (lf 1531963) (lf 121510733455565) (lf 3473719)) (node (lf 1302559) (lf 1153027620231151776) (lf 130857387475110) (lf 3424615)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 15906709681) (lf 15436128358)))) (node (node (node (node (lf 1335431) (lf 1572999) (lf 1335431) (lf 1335431)) (lf 10920724719606218129416) (lf 7315628109) (lf 140754200363224)) (node (node (lf 139273) (lf 119858042454056) (lf 139273) (lf 139273)) (lf 3691405331) (lf 123709622493337) (lf 3227925)) (node (node (lf 10330428896601853558792) (lf 16644833376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570860061) (lf 1843297) (lf 3424585)) (node (lf 53328528777241) (lf 5704884293) (lf 13355938164705535475754) (lf 3252619))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (lf 1417261) (lf 5302214727) (lf 16980484317)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 1558296054712582170) (lf 3178785)) (node (lf 10404224882845128286226) (lf 9298023808194401697964) (lf 9445746397716005126304) (lf 3539285)) (node (lf 6644129827) (lf 98531217785703672605851654) (lf 16980484301) (lf 3506559))) (node (node (node (lf 630813) (lf 14228267092) (lf 630813) (lf 630813)) (lf 3288719399) (lf 12396576851988690042896) (lf 17249018081)) (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 105015642742935) (lf 53332555767837) (lf 3457327)) (node (lf 6241361941) (lf 864796144299327662) (lf 195720318058532) (lf 3408225)) (node (lf 99517413499043) (lf 128106595147973) (lf 16040911023) (lf 12483338298))) (node (node (node (lf 385031) (lf 102264782405656) (lf 385031) (lf 385031)) (lf 8781505959783715651750) (lf 121510599237829) (lf 3547567)) (node (node (lf 87421443301523) (lf 128656283091016) (lf 87421443301523) (lf 87421443301523)) (lf 34638576115755) (lf 139103322218709) (lf 3211577)) (node (lf 2080595991) (lf 1597507) (lf 136904835915977) (lf 3359083)) (node (lf 100617059377319) (lf 12175256455500821782594) (lf 17248886993) (lf 2031749)))) (node (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (lf 1044928033423917192) (lf 15906480331) (lf 1925339)) (node (node (lf 1187977) (lf 16644374568) (lf 1187977) (lf 1187977)) (lf 33538930286643) (lf 136904298930377) (lf 3227927)) (node (node (lf 119307280507029) (lf 138553901154406) (lf 119307280507029) (lf 119307280507029)) (lf 11658900734477227884572) (lf 193520556703776) (lf 3195211)) (node (lf 123705863954585) (lf 117111747322053) (lf 1071986469458493610) (lf 3375485))) (node (node (node (lf 1237127) (lf 11275477032) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 14027448519) (lf 141304224522429)) (node (node (lf 29138736029715) (lf 116560447045686) (lf 29138736029715) (lf 29138736029715)) (lf 103366241058964) (lf 999920078253801626) (lf 3457315)) (node (lf 120409073885339) (lf 1564735) (lf 876643) (lf 3473751)) (node (lf 11476983971) (lf 127007486173379) (lf 7449960551) (lf 1089543))) (node (node (node (lf 1417361) (lf 15033573472) (lf 1417361) (lf 1417361)) (lf 7449600047) (lf 14027448521) (lf 1157563659344150720)) (node (node (lf 117110136348821) (lf 13423345736) (lf 117110136348821) (lf 117110136348821)) (lf 104465886920854) (lf 68725718556701) (lf 3391797)) (node (lf 12684861595) (lf 106115691421873) (lf 1612349146651181094) (lf 3375461)) (node (lf 810742502000967812) (lf 128107668906181) (lf 16040960209) (lf 13422862408))) (node (node (node (lf 9961593105864873607174) (lf 119856968712216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 120960776315076) (lf 3244301)) (node (node (lf 711652314142883974) (lf 123159530176596) (lf 711652314142883974) (lf 711652314142883974)) (lf 11584834534455804051498) (lf 139103053717709) (lf 3473723)) (node (lf 10805829787) (lf 6644392003) (lf 16712016041) (lf 3506539)) (node (lf 127005338427555) (lf 129206375243971) (lf 1071986469257216176) (lf 1187847)))) (node (node (node (node (lf 172037) (lf 15033491552) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 14832738501) (lf 2072701)) (node (node (lf 1204243) (lf 12886376500) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 1008925627771322520) (lf 3424537)) (node (lf 972865490711134356) (lf 139101174472891) (lf 123710025113761) (lf 3178833)) (node (lf 123708011454617) (lf 954875284611965060) (lf 7315742765) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 12215001142) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 16040714443) (lf 3129406)) (node (node (lf 46731190542357) (lf 128655075131446) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 68725987057755) (lf 3424553)) (node (lf 2214830107) (lf 4228309039) (lf 6913024035) (lf 3391835)) (node (lf 2751766563) (lf 1646665) (lf 7449960495) (lf 10201636888))) (node (node (node (lf 1417373) (lf 15704662122) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 15101206733) (lf 3219847)) (node (node (lf 1237015) (lf 15436611686) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 123709890978005) (lf 3522869)) (node (lf 12684861589) (lf 106115557105825) (lf 130857454854342) (lf 3506533)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 17248936145) (lf 14630821978))) (node (node (node (lf 1302663) (lf 16644243480) (lf 1302663) (lf 1302663)) (lf 12953460909) (lf 120960574849172) (lf 3162383)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 11584834533905444192282) (lf 9298154428528259072156) (lf 3309885)) (node (lf 10671579287) (lf 111063963566275) (lf 1925227) (lf 3342703)) (node (lf 8486285992611741450374) (lf 1679437) (lf 811059) (lf 11274616839))))) (node (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 7315529805) (lf 17181909208)) (node (node (lf 1695919) (lf 12886278184) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 22951804950) (lf 3326223)) (node (node (lf 31338296188949) (lf 138553095848026) (lf 31338296188949) (lf 31338296188949)) (lf 33539064504349) (lf 123160269373598) (lf 3342663)) (node (lf 8191210140627843104918) (lf 46734412161093) (lf 59930564976683) (lf 3473779))) (node (node (node (lf 1351813) (lf 2031623) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 5436465227) (lf 1711436585126035516)) (node (node (lf 3422740499) (lf 126455917625396) (lf 3422740499) (lf 3422740499)) (lf 11363446580124630417428) (lf 190221686366282) (lf 3244315)) (node (lf 50031738724379) (lf 139101174472877) (lf 9445746397716005191888) (lf 3424597)) (node (lf 2885984291) (lf 6912811079) (lf 16980484331) (lf 3408255))) (node (node (node (lf 237585) (lf 13422362641) (lf 237585) (lf 237585)) (lf 15906349229) (lf 1712209) (lf 17249050849)) (node (node (lf 83418980840616371454885892) (lf 116560715481146) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11437233557518980268054) (lf 68725718605853) (lf 3195179)) (node (lf 4093911069) (lf 106115691405471) (lf 195720318304292) (lf 3342685)) (node (lf 3557138469) (lf 1477220814650114056) (lf 16040943823) (lf 12214255621))) (node (node (node (lf 385041) (lf 92369177608216) (lf 385041) (lf 385041)) (lf 12819226791) (lf 186923151433748) (lf 3449251)) (node (node (lf 3691175955) (lf 119860189937736) (lf 3691175955) (lf 3691175955)) (lf 34638710399019) (lf 139103053766869) (lf 3506487)) (node (lf 2214846491) (lf 9445602264933595480224) (lf 16712016103) (lf 3457383)) (node (lf 96218610196643) (lf 58829979623499) (lf 17248919761) (lf 15704342533)))) (node (node (node (node (lf 1597575) (lf 13422362631) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 14027432139) (lf 2072811)) (node (node (lf 270353) (lf 123156577386536) (lf 270353) (lf 270353)) (lf 3959840803) (lf 136903762026697) (lf 3277077)) (node (node (lf 10330428900450345598984) (lf 138553498501216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810925) (lf 193520556802128) (lf 3457353)) (node (lf 10625473221738958618640) (lf 112713432342723) (lf 13355929156955920744490) (lf 3449251))) (node (node (node (lf 319495) (lf 10200743953) (lf 319495) (lf 319495)) (lf 3020251173) (lf 7449731147) (lf 16980484285)) (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 12617949348) (lf 190221619118106) (lf 3211553)) (node (lf 10404368998033204142098) (lf 9298023808194401697948) (lf 9445746397715736690848) (lf 3359063)) (node (lf 87650737709102135901454371) (lf 113812943986883) (lf 16980484269) (lf 3539327))) (node (node (node (lf 630829) (lf 14630469649) (lf 630829) (lf 630829)) (lf 4228243499) (lf 12396644407632502292496) (lf 17249018049)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 12752183462) (lf 68725987057741) (lf 3178801)) (node (lf 6241624093) (lf 864796144299327646) (lf 1892455) (lf 3440993)) (node (lf 99517413531813) (lf 119311039013063) (lf 131407411994831) (lf 1572869))) (node (node (node (lf 647175) (lf 12886147096) (lf 647175) (lf 647175)) (lf 1450033) (lf 121510599237781) (lf 3383707)) (node (node (lf 100615582834835) (lf 16644636744) (lf 100615582834835) (lf 100615582834835)) (lf 34638576115739) (lf 123709890928797) (lf 3359035)) (node (lf 4228112411) (lf 5033730115) (lf 136904835915945) (lf 3391851)) (node (lf 127005338443943) (lf 12175328513094859710530) (lf 15638077617) (lf 16912449541)))) (node (node (node (node (lf 873787397950718084) (lf 14630469639) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 14027432133) (lf 1925307)) (node (node (lf 1319057) (lf 138549740404776) (lf 1319057) (lf 1319057)) (lf 31339638579221) (lf 123709622395033) (lf 3277079)) (node (node (lf 119307817394327) (lf 16644915306) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187765) (lf 123710025179345) (lf 3244363)) (node (lf 123708011454623) (lf 918844288368394372) (lf 1941613) (lf 3391869))) (node (node (node (lf 1368199) (lf 12080021521) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 14966989007) (lf 1153060608667254972)) (node (node (lf 46730922074131) (lf 119858981978166) (lf 46730922074131) (lf 46730922074131)) (lf 103366241058964) (lf 1810525) (lf 3227943)) (node (lf 837756402579759250) (lf 4228341815) (lf 811075) (lf 3490135)) (node (lf 93469629776035) (lf 927851487757353094) (lf 61030076833871) (lf 139269))) (node (node (node (lf 1679505) (lf 15435874321) (lf 1679505) (lf 1679505)) (lf 91277957943850287122169894) (lf 15101206735) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 14228652116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104465886920854) (lf 105180088500219139439820828) (lf 3424565)) (node (lf 10805813397) (lf 106115691421857) (lf 1612345298024710182) (lf 3391845)) (node (lf 1368103) (lf 128106595131529) (lf 17248936169) (lf 14227767301))) (node (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 990910679573102740) (lf 3260685)) (node (node (lf 819742003734659206) (lf 126458065109076) (lf 819742003734659206) (lf 819742003734659206)) (lf 11584834534455804051482) (lf 139103053717661) (lf 3506491)) (node (lf 10805829783) (lf 13356277955) (lf 15638012073) (lf 3211631)) (node (lf 127005875298467) (lf 129207314784459) (lf 1153052362329948336) (lf 1187975)))) (node (node (node (node (lf 303109) (lf 15435874311) (lf 303109) (lf 303109)) (lf 58827831861283) (lf 15906480325) (lf 68726792364093)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 33538930286629) (lf 1117015867454554264) (lf 3490073)) (node (lf 972861642219094152) (lf 103916399665309) (lf 141302345490593) (lf 3211601)) (node (lf 7084274890716363292816) (lf 1630279) (lf 68726792478797) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 12482723857) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 14966972615) (lf 25636487230)) (node (node (lf 46732801155093) (lf 16644489270) (lf 46732801155093) (lf 46732801155093)) (lf 34638307680279) (lf 53332555816989) (lf 3457321)) (node (lf 1946378261) (lf 4228309023) (lf 7315677253) (lf 3440987)) (node (lf 3557072931) (lf 44535120453701) (lf 7449927759) (lf 11274616837))) (node (node (node (lf 1679517) (lf 2031633) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 15101206729) (lf 3227907)) (node (node (lf 1677910035) (lf 15705047146) (lf 1677910035) (lf 1677910035)) (lf 31339638497305) (lf 123709890977997) (lf 3359031)) (node (lf 14832345237) (lf 141300197728417) (lf 130857454854310) (lf 3539301)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 17248936113) (lf 15033171973))) (node (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 12953460905) (lf 990910679573102740) (lf 3211535)) (node (node (lf 31337759301653) (lf 123159932829786) (lf 31337759301653) (lf 31337759301653)) (lf 12819341499) (lf 9298167940976408625308) (lf 3162431)) (node (lf 12819095707) (lf 1613893) (lf 61030211084363) (lf 3482023)) (node (lf 8486322024707295297670) (lf 5436448843) (lf 24831082546) (lf 11275395112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6a48ec0d308f5 0x2486310891f8cce 0x19fa491c67f00e9 0xc03a865b0f26) (w 0x7860f081e3124b 0x18ea0f1c38b11d1 0x1e9436f4927866e 0x195c3c886708dbf)) (q (w 0xa494c00300a2 0x197433946578cae 0x19fc496c0511257 0x24c63378722925f) (w 0x24ce33286d50549 0x1cba0f1c1e311e9 0x39416249359262 0x24e6334875a926f))) (q (q (w 0x2cc233493b8a8a 0x24fe3bf8766927b 0x78607480e703c1 0x2224a0c5350b21) (w 0x1e943b6494384d6 0x162a4a2c7950edb 0x250a4a3c5350b32 0x14dc00149438882)) (q (w 0x151a32ec65d0cb6 0xe2c2a449498a66 0x25363d287609297 0x253e14183090545) (w 0x159c4a8c64d0c05 0x2556192836a92a7 0x255e33787a30c79 0x25663e381d705a5)))) (q (q (q (w 0xf1a4adc3ab0901 0x18124aec7d3074e 0x1e3c3d4495f8c9e 0x1c424b1c73312c3) (w 0x7415347118cd6 0x10c431c4965803e 0x19bc37749678902 0x18124b4c2f50ddf)) (q (w 0x1e3435b496b8c8a 0x25b629985488d6f 0x1e8a4b7c4bd0c49 0x24e436c49718f4a) (w 0x25d63cc872492e7 0x1d4c36d49778e16 0x11a4153872b12f3 0x1d6c3bf872892f7))) (q (q (w 0x181a4bfc46912fb 0x19ac39549818c8a 0x260e19380628cd7 0x1b724c2c27f042d) (w 0x3944ac46dd8cda 0x9fc1b5495981ba 0x26263328762930f 0x262e010801d08d1)) (q (w 0x1f1a4c6c7990f2d 0x6cc113498f85a2 0x19bc3d186389323 0x18124cac6d31327) (w 0xe4c23a49978ade 0x1b4c3d287809333 0x19a435f499b8bfe 0x267613f83688d7f))))) (q (q (q (q (w 0xf1c1d389970fc5 0x123c10487d30f7e 0x6c4c586070fae 0x1c8c3278021003e) (w 0x1e8c33786b90e12 0x263c19a87eb0c7a 0x4044ac80e50f9e 0x1e4c352495981ba)) (q (w 0x1a8e3c886a28d4b 0x18ea4c7c5730c05 0x1d4c34f499f92c2 0x26862d780628d3f) (w 0x1b523abc7990ead 0x10ac31c49a38f32 0x269e2b38602934b 0x222498c9310f45))) (q (q (w 0x268c34d49a984ce 0x26b64b8874a9357 0xcd416849af8c72 0x26ce0f8855e9363) (w 0x1a624dac34305a1 0x6c00e811112ae 0x26e64c587d6936f 0x1f8a4ddc64f0f9d)) (q (w 0x6c4cb857912ba 0x123c4ae49978042 0xabc159832301b2 0x153c0fe80110362) (w 0x1ecc010801b0032 0x1ecc2b387e28f67 0x181c1a48605132e 0x1ece38482d305a2)))) (q (q (q (w 0xb7c3df89970c09 0x3e438487b30f86 0x257629985568f67 0x1eca4cbc5330aa5) (w 0x26dc4dd87cf12ae 0x3744ac80e50f8e 0x256648f87268f67 0x1eca4dbc91f0dad)) (q (w 0x3943e380dd1362 0x26862d689a08f67 0x25b24dec5ad0bf5 0x1faa4dfc021003e) (w 0x25fc4a547b38f66 0x19bc3aa85489383 0x18924e1c63b0f46 0x75c10449c5936e))) (q (q (w 0x27264b88754938f 0x18e235ec78f0d79 0x19b436149cb8b7e 0x1b0e14087c28cdb) (w 0x18f24dfc9bf0fc5 0x273e16889cd866a 0x27463b087a50e11 0xbda4e9c9c90c71)) (q (w 0x198c34349d58612 0x9fc1b0466380ea 0x275e18b82ae8d0f 0x276634887910d59) (w 0x14ec4edc3a70aa5 0x1a0c3bc870093bb 0x26fa380c0750682 0x25343aa49bf8ace)))))) (q (q (q (q (q (w 0x27863d2872e93bf 0x1cca4f1c9350901 0x258c24047338f1e 0xe9c4f3c63d13cb) (w 0x27ae3cc86ba93d3 0x26e24ddc9bb0fd5 0x1d6c4df49b98926 0x181c4dc87290cd2)) (q (w 0x26e63d987bb0c0a 0x27b633787610aad 0x26e63f589bb1371 0x12024ddc9710f29) (w 0x15224f7c66f0e5e 0x19a639486690eb6 0x18f23adc1d70abd 0x1dfc38749f1866e))) (q (q (w 0x17ec12f85f08e1f 0x27ce13f836284bf 0x1b524fac5b30c71 0xecc2ae46d593d6) (w 0x27de19282b093d7 0x4424fcc4970a5d 0xe6a4fdc2df007a 0x13cc2d849fd883a)) (q (w 0x157a4ffc42100c6 0x260a500c5cd03ea 0x7c410b49838652 0x244c2e289169407) (w 0xaca502c5330a6a 0x1741964a078362 0x10441cd432d865e 0x1e44389432f86f2)))) (q (q (q (w 0x71416f82a68e27 0xf9c4944a09817e 0x129c093812b07d6 0x87e10d821f0952) (w 0x170c34287490ef5 0x25f42324a0b80ea 0x283e1c58545141b 0x1514490c9210eb1)) (q (w 0xa92509c38b1423 0x19ac2334a15817e 0x28662cc8620942f 0x195a50dc3a70901) (w 0x25fc2a246578cb2 0x28761c585448cb3 0x252a50fc0bf08cd 0x19c40284a21838a))) (q (q (w 0x2542ba82188ce3 0x16d42aa4a238132 0x289e05f8468944b 0x17da514c0bb0549) (w 0x3941634a2b8ba2 0x28be0728484945b 0x196a497c92f00e9 0xc0c157465b8f26)) (q (w 0x28ce14485fe9463 0x28d62fb85670ba1 0x17ea51bc5990c45 0x28e604d80990b2e) (w 0x181251dc0b30565 0x28fe2b38a3d8c82 0x18da520c1df0aad 0x132c3104a438c8e))))) (q (q (q (q (w 0xe041d083c6948b 0x29261c48544948f 0x28aa48fc91f0eb1 0x26c04c807b00f2) (w 0x16c42b388610c02 0x154300836b064a 0x20e404c809700ae 0x21845118835038a)) (q (w 0x288e430895f0372 0x189a525c91f146d 0x288c4224a4d92b2 0x132c52684669447) (w 0x293e2da8552949b 0x1d542a34a51874e 0x28741c5897e94a7 0x295629a8546943b))) (q (q (w 0x1592176c2ed0c7d 0x294442c4a5783ee 0x27d42fc4a518ace 0x28e4320886494b3) (w 0x180451a4a398b32 0x1ec03c85971472 0x28d642e809b0132 0x294252dc9e10da5)) (q (w 0x28d4424854713be 0x288c42e85350ae6 0x16c42d985f4946b 0x15c02a86410c72) (w 0x1e8c52c809b0132 0x28e42a387550cde 0x288c29a809b0132 0x11923d1c85d146a)))) (q (q (q (w 0x296c1524a238716 0x19bc3978482946b 0x296607284829473 0x1cbc337874b0a21) (w 0x296e0e2896c8e5f 0x278c2334a5d86fe 0xa9c50b86da93c7 0x297e1818624942f)) (q (w 0x1ec03b84b10a15 0x120449a846494c3 0xe9c532c38b14c7 0x1cc43cc878294cf) (w 0x19bc3c085fe94d3 0x1cdc3a986e68f03 0x26404b895494d7 0xa8c4b9894a92ab))) (q (q (w 0x1e3c3b24a6d838a 0x1b8a538c7a914df 0x29ce3d486e38f1e 0x15544c4c9890f05) (w 0xa9a53ac1df0bfe 0x1ea431c4a77817e 0x199e3b2866714f3 0x2642fc86330be9)) (q (w 0x7144a446338136 0x2cc1bf847a94f7 0x29fe4c6874c94fb 0x18e2420c3431081) (w 0x2a0e3108a819376 0x1882542c9bb0c49 0x1882332c6650f2e 0x19be3b0866f0f2a))))))) (q (q (q (q (q (q (w 0x18923cbc9e10e95 0x27141514a878612 0x2a2606e8486938b 0xb123a8c7530ea1) (w 0xcdc144863d14e6 0x2a362d985f69517 0x1a0c3bc86b3031d 0x1d9c2a94a8f80ea)) (q (w 0x120439a8a918efe 0x181254ac3a71527 0x14cc5284a978ace 0x18cc2fb85a710ba) (w 0x1d4c3b387ad13ea 0x120439a87370efe 0x26c04c8859074e 0x123c4248a3f0c82))) (q (q (w 0x15c27c84fb10c2 0x1a0403a463380a6 0x1d9e53582c48d03 0x1e8a4fac3a7132d) (w 0x218424584fd0c1e 0x18ce319805300ae 0x1cae39589790549 0x18ea4bcc335059d)) (q (w 0x194c4224a998b66 0x17d42e2885c9537 0x26c04c85970b32 0x25c54d852e953b) (w 0x15c27d8a610136 0x18ac54fc63300a6 0x18e44b087848c57 0xcd41b449618bfe)))) (q (q (q (w 0x28aa550c099012e 0x26403c807b134e 0x18cc307862d0136 0x2172315c62b153e) (w 0x16cc2da85f70b4e 0xeea316c09b0132 0x1ec1f083e30722 0x18ce04d80950fee)) (q (w 0x21823fbc93f0e69 0x75c167462b8c56 0x1ba638286e89457 0x1c3254fc1470a21) (w 0x193c303470d8f1e 0x269e32789a69547 0x1a72548ca910f55 0x1eb431c469d8f1e))) (q (q (w 0x1d62552c7370ea6 0x193c42247598f1e 0x159c3d18603154f 0x2aa430a862a9553) (w 0x1c9e3c787269553 0xf441a85750bf1 0x1c2c2a983c70b66 0x1c943d287990ec2)) (q (w 0x14cc1c584650e46 0x21241d3809b0132 0x14bc24c84951062 0x12dc42684ff0c9a) (w 0x26c04b805300ae 0x1c96554885914c2 0x18ca3b0c1d70aad 0x19bc52846338ae6))))) (q (q (q (q (w 0x16c42e885990bea 0x15c299861510ba 0x26403c805500f6 0x212443288590136) (w 0x1c9455484b70c66 0x18543d1466f8c56 0x119a337c62b0cde 0x1844337472581f6)) (q (w 0x19a4232462b8c56 0x217614182a28cdf 0x3ac34187790d2d 0xa423e469780ea) (w 0x29a42404a51804a 0x277c2a24aa98bfe 0x123c4734aab8aa6 0xde41fd4aad920a))) (q (q (w 0x2ac64b982a2955f 0x19f249dc93b0f0d 0x26242a9467d8f22 0x29624c4c3a70bfe) (w 0x2442519ca3314d2 0x29ea534c5330a6a 0x17fa559c1c51562 0x2ad61c5893b9276)) (q (w 0x2ade1418281115d 0x2ae60e2838b0cdd 0x2aee4638a231189 0x2af6012802908f5) (w 0xf1a4d4c0371351 0xe2c473497792ee 0x2b061df850e957f 0x18123c1c7830bfd)))) (q (q (q (w 0x14cc5074ac38aea 0x2b1e20d8460958b 0x2b261a580f105a1 0xacc157815d01b1) (w 0x2b360c283509597 0x2b3e28a84290901 0x2b4627884f300c5 0x13de27b84f500c5)) (q (w 0x18f23b2c99f0ec9 0x2a7c312499f867e 0x2a7e3cd874f09a2 0xd361a780830699) (w 0x22c21a7c1f705ad 0x183c47c4ad3924e 0x2b5e0f882ce95ab 0x2b660eb80dd05a9))) (q (q (w 0x17e256dc5330aa9 0x2b0a56ec65308be 0x2b8647d8adf8c9e 0x2b8e0ba81510341) (w 0x1822572c5b50c71 0x26ec3114ae78936 0x2bae072887295d3 0x482576c4bd0c41)) (q (w 0x1572577c03f0936 0xfc08d4af1873e 0x2b9e2bc8ae695e7 0x24ae028892b0da1) (w 0xd9a32dc65b0005 0xb040854af58336 0xb1c53584868583 0x2bde14080e505b6)))))) (q (q (q (q (q (w 0x106e2f9841b0bf1 0x23ca57cc5250bf5 0x1d2433c4afb897a 0x534152467980a2) (w 0x2ec18882a495fb 0xc3c267805095ff 0x2c0631186210622 0x2c0e26883110c49)) (q (w 0x1452582c4470a29 0x2c1e13783690312 0x18a33ec67d00e9 0x14b2584c5a90b56) (w 0x167c0284b0b88ba 0x1e4c3398b010b42 0x2c0c2dd80750cfe 0x16860a883648b3f))) (q (q (w 0x1b5a339c7990edd 0xfc091467f8f1e 0x1dbe3bf87728daf 0x17ea3b9c2db126d) (w 0x17e2580c5f30872 0xdaa586c443086e 0x66c1b54b0f8332 0x149c0ce84a09623)) (q (w 0xfc0904b138a5a 0xcbe014832e962b 0x2b8a557c411155d 0x9c0e94ae3812e) (w 0x74601381d083a7 0xe720eac02703a9 0xa41cb439d8052 0xe6e014839a872f)))) (q (q (q (w 0x7fa0fec03703f9 0x25c0d141ff806e 0x3de01a80f68347 0x3d20fdc03703f5) (w 0xe44a140f5806a 0x68604b81a09287 0x102021c0330085 0x25c0cf40418066)) (q (w 0x36e01280da833f 0x35a06cc02501b1 0x26c23040d7804a 0x116019804488c3) (w 0xee21ccc0290731 0xe41db43b98072 0xeee01c83ba876f 0x2b1a4fec02913f9))) (q (q (w 0x19144aa4ac78136 0x30e00e80c292ab 0x113a226c0930899 0xc41d6444f8126) (w 0x79601781e4875b 0x31a075c02d01d5 0x7406240c7803a 0x6460478190818b)) (q (w 0x9ca0c7c08f031d 0x123c31942738122 0x78601681e08c67 0xa555c5331555) (w 0x1984001465f8cbe 0x198633b80508007 0x14233ac67500a1 0x1a0c03a40518cf6))))) (q (q (q (q (w 0x1d634280748cef 0x6ba0b9c6ab02e5 0x1b3412b41af8d6a 0x19ee3c385fe84af) (w 0x17fa341c7850bfd 0x1e2c2ff46858f12 0x6be3bf81ae8bff 0x1cda12bc77f04ad)) (q (w 0x1d4c3a046ab8ea6 0x1a8638286a08d6b 0x5ca366c7050df1 0x1e9439d41738e0a) (w 0x1bc63cc86f08df3 0x1e0a382c7990e79 0x1e3c34147378f32 0x1a463c886908d07))) (q (q (w 0x1bfa362c7910d89 0x1e4c34546ff8f22 0x1b1e3c986c68d17 0x1a3238ac7930e29) (w 0x1e3434a468d8f1a 0x197e3c6865e8d2b 0x198238cc7790e31 0x1de433b46618ef2)) (q (w 0x1d63a480748cef 0x142001c7030005 0xd400b40518e06 0x2060408016806b) (w 0x5a019c033002d 0xe400b4037806e 0x1f603e80168073 0x5a03fc07f002d)))) (q (q (q (w 0x202400b47039032 0x1cf63ff80168e77 0x5a3a0c821002d 0x200c00b47498ff6) (w 0x1de640880168ea7 0x5a3bfc825002d 0x207400b47839052 0x1e1e41680168f0b)) (q (w 0x5a3c4c805002d 0x205400b478b901a 0x2e0058088802f 0x222006c00d0111) (w 0x8c021400f801e 0x10601180408087 0xca022c0230089 0x1f7438140338046))) (q (q (w 0x1c0e3e6873a8113 0x1d0239dc7c10e79 0x1ef43a4473d8fca 0x1d263e287528e83) (w 0x1dfa3a9c7d50ef1 0x1fb43c147798fd2 0x1e0e3f087848eff 0x1e223c2c7f10f0d)) (q (w 0x1f443c547878f92 0x5e3ec80168f13 0x23223c5c1c31291 0x18223c6c8cb097a) (w 0x1e46247878f8ada 0x7423c6c78d0c41 0x1e4e15982b10486 0x7144a74799819a)))))))) (q (q (q (q (q (q (q (w 0xe401b85648f4b 0x1fc602f81368fd3 0x1e623fdc9b70c45 0x12f445147998022) (w 0x18843118309114a 0xf5c022478d8f1a 0x25402247ff8246 0x200e1ca83da812b)) (q (w 0x1422402c18301e9 0x1412404c08100fa 0xaca282c507010a 0x1422283c027004a) (w 0x14d42a2480d8106 0x20562cc85449023 0x27c4458481994d2 0x208619b88b0903b))) (q (q (w 0x240a412c81d1185 0x2892414c90b097a 0x10fc1dd482d8a76 0x2c5e2b4855c944b) (w 0x159258cca37122d 0x5ec0d041f583ea 0x2c762cc88bc9637 0x2c7e06a83230561)) (q (w 0xf461e883d50be9 0x2c8621b843f07c1 0x2c8e48684bd1209 0x12a2592c2890585) (w 0x3742414b2785d2 0x2cae29c89249653 0xfba596c6a51245 0x1e0425385370a6a)))) (q (q (q (w 0x21741fe86d30df2 0xd9438a83031306 0x14444d281891246 0xce419d82830a1e) (w 0x2c9c42e4b2f8c7a 0x1d3c3a6867f0e0a 0x1cfa593c63d165e 0x2cbe25484670e4e)) (q (w 0x1acc0c7813d028a 0x143c28889a50cee 0x10c44924b318972 0x14dc29c84a90142) (w 0x1a0c38284670902 0x1d3c3a687270e66 0xce459382df1662 0x71431e86390676))) (q (q (w 0x63a593c2830972 0x195c0948b318d5a 0x1444050813f017e 0x119c29b85390952) (w 0x1c9c34187050ea2 0x2c9c3d487a70f5a 0x22ac25c828311c2 0x217c48288d11236)) (q (w 0x21844868895104e 0x2c9e47d87eb0fda 0x2caa599c3051251 0x2fc50b4b2b8a6e) (w 0x2cd62998736942f 0x119259bc65f0e2d 0x2cee2648b39871a 0x2e418286570ce2))))) (q (q (q (q (w 0x217429b85390182 0x25d44d18737054e 0xf042264b3d8506 0x6244c1851507fa) (w 0x824137836906c6 0xb5439081d7040a 0xcec19c84310cc6 0x18f431c80dd116e)) (q (w 0x1e9c240848313e2 0x2cf435d87310e9a 0x1f7442788170fb6 0xf0646c81c510a2) (w 0x2cfe29a860f1205 0x159c4804b418e6e 0x2d043988481074e 0x1814303849b11ce))) (q (q (w 0x241c1e082df10ea 0xf0614188ff111a 0x1c1a5a0c56d0c09 0x10b45a1c3ad0006) (w 0x1c643594b458062 0x109c38cc18f07de 0x27843a5850f0a22 0x2e40948b450902)) (q (w 0xe2c1c680c1017e 0x14cc29b85390a6a 0x119423384a9094e 0x25d438287371316) (w 0x1aca5a3c4b90506 0xc145a4c18f0cc2 0x217409383ff017e 0x1b7425484a708ce)))) (q (q (q (w 0x1a142ff873f0cd6 0x24c0e282830d06 0xe2c05c8b429697 0x14cc018846508ce) (w 0x2cca5a1c5390a6e 0x2174093812b07fe 0x1be436e84a9094e 0x14e45a187230e5a)) (q (w 0xc40e28b4b0a6e 0x3aa5a5c0930852 0x49c095818f13b2 0x2d0c34149d982d2) (w 0x2764254873f0e4e 0x5a45a582d905be 0x143c28884291372 0x1cc43a684810906))) (q (q (w 0x276614184b9168e 0x14d45a3c60f1215 0x22e25a5c2830e6e 0x120c4f880dd05a2) (w 0x243c5a587310f4e 0x1cdc3d349d993b2 0x220a5a7c9f1169b 0x120c4f880dd05a2)) (q (w 0x2d4e3988b518f4e 0xe2c4488b411111 0x25d439b84650a66 0x276444784b916a6) (w 0x1a5a1e0c2830782 0xb4445a49d98672 0x1e9c24189f101ba 0x10042a64b418e62)))))) (q (q (q (q (q (w 0x10b45a283ef0712 0x2b5629a8ad496a7 0xf0447e8b410e6e 0xb4444c43c18506) (w 0x120c4f88b4181ba 0x2d125aac7310f4e 0x1e2a5abc5330a72 0x1c5c33a83ef0b3a)) (q (w 0x1cdc147865f168a 0x2d663ab842d16ae 0x248c39b85390cb5 0x18e419c82ef085e) (w 0x120435587ad0c7a 0x4a4093812b16b2 0x129c1c5838d070a 0x25d438284650952))) (q (q (w 0x20dc45184b916aa 0x220445287c31002 0x4b21e0c3c11142 0x2d560b480a5027a) (w 0x11941de838d0899 0x12a439f87271576 0x19dc39086a916aa 0x10a40b482550cc6)) (q (w 0x143c288863d0c72 0x1d343d384810906 0x12e441f88070e62 0x2d5646388cb1192) (w 0x4b4142865f0d4d 0x120c5ab816d0e6e 0x2cb40964b578902 0x5ac2178255165b)))) (q (q (q (w 0x1d2c31e86390a22 0x2d5c35589e10f5a 0xef41c280c10172 0x119423384a9094e) (w 0x2d544ba87051576 0x20fc44d88c90972 0x232c46387cb100e 0x87c2c643c18782)) (q (w 0x2c9a5adc6f90eda 0x2d2c48743c18782 0x129c2168b42964f 0x262c2408b270972) (w 0x1c9c39986830e0a 0x18f414187a90f4e 0x51404f8b589317 0x14441c5838d070a))) (q (q (w 0x119c2408483094e 0x1ccc382875108ca 0x1ea43d387ad0e4e 0x200441b863d0972) (w 0x262c44088a50f86 0x1ea459f86829317 0x228c483863d0506 0x2b54341498b9316)) (q (w 0x23f431e82830f52 0x2d5a4c5c98b1142 0xef41c280c10172 0x119423384a9094e) (w 0x25d438287331576 0x12e431e8b550f52 0x1f2c403889b1192 0x1cda55dc8cb118e))))) (q (q (q (q (w 0x262c55d4ad58506 0x2c00680889317 0x262a428c851001e 0x24221e0c3c1066a) (w 0x123c47483a70ace 0x2aa44c5c6070c0a 0xa0c307890b0a6a 0xb4255dc90f114a)) (q (w 0x23c28a4b2781ba 0xb7c42e4b3f8126 0x22f25a1c2e9031e 0x2c9c2414b4b8c1e) (w 0x183c2b3891096ab 0x2d5e29a85330c0a 0x2d66137818906d1 0x1aec3a68b070419))) (q (q (w 0x2d5c54b8914960f 0xb7c0624b578a66 0xc14154885d013e 0xa0c25f84bb0ce2) (w 0x14440938b4296bb 0x1a3c3598b5d0952 0x18e421886770cfa 0x5c459f80310672)) (q (w 0x1e9c24189b91687 0x1d2c36986ab0d6a 0x1e0434287371552 0x714141846316ae) (w 0x2d76307887a96af 0x2d2a5afc4930c0d 0xb445af8b5d14b2 0x1ccc24180dd0a6a)))) (q (q (q (w 0x21725a5c63d0f52 0x2cce16f80df1666 0x19fc399887f0906 0x1fbc31e87a916be) (w 0x14e45a5882b10c6 0x12ec25f81c50a6e 0x2d863d3863c9697 0xa0c5a58b638e6e)) (q (w 0x4ac59b8b529697 0x12a425380311372 0x1ccc38284810906 0x14cc3d487a70eb2) (w 0x2cde29a85390a6e 0x2d2c31e87a90d06 0x2d2e14181c516ae 0x2d5e29a860f1125))) (q (q (w 0x1a1439b86ab16a1 0xa0c5a5889716ae 0x2d4609589289697 0x2d9629a860f1151) (w 0x18e42da8567114d 0x1ea43998b5496cf 0x183c30288a916ce 0x2d025b4c3371132)) (q (w 0x1ccc34184830512 0x2d945b4863d0f52 0x2d725a0cb4b115a 0x26e4599853516be) (w 0x12042418b3f0062 0x1ccc3a884bf0976 0x1ea43d68b370cfe 0x14e429b83350c7a))))))) (q (q (q (q (q (q (w 0xa0c5b18b57038a 0x87412b4b4b866a 0x1a0433a82710b7a 0x227c1d083a30cbe) (w 0x21a424781d701c6 0x2d7c454860705a6 0x20dc40087c30c1e 0x12fc25d825781ba)) (q (w 0xffc093825684e3 0x9c4253850f0952 0xa3c14482911132 0x1c143a884810906) (w 0x1eac3d687330d06 0x18f45b287a90f4e 0x95e19a8b4b1102 0x2ccc138cb5f10fd))) (q (q (w 0x14e459b84bf0976 0x1ccc34184830a6e 0x71431e87a90cfe 0x218c3f788970506) (w 0xcd412b88ad1056 0x2d3212bcabb1682 0x2a5c4804abb8512 0x9ca599c6390b6a)) (q (w 0xc1c126892b9256 0x824106859b0b3a 0xb7c01e854710ba 0x2d7c3038875155a) (w 0x14d40e2884f0fb6 0x1ea43ac86bd0cfe 0x241c30789031666 0x95e12b888d1146)))) (q (q (q (w 0x245a599cb430905 0x2d0629a8b378c1e 0x1b4c3a58b331551 0x1a1435a86ab0f02) (w 0xa0c39b87a70c7a 0x225423181c50fd6 0xcec19c892e9667 0x2d0459989049687)) (q (w 0x95c48d88ab121a 0x23b212bc2e50782 0x11041db43c18c1e 0x2d063d386389667) (w 0x258629d85b512c1 0x119a5a5c3370589 0xbd25a6c0bf0972 0x2d5e379873f043e))) (q (q (w 0x20b2389c7130ce1 0x7041514b5d83be 0x112c2874b65860a 0x249225dc4bb0897) (w 0x24ba5b4c1dd03b6 0x18f242bc857103e 0x102c4964b6b8676 0x288a5b6c5491246)) (q (w 0x1c9c2324b6f8972 0xa0c5b24b718716 0x1334264892c96cb 0x2cf60e28b3c96e7) (w 0x8325bac5c50ab9 0x624082836b04de 0x1443a384da820b 0x218c2888515080a))))) (q (q (q (q (w 0x1ffc30644058fde 0x41443f849308f6 0x2cc44b88650312 0xc0c1838305080a) (w 0x19fc3a8885d054e 0xa0c3d487ad0d7a 0x225c47e88e3038a 0x21741828404820b)) (q (w 0x1aec36089a30ea2 0xd8c0c4826f041a 0x159c48a430586ca 0x291c4d28b69080b) (w 0x1afc3878b070412 0xc0c42e86d91346 0x20ac05d80b5060a 0xcd40e287ef10c6))) (q (q (w 0xf4302863d0676 0x21fc303848f11e2 0xc1647e88e316be 0x1a7c1048ad90219) (w 0xa9c36c86db0d7e 0x123c478803d060a 0x23045af860710fe 0x41431e89f1066a)) (q (w 0x225c47e81c50506 0x41416f8270820b 0x129430888fd112e 0x7142a6410584ae) (w 0x29ec2e08b6c84e3 0xf2a182c1c50a66 0x4fc17b44db807a 0x2c01b47ff854a)))) (q (q (q (w 0x5ec1b34b07801e 0x2dde308891a96db 0xa92082c257020a 0x2de614183070182) (w 0x2dee59f8b490a21 0x14525bec38b0a99 0x26942874b7f877e 0xe0e1c184649703)) (q (w 0x19c45b9838d08d5 0x245a235c67d1246 0xe2c2344b738a6a 0x3ac05c83ad1707) (w 0x198c34087070d2a 0x1a563c08a52875b 0x14d44cd47078a6a 0x184412b4b85854e))) (q (q (w 0x2cf435d8204970f 0x181c08b82d503ae 0xd8c1b288c104de 0x218c4158335066e) (w 0x2cf43d34b898fde 0x218c4158b890c7a 0x225c48d83030fde 0x10c42a883ac967b)) (q (w 0x1e0419d833906e6 0x12044f884830c72 0x218c41582830c7a 0x1b4c4b889e101f2) (w 0x21721b9c6db0cd6 0x225c0e28373167a 0xce450543ad91c6 0x14d429983a302e2)))))) (q (q (q (q (q (w 0x1204241863d0c72 0x1c8c4f089710f02 0x126c478838b08d2 0x218c41582830c0e) (w 0x15461d6891b0542 0x101639b85330809 0x18f44ecc33b13b1 0x1e9c24084830746)) (q (w 0xaa405c84050e62 0x181424d88f1038a 0x20ac14183730c0e 0x246c2a880f910c6) (w 0xdce44b83ad05b2 0x42a1d6c1b50449 0x9bc0c4820515b2 0xcdc460836306ca))) (q (q (w 0x1afc181863d066a 0x1a7c36989710db2 0x2fc14182a70db6 0x832085c1c505be) (w 0x23c401e89fb16b2 0xcd416f86050ae6 0x25c436c86bf0c7a 0xa9436d869f0da6)) (q (w 0xa0c16f891b0216 0x21fc47181c5017e 0x4145c3889706e6 0x414308890e820b) (w 0x14e432e410584ae 0x19c41c1865a8217 0x9be05e80b7040b 0xf1a1b9c5331295)))) (q (q (q (w 0x184445643838716 0x248a082c257020a 0x8165c0867d040a 0x1ab4199813b031d) (w 0xd941b4867d047e 0x18e428781890856 0x19fc3d2413b8a22 0x2a1c202c79b04af)) (q (w 0x27622a8c4cb0857 0x2e42418b3f005a 0xcdc14181c50552 0x2e043cd87330cfe) (w 0x1e544b8879f0ea2 0xb7c2658a870612 0x168c494465d8aa2 0x71c10249d98b4a))) (q (q (w 0xa9405c8971037e 0xcec141885d16f2 0x1ff43df88330672 0x1bac50f82e2840b) (w 0x1ff44198b810cfa 0x25c43a8865d040a 0x1e543cf87270cfe 0xc242658a870f36)) (q (w 0x81619c83370676 0x1202171c9e51395 0x259c33e465d8862 0x134c26a85a50ce2) (w 0x25c43d08a870c46 0x1e9436986dd13c2 0x214c3ef881b0612 0x14cc53646eb911e))))) (q (q (q (q (w 0x2cf630a890a93cb 0x3ac2414b59946e 0x14dc05c865b0d26 0x1ccc34182a90a72) (w 0x7145ac879b0cfe 0x1f7c40d82830612 0x2d6649f867a8d27 0x223c37582df0d25)) (q (w 0xcec19b8339040a 0x255c3ca4205820a 0x132c375ca870d27 0x8c44b486d296f3) (w 0x2e4154496996ca 0x2e262d28670970f 0x8c433c86cb0445 0x134c26a8585035a))) (q (q (w 0x1bc4543862305ea 0x1ea43d38683131a 0x1f7c14183090c7a 0x2a5c4844b8b90a6) (w 0x161459e4b8d8b82 0x2634378862305ea 0x18ec3d487a70d06 0xa0c1848b8b171a)) (q (w 0x95c3d44b3d921a 0x8145bc8b3c9717 0x5ac2884205820a 0x26940c78514967b) (w 0x1a8c33b86ad171b 0x1ab63d4874f0d52 0x1d3c3578b8d1245 0x16944964b8d8f52)))) (q (q (q (w 0x284354812e971f 0xa0c5b282a50cc2 0x29605284829723 0x1b4c17d89e1025e) (w 0x2e344968b650462 0xce419d82830d5a 0x2c0c25286ad8de6 0x2a1c26783090c46)) (q (w 0x245a5c9c8270fd6 0xcec31c859f0c2a 0x88a5cac7a90672 0xbec36586390b02) (w 0x209c5ca4b978cf2 0x1b6c34f810c972b 0x6c3d989651733 0xa0c5c98b95003a))) (q (q (w 0x2e5604f84829727 0x95c5c94b9b818a 0x2e5a5c9c40510be 0x21745b28b910376) (w 0xce419d828312ca 0x188c58187a90de6 0x1e6c54384cf0612 0x12943eb86ac8377)) (q (w 0x188c5818b8e8d5b 0x2e5e54384cf0612 0x1ab45cb8b5f0f75 0x2c0c19c833b171a) (w 0x2a1c26783090c46 0x2d7c3fc46ad8f36 0x1ab63568b9d9026 0xce419d8b971245))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e30a88f8972f 0x18e44f0865d172d 0x6c3d9810c972f 0x121a5cbcb97003a) (w 0x2e5c5d0c031005a 0x1b6c4f0869f0d5a 0x1e6c3d481bb0da6 0x161411141bb894a)) (q (w 0x133c5a485148b0b 0x6ea356cb81134a 0x2b6410541bb84ae 0x1d3c34e86bd021e) (w 0x20ec5af882f167e 0x23c04680911096 0x2e4c19b83350376 0x188c2678b8e8377))) (q (q (w 0x2a7c5c6820b950e 0xce419d83090f36 0x95e42f88270fd6 0x10c4062809f090d) (w 0x24b433089230d1e 0x27e0e285a50552 0x1fac19c833b0506 0x1ccc33f885f104e)) (q (w 0x2a1c2678b0304ae 0x2b3a56cc3090c46 0x24b43578923031e 0x217c41387eb0b4a) (w 0x112428a4b8f85be 0x2e5e3578923031e 0x24b45cd81c10551 0x23bc5cb8ba38d16)))) (q (q (q (w 0x2b6431c4ba58922 0x133c5c7874b12e2 0xc245438b030c46 0x95c39983390676) (w 0x2cc23c4ad985be 0x23ec5c7c1c50552 0x12dc26784d1174a 0x1e7c4b887510276)) (q (w 0x19fc3998ad90f2a 0xa0c184861d04ae 0x1fac19c833b066a 0x21f4470885f104e) (w 0x8140dd88fb05be 0x244a5d2c10505ca 0x9f42fd4ba78b6a 0x2eae0e282a89753))) (q (q (w 0x1f5c31c859f173d 0x1d445674b9f9096 0x63c3998b9f0f5a 0x24b43578b8d1246) (w 0x2c0c31184cf0b4a 0xce419d8309150e 0x1abe42587d7173a 0x1ab649686ad1245)) (q (w 0x19f40758431090d 0x2e5406286890d22 0x134435681c10552 0x1d4431c813b099e) (w 0x1e7c33f873312e2 0xb94357879b0f2a 0xcd414183090c3a 0xcdc5ce83390676))))) (q (q (q (q (w 0xb7c46b884b0fae 0x26bc5cb40eb8376 0x2e3433f8733013e 0x188c26785a5125a) (w 0xa0c1848a871606 0x1eec41783390676 0x1a2c5cd82a8813f 0x13443568b970382)) (q (w 0x25c43a8813b099e 0x1e543cf867f0e66 0x1eec438809f0f36 0x124c247882f10de) (w 0xc2430e82e50c0e 0xce419d83350506 0x3ac16f809f973a 0x81408281bb174a))) (q (q (w 0x248c399865c81d7 0x159c44841bb971a 0x121a32ec5bf0863 0x1ccc15283c901fa) (w 0x18e43d4867f0e1a 0x3f61d184490cba 0x1efc41983090415 0x15f454b88188417)) (q (w 0x8bc111892d0712 0x2d409782fb034e 0x19fc377885d054a 0x82c3cd87950eb2) (w 0x1efc41982830612 0x2bfc33f8a9e834f 0x248c35486cb034e 0xc2407e867700ea)))) (q (q (q (w 0x3f63fe88330506 0x1ccc1e48103090d 0x197431c87a90e1a 0x112a081c3a30892) (w 0x86c2e141a7899e 0x121c09783a705f6 0x3fe14180ff016a 0x24b407f81c70551)) (q (w 0x25c43a88639034e 0x1e7c33f87330dde 0xc24105879b0f2a 0x1aa449187bf0506) (w 0x40c03a877b0cee 0x144207fc7fd1066 0x2c0c0c6879f0ea2 0x222407e80ff09a2))) (q (q (w 0x181c5af848f10ce 0x3ac44588950c0a 0x1294082833b0672 0xa0c4b440eb840a) (w 0x3fe5c5863c81fb 0x1e5433f86ef0ffd 0x120a081cb030f36 0x1a8c052812f02da)) (q (w 0x133c2d2820b8ce2 0x2a1c581862305ee 0x1e9c399898d0de2 0x1f5c425863d0f52) (w 0x8be25282830612 0x1454087803d0899 0x1cc0b68167018a 0x1ce5c8871f0d1a)))))) (q (q (q (q (q (w 0x40e14183090205 0x2cfc49680730ce9 0x259415282f70142 0x1a7433f86f10ea2) (w 0x18f43d487a70f5a 0x2a1c31184cf01fa 0x101408182830612 0x1dfa07ec4a500e7)) (q (w 0x2840624103801a 0x19d434681c50552 0x82a225c7eb10be 0x181c2498b3f0f76) (w 0x188c26782310896 0xa0c1848a871606 0xbdc17a898d094a 0x19fc39986f10ea2))) (q (q (w 0x18f43d487a70f5a 0xc2411780fd05be 0x3439d40fd8506 0x121c1d384308417) (w 0x2224052812f02da 0x22543028607091e 0x133c11886610d52 0x2c0c31182f705ea)) (q (w 0x1ccc4c686f1150e 0x1efc31e87a90f4e 0x3ac07e888b1066 0x129414181050612) (w 0x1b5410640eb840a 0x3f60e08b650466 0x70626b86610e89 0x53457f89ab0221)))) (q (q (q (w 0x103407e81c10292 0xa0c1848a870c46 0x21dc474803d080a 0x24343038b5f091e) (w 0x52647a88530fbe 0x2434117cb5f10ed 0x223c47a814905be 0x814252810501d6)) (q (w 0x5c40b5810e81d7 0x11241d183c88293 0x2492202c923040b 0xa218c42f06ea) (w 0xfbc38d80510fe6 0x135e25e842a8007 0x1baa2a8c55111e6 0x135c482465d897a))) (q (q (w 0x19f40a28b308d13 0x2cfc5c085110d17 0x3f449684048d23 0x21d43038aad007a) (w 0x1f6c40b884f16be 0x2a1c581840d097a 0x1b7438787a10f1a 0xce434487a50db2)) (q (w 0x3fc2a882e50676 0x10aa07ec0eb020a 0x262c4f744058986 0x101447a87a50da6) (w 0x41407e88ff121a 0x6a421840fd81d6 0x101605c8683094e 0x219c28880fb0905))))) (q (q (q (q (w 0x2254202888b16be 0x1d4442e82a50c72 0x19fc39986f912e2 0xce43cd87950f3e) (w 0x12f432e8a870676 0x20cc3df87fd111a 0x41418480fd111e 0x2bea07dc0eb0506)) (q (w 0x4ec46c40fd8996 0x1c62202c817109e 0x1194288850f0806 0x10bc2c48375024e) (w 0xa0c34184a70952 0x235a218c7270676 0x10c442588130276 0x25c43a884050c72))) (q (q (w 0x1e6c3ca879f0df2 0xb9430e80fd150e 0x101619c833b066a 0x1e7c4b887510275) (w 0x217c4708a870f2a 0xb9430e8b23104e 0x3ac19c833b066a 0x10c607d82df020a)) (q (w 0x27a2a8cb5f10e9 0x414202843108c6 0x27e07d82df01d6 0x18e4217812b1655) (w 0x1be44b884a70952 0x2a1c3cd87950d06 0x21dc5af88f50986 0x1f7c42988ff121a)))) (q (q (q (w 0xcec19c809f1036 0xb7c0758283020a 0x26ec543409f81f6 0x154407e86ea880b) (w 0x1012218c65d120a 0x2d7c47a863d0986 0x10c447f890d10ee 0x3ac08282df013e)) (q (w 0x287c09d409f81f6 0x14440808482880b 0x222c44a8b5f10ce 0x1ccc4b88751080a) (w 0x1e543cf88870e4e 0xcd419d83390f36 0x223425e865d150e 0x27c44788330ffa))) (q (q (w 0xb94082861d01f6 0x1854454409f81d6 0x25c431c85bb01d7 0x24b449185110e96) (w 0xc341b281890b46 0x189431083030616 0x132c41b88010f86 0x227419c833b066a)) (q (w 0x20dc400813a81f7 0x6f42a5413b913a 0xe3405b826f0216 0x248c496867d08d6) (w 0x248c3e1892d0b46 0x63440088371702 0x1132137c4cb0a22 0x9bc02784059446))))))) (q (q (q (q (q (q (w 0x2e0433e871d0a1e 0x1c9c4b887510276 0x1e6c3ca879f0eb2 0xcd419d833901f6) (w 0x2004440861d05ca 0x63a027c4cb106e 0x102c33086b302d2 0x1d4423284830a22)) (q (w 0x1ea43d687270e66 0x13c41b87c30c7a 0x1894186830b0c42 0x343a441698996) (w 0x9be41c800b001e 0xd2c13784250809 0x62444e83650692 0x101c496871f0a22))) (q (q (w 0x1f0c41b84cb0a1e 0xa2439282c4880b 0x1d4428884051132 0x1ea43d687270dc6) (w 0xc2c18681690c7a 0x132c31286210606 0x13c34988a5009e 0x103c230404f914a)) (q (w 0x25c43a8813a82d3 0xce407d87950f3e 0x187417283350676 0x24b4376413b8996) (w 0xc2c18682e10b46 0x1e9c4c686250c42 0x1f0c15c813b0c7a 0x226209dc4cb106e)))) (q (q (q (w 0x13c452813b13e2 0x102c0748b4885c3 0xc3423284830a22 0x1d4431286210616) (w 0x1eb43938733131a 0x226417087a90f4e 0x132c41b87c30276 0x18f209dc04f114a)) (q (w 0x119a07dc8a501f6 0x132c3938511020e 0x3ec3cd879f0ea2 0x3ee027813b114a) (w 0xc0c185830d0809 0x26343a886250c42 0x1ea43d387ad0e4e 0x4ec16e889901f6))) (q (q (w 0x22942658881009e 0x10bc5958682809f 0x12a4253812b05de 0x3ee3cd87950df2) (w 0x248c37c874b1701 0xc34174892d0952 0x1e3431282370b46 0x18e419d833901f6)) (q (w 0x20043e182e50c7a 0x228c45284cb106e 0xfbc213850e820f 0x1a0c38d83750b06) (w 0x100418682eb00a2 0x189425484a7046e 0x263438287510f1a 0x41c3d487a70f5a))))) (q (q (q (q (w 0xb94265804f1146 0x13e41b87c3114a 0xc2c083c5a50c45 0xc2c203892e8277) (w 0x1894310850f1702 0xb8631e83390676 0x229a175c09f1155 0x24b449185671396)) (q (w 0x109e1448b4a880b 0x1012218c5a50f15 0x20dc40087c30b4a 0x18145b380ea880b) (w 0x21a2075c09f05d6 0x7742ab446b96be 0x159c4538533074e 0x123c44f84491246))) (q (q (w 0x20dc40086050c0e 0x143c0c58407125a 0xc2c186846b0a22 0x20dc3e186250c42) (w 0xce4491446b931a 0x17044cb45518676 0x160e2b388a7074e 0x5cc08480a5018d)) (q (w 0x160c49180e30316 0x24b433a868d0aa2 0x227c01e82050276 0x21a43028607091e) (w 0x20dc40087c316be 0x8c417a41739142 0x5ca2c1c30b0c46 0x1d4423584cf09a2)))) (q (q (q (w 0x1c343998a6f131a 0x1e9c3d687af0d3a 0x220417580eb0f52 0x41402788a1114a) (w 0xc3420240eb813e 0x3ec3c686250b46 0x18e4302833b0672 0x20043e182e50c7a)) (q (w 0x229445184bd106e 0x29bc3a8846a81f7 0x3ec3d487a70f5a 0x3ac45184bd1156) (w 0x2204452804f1142 0x2382027c105013e 0xc1c514409f8c92 0xc1c57e40eb8506))) (q (q (w 0x7cc16740fb8506 0x5ce0fc8564820b 0x12a20f9c03d078d 0xcdc49b42eb824e) (w 0x11ae52e8474880b 0x13a175c4bf05d5 0x3fa04fc91b013e 0x2c8c21540ff9726)) (q (w 0x3fe486889501fe 0x6ec33f87331745 0x1fac184828304ae 0x18e4231885f104e) (w 0x133c31e83390676 0x3fc16f890d09a2 0x2eaa0ddc09f112a 0xcec41382830d22)))))) (q (q (q (q (q (w 0x19fc3a8863d0672 0x6ec543879b0f3e 0x3fc48682df0612 0x2b620ddc895013e) (w 0x1e9c4c6890d08c6 0x27c44a80ff0376 0x160c22582f684af 0x2a1c58184cf04ae)) (q (w 0x1e9c33f898d0de2 0xc2414181bb0f52 0x3fc48682df08c6 0x119a0ddc895013e) (w 0xcec19c82578d22 0x1c9c31e8827121a 0x1d443ca89710f36 0x24342658a870f3e))) (q (q (w 0x3fc16f81bb11f6 0x238a04fc09f112a 0xf341cb40ff8c22 0x190404f41bb86ee) (w 0x1be43a5444b809e 0x27c327804e8b07 0x112e22588e30d13 0x2e22348c49b0f1d)) (q (w 0x2a1c5818623099e 0x29fc28746938612 0x23c28946a3950e 0x185446f46af8126) (w 0xcec36e87a10b3e 0x202c42187cf0672 0xb7c3d286d31326 0x1b5426b88d88dab)))) (q (q (q (w 0x197403944d785be 0x1ce23182df09ae 0x16fc1d28a911395 0x152453e82a8874b) (w 0x1a4c3cd87590cfe 0x71429983a50cfa 0x159c2b988dd11aa 0x202c43784930c12)) (q (w 0xcec19c87cf1086 0x2e3a26bc3090506 0x21bc5438493096e 0x1ea43d3867f131a) (w 0xa0c03984d70c7a 0x12dc21540738612 0x1a24039442b85be 0xa92039c44b013e))) (q (q (w 0xb7c50a44d7936e 0x25c43a882570cbb 0x1e543cf87270cfe 0x202c2658a870f36) (w 0xcec19c864f11ae 0x2a1a12bc3090506 0x2de446b4689936e 0x13c03982570c9e)) (q (w 0x221a039c44b013e 0x1cc04f804f0c9e 0x7145c3810a80e7 0x6b60d6858484af) (w 0x27c039864f11b5 0x2cc23e409f809e 0x16161d084808897 0x1a4e1bc8411072d))))) (q (q (q (q (w 0x76e29e81db0aa9 0x9cc119830b0c45 0x1b5604f88aa8467 0x143c376ca7f0c41) (w 0x1c9c39284828e33 0x69c338471b8e66 0x1892392c74f153e 0x18223a2c4d1061a)) (q (w 0x193c44e477b8ace 0x13e027809f0daa 0x24a20d5c1ab0445 0x129c09581270982) (w 0x14439046d5895e 0x1e3e29d87368f1b 0x834104824d04e5 0x1f7e27684788f5f))) (q (q (w 0x14ba3eec6110fb9 0x1e023fec0970136 0x298429847ff8a6a 0x11fa40bc0970136) (w 0x9401487d909da 0x1ff640b87fc88ff 0x19ea40bc19d06c9 0x125430348399272)) (q (w 0x181a4c5c65112d3 0xe2c4bd49938916 0x265e16f80bf12f7 0x23e24d7c6510c0d) (w 0x286a4dbc87b1412 0x2fc5c14a098e66 0x28a647c88ed142b 0x1a121c1c03d0705)))) (q (q (q (w 0x49c0624a5d8cd6 0x1b343d04a618256 0x1e5437c84a694fb 0x43c350873894ff) (w 0x25945cc87ba9523 0x6e00e801b1372 0x235a4b2c65116bd 0x95c4914aad935e)) (q (w 0xd9c2f5853084af 0x9f42fb4acf82ae 0x21fc329881695b3 0x2b3c4d04afb91c6) (w 0x35a567c6470c6e 0x14c40ce82d10156 0x2b3c4c1832908ba 0x238432384ed08f2))) (q (q (w 0x218448d88fb117e 0xcdc19a804f0fda 0x2b3e0ce812281af 0x11257ec45d0a61) (w 0x574298812308be 0xda411f833302c2 0x7145c24045833a 0x2fc16f860f122e)) (q (w 0x205e323881710fa 0x21f42d989950cb9 0x14c41ae819d0bee 0x260c278845d0b5a) (w 0x238432388170606 0x35c3f688611236 0x35e19a8283009e 0x2b424cac37f0895)))))))) (q (q (q (q (q (q (q (w 0x2bfe290836704fa 0x18dc2cb81c50e0d 0x1c1e32384ed166e 0x2384383881711f5) (w 0x1c1e48d83350506 0x71429a899b10b9 0x123459b887d05be 0x252c47748178506)) (q (w 0x1b4c32e887d092e 0x245c29a87810eaa 0x23ba591c1c50c1e 0xe2c48985f10ad2) (w 0x1e042348533140a 0x2fc36986db0cd6 0x2c8c47d4a058cba 0x246c1818283102e))) (q (q (w 0x35e02780d70e0e 0x180c0ab85e30a61 0x1f7c27686371342 0x19343fe847f155a) (w 0x23e44b088f688ff 0x122c302860f0ace 0x11fe326847f0e0f 0xd923efc64d0c0d)) (q (w 0x205e32689a10336 0x193440b8aff0c6d 0x265e0e28996902f 0x2a8440b87bd0faa) (w 0x125424c864d066a 0x21bc4cb88d4902f 0x1f7c24c8495102e 0x1f7a23fc28308fe)))) (q (q (q (w 0x1c1e32682830e0e 0x205e0e288391295 0x19744db88710a6a 0x14d4514499788c6) (w 0x21ea4dbc4630f02 0x1b6c33589b70ffe 0xc0c30789970da6 0x2e0a3ffc4950932)) (q (w 0x2fc32e86db0cd6 0x1c1c3ff87de932f 0xa9a23fc28308fe 0x23c40e289fb1356) (w 0x2fc16f860b0ae6 0x1a6c4ba8b828e0f 0x1c1c24a88f113f6 0x2bec1b28189017e))) (q (q (w 0x264c47e83350506 0x1c1e23f864d11c6 0xe2c299883912d9 0x15cc48a88f1038a) (w 0x264c47e860b0ace 0x265c47847ff8c9a 0x1ffc24c849510fe 0x264c47e87070606)) (q (w 0x13c06b864d08fe 0x67443e40d78506 0xb7c3d2447f86ca 0x15a423589128e0f) (w 0x188c2d985970be2 0x24e44b887a10c72 0x1c1c36c86d30dba 0x10ac22f86530612))))) (q (q (q (q (w 0x50c0d582fa8857 0x1b3c36886c5125a 0x1694104820d0466 0x23bc01e81c5146e) (w 0x188c20687eb10be 0x1afc37787a1150e 0xa0c36c86d30dba 0x1e940d5c2df0612)) (q (w 0xb7c47d842b0467 0x10ae02780d70672 0x13c329833508fe 0x17142af446b91c2) (w 0x23ec24482328d7f 0x23ea119c33905be 0x11ac119887d091a 0x11fa235c0d7009e))) (q (q (w 0x241223fc8e10ca6 0x2a1c58c84c30c2a 0xa0c32e86dd0f42 0x13c23f86c58612) (w 0x11ae23580d7066a 0x117c31185971409 0x11443e447f8f42 0xcb4362842a808b)) (q (w 0x35c172861d08d6 0x194c19a87fd008a 0x35c30e846b065a 0xd2022c04f05ca) (w 0x6aa215c00d001e 0x8cc3d286dd08fe 0xc2419c828305be 0x109412b85488357)))) (q (q (q (w 0x28e421587550da6 0x46c06e80f101de 0x8fc13b833302ba 0x23bc47d83690716) (w 0x125c246819d012a 0x22fc0e281ab10fa 0x1fb4430882710be 0xcb432980450fd6)) (q (w 0xa0c02782e508d6 0xce419b833b066a 0x11606b83090c3a 0xb1a06bc1f10429) (w 0x1cda0d5c2c504a2 0x41a119c539050a 0x75c4bc4107861e 0xa1434142578c76))) (q (q (w 0x1c14254432d8a72 0x340058782884b 0x17f4151446b90aa 0x1d6433f85470547) (w 0xb1449986e088ff 0x1c1e39b86e08d8b 0xf823c1c3770775 0x1cac23447a188be)) (q (w 0xeac49247ff817e 0x1fdc2ab49338752 0x1742d84979890a 0x34c158499780be) (w 0x26de0e38a549357 0xb1437386ab14b1 0x1cfa502c0e513f7 0x287a514c4a716e2)))))) (q (q (q (q (q (w 0x295652c8935926a 0x24a2550c7810f29 0x1f52556c38d070a 0x15cc39e873b13ca) (w 0x1c00285670aea 0x159c3f24afb8012 0x5dc0d14aff94ce 0x296258cc123023e)) (q (w 0x28ba51ac0bf146a 0xe9c3428b238d56 0x2cc62458abc9657 0xa9259bc79b0c45) (w 0x180429442a58ff6 0x2ac413847fb8a5a 0x1cf452d873a9563 0x1c00285670aea))) (q (q (w 0x7144bd4a5b8012 0x14dc29c865692f7 0x158c2e681fa9697 0x9fc10c4b678aba) (w 0x2e0e011802716f3 0x11925c2c19d06d1 0x18844ba87370a7e 0x294400b4b87931a)) (q (w 0x1c00284b70996 0xd2416a4b898012 0x9d41364b8b83da 0x141c3e2426d83de) (w 0x9c19282b48f8b 0x1bec1894b8d804a 0x3a42414b8f8cc2 0x2e4637482c681d3)))) (q (q (q (w 0x1baa1b7c36f07d9 0x1f8428387491712 0xcdc0048007000a 0x2b3a1f6c7cd0f92) (w 0x1ef43f686eb8932 0x2e26012802305b6 0x2b3e0128023159d 0x182c57d847b002d)) (q (w 0x940048007000a 0x2e2414483090052 0x2fc36240298ca2 0x12643ec874101ca) (w 0x1c00280290916 0xc2419b82890012 0x1c002877f1712 0x1f241f687c50012))) (q (q (w 0x28143a040298f9a 0x2400380050932 0x26043e683370512 0x245c687491712) (w 0x3da1f6c007000a 0x14091811f0326 0x2812011c0250046 0x963e683370512)) (q (w 0xe9c362c5331551 0xa43ee87848f8b 0x1f7600280070012 0x1f6425c8aff0c09) (w 0x8c24d84930faa 0x1f843ee86450f7a 0x24014878507da 0x8e3e48005000e))))) (q (q (q (q (w 0x1d2401182db0049 0xa43c287c9171a 0x1dfc00280070012 0x8e0048007000a) (w 0x1bea012c64913e5 0x1e12014c3150cc2 0x38416243158c26 0x185c3bc40e1867e)) (q (w 0x1bee2dd867c87db 0xa040e2899b054d 0x1f7629980bf05b6 0x1f044c0c5751705) (w 0x28b23eec7dd140b 0x2e0a57dc6d30dbe 0xb0431e4aff8ade 0x134c33086b30322))) (q (q (w 0xa9431083110996 0x1ee400c8afb020e 0x1e6c36d869f12e2 0x1b4c36f80e10cfe) (w 0xb6c05f81c5054e 0x16641f641918502 0x1f9457f873b0322 0x1fb44eb87490fba)) (q (w 0x1400480270046 0x263a0c8c7c9000e 0xb0624d82a58c9e 0x14dc06080b913b1) (w 0x252c4bd82710a72 0x1ed400c82d9038a 0x661c582810f72 0x28121f6c499159d)))) (q (q (q (w 0x1ef416087d50032 0x275c3a487c90322 0x2401380230fda 0x119200cc007000a) (w 0xfb43f081918996 0x1ef416087d50716 0xb640e282a7017e 0x19ac36e89810e76)) (q (w 0xa0400c875d0ebe 0x1fb44eb87490f92 0x1400480270046 0xe9c57b4019800e) (w 0x186427d402783be 0x1874598805900b6 0x1fb400c801714a2 0x1c00280090046))) (q (q (w 0x1c0028023062a 0x1cac50f40198012 0x18443c24023817e 0x16e1c2865e80b3) (w 0x1202359c56f0c11 0x132c54346db8746 0x6600c87d08dbf 0x1892395c4c308cd)) (q (w 0xe1423247b58986 0x10a6214844e8f73 0x7f23e4c28d0e6d 0x5ac31e47dd84ce) (w 0x35e2b780d68fcb 0x1fb42ba8b830fa1 0x132c51187d493b3 0xfb43f089750582))))))) (q (q (q (q (q (w 0x1f840398703062a 0xb7c3c487bd07da 0x141c3a489d90e76 0x1c00280090fda) (w 0x27345aa801880e7 0x1ce03987a70e62 0x1e2218ac4931579 0x1d0416f87c11302)) (q (w 0x142838749062a 0x5c3bf8009000e 0x24003800500e6 0x1cee06e89b080e7) (w 0x15223dec4570be1 0x18ea1c0c3810a6e 0x257c3f647c18b6a 0x17f44a549d98fa2))) (q (q (w 0x296a4bdc1c512f6 0x264c3ec8a058716 0x1c28387490ca2 0x2fc4bf8009000a) (w 0x1d044c987d90716 0x1d243ea83ed0ca2 0x1c00280090a0e 0x132c02c808887db)) (q (w 0x1d7433584650972 0x141c3a4838b140a 0x1f8400380050012 0xb4c1a580f480b3) (w 0x22600c8005059e 0x3d4041856703f9 0x1f32502c007000a 0x22450289b5013e)))) (q (q (q (w 0x16400b83151302 0x14283874907da 0x1f4400c8009000e 0x143bf89d90faa) (w 0x273a02cc009000e 0x27345aa408981ba 0xfb612d8368862b 0x1f3602c85730fd9)) (q (w 0x1e143e6896b0efd 0x1f440048007000a 0x1f8426580228f9b 0x125414183090fb2) (w 0x141c1528749091e 0x2400380050fda 0x1f3402c87d100e6 0x132c49a84828047))) (q (q (w 0x123c24a87d90fc2 0x1428382a50e92 0x3743bf8009000e 0x1d040118703136a) (w 0x640048007000a 0x663e680590fa2 0x1400c82c10efd 0x1643e88009000e)) (q (w 0x1e3998482800b 0x2618880bb0555 0xe0a00cc2831565 0x12543014023874e) (w 0x1ce2d9875a80b3 0x2ee1c5897f12f5 0x14b2155c56b1365 0x5f407a43838baa))))) (q (q (q (w 0x136c21483c68a0f 0x1a244a745d5807a 0x1a2632889928c07 0x2ea3a4c5750c15) (w 0x6f4494475b817e 0x120a3bfc1c3037b 0x1e2c0de47cd81c6 0x15a41ee41bd9292)) (q (w 0x17142b0478b88be 0x1f560ab82b08fa3 0xad23ecc15b0341 0x55c1b347e183a2) (w 0x1f5619287d48fdb 0x4da494c2390449 0x14031493582aa 0x25ae002898280c7))) (q (q (w 0x27fa4c0c0051341 0x145654983800a 0x27360028b089343 0x13da4e7c00515a1) (w 0x143f444f7800a 0xe600280388fd3 0x20201bc005006d 0x1401a4081800a)) (q (w 0x1f6002807c806b 0x1fa404c0051011 0x14583407f800a 0x16002842a93b3) (w 0x1b12215c18101e9 0x6c58502 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17613853160288775911932482322849480708),(2,7600842271575050961040),(3,3448854),(4,93091900048575592447320089),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,954869784503271508),(12,32644797429122588878479401),(13,684577933243072517),(17,12101528029849228484633),(18,1139516821349040297),(19,3800358072197092548633),(20,307032101584110996091390001156),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(32,92369178460297),(33,109961364504713),(34,74960042400612920244740137),(39,123157383282747),(40,15089778950057228369924),(44,1153058409375604937),(45,119989023854011543407607812),(49,112161730035856),(57,127558851878951),(58,14942214005766452543494),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,25637085207),(74,13423149193),(79,1008905283852263477),(82,22951452691),(93,3136275286093304504340),(97,10182836931263069331474),(98,10182981046451145187346),(99,10182981059645553156114),(107,9187518980837935972488),(108,954848893111279762),(109,954862087519248530),(112,11437233557518980210713),(116,22951682079),(117,11363460092572981239833),(122,86871620378770),(123,100066162565266),(125,11363613216609780801565),(126,981901275388715101),(127,14698414204),(129,74961001748459372992938128),(130,104465886994595),(131,208915598319661),(133,1769969080590188548),(157,208915598368813),(164,10330460438842279403528),(180,1008921229322182856),(185,1071983718196240559),(199,1297054836638056472),(200,1531292599292960836),(207,864779649745649816),(208,1008894837821505688),(209,1008911880453079196),(211,1585335794821341257),(213,11437233557518980341782),(214,10994750414719189090347),(215,128451984121095870547787811),(221,128106796474565),(222,484580037162635844347011856612615077806084),(224,1947341606001797778061369811271684),(232,94569275629730),(233,98967322140834),(234,98967590576290),(237,1612349146650714147),(240,255039224581488759049312927748),(241,1008922878186094661),(242,10846928735012546469922),(249,12101392913613734617113),(250,1071983718196175011),(253,819750800968704162),(254,1035923583082487970),(255,1035927981531652258),(258,1477234009393668104),(261,510089935508051612032952303656),(271,7017978669840536462358482102829060),(279,9445854485206102966296),(281,27984830499),(299,210019002728487),(303,1153051262549885103),(310,71939609532131683140452521),(311,927840490963058740),(312,1603340845535633449),(313,167129056133164),(337,11363640238757300838436),(338,136903694819521),(341,130857387352233),(352,136902688120985),(368,520014602124711450491054257581354672766980),(369,6912860230),(373,1558298803491528733),(374,1720435534754897963),(386,3969683747824756420785956145820899327330009092),(394,25638387895),(406,28253265955),(407,14228742341),(422,105565935583414),(423,1040435979809480854),(439,12175256455500821782597),(441,1603338097897578532),(448,195717969240100),(449,77380071066480321991770272),(459,112163609419970),(460,116561655931074),(461,116561924366530),(462,116561924391109),(466,56631426146377),(470,837765199746654375),(475,113263121064130),(476,126457260597442),(477,126457663250626),(480,139101643554888),(488,8781713147908308115632),(502,9445602264932722991264),(514,11437247068867953836057),(525,1153052362061488304),(530,229254349152282),(531,1396148323836420118),(532,1513262256791060551),(533,105013562237074),(536,1603350193733214249),(549,120960574849045),(550,1513254010252525640),(551,1513262256791076940),(560,1008921229322191048),(565,8265069193209423577184),(575,15532644931812305838116),(605,1585320401255899209),(619,14056689230934203318292),(621,12101424440460393652249),(635,1139532216055201936),(642,15034212570),(643,85222352937106),(680,14462598669197799194630),(705,2892123),(706,22951829571),(719,517249969158873018266992701427225173475332),(720,9445602264933595324571),(746,831994841859101120185189605401),(767,28991832114),(769,4612100382032457539620),(789,16711917713),(790,1153060602559455335),(793,1121522765348282513),(811,14351864145614343290884),(812,486442641530585108),(813,14499438098204019703812),(814,93090424327064095132295193),(815,14647012050793696116740),(816,14794631044877875544068),(817,15089787958356128956422),(818,229256563884124),(819,2941038),(820,187473309761572),(821,3514709),(822,3547433),(823,441403346721996836),(824,14315015698961427202052),(825,3416427),(826,14610163604140780027908),(827,14794640053176776130566),(828,14942204997467551956996),(829,28454961202),(830,14351918195407746891782),(831,3449141),(832,14610172612439680614406),(833,28253634610),(834,28723396658),(835,869299194304995488),(836,136904298897601),(837,193132549993065121168972972038),(838,3252501),(840,136904701452441),(841,13624737989),(842,59380204978212),(843,1582161660512826952449269436645382),(846,3449113),(847,3514649),(848,3547417),(849,4612122918174146912309),(850,3219739),(853,3514711),(854,34897276692587550453281043164595659307010538651652),(855,193520556802065),(857,136904701575337),(858,3514715),(859,3252519),(862,3449129),(863,129208187412646),(865,98959737905157),(866,56629546901557),(867,3219755),(870,3547451),(874,470965917511218938237023897426234808778756),(875,7969898756287098986644),(877,22951878729),(878,3547445),(879,14020088499304699224117),(881,3449143),(884,3547447),(885,9187491964736656015496),(886,194072191795292),(887,3383611),(888,3416379),(892,3383643),(893,117572131616617501670113286),(895,3187007),(896,193137688850243785514731831302),(897,873800593164091450),(898,3416411),(899,20871659570),(902,3449161),(903,3481929),(904,3514697),(905,12212086874558538317828),(906,3219787),(908,563009333559525456),(909,1896066026362380313),(914,1039986903416344957671581024260),(915,3449173),(917,1531292598890307604),(919,188572754477088),(921,3449175),(923,27985199154),(925,12281438231),(926,1035934577795940454),(928,873787398353469464),(930,1711436584387567645),(932,140754200232105),(936,3514721),(937,900826588974825544),(939,3416421),(940,3449189),(941,3136275286093304504345),(944,1612380482732572742),(946,24092983358),(947,12654745688531666354198),(950,3383659),(951,3481963),(953,11437260579116945915929),(956,1053948976305422442),(957,16711999704),(959,1541626550355567458638367574507524),(960,27716763698),(961,126457663250629),(962,1135013769598091388),(963,873798394140835894),(964,106665514123410),(965,8523409182484178960520),(966,12433447803443052937220),(967,229255355883570),(968,136904701550793),(969,99517077930132),(971,2892119),(972,117110136438931),(976,8560302678878136615048),(977,136904902910097),(978,11363757331797856657449),(983,91889283015429224472543240),(985,1677910021),(986,1711436583985127484),(988,186923151433795),(990,9445804952208547782863),(992,210013902397502),(994,6912811058),(996,229254751510547),(998,22951485465),(1000,1058473471284658342),(1002,1139516820744839325),(1004,1008927823371681944),(1006,1035932928931324066),(1007,16711950552),(1008,6936791017816621072532),(1010,25635856415),(1012,1071983717927633042),(1014,77378373754336014173970581),(1016,923340188796805266),(1019,2941271),(1021,75264229467180991491211424),(1022,140752589619345),(1023,25692182694251661986512921),(1025,65289853509026811628535944),(1026,122605748281490),(1028,1008928925097934994),(1030,123160269275311),(1032,195720318378052),(1034,1603350194002083908),(1035,3615944684551130202153),(1036,13135135749246232125508),(1038,210019607298107),(1040,105565330595899),(1042,210019607330998),(1044,8634085152667758051421),(1046,196819762864166),(1052,23958667314),(1056,869299743725068346),(1064,981897980142665818),(1067,4665206772184756009858194104090628),(1070,11363464597822077575204),(1166,972894630655205529),(1167,3121509),(1168,196271215050844),(1169,14462598659850004201478),(1170,1582191371073917402547305542893572),(1171,210014103363639),(1172,837765199679496354),(1173,22971398560786951849508868),(1174,14499483139698522718212),(1175,1582216129875072045039775274549252),(1176,3137877),(1177,2089263990565602016948735816286212),(1178,851282594758877330),(1179,11437260579666835947545),(1180,3481957),(1181,59380205125682),(1182,186926976696405),(1183,3481959),(1184,1630363545428901930),(1185,1076469725167599760),(1186,3121515),(1187,1630371791967707210),(1188,195720318345252),(1189,1603335349118509092),(1190,3383655),(1191,11363757331797856657444),(1192,136904768757976),(1193,136904701649112),(1194,1139547607875887249),(1195,3383358),(1196,3121493),(1197,22952075343),(1198,196819494158374),(1199,16712007873),(1200,7181492274),(1201,3137879),(1202,1121520016569147545),(1203,25638387791),(1204,140754200305865),(1205,1139522868864327824),(1206,195719982514212),(1207,1711436584387829820),(1208,3383679),(1209,2924853),(1210,3416405),(1211,1535767609805930504),(1212,463924642386853910),(1213,107597534220988089853354004),(1214,2924885),(1215,196268530368532),(1216,139104126992528),(1217,8744810656961022754960),(1218,1044941227764793480),(1219,1153027620096778400),(1220,495452590436851762),(1221,136904298799297),(1222,3416445),(1223,140754200232137),(1224,1053937981860438181),(1225,140754200305877),(1226,120960573808661),(1227,138554371817629),(1228,990910679573176515),(1229,20737441842),(1230,1153027620230996128),(1231,25636036639),(1232,954862637811957906),(1233,3416373),(1234,25636249679),(1235,136904701575361),(1236,927846537807249552),(1237,117110606307481),(1238,3137889),(1239,136904298922177),(1240,12282150975),(1241,1071984270166646953),(1242,106115422937238),(1243,1603340848152879149),(1244,188421),(1245,3137917),(1246,9445872504002324308144),(1247,195729781760005),(1248,3615944684552136720404),(1249,495449839644426276),(1250,37782326334113491792052260),(1251,10921224623562902765576),(1252,3137893),(1253,25636429903),(1254,130307899752592),(1255,1139534415615328400),(1256,2941257),(1257,2924654),(1258,94905288805022433649508378),(1259,106115422920868),(1260,7600842276523591581840),(1261,1612349146651181129),(1262,1612349146919657545),(1263,2941285),(1264,3383639),(1265,50583239704596),(1266,255041340459950029028301619241),(1267,573502),(1268,6912811070),(1269,1071984270166843593),(1270,1860043277530087462),(1271,3383366),(1272,25636069431),(1273,1153027620231151785),(1274,196819964190793),(1275,139101174407316),(1276,77379554490082916455153817),(1277,2287648496959042560022),(1278,121510263562434),(1280,127558852403363),(1281,8560329682332281020552),(1283,99517010829460),(1284,28253675593),(1285,274854729019061305799199555590),(1286,196269000269892),(1287,486442642000486473),(1288,563009333626634308),(1289,4612172461069388390473),(1290,1531270607449530393),(1291,27808430049859721188638745),(1292,208915598762076),(1293,22952075337),(1294,486442641530626068),(1295,1531274456545533977),(1296,13134523179978826620969),(1297,186923151433801),(1298,126458804101314),(1299,1531270607113986073),(1300,414381199202009161),(1301,12752183335),(1302,11437233557518980268057),(1303,188021186420761),(1304,12148047933),(1305,53880029634585),(1306,25691887528331534368391193),(1307,208915598762044),(1308,3383318),(1309,12148047893),(1310,16980582632),(1311,16980582631),(1312,13208332681418425950249),(1313,1139540463198109884),(1314,1711436585126076501),(1315,180324806451208),(1316,1603340847549096009),(1317,196271215042620),(1318,4612172460519162609684),(1319,1612347497383739462),(1321,226506643882020),(1322,414377898653687833),(1323,1071983718196240547),(1324,22951682073),(1326,22884925490),(1327,208919893876828),(1328,83419239239165634297397269),(1329,50583239704644),(1330,50583239729222),(1331,56631023542345),(1332,15705358435),(1333,2810167),(1334,242661940067096226279310377001),(1335,3449191),(1336,3137895),(1337,3137847),(1338,4058747620857481674793),(1339,93090424309049696622772249),(1340,3440750),(1341,1603340847884443689),(1342,3121467),(1343,209463139852362),(1344,3121262),(1345,68726859595868),(1346,210564866080828),(1347,1711436584052023349),(1348,22952468550),(1349,32439351566358),(1350,1153051260939010159),(1351,193132549993065123368197554182),(1352,12654718653737749102600),(1353,60480052543558),(1354,60480052543561),(1355,17181909223),(1356,25637543998),(1357,17248821393),(1358,1044962116874772589),(1359,230905831235613),(1360,25569280050),(1361,16711876801),(1362,2809966),(1363,17249018001),(1364,6577242162),(1365,495455339551440964),(1366,1724175665335251888982071854546948),(1367,128656686538949),(1368,267415602438437107638873694244),(1369,32644797429120939409686569),(1370,486442641530626098),(1371,102266795630643),(1372,3615976216346933764137),(1373,210563053871159),(1375,981894675970039877),(1376,12986944727637813682245),(1377,17181909161),(1378,486445390779555913),(1379,1067476271016558792),(1380,106115154305177),(1382,1004408282839204014),(1385,1720480622986510395),(1386,229254751543349),(1387,127006345191593),(1388,9445804952206936907949),(1389,196819964190758),(1390,8781695137907845111984),(1391,16711688361),(1392,116561185939540),(1393,123156108107928),(1394,25636462695),(1395,136902687924377),(1396,210564866211900),(1397,954846689523851287),(1398,1711436585126076507),(1399,9187383865151929393302),(1400,130857454854215),(1401,7416352313939464470676),(1402,77379554359468630784475293),(1403,315282214042779673),(1404,77379960363497881261703329),(1406,9445746396616225038496),(1408,1153051262549876912),(1409,1711436584387518493),(1410,193528073035808),(1413,9445746397716005101728),(1414,1153049062922641584),(1415,9445602263833278390425),(1416,9445746381770938777757),(1417,5192910944804581875746944627310785),(1418,7969898756287098986646),(1419,130857387499718),(1420,67707815756635976940814472),(1421,1008928922883293336),(1422,1053942376752324662),(1423,117110941851805),(1424,8560293671679284551816),(1425,235849942229017),(1426,11437260581316170539046),(1427,12752183319),(1428,2801815),(1429,3800470672083515752473),(1430,1582171564033141253508066162376710),(1431,414381199201615892),(1433,131405062922434),(1434,27985240114),(1435,230905831325756),(1436,186923151433805),(1437,186923486978125),(1438,1585320401322893343),(1439,23623114769),(1440,3407982),(1441,1582216135013560243774555336785924),(1442,252562438029986288850331385860),(1443,139103254167648),(1444,188180185373013794954013704196),(1445,1751954682080706564),(1446,12544222869319833788441),(1447,53880029634610),(1448,123875410563966681466545386598760192196612),(1449,484616923300430480176672858228695234658308),(1451,571692156717827249231937126173444837261316),(1452,24092885042),(1453,562164749229097570219611947317471586861060),(1454,1612347497383387177),(1455,140754200207513),(1456,3407934),(1457,6577176626),(1458,11363460092572981370921),(1459,8560329690579020873890),(1460,17115392637100354808231985657279463428),(1461,25636069407),(1462,77379480572492335946268831),(1463,1531277205727518793),(1464,231453372358729),(1465,16644915299),(1466,129208187412678),(1467,16644792444),(1468,1044941227764777096),(1469,7139648368661107307413315910828036),(1470,1603340846676647972),(1471,12986944717192318984224),(1472,1720568578212331599),(1474,9445746381771072995481),(1475,1878069770264944690),(1477,869295345141883030),(1479,188185324230183448801647394820),(1480,15975132599651529965590),(1488,2801671),(1491,136354877792363),(1492,9445795942808658911405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457609,get4 s2457609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34007800b0e81 0x7c2a647419062 0x194c298454d8042 0x9fc2fd49ff88be) (w 0x3c3c34a058c92 0x1e1e41e800d0016 0x14442248147125d 0x19c2224c1a70a1e)) (q (w 0xc2418783410dfe 0x193c13e83628683 0x29262d18a488dff 0x294622f84890a4d) (w 0x129c0b781431659 0xa3c39b4143895e 0x1aa432f810b025a 0x95433b86811246))) (q (q (w 0x10bc0b780a1027e 0x1c1425384a90c7a 0x5d40a881368217 0x18a0a8c4b50c32) (w 0x1cda33bc42102c2 0x4c06c4a5b8a82 0xb4c3ee82d0957b 0x22bc5ae88ce9597)) (q (w 0x2b4613f85f2959f 0x185c12c8991055d 0x54c0ab830106c2 0x9661a1805d0562) (w 0xf8e1f0878307c5 0x1ff23c1c0d308f1 0x165c2fa49919536 0x48405580f695f7)))) (q (q (q (w 0xe7c5ba4aff8246 0xa0c420883c960f 0x1b8449b483d8502 0xa245ac48418e6e) (w 0x2cb62658a129613 0x1882598c9e11435 0x248440c4b558986 0x1e3422649218b32)) (q (w 0x2e0e2d186208f1b 0x14425c4c5990a8d 0x2ac4d04b8d8316 0x25c44b34b938566) (w 0xcd454c496793c2 0x159c5ba87a29533 0x12544248a1b10b2 0x1ccc240839f10c2))) (q (q (w 0x2e5654d87fd0f52 0x8c1d389ef0e11 0x212441a8859172f 0x20c424a85750ace) (w 0x18e42d985f910c2 0x1ff404d8099172a 0xe1c23248319536 0x1354312438789a6)) (q (w 0x19963328730972b 0x20c44c8849910c1 0x26465a1863c9063 0x18f45ccc1710905) (w 0x1ff424588609737 0x4da3fec831109a 0x2a6c3fe48318022 0x2a6e12989228ffb))))) (q (q (q (q (w 0x29ae49b8a6b145d 0x86410b81b103a9 0x18b6320862c973b 0x742003c0070f51) (w 0x6e41574b9f8362 0x14d451b85470606 0x159c54e4ba38b32 0x132c3328480953b)) (q (w 0x2e96249877a8ccb 0x21225d5c0f51595 0x17e42cb8573165a 0x18b4432864f0bee) (w 0x215404d80990b66 0x18b629988450ffa 0x2a161818a850c75 0x25c1b4836b066a))) (q (q (w 0x2154265864f0132 0x18b631688450ffa 0x15cc41a88171091 0xda441e86051586) (w 0x19142998099012e 0x18b4432895504de 0x1ec03c8077108a 0x21143228a968c5b)) (q (w 0x1a2a322c62d10b2 0x2e0459e82550e36 0x18f431c84670a22 0x1e7c39389710ea2) (w 0x132c310879b0f2a 0x21643228865153a 0x21543fa808b0c5a 0x1e44426408b8ffa)))) (q (q (q (w 0x22c42686330116 0x18ce55386068c5b 0x2aa2322c2810ee5 0x1e41378369107a) (w 0xe9c03d8099012e 0x1ee03b88591092 0x1ea41698a6f0ec1 0xcd418b863d06a6)) (q (w 0x1e403b836906d6 0x3d403d8099012e 0x21241d3849300ee 0xccc1b5407790b2) (w 0x11f406686170c1e 0x1e8c03b8013072e 0x21642998aa70c66 0x25c02a805300ae))) (q (q (w 0x213431588450132 0x17e2029c62d0116 0x26c04c85670b8a 0x211432780530f46) (w 0x156574863c80a7 0x218442280531545 0x18ec1288ada80a7 0x1cdc39840578b82)) (q (w 0x2cc18182b080ef 0x1ee14082c680f3 0x22e00881b11341 0x25e24880d30dad) (w 0x74204cc1e9059d 0x193c306409b8366 0x18ae5c8876a84a3 0xaca316c3090c45)))))) (q (q (q (q (q (w 0x44565463381a6 0x18f2345c9a11726 0x143a3b0c48712c6 0x1a843964773897a) (w 0x1fd600689d88f47 0x1fa23fec0531351 0x14c005800f001a 0x141e05785068fd3)) (q (w 0x1e2241ac9eb0fd1 0x14c006800b001e 0x2c007873c8f13 0xf6239ec053001a) (w 0x6cc494483d86fe 0xeb613083ac8367 0x293a0d6c2310359 0xdc45a242318a76))) (q (q (w 0x21263f18856908b 0x28d2426c08f151d 0xbc5b4485585b6 0x2166018893290af) (w 0x284a00fc01f0efd 0x804022477f8a66 0x8061888340808b 0x26da1a0c37116a5)) (q (w 0x15f440c43718b3a 0x215614088549033 0x11204fc293013d 0x14c3fa40458526) (w 0x85a430c2690feb 0xfc10c4865807e 0x24ce0c089429253 0xf7c1f084170735)))) (q (q (q (w 0x1e124aac3bb1287 0x14c006800f0016 0x39416d89fa8f0b 0x7b416749a98502) (w 0x23d426188fe936f 0x2c00240fd81fa 0x2bc09b49d980a6 0x27ee0e2888493d7)) (q (w 0x2262509caa10c41 0x2aaa51ac89b0512 0x8c2527c38b074e 0x14d440a4a8f874e) (w 0x2a760fc82ce902b 0x129c12a842f1415 0x25c437c863d0c72 0xe9c2da8aaa9417))) (q (q (w 0x2ba65408a18954f 0x2cb639b87a70c7d 0x7e42af4b45866e 0x2da60f5821496a7) (w 0x166429a84cb1421 0x25de01e89769423 0x14740cd89cd0bed 0xa24165451d80a6)) (q (w 0xa243b342cb866e 0x1e9c4934767866e 0x5a62198168975b 0x17cc22385970e31) (w 0x16943c644338bf2 0x143c1c6814b0756 0x119c24086210c4a 0x1ccc4c6875108ca))))) (q (q (q (q (w 0x1ea43d387ad0e4e 0x17c238cc4cb14ce 0x18da3c6c597088e 0x9f422e89cf12d6) (w 0x2ebe02985f30be2 0x17ea5d8c27d06d5 0x6742974bb38aee 0x2ede3298ad0976b)) (q (w 0x22a2432c57710c9 0x179c2944bb98b6a 0x5f44f545e78a56 0x2eee00980f493d7) (w 0x1d225dec7f7090d 0x3c38147498c9e 0x2efe029800d0016 0x4416980ab0f25))) (q (q (w 0x13ac27780629783 0x1840ea4bc380a6 0x2f1600980110736 0xb4c2b189330abd) (w 0x3c105493380a6 0x174c1c1420b80a6 0x174e2658a188707 0xada5e3c0cf0561)) (q (w 0x1dfa5e4c247048a 0x110c52b4bcb8b32 0x3c0814a57887e 0x90c0ea410380a6) (w 0x2e2629a8b88979b 0x18a5e7c1591355 0x2f4602984e909ca 0x15a42e583b30ac1)))) (q (q (q (w 0x2f5611b8b8e97a7 0x10a031c05300c5 0x14c020404380a6 0x25ae029896a8083) (w 0x260a4c0c0531301 0x14c4e6498380a6 0x273e02989ce939b 0x3a27bc05309ed)) (q (w 0x14c005400f80a6 0x36029800c8017 0x19da002c0530009 0xe9c554405380a6) (w 0x2f5e1a182ce8cef 0x18a5ecc3e7125d 0x14aa18cc31b0632 0x2ccc2b145ed8bda))) (q (q (w 0x13bc4e64b338abe 0x16d4333882c89df 0x15e424786088ccf 0x2f76068806297b7) (w 0x2f7e191832100c5 0x1bea5f0c56b1409 0x71c01446fb8b7a 0x215426584cd0992)) (q (w 0x11e2014ca5514ee 0x20d2264c48d1786 0x2bb25f1c55f03f2 0x1740e84be5931a) (w 0xf2a5f3c9a101b2 0x67a1e5c3c70852 0xc0c4b7419f82b2 0x172c2e689d88853))))))) (q (q (q (q (q (q (w 0x2fae4ec82d297d3 0x2fb61a587fd0692 0x17da114c2790451 0x24cc56b4bef84ba) (w 0x2fce0f8856b17e3 0x15942e585cd0019 0x2fde07882d497eb 0xbda5fcc2750421)) (q (w 0x29f6184862d14fa 0x2d425fdc79b0ba5 0x73c15b4b51824e 0x27e622f89f897fb) (w 0x2f1a5b4c1cb16d1 0xdf25ffc06317be 0x30061c783dd081e 0x85a601c73114b1))) (q (q (w 0xda2602c27f0ad6 0x194c57e4c078692 0x7742dc855495fb 0x2ed63298bb48b73) (w 0x302602f80610665 0xe9c1e187110d09 0x303626588da9817 0x303e31e89c90a89)) (q (w 0x245a608c6550bed 0x1522609c7591032 0x2e9c48b4c158eb2 0x270e53489c3174f) (w 0x246c3e089c91031 0x237a3e0c9171226 0x205448d4c179032 0x7144494c19922e)))) (q (q (q (w 0x152440c8c1b9152 0x1d6460fca69183b 0x308e3d4863c9843 0x308c60aca691829) (w 0x309630887c09847 0x295c25a4c278c2a 0xd4c19a837f184e 0x541cd805f026e)) (q (w 0x21c042832f0022 0x541cc85730c32 0x30a65ef82ae984f 0x30ae47c853b11ed) (w 0x27522aac53b0aa9 0x27ec61149d58506 0xac4616c04f1136 0x181c1aa8471185f))) (q (q (w 0xdfc2ba864f0bee 0x110c52b87c1066a 0x12d430a86110a02 0x17c2088417026e) (w 0x4419a837f072e 0xd4c1a88c27002a 0x10460428619010e 0x84252bc04f11a1)) (q (w 0x17da114c1b70452 0x54c09b4c31887a 0x3540e680629867 0x194c5284c359852) (w 0x3d261bc57714ae 0xb4c11481c917ba 0x30da0e4c01103d2 0x8a623c8c350ae6))))) (q (q (q (q (w 0x14040e4857314ad 0x21423c8c350452 0x21c1a98351010e 0xf5c1ca8615010a) (w 0x1864613841107aa 0x1ff413181b68393 0x5fc25a41b7801a 0x6de0db8229830a)) (q (w 0x308a1ebc9570ea9 0x17da208c1b9066a 0xedc0fa4bdd8ca6 0x308e0e4826b002a) (w 0x9ac61183cd03e9 0xdfc20881b683eb 0x18540fa81c9155e 0x12d430a8aae836f))) (q (q (w 0x320fac18502fe 0x6de0e481f5036e 0x7261e683770731 0xcc602f80610661) (w 0x7242b2837f1849 0xf36133826b066a 0xe72208c3350f81 0x1fc2611c3d3082e)) (q (w 0x1fc61cc839d0026 0x230a612c57714ad 0x30de1578c27809e 0x1934030833103a2) (w 0x15d42fb839d0c9e 0x97461181b70ae6 0xf361e6861104d6 0x17da619c0ad1865)))) (q (q (q (w 0x174c4864c398c92 0x263447d89171236 0x30ee280863d0f4e 0xcd461d87fd17d5) (w 0x30b261dc18506a6 0x17dc0e88355055e 0xcd432785750ace 0x3c03085010886)) (q (w 0x308c1bf8399073a 0x6141a881b71876 0x15cc1e6832f096a 0xf3419784b51876) (w 0x149c3c98c24985b 0x1f745f584450bae 0x30cc1a985690aee 0xf542b984b302fe))) (q (q (w 0x6dc616817f0fe2 0xf3461181c9065e 0x74c12441c98c22 0x72630c81c883a7) (w 0xf361e9841708c1 0xf342fb86010ca9 0x24642da89148967 0x2fae2b287c08baf)) (q (w 0x2faa612c087076e 0x12cc2458c2506ee 0x9ac043833506fe 0x11e41ea825d04ce) (w 0x12ce0e480831866 0xac452b856b0f81 0xf342fb860106b2 0x15ea5f5c33506fe)))))) (q (q (q (q (q (w 0x4dc2b28155130e 0x14941cb801306ee 0x122c5ee8653082e 0x9ac04384b317d6) (w 0x11e41ea825d04ce 0x12ce0e480831866 0x124c16980af01e9 0x15941bb83b697d7)) (q (w 0x2abc25984b4984b 0x2140fa44b3810e 0x238c1eb8c1683eb 0xf342fb86550ace) (w 0x15a461243d786fe 0x21c1bf87c10cab 0x145c28c85f6955f 0xcd41338aae8a33))) (q (q (w 0x7d41a88aaf84d6 0xcd41eb85190fbe 0x12cc12e826b010e 0x14221ebc1f506a2) (w 0x1e4c52b4c25810e 0x1a4c25a8c33185b 0x1f040fa85690ad6 0x12d261dc33506fe)) (q (w 0x1a4c3ee860717d6 0x15cc2ba85670c9e 0x30625f5c1f51876 0x306631e87a90eb2) (w 0x2a8c3e04c3b8ace 0xd546174c3b9876 0x15d42b3864f0bee 0x142422184371832)))) (q (q (q (w 0xdfc5f58c3b08e2 0x7240fa81b7066a 0x30941a94beb87ae 0x2fac1a984b303ea) (w 0x115c3f44beb83ea 0x172c5ee45d98bb2 0x14b40a8835b0016 0x1a4c3e086530bb2)) (q (w 0x7d419a837f14a2 0x2fac34483490ca6 0x303a0e4c1c907ae 0x1e143bc85350b32) (w 0x724280800f0016 0x6dc19a837f0692 0x6de5f583d703ea 0x244c0e4c599154d))) (q (q (w 0x176648b891b11de 0x7d40db8aaf06a5 0x1fa65dc88a68f0b 0x12cc28c86070f09) (w 0x6dc1a9826b04ba 0xf5c0fa8beb0ca6 0x7d64fd889a836f 0x6de30c8611036d)) (q (w 0xb4a1ebca710461 0xe9c0f944b39726 0x1e165ef82b48a33 0x27ee4668acf1109) (w 0x225a53ec28314f9 0x2464460891516ba 0x244428c887a954f 0x92228cc8ed1126))))) (q (q (q (q (w 0x18540db4aaf86b2 0x2b3e2cc88de836f 0x10462b985690821 0xdfc0db841d073a) (w 0x19ac23288fa9773 0x9f461c4beb8eba 0x2ee63088bb8981f 0xe5a1a9c08706a5)) (q (w 0x1074273837f0822 0x2aba208c1b71772 0x30444e18ad90372 0x48c5d549c3866a) (w 0xd340d18575012a 0x68c3278ad88347 0x541c885651386 0x9741e684110026))) (q (q (w 0x20c135826704c6 0x11cc26e837f010e 0x13a423684e717a2 0x6dc20e81bb1772) (w 0x139c19a8c188347 0x6ee0db8bb906fe 0x295c12ecbdf0561 0x233c49088d284c7)) (q (w 0x6041694267809e 0x1f745518351069a 0xe5c00a85750ace 0x6dc20e8bb908da) (w 0x6ec2b981bb0346 0x6de1358bee8347 0x68a0ddc3091139 0x26a443e41a38c2a)))) (q (q (q (w 0x21b21a6c8bf1156 0x2141a943cd81ca 0x57c0b082b486a7 0x234454388aa8823) (w 0x2334013886c88db 0x22bc442889b118a 0x15962bb839689d3 0x11123eec573072d)) (q (w 0x18640d149218a02 0x26a650c88de8347 0x27f24e1c01103a1 0x7144564aaf89ba) (w 0x2ee64f582d09757 0x234445f83370f81 0x26344d488e28f83 0x12d402f8bb897df))) (q (q (w 0x1f025dcc693072e 0x15a425a89eb05a2 0xe6c1cc832f00be 0x33401a432f86fe) (w 0x295c4f5c2d1186a 0xf542bb839508f2 0x2042197c32f1772 0x233a608c8bd163a)) (q (w 0xcdc60c4c2f902a 0xdfc60cc8d1117e 0x30ee2da89269873 0x234c48a89191182) (w 0xcbe1978c38987b 0x30e61ea83d30a4d 0x194c61c8bb91831 0x23840d1837f065e)))))))) (q (q (q (q (q (q (q (w 0x30b40e68784865f 0x1594131478594ae 0x10744fe8473155e 0x2022131c8e1065e) (w 0x1e0c0668805069e 0xcbe258847914ae 0xacc16781b10f25 0xe64197847114ae)) (q (w 0x304419b8c2e865f 0x234c19b88c0869f 0x15ec1978c188acb 0x15ac2ec432f86fe) (w 0x2fea197c37f065e 0x246c48688fb1826 0x2382404c37f122e 0xe5423c8a5713d6))) (q (q (w 0x15dc3e084b11012 0xdfc19783d50ad2 0x1952197c2630346 0xb5a32ac5cd03f2) (w 0x1600580050fea 0x26dc4ec46558caa 0x140c32a857b05a2 0x9dc5ee46558a02)) (q (w 0x1d944ed48098b9a 0x23c448a856513d7 0xdfc32a8c1893fb 0x98e131832f0346) (w 0x244c40c85b513a5 0x15a41bf89171236 0xcdc45a426384c6 0x98e3088262865f)))) (q (q (q (w 0xad232acab71469 0xc2417d42b59866 0x28d60cb89fe93a7 0x22ea131c61504c5) (w 0x2422557c8cd13e2 0x2ac01a4ab78996 0x2fee14488be9773 0x1fb2609cb3f10a5)) (q (w 0x286c47247ed82ba 0xa245544c2f91ee 0x22cc50d88ba987f 0x310e1d38a409883) (w 0x88a2d0c1550b41 0x88e17d82f7049e 0x140c25a81750a59 0x60c0be84b485ef))) (q (q (w 0x311e32982f6988b 0x234c46584cb118d 0x2be05780349893 0x312e46f85b511b9) (w 0x2464485819111f1 0x16d429d8a94989b 0x244c48b88ef189f 0x2a9c5388c3c98a3)) (q (w 0x30f607889d8954f 0x314e31281bb1185 0x23dc55bcab71229 0x315e24c89ae98ab) (w 0xaba535c2dd14d5 0x209262ccb9f0662 0x15cc1cc4c5b8f52 0x122c3ef4c5d84c6))))) (q (q (q (q (w 0x317e1318c5d0fbf 0x2a9c3d48759182d 0x2c6c57184b4982f 0x2c6e60b882495c7) (w 0x18541578b9f059e 0x305e030837f0662 0x28dc3ae87110a31 0x30543cd8a690a92)) (q (w 0xe9c1448a6a8a33 0x225c460856510fe 0x1464469891511e2 0x6e45cf82cf0c2a) (w 0x124c15882b30606 0x305c327860708e2 0x1f74030857506fe 0x21c40645198ae6))) (q (q (w 0x13a602784e8901b 0x199a535caa3184d 0xb3c46688cf03ae 0x305630a8b1b009e) (w 0x124c60a8ae306c9 0x14646048a6b0c02 0x1f74349805f083a 0x68c1bf85730aea)) (q (w 0x146662f826318ba 0x1462349cc4501e9 0x146630882630ace 0x23ec48d84cb1219) (w 0x2062535c54917d6 0x132c47c4a4b9496 0x305e18b89aa95c7 0x2c4a28cc6190a31)))) (q (q (q (w 0x2eac44b4b138ca6 0x10dc22185f69757 0x23940e488f6984f 0x29644374c5d91fa) (w 0x22840e2888a98bf 0x312e625863898c3 0x3c2e681731831 0x28b443941738a02)) (q (w 0x25c46254a2d916a 0x15ec4db87c098c7 0x18541bb837f02e6 0x68c2808503001e) (w 0x1f020b9c5190c32 0x67443080f505ae 0x194c13b89ff0bee 0x15a447085030a02))) (q (q (w 0x3c0b983d507a6 0x68c1bf85010a06 0x146430c86150026 0x18541bf85d882e7) (w 0x306440282d087a7 0x15ac52b8bdf1356 0x4c1bf839307a6 0x185462843d38c2a)) (q (w 0x24342cc8a4c8f83 0xc0c48d891711f6 0x5461682af0166 0x1f042b581d114ae) (w 0x541e9839d00c2 0x18640d188e10c2a 0x30a21e9c1730a32 0x29a453587c18372)))))) (q (q (q (q (q (w 0x295c1c8838f136f 0xdfc30a85690aee 0x14640b983d311c2 0x14b20b9c6110c32) (w 0xf4e32983670bde 0x18640a8893511c2 0x194c1b44a4d896a 0x12d4099806304f6)) (q (w 0x17b429441338af6 0x311c20b81328a53 0x11453e413391c2 0x245c44a88ab0b32) (w 0x105c5ef88d11236 0x12d40928c4707a6 0xf4e40a88e2824b 0x4cc2b5812511c1))) (q (q (w 0x185430c81a3149a 0x4c1bc81510c22 0x14a41ea81730a32 0x4c1bc817302a2) (w 0x24d415a41258a32 0xdfc30885d88267 0x7440998a56856b 0x3062099c13700ba)) (q (w 0x15ac0998c4505a2 0x12d4009837f056a 0x184400a86150c32 0x26dc470413386f2) (w 0xe442b4857714ae 0xdfc0928133071e 0x184430a86190346 0x2462092c51902e6)))) (q (q (q (w 0x16d446f41338a6a 0xafc62041378c72 0x27843c0863d0906 0x5ce234872312e2) (w 0xad653488391839 0xad22f6cc5d11f1 0x26841688aa70caa 0x18424c81d1100a)) (q (w 0x1f7c611839d0a62 0x19342ba857306fe 0x146c30342b58ace 0x193400a8013056a) (w 0x18540d181250c32 0x242215ac6110a32 0x19ac62685b50ba6 0x18e42f68c1d0eba))) (q (q (w 0x29a4610879b0f52 0x1e4c16884e8902b 0x181c2498471100a 0x5ce0b985ec89d3) (w 0x2a9c40a87930166 0x30940fe45ed94d2 0x17b416882cf188a 0x15cc1bf864f09d2)) (q (w 0xf4a274c5670aea 0xdfc62588df1392 0xad430c84e90ace 0x4c00a83790c2a) (w 0x184409281a30a32 0xf4e571890a856b 0x13a645c84cb1169 0x30da2f6c1fd059d))))) (q (q (q (q (w 0x122c29448158662 0xda411f80628a53 0x8fe32785a106ca 0x30cc49a82b11829) (w 0x16862b38575096a 0x2c6a4dbc4930f05 0x20c62281fd05ae 0xe4c294823f0b42)) (q (w 0x12d4009815106fe 0x15d41bc80150c32 0x193417b423f8ace 0x14a6604836485ef) (w 0xacc0598a6902e5 0x15cc2b3864f0a52 0x74416b82f7102a 0x20c622806103fa))) (q (q (w 0x8fc3f8839d1846 0xdfc2b985750ace 0x186425a801302a2 0xac20b9c379002a) (w 0x5ca11fcc33126a 0x49430a8611056a 0x12c4092c1a30a32 0x68e60d866e82e7)) (q (w 0xad64ee83a71779 0x176216bc5730739 0x185430c82630722 0x98e09284e706fe) (w 0x185430c879304cd 0xdfc2ba87dd002a 0x139c239841d096e 0x98e131812509ba)))) (q (q (q (w 0x22d2133c4571241 0xd9a17bc88b03be 0x2fac60f43798a46 0x2ed406c87931236) (w 0x4c1ea8c2309c6 0xe742bb88e1002a 0x12dc20e839b02e6 0xdfc1318615024a)) (q (w 0x29ac0dc841082e7 0xdfc0b984ff14ae 0x15dc30a8a690c32 0x98c092841d073a) (w 0x98c092841d05ae 0x15a41ce41738c22 0x15ac3c288e084c7 0x98c2398bd109ba))) (q (q (w 0x5cc092841d0c32 0x245a092c1730ace 0x2a4a0b9c9130462 0x1b3c13942318b6a) (w 0x34c25142638cfa 0x1892139c47508fa 0x2c08142d7861e 0xe7622985f68207)) (q (w 0x23a21eac3a711e1 0x113a208c8e50996 0x100e1e383c90806 0x113e184828305e9) (w 0x100e33187210805 0x230a258c0ef0069 0x33423e44e79042 0x23342da88ce89ff))))))) (q (q (q (q (q (q (w 0x14a622e80628a33 0x15522d0cbed05a1 0x7145c4425784ae 0xc162df83048aab) (w 0x27e22ecc31d0c6d 0x1c8632986cf833a 0x1e163ab898d1745 0x53c216871306dd)) (q (w 0x28dc4a38409046a 0x1d645748b891032 0x1e9c339898d0f52 0x168c2a2414f8c72) (w 0x8e404d4235871a 0xdbe2678b828137 0x108a204c3111729 0xfde2d483f709be))) (q (q (w 0x7760ee85c115b5 0xfde2d4812507ed 0x2d0a216c71d0899 0x272c4c847138e8a) (w 0x82e005820a8fbb 0x168c11a891f1489 0x16fc1d585528fe3 0x18e45388172902b)) (q (w 0x16d442f87eb029e 0x261a0b9c913122e 0xdaa410c653032e 0x194c4c34921833a) (w 0x272608386709323 0xd8a1fbc45d07ed 0x27e613f865317be 0x11a2389c13b0e25)))) (q (q (q (w 0x6fc111429d853a 0x29361d38a2e948b 0x24c04683a70791 0x263452487128793) (w 0x1cc42404a578eae 0x14cc1d2863d14ae 0x28243d44a6b874e 0x53c1eb4a0994d6)) (q (w 0x211c47685b50c72 0x5cc48d414f8fa6 0x920b9c4a50c2a 0xa0c45243d792d6) (w 0xf5c4704a6b9196 0x18440b943d7866a 0x29c60e7821082e7 0x11aa53ec01101b1))) (q (q (w 0xc9c31b446b801e 0x7345654aa78b5e 0xac461480d90156 0x172428e4ae380c2) (w 0xe1442b451d84ee 0x256c3e6882d0522 0x1ccc53786831022 0x1e0242bc5330eb2)) (q (w 0x6145b64b1b8506 0x2e0e19a8b2c96db 0x2e5603181cf1851 0x18dc1b581991301) (w 0x5641584ba38c92 0x1d1c26c415982ae 0x79c5fc405180a2 0x13665e48bd083cf))))) (q (q (q (q (w 0x188c14cc2990e6d 0x2b4c4614747931a 0x2d0656a8b4095a7 0x14b20ddc1bb0c45) (w 0x174c46d4bb58336 0x174e4d483d311ae 0x2f421e9c3d31231 0x11f43c982b3039a)) (q (w 0x23f450f88ac9793 0x2fae13c836097a3 0x2fe60bc81810241 0x22d444c8a1f10d5) (w 0x90c0aa80629133 0xa245ac8a4082ab 0x306616c88aa982b 0x257260dc45d17bd))) (q (q (w 0xa2449d41e183c2 0x23ac45d85990716 0x5340284c1d91ee 0x244460e891480a3) (w 0x23e260eca69119a 0x16d44764c218b6a 0x19bc3e081a29847 0x188a0d1c38b1796)) (q (w 0x24e43ce87e90536 0x165c60f893b0cb2 0xd6c0318bdd15c6 0x14b424c819b06ae) (w 0xe2c0d184b70a4e 0x15d42b98c211846 0xd4c344845714d2 0x29a44f541a382e6)))) (q (q (q (w 0x224c60a88bc86b7 0x308c28c85b5074e 0x22cc5848b5c8f83 0x2b8e44488ed118a) (w 0x27ae53487c113d6 0x2c2619a8bed183a 0x231a028c05108d1 0xd3c1c5832f865e)) (q (w 0x15944ed87630eae 0x29a44f587c115c6 0x2c9c5158978869f 0x1f061d38a690acb) (w 0x227c0eb8c570965 0x2e2453d882d0372 0x1e043c787550ec6 0xc8437f44b38b32))) (q (q (w 0x227c62b8b93173e 0x12cc14182d1059e 0x1f0444488ed118a 0xe9c2b244b394d2) (w 0xd3c25988f10dff 0x281c3c9434f94d2 0xa0c05982cf114e 0xe2c2cc893b0cb2)) (q (w 0x23dc4758915183a 0x29a41a788cd1222 0x99c00983b8869f 0x137c1f887fb02a2) (w 0x5cc2b985b30346 0x1ea431f415188ae 0x2314438859910ae 0x1f4c42388ed11ca)))))) (q (q (q (q (q (w 0x15cc0a8835b1112 0x181c24c83350aea 0x2744011415182e6 0x225c43f85d713ba) (w 0x54448c88fd11e2 0xd3c58486070932 0x5460b985750ae6 0x11941ab84b70ff5)) (q (w 0x2cc33588a70562 0x24ec32c875d0506 0x115c1c585991032 0x244447b88eb122a) (w 0xd3c0a88b09119a 0x1a2453485750ae6 0x2534547415182e6 0x237c1c588190eaa))) (q (q (w 0x11920d1c8d511ae 0x16743b1897500a2 0xe2c55585530b36 0x218c47883a70bae) (w 0x235c0d189190fde 0x15cc252850d14d2 0x54446e817302a2 0x11d42f1812480a3)) (q (w 0x14426e848b0a4e 0x295c1ad405182e6 0x308431c83a50f4e 0x1f5c425881311ca) (w 0x54653488f5118e 0xe2c0e483d314cd 0x10446118ae88347 0x5460a881a311da)))) (q (q (q (w 0x175c54a41a38ae6 0x5ca133c8f10393 0x29a454a41a38346 0x5cc2b9814f0b6a) (w 0x2824485434f894a 0x233c3f3882310b6 0x144252814f069e 0x18fa1a7c1730ae6)) (q (w 0x24fc06e87ab1362 0x175c4fe89db056a 0x15cc1a7891911e2 0xc5215ac17314d2) (w 0xd3e3c287310f4e 0xd6e45d8abb155d 0x244448a804f069e 0x15d402882b5119a))) (q (q (w 0x4da028c17314d2 0xad64d4879512e2 0x18040d18475096e 0x4940b9864d0c9e) (w 0x193c47180510bc2 0x193c46e817300a2 0x299a028c17300a2 0x68e46388c51892)) (q (w 0x2702208c1b1006d 0xac415780b30372 0x27bc36944b38716 0x21cc18482df10ba) (w 0x175e44588a118c2 0x205a2f0c7551295 0x180643488670506 0x22041418a5d144d))))) (q (q (q (q (w 0x175c1c58601172e 0x18062998575074e 0x181a3e0cbdf0965 0x185402848178932) (w 0x215e0dc8a3a80a3 0x21fa467cbb90f25 0x1d8c56d49c197a2 0x1e5431349d195aa)) (q (w 0x277652e846493b7 0x1424f5c04f1199 0xe2c4ee40518c22 0x108420c85fa93fb) (w 0x282653388b2940f 0x36249ec93d0561 0x257a056c0ad02a6 0x16cc3c64a3b80a2))) (q (q (w 0xe2c4fa8c0b0a8a 0x1516299867b1272 0xad651d86150569 0xad43c6c4cb11ad) (w 0xad651d88e31476 0xac4159833102a9 0xad446e4155815a 0x26ec2e942b59476)) (q (w 0x236a198c615026e 0x2aba15aca3b056a 0xa244584a3b862a 0x2aae16d886e94af) (w 0x144557c64d0c09 0x2d642a242b5856a 0xdac1228af88a8b 0x8640d88bcd03aa)))) (q (q (q (w 0x175a55dc27f042e 0xaa22ebc8e5074e 0x1b4c513862d0a86 0xa0c3c087230f2a) (w 0x1d6a56dc0bf0612 0x111c1ec475b85be 0xb6c3ff4ae3873e 0x18323ffc2890612)) (q (w 0x2be6328860d8932 0x1622a2c5330a89 0x256450f4b098ca2 0x2c9e62a8879150e) (w 0x118241ec39f1079 0x27f25acc5fb1602 0x29a439b49fd8506 0xad630882b4972f))) (q (q (w 0x2a6a050c0a10445 0x155c2a9848501c6 0x195c49483a910fa 0x2254496867104fe) (w 0x6e40df81c5038e 0x256c42f88270fd6 0x132c5508a869537 0x2f2e4868b770506)) (q (w 0xeda029c24700a5 0x1924553443f887e 0x274e14189d2954f 0x29c25e8c5af181d) (w 0x194c5d74a7184f2 0x16e629d85b8975f 0x98a28ec51f0a39 0xeac17142638122))))))))) (q (q (q (q (q (q (q (q (w 0x147e3298aba85c7 0x11220dec54d0379 0xb6c0144449967e 0x42e00e810a8053) (w 0x962170cb3f05c1 0xc8c5e34259863e 0x1536286809e863f 0x119a2cfc5bd0b3d)) (q (w 0x26f255dc0c1099a 0x2f2c46849bd88b6 0x244c29982b511f6 0xad44704b3f856a) (w 0x62401d8108978f 0x9fc29680df0432 0x12dc26a81b91536 0x287c1548895071a))) (q (q (w 0x21f405f865d144e 0x151447786cf08be 0x1a6436987230ca6 0x1cc433d893f0f02) (w 0x246c18488fb0e6e 0x14430882831226 0x2f1c59f82b511a2 0x14615a89130a66)) (q (w 0x5a07fc33101fd 0x343a94331801a 0x2bba26ac00b001e 0x2c84284818302f6) (w 0x5ee24d803f0af2 0xcc6005800f0661 0x1b3e3278ac3009d 0x1b3a3a9c5730c09)))) (q (q (q (w 0x278418a4a9b8526 0x295439188af12e2 0xb040d14aef943e 0x231c6248aef10da) (w 0x3fe07f86111536 0x184455b82e11229 0x1e9c3cd866b1576 0x2b5434186850e9a)) (q (w 0x23dc3f188cd0506 0x3fe07f881f1212 0x68e2fc8ac70be5 0x1ccc0c883bf0901) (w 0x5ec3cd88eb0e4e 0x27ac59386a3150e 0x23341498ab7122a 0x184429988f71212))) (q (q (w 0x97a07fc05101fe 0x2354326857308be 0x286c0dd87890b2e 0x1a143c086ab0f2a) (w 0x5ee141829311c6 0x175c2ba851f0e91 0xd2457f425f8086 0x12642ba8369012a)) (q (w 0x262c12f8af9033a 0xcc447e82770ca2 0x1f4c40787dc84bf 0x41c269898b108e) (w 0x1e543d38a870812 0xa0c2a287810e6e 0xe9c438451f8ca2 0x15cc1418aa915b6))))) (q (q (q (q (w 0xd243f6451f8a3e 0x3bc4ec80db04ee 0x25457f81230242 0x67424c82c10aea) (w 0xf8a2ebc65115f2 0x125422f87490082 0x97c2eb851e8d47 0x140c280829302f6)) (q (w 0x175c2b986a284bf 0x1aac50d88f10a3f 0xa4c0bd825f0d0a 0x14407f85010a06) (w 0x147a0bdc6110506 0xd242b2425f8526 0x23141d38aa90caa 0x230c5df829304be))) (q (q (w 0x3fc280850302f6 0x2854475417b80a2 0xa4c2eb851f10f2 0x233414186850cd6) (w 0x140c0bd88dd11ee 0x5ee02880ff0a02 0xda212fc53311b9 0x22ec1a48a690a3a)) (q (w 0x175c13b887910aa 0x1cf447b86510526 0x184429989150612 0x97e280850304be) (w 0x5ec12f85331199 0x5cc028c05101fe 0x5ce606862081ff 0x20743d48a570d05)))) (q (q (q (w 0x5cc1078afa82f7 0x1cc40d8898d03fa 0x182424d84831726 0x23520b9c0dd0ae6) (w 0xb4416781730dfe 0x276421b844311c6 0x22740bd82d10306 0xad4308880d159a)) (q (w 0x263452f893c82e7 0x5cc46b425f92ea 0x14cc46e88c301fe 0x1d8c520417391ba) (w 0x18540a88266886f 0x193c30886050ae6 0x99e1ad88cc82a3 0xc0c52586151221))) (q (q (w 0x15cc47584b30716 0x245447b864f0c0a 0x5460a888a70c22 0xd6e0b980ff0a66) (w 0x2e1c39887a71475 0xd6c47b8ab7122a 0x5cc0a885fd0c22 0x96c0ff40ff81fe)) (q (w 0x2d3a0a8c219042a 0x2cec38941738512 0x11321adc975131a 0xd6c3a6850f0fe2) (w 0x18f42e0867d0e3a 0x299c38c863916d6 0x209c42f87eb0996 0x244c5bb82e3121a)))))) (q (q (q (q (q (w 0x14cc07f88d111f6 0x53a07fc0ff1226 0x6e44718c630bc2 0x2b0c2b986150d16) (w 0x19340bd8605102e 0x184429988d7094a 0x1620a7c8dd113a 0x230a02cc5730c9a)) (q (w 0x1804302414f829e 0x175c28f88ad113e 0x140c45386510c22 0x5ee15a814f0a02) (w 0x22d41adc53302e5 0x175e24c8afe8a3f 0x26bc5f6851b06d1 0x194419882770a3e))) (q (q (w 0x30444e68bdc8a3f 0x1d5c02f845d0b66 0xe2c39887c1152a 0x1e1c45982771436) (w 0x178629981731182 0x1782300cbdf06d5 0x140402c86110a06 0xfdc20d45e1856a)) (q (w 0x172428e836b17be 0xfb400243f784ee 0x26bc5f682cf0a36 0x178428f40058ca2) (w 0xad42818501000a 0xfdc534826687db 0x1432883ed0e7a 0x1615a85030a02)))) (q (q (q (w 0x126c133c5730c11 0x146e0c6851087db 0x3b405844cd899a 0xa3432f40b18192) (w 0x147e3c287a68a3b 0x1194146828b00b5 0x119a02dc7270d06 0x1786265863d1262)) (q (w 0x296439889a30051 0x14cc25940298502 0x1bfe52e8a1e8d47 0x3fa26bc4d70c49) (w 0x1fd416940ff8c32 0x237433388de8f83 0xb4c3fe82d08ccf 0x177e2ef82168fbb))) (q (q (w 0x1894311859907a5 0x1fc62cc88a88fdb 0x238a42ac3731229 0x85a4d7c98d0ba6) (w 0x216c4974a3b83da 0x23da3f3c7e71046 0x10c10c48239842 0x55e0ab836a90b7)) (q (w 0x226a2ebc19d0bad 0x1d6c137417b82f6 0x1d0410584d50662 0x225c3ad887e8663) (w 0x226e47e88f1115a 0xfdc497c5191529 0x23344628bbf0a66 0x5ec2808503000a))))) (q (q (q (q (w 0x186402882b5029e 0x22c2002c0ff0c9a 0x14ec2c6405198be 0x3fc02c8004829f) (w 0x19342ba860c800b 0x5ee61188ea81ff 0x1b1215ac31906c9 0x10ec2ae43f7874e)) (q (w 0xe42b1443b887a 0x14d432c460d806e 0x280400646598716 0x28061da855c8d8b) (w 0x2fc2525cbe70f25 0x18ac5204a5783e2 0xe9c0ef82dd01ca 0x29764c68c028c57))) (q (q (w 0x124c48e81250c11 0x124c3c180d309b2 0x74e11581d2824b 0x1572115c3b70ab9) (w 0x166448d44d986f6 0x64c1b0491d922e 0x23b4621889294bf 0x9142fa4a9b9222)) (q (w 0x86255bc27b0432 0x257213dc27b039e 0x1041ee4ac783ae 0x2bbe1d8837c95b7) (w 0x23a24a2c945128d 0x21f257dc9091436 0x2c6c44e4aff9466 0x132c6294b219186)))) (q (q (q (w 0x2cd61418b34964f 0x2aa259dc02d0d2d 0xe2c4774b3f8a6a 0x2dde0738482969f) (w 0x7fa113c239044d 0x1c1a11cc9290362 0x24de46f89370a6a 0x1de25dfc5351541)) (q (w 0x1de6007800b001a 0xd9a3e0c9d90f81 0x24da5e3c241048e 0x24de458886f0512) (w 0x314a5a7cb4f11f5 0x21625e5c8251376 0xa34145848501d2 0x124c5e7812297cf))) (q (q (w 0x110c2974bcf81aa 0xa6451b4bf18872 0x1d5c5c4898d0a6a 0x30061d88c008533) (w 0x300e076819315e5 0xeee1dd801301ed 0x3dc0e581e90429 0xeea10ac03503d3)) (q (w 0xeee0ff80870106 0x7b44ec83af0429 0x6c41dd8ac901de 0xfc13f82171252) (w 0x2f7c5fe80629817 0xf7c0cc8417181b 0x303e01f86d707c2 0x9d410b87fd06c1))))))) (q (q (q (q (q (q (w 0x7fa608c0870106 0x304410b8361059a 0x3f425c8906859b 0x85c13481fe982b) (w 0xf7420f827f0bea 0x15dc22d8c0b0396 0xf7260ec03f01de 0xfc2bb845b1816)) (q (w 0x72c60e8035071e 0x24a40d882cd17be 0xfc13f857710ca 0x2fa41e84c0b822e) (w 0x107c01a8c0304fe 0x15c401f8b69071e 0xf721e8c1151816 0x158a228c3b308a2))) (q (q (w 0xd841d88be9841e 0x2764076818100fa 0x2da408b82b71822 0x4546058571007e) (w 0x3b4600807c9807 0x7bc13a8216983b 0xfc1e8845083df 0xf721e8cc0b0ae2)) (q (w 0x3dc009839b08aa 0x7bc4ec83b31406 0x2fa415b439b8ae2 0xecc1e88bdf0736) (w 0x7bc08a849113b2 0xe6e01f8c0b0ae2 0x2146018c1d17bd 0x302c2b88b690736)))) (q (q (q (w 0x2fac031439b807e 0xf841ef841717be 0x1f436b83b1019e 0xe6c07681810326) (w 0x3b62b8803f16d2 0x32421c89b301ed 0x27641d98c0f07c2 0xfc2b881ef01da)) (q (w 0x9e416640ed8736 0x2ee41c78bdf00c6 0x3dc13a8a3a859b 0xb341ef83af13b2) (w 0x33c08981e91772 0x3b41cd803f0192 0x72c0f683ba8227 0xfc13a8929042e))) (q (q (w 0x7a61cd8c0f01da 0x4407781ff1309 0x7a44ec83af042a 0xe6c01f8113181e) (w 0xab434340ef81da 0x3b407881510302 0xe6c0c986d7007e 0x544aa411381de)) (q (w 0x2140c980970226 0x3b41cd803f01de 0x3b619282ae812f 0x25a077cc1508cd) (w 0xebc1ed40978aee 0x7a653880628227 0x7b606781990dad 0x79e0e581e70019))))) (q (q (q (q (w 0xf840d883af006d 0x9fc22a82171252 0x47c0648577007e 0x24a20ffc097007e) (w 0x18a10ac1cf04f2 0xf8c0a881cf08b6 0xe41d8800f1716 0x7b40ff819303ce)) (q (w 0x2c5401f811f0192 0x18a0a8c577012e 0xf8c1ef841704f6 0x3c4a142cd8aee) (w 0x47c069857103de 0x25c58a8193007e 0x544166815103fe 0x54601f81ed03fe))) (q (q (w 0x21941ee838f006d 0x18c01f827f08b6 0x79c0f6c03f04f6 0xf720f3c577007e) (w 0x218422d85f5083e 0x303413a8577042e 0xfc0f380c90016 0xfc11c821683cf)) (q (w 0xab41a58a5e83ff 0x15dc13f892903fe 0xfc0c9811b0106 0x6645794239812e) (w 0xac213ac097019e 0x9fc0ff82d106ae 0x21c04b8af30aee 0x79e13a823903ce)))) (q (q (q (w 0x85c49481b103d9 0x9d401f857704fe 0x278a0f3c1e70192 0x23ec48d890d0996) (w 0x125c24d81e7073e 0x21920f3c1510922 0xd74494423984fe 0xb3604b8af3056e)) (q (w 0xb440ff82690835 0x9d4606835706be 0xb34107809715e6 0x219415881e70166) (w 0x79c059857704fe 0x281420c84f883cf 0x15dc30889811746 0x544248849704fe))) (q (q (w 0x5460f3832504ea 0x79e0a885710429 0x11442e5841f0be9 0xec4208420f88b6) (w 0x64c08d80c903da 0x3014494820f0fea 0x2da40f3806304fe 0x9d40a8857103de)) (q (w 0x75204bc03f012e 0x9fc602892903d6 0x2c5a064c03f012e 0x2ada0a8c3dd0bba) (w 0x2f140a8855b079e 0x604248811b01b6 0x90c5f5836b17f2 0x1fd40c980c900ba)))))) (q (q (q (q (q (w 0x25c13f8c051252 0xfea064c03f03de 0x215c23440db8876 0x79e2b78a5682a3) (w 0x241c48784b911f9 0x12fc28d41ed81fa 0x540d88b32841f 0x90e30b88de842b)) (q (w 0x12f413ac61911b1 0x10040a08bd4859b 0x129c1cdc6210c4a 0x1f3c42184bd0952) (w 0xebe3cd873f13e2 0x235a1ddc5750c11 0x18da1e7c8e30986 0x239a1e8c0d902be))) (q (q (w 0xf7e47989030cb2 0x11a41f1c38b11e1 0x166448143fb8e56 0x2c744604417920e) (w 0x12462b38aae8873 0x174c099817311a5 0x12041cf8b751162 0x1ea43d38733131a)) (q (w 0x257c51f84e70c7a 0x236a28dc4910ace 0x156e2b3895f0922 0x177639987a9075d) (w 0x238c45888d900a2 0xa4c07c855b0cb3 0x1864309856712be 0x25c41d7455b8a36)))) (q (q (q (w 0xe2c0c887230e4e 0x235c46c869111aa 0xa4c471886f1162 0x1864309856712be) (w 0x257c46d855b0a36 0x238a1d7c4910ace 0x257c471451b8f1a 0x1fb2343c5670ab7)) (q (w 0x35415846d78c2a 0x190431b80d59302 0x1fb600a8b328f1b 0x230c3d486e3084d) (w 0xb740728619104a 0x21bc458888711b2 0x238c46d84bd0926 0x257c24883af147e))) (q (q (w 0x15821d7c77b0ace 0x28bc0eb839f0bbe 0x1ea437187330596 0x21bc46180e513e2) (w 0x257c5ed80430597 0x236c28d85671586 0x257c24883af147e 0xb3447143af8ace)) (q (w 0x124451f88db075e 0x257c458856712be 0x13a446042cd8ace 0xf4c5df85d2875f) (w 0xebc144895f0c2a 0x28fc0f686191892 0x182416684930922 0x159c4af88e30ace))))) (q (q (q (q (w 0x4c40242cd947e 0xb3c16881f7119e 0x292a1d7c80d159a 0xb3a055c7930156) (w 0x2ac36281f70302 0x18462c44278ace 0x7dc525801301b6 0x185421d842705a6)) (q (w 0x257c0aa8a57096a 0xb3451f81ed0c32 0xebc2b38491096e 0x18642b3895f14ae) (w 0x12441668a3f03da 0xf4c4a285d281b7 0x18f4498846882ab 0x16cc0aa88fd07c6))) (q (q (w 0xf9401b837b0aba 0x12d405880b30c2a 0xcd456683510f26 0xb4c16881f903ee) (w 0x1a440f68619096e 0xacc10a87928163 0x5fc1a841558d22 0xb4c16880b103f2)) (q (w 0x18643048155022a 0x257c06d8a5703da 0xb3451f85670922 0x36e0f382cc8163) (w 0x172c0fb8a01006d 0x2e9407a87dd05a6 0x2c406d87990ace 0x12f44714155859a)))) (q (q (q (w 0x12444af88d911b6 0xb420fcc567147e 0x238a114c6930452 0x1e9c33988df128e) (w 0xdec01b43518c72 0xde2af855d03ee 0xf9401b85b306a1 0x5540fc86150452)) (q (w 0x2c45d280db0f32 0x257c25b82cd147e 0xf941a840378ace 0x28fc4af85c50b66) (w 0x10ec11540b18ace 0x1e442b380b109b2 0x8a42378bc88163 0x36e3cc808303f6))) (q (q (w 0x11bc30c823f0969 0x36c28487991792 0x15742af8377076a 0x11bc25a40db802a) (w 0x2141598619126a 0x104421f83b7055e 0x1e4406d855f0aba 0x139c54240db8f32)) (q (w 0x85430c88e3055e 0x1e643068b3303ee 0x2fbc3d341558f22 0x186411484e70c76) (w 0x3c3cc879308de 0x17342e28155002a 0x2c406d85b30b96 0x28fc01b849112be)))))))) (q (q (q (q (q (q (q (w 0x2c63bd8ba50ace 0x21bc45885dd14b1 0x196446d40db91c6 0x1ccc4b8831482ab) (w 0xe6a0fcc74f0e96 0x1ea425384a905c2 0x271a10ac73f0f36 0x37c08082d3003e)) (q (w 0x1ccc523848301ba 0x83c10a86bd0e1a 0xf40fc81a70a22 0x21bc44388d511b2) (w 0x210c40587cf11c6 0x2e943c880b102aa 0x257c2488037147e 0x257c46d85670526))) (q (q (w 0x79c058c5670922 0x209450c824282ab 0x1d343a5898d12e2 0x7e601b856712be) (w 0xa4c41280db04e9 0xb2c1728bd48453 0x51c20388b10f9e 0x1e9c4c686250c42)) (q (w 0x304c288850f0452 0x10c058829303f2 0x18145d281550f22 0x257c2488037147e) (w 0x28fc4af88e30ace 0x12444af88db0ace 0x186462d40b18ace 0x14406d88d90e66)))) (q (q (q (w 0x36e15c829311b6 0xb3c16881b10155 0xc0c19a82af15ae 0x1d344c686250c7a) (w 0xb3a0a3c74b12e2 0x2f520aac1f71266 0x188431282e10b46 0x133438d879b0f52)) (q (w 0x22c446b81470a22 0x210c40587cf10de 0x2c406d88e30526 0x257c2488037147e) (w 0x12444af88db0ace 0x299446b40db8ace 0x26a45ba839f11aa 0xdc05880db0d22))) (q (q (w 0x21320a3c56712be 0x14442338ba1028a 0x18f412a88d7167a 0x25c43a88b810c72) (w 0x1e543cf87270e66 0x236c07c81470f36 0x124401b80b101b6 0x257c471856712be)) (q (w 0x2cda01bca3f0ace 0x107427d40b188fe 0x28e0518b8681b7 0x30c14d8b4b0e6d) (w 0x19c4330868f0146 0x119411b814b0816 0x26344ba87b50c42 0xfa42db858a8147))))) (q (q (q (q (w 0x42e08586388187 0x200a0a2cadf11c5 0x15cc3d0414788b2 0x159c2b141f9892a) (w 0x3c00580390fea 0x2cd43704229801a 0xa0439e81df0586 0x1e1c19b820b05b2)) (q (w 0x2c38182290f82 0xa92114c00d001e 0x159c5b3422b891e 0x1e1c01c80270e7a) (w 0x34007820b0f82 0x193c5af87410016 0x295211fc22b09aa 0xb0423587410972))) (q (q (w 0x1e1c01c803303f2 0x3c00580170f82 0x8fc30c8851001a 0x159c5ba41f98452) (w 0x14d439e87790487 0x11ac25c89dd14ce 0xcc1c583310bae 0x1e1c14082930072)) (q (w 0x3c00580170f82 0x21440fc84d5001a 0x5e114823f0c32 0x286a01cc5751309) (w 0x25740fcc7690d56 0x8fe0ef8229874e 0x257c2b984d50e7a 0x1e1c00b826f006e)))) (q (q (q (w 0xcc01c820b0f82 0x1fd4007800d0016 0x2a94241400b8f12 0x2e0058102801b) (w 0x2b72007c56b0fa1 0x144200bc27f0aee 0x40e5c08033909a 0x11d2105c38b10e1)) (q (w 0x95431e426f883e 0x1c31e42558c72 0x197c1f5814284eb 0x1122146c28b051a) (w 0x2c5a152c99f04aa 0x117c25042cb8766 0x2a166c52d0a56 0x25ea18ac5cd0b96))) (q (q (w 0xb641408a7712e6 0x1afa198c0bf038a 0x1afa1a8c1f10ad6 0x11742f84377875a) (w 0xddc2ca437b8b52 0x16a42fa840f0c2e 0x11f21bbc5c500c2 0xac412e8053083e)) (q (w 0x20403f800a84bb 0x20658f8b9480ff 0x2c01b88210945 0x11d402183b503de) (w 0x108420a8aef06fa 0x7be4d58081083e 0x7ba03ec07d00fd 0x3340e5807d0ad6)))))) (q (q (q (q (q (w 0x2de203fc2b1055e 0x34c15680430ad6 0x105403e8aef04ba 0x1fe03f8081083e) (w 0x7be2b5827f0425 0x1fc0e5c1eb0396 0x20420f842109fe 0x3640ac898680ff)) (q (w 0x18a403f83250562 0x27dc065898084bb 0x56c5d140cb84ba 0x9fc3248981130e) (w 0x2a065c0cb064a 0x9140e8425d868e 0x67e1ab819e86fb 0x2bb21d7c6531769))) (q (q (w 0x6821dbc4bd14fe 0x6042f641a182b2 0x1caa1e9cacb0106 0x30ba205cb5512b2) (w 0x1ccc3938afb01de 0x103e119865e81df 0x22744588a5510dd 0xfec03c87b48823)) (q (w 0x1d3c3a68727131a 0x3440b0847880f3 0xfee0c2800a82c3 0x6ee31d89bb0375) (w 0x105614487071649 0x2a213c643102d 0x254221dc5c70b92 0x1ad437b443f8916)))) (q (q (q (w 0x11fe06e876088d7 0xac226ac5e506d5 0xc944c085e502ae 0xf4615683d082af) (w 0x39416e876714b1 0x13a6325863689b3 0x1ad43ba44fb864a 0x14262768a4289ff)) (q (w 0x10ae167842b05a5 0x14c2105c20b10e5 0x13ea28dc19d092e 0xc7c13e8981139e) (w 0x674324832506d6 0x14ae13b8c06863f 0x158631b8355184d 0x1a5a193c3271761))) (q (q (w 0xc9c4e745b784aa 0x171e2cc8892864f 0x6742e4c65306d5 0x9a412d85f28b9b) (w 0xd6079803484b7 0x2222079ca091175 0x21722ebc893151e 0xa0c44045dd8da6)) (q (w 0x16d44c445df910a 0x21ec43888790512 0x288447b45ed90da 0x2a6c61d88eb1122) (w 0x1d8c3d3893913f6 0x183c5348b970cf6 0xa042b985750c26 0x1012306ca3d0ace))))) (q (q (q (q (w 0x27ec14085ed05b6 0x2e5c370876316be 0x1834307861314d2 0xa042b985750c82) (w 0x1e32306ca3d0ace 0x181c19282b108de 0x55c1e889a08c53 0x13e455343d193ee)) (q (w 0x177a321c06100ba 0x25741e3894b0406 0xe9c1c585330f8a 0x24fc38787310eae) (w 0x15d446e8a1b0e6a 0x16da101ca3d0ace 0x1b6c24180a502da 0x1be425489e112e2))) (q (q (w 0x5b61c584650e46 0x1d52101c6130405 0xe2c0e2896d1662 0x16de44689011146) (w 0x14cc1d38231168d 0x210c0b645df9212 0x205c2ef84b91016 0x159c32080f90572)) (q (w 0xa243e2416d947a 0x177e45888dd1186 0x184c51e856702da 0x2e7c5e0842a82db) (w 0x183c53484b30656 0x28f42b385750d16 0x28f42b385df08c6 0x23640b682030c26)))) (q (q (q (w 0x28f42b988d50c22 0x80e564800a82db 0xcd4003c0070c7d 0xcae06e811706d2) (w 0x82c4738b4d113d 0x1c9c23284630716 0x2cb431f8a6b0f52 0x177e278896a8857)) (q (w 0x7f232cc521064d 0x3d413486918022 0x65c5ee82d1059e 0x2012349c35d06ae) (w 0x1a4616882cf0d22 0x1a441a585610a15 0x1174349852b0ff6 0x159c2ba863712d6))) (q (q (w 0x19642138611147a 0x109e320816d0c0e 0x260431785e51621 0x5b451e8641084e) (w 0x135631784d4884f 0x5ec3f489fd0a31 0x29a421585e594d2 0x3742f280068857)) (q (w 0x159c4fb842b0236 0x18442b98575012a 0x12dc213860f0c26 0xcd451e84d50c6e) (w 0x1e0b6864106ca 0x2b2c22280150771 0x159c2ba81150a0a 0x181c3088a3d0ae6))))))) (q (q (q (q (q (w 0x104c24e84270c82 0x2c003815f09f2 0xdac1a585ef0bb6 0x18442b9863706ca) (w 0x14ac213860708c6 0x190451e816d09aa 0x181c2b9849c800f 0x118c2138a3d0c82)) (q (w 0xd54546832a8773 0x2bea195c2cf05a6 0x16dc56a84b90e62 0x5ec3f485190bca) (w 0x2624484442b94d2 0x28a2282c8e914d6 0x227a28cc5b70972 0x16de47588c513a2))) (q (q (w 0xf9421585050a32 0x7f400a83990846 0x80c229832b03ae 0x25ac19286310772) (w 0x15d429584d5000e 0x181c23186110ae6 0x29a4309816d0c82 0x109c51e85670c1e)) (q (w 0x1ea425b8b70800f 0x75c31f86370b6e 0xb44169833506ae 0x12740cc81171302) (w 0x190430384630ae6 0x183c534861302da 0x1c2138a3d0ace 0x15cc2b385750856)))) (q (q (q (w 0x183c3098611147a 0x270c06c4117884e 0x27dc15781590232 0x190c0038117064a) (w 0x15d43208607084e 0x5b42318611147a 0x27ec14480f2800f 0x119c391894d0f02)) (q (w 0x18dc15884b70166 0x183c192815714d2 0x15cc2ba86410c26 0x28f42b3800702da) (w 0x2a6c61d88a681b3 0x1cc42b98c410c1a 0x1cdc3b189fb0f4e 0x159c53480d90caa))) (q (q (w 0x15d400386130c1e 0x18ac4344007947a 0x36629986550c1a 0x39416c8707058d) (w 0x77c06c889f10e2 0x28f42b985330caa 0x2224595886681b3 0x14cc32a857501b2)) (q (w 0x22ca06cca3d0ae6 0x28f42b980d90cee 0x22ea06cc5330caa 0x159c06c88a70c1a) (w 0x105206cc613147a 0xbdc29982dd065e 0x222c45a8873118e 0x184c0038a3d0aea))))) (q (w 0x22141d38c3e81e7 0x29045918768822f 0x29a42f683a714d2 0x18a208bca69022e) (w 0x15d408b41598c82 0x28f42b3860f0ae6 0x28f42b988d50c26 0x3ce06c80f302b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17613853160288775911932482322849480708),(2,136904634491092),(3,16980582485),(4,93091900048575592447320089),(5,13825851550),(6,901142),(7,1058472919314014374),(11,1071980419862765737),(12,32644797429122588878479401),(13,684577933243072517),(15,188186834760201105790816354310),(17,12101528029849228484633),(18,1139516821349040297),(19,3800358072197092548633),(20,240186059435100623868941959172),(25,7139648368661181103396810003775494),(26,873798943896756375),(27,16711999669),(28,1121502421430091912),(32,11275534473),(33,13423018121),(34,1116927346164015145),(39,123157383282747),(40,188029374742680),(41,15906611389),(42,68726725001276),(43,210030746722351),(44,16711950537),(45,1042465502581863159756377604100),(49,13691617436),(57,127558851878951),(58,14942214005766452543494),(59,23019143218),(60,106697001640823613947600981),(61,11437233557519181594646),(62,13020446866),(63,8744797139563191902377),(64,959378883769442473),(68,25637085207),(69,954862638013374616),(74,13423149193),(75,905329640121639065),(76,104465886945443),(77,11476992165),(79,123156577083445),(80,52178243255081260601996605983754985491),(81,69288544809297669760874730286313684996),(82,22951452691),(85,7822234731155253559447),(86,116558635663509),(87,106663500800151),(88,4612172440176251281444),(93,3136275286093304504340),(97,109411771653785653128945743),(98,10182981046451145187346),(99,10182981059645553156114),(100,70126220861262583056113817),(101,9335119981415266427049),(106,1139541012148355253),(107,9187518980837935972488),(108,1139547607137681560),(109,9298167940976811221148),(112,11437233557518980210713),(116,22951682079),(117,11363460092572981239833),(118,139101174407332),(119,1042421683891437113186989965332),(121,9335173997670007889975),(122,86871620378770),(123,100066162565266),(125,11363613216609780801565),(126,1008926177526521949),(127,136904298537113),(129,7748752007702440543407776431538182),(130,104465886994595),(131,208915598319661),(133,1032557448574391119765995388934),(137,65289669037080275546824840),(146,1121516718034165913),(153,138554169589859),(155,210022425952359),(157,208915598368813),(161,57490956710112557385831415436753895430),(162,138555176591484),(163,68010047306142167665787016),(164,10330460438842279403528),(167,13355938164705535516714),(168,1531323384813092901),(170,127558852468899),(171,9445872506752781000885),(172,1139547609218162869),(176,972894630185246873),(180,123159329726664),(185,6577152055),(189,1053968770064572488),(199,1297054836638056472),(200,1531292599292960836),(207,860291443482411160),(208,1008905833139126424),(209,77380034150473625606095024),(211,1585335794821341257),(213,11437233557518980341782),(214,1342132618984276011),(215,128451984121095870547787811),(217,102266259726501),(219,1153051260939133103),(221,58035080732379169633583163),(222,59152836567704570843141095777907113990),(224,1947341606001797778061369811271684),(228,76170960747844225005797449),(229,1040437628942753955),(232,94569275629730),(233,39216972425023949205077171292744253602),(234,98967590576290),(237,1612349146650714147),(238,196819493969961),(240,7261357677332027124033146943832068),(241,1008922878186094661),(242,10846928735012546469922),(243,136904701305001),(244,61662338058802992224895112),(246,1135030266031145053),(247,1040437628137423012),(249,12101392913613734617113),(250,837768498012176421),(252,24092926025),(253,819750800968704162),(254,1035923583082487970),(255,574473698879455158262861996185),(256,20770729053268071102268319071845089284),(257,927847638392750233),(258,1477234009393668104),(261,954873082366435352),(263,1585320401255505945),(266,571732864994532543549608667523220787740676),(271,7017978669840536462358482102829060),(273,6369414459848786694579663816376346),(275,1053937981793280162),(276,6912811046),(277,136903493492929),(279,9445854485206102966296),(280,58830785101894),(281,27984830499),(282,1603350193397997645),(284,905329639316308121),(287,56629748228137),(289,136904970133702),(296,136904768684225),(298,3129391),(299,14094924861593392865383),(300,869297544702107805),(301,1153051262549614759),(302,927847638929727662),(303,1878100558805172309),(305,2877912777172151681030),(307,16711876809),(310,71939609532131683140452521),(311,1067474072463122637),(312,1603340845535633449),(313,74961665948361060144152757),(314,507926),(317,1044934630963486856),(326,36267367550848349048530078432646560329485655261188),(332,229256563875893),(334,12544168813477774123045),(337,11363640238757300838436),(338,520009945222549897102511684954180408098820),(341,130857387352233),(346,9445651806178898305184),(352,136902688120985),(357,130857387548873),(358,633900261816965561004265308312),(363,1711436584051974189),(368,63478344985926690733771271677411377156),(369,843855),(373,1558298803491528733),(374,1720435534754897963),(386,484580535623077311799565069179853675216900),(394,16040911006),(396,112163139592379),(399,1139534413736353945),(403,9445872500154905927840),(406,28253265955),(407,954865387798429759),(408,3136275285543548690457),(416,59157339270072080099691494521436258308),(422,1116992775226851390),(423,100617461669995),(424,129208119910569),(425,113812272791734),(429,6912696375),(439,208915598680141),(440,195720250826797),(441,1603338097897578532),(443,1058473471284715696),(444,633893310345870262656795377840),(445,9445804951658791968973),(446,130303403532450),(448,195717969240100),(449,8818611144054810575008),(451,1531292598487588937),(459,112163609419970),(461,7707625162205517230153575222607876),(462,9445804952206869897392),(466,56631426146377),(470,102266125508775),(471,8302034753246813757597),(475,563009333559517258),(477,16711876777),(480,139101643554888),(484,180326819766289),(485,101561870344128554710106120),(486,837753097467387927),(487,1135023667215573083),(488,633901773269342933628325396626),(489,1035928530884771999),(490,1135017065582485575),(491,1139547058858172479),(495,70730204182745023498633236),(497,1135017065582338117),(502,16711753881),(507,56629748228149),(509,122609372487854),(513,54500295131644212956895430670263844870),(514,11437247068867953836057),(516,1711436583582212125),(517,563009333156814868),(519,126045163706886330519699460),(520,7084369478402897051733),(522,3615841094063320653862),(523,1135035763588440154),(525,1153052362061488304),(530,229254349152282),(532,1711471770639016027),(534,1747441190875791432),(536,1603350193733214249),(537,77380034150447231890366556),(539,15348154993968733937705),(540,1135035761172521014),(541,16040943774),(543,136904768757973),(548,479138343779737030453533028276460467568644),(549,120960574849045),(550,1513254010252525640),(551,11585118262331840045098),(552,70126220865768382243831944),(560,1008921229322191048),(565,2842939),(566,14020642490993509113948),(575,10134011966),(584,16711999713),(600,873798943896707223),(601,846776242325332041),(605,1585320401255899209),(612,1013427025690697876),(614,1585320400852852761),(619,37782326334113491792052244),(620,32439284342809),(621,12101424440460393652249),(627,105565600006207),(628,9335115474518916210876),(631,1067482319404376277),(635,139103053717676),(637,9335115474518916210869),(639,2974043),(643,10403119255),(644,1139540463198052540),(653,77379554481075717200683161),(654,119988322814695694584037380),(655,210568624447595),(660,123709085286556),(661,1153027619761283232),(674,9445777857483394064434),(678,92365486776373),(680,14462598669197799194630),(682,1603350194001715241),(685,138555177107580),(688,633901773380072952511635923135),(690,855784541427351622),(705,2892123),(706,22951829571),(719,63140865375838991487669998701407944708),(720,113262651170966),(732,1612347497383321641),(739,1053934680170930216),(740,1013416031648350368),(742,1013416031648350361),(745,14020579461491594887293),(746,831994841859101120185189605401),(747,13208922709051281563688),(748,9445872506202152771771),(750,15200387365153664311332),(751,1139534415615500477),(752,563003285440020500),(755,8744770122915042230432),(767,28991832114),(768,9445651806178294235296),(769,4612100382032457539620),(789,31133455745708161044389913),(790,1711436585125765173),(793,117110136406169),(801,9335061427474560196781),(802,1396149973036736537),(810,102266796671027),(811,14351864145614343290884),(812,9445872500154906124481),(813,14499438098204019703812),(814,93090424327064095132295193),(815,14647012050793696116740),(816,14794631044877875544068),(817,15089787958356128956422),(818,563009333559468102),(819,128658297061414),(820,187473309761572),(821,3514709),(822,3547433),(823,441403346721996836),(824,14315015698961427202052),(825,3416427),(826,14610163604140780027908),(827,56631426097202),(828,14942204997467551956996),(829,28454961202),(830,14351918195407746891782),(831,3449141),(832,14610172612439680614406),(833,28253634610),(834,28723396658),(835,138555177099388),(836,136904298897601),(837,69521056871586679282237592),(838,3252501),(842,59380204978212),(846,3449113),(847,3514649),(848,3547417),(849,846776242660876361),(850,3219739),(853,3514711),(854,34897276692587550453281043164595659307010538651652),(855,193520556802065),(857,136904701575337),(858,3514715),(859,3252519),(862,3449129),(863,129208187412646),(865,98959737905157),(867,3219755),(870,3547451),(871,1121519465471049787),(874,470965917511218938237023897426234808778756),(875,114857251031329648493436988),(877,22951878729),(878,3547445),(879,14020088499304699224117),(881,3449143),(884,3547447),(885,9187491964736656015496),(886,194072191795292),(887,3383611),(888,3416379),(892,3383643),(893,14352066847730554765318),(895,3615976216345591562265),(896,193137688850243785514731831302),(898,3416411),(903,3481929),(904,3514697),(905,63140865341167904900768945786106986500),(906,3219787),(908,115759259378043264503513092),(912,1013431975439507609),(914,1039986903416344957671581024260),(915,3449173),(917,1531292598890307604),(919,188572754477088),(921,3449175),(923,27985199154),(925,12281438231),(930,1711436584387567645),(931,15385147566807392362533),(932,136903694753961),(936,3514721),(937,17181909193),(939,3416421),(940,3449189),(941,382846104058011673),(944,4698128406),(946,24092983358),(950,3383659),(951,3481963),(953,1585335794821455952),(959,4612172463818167459913),(960,27716763698),(961,990910679572979865),(962,229260322119787),(965,8523409182484178960520),(967,229255355883570),(969,99517077930132),(971,2892119),(977,2793753),(978,11363757331797856657449),(983,91889283015429224472543240),(985,1677910021),(986,1711436583985127484),(988,186923151433795),(990,9445804952208547782863),(996,229254751510547),(998,22951485465),(1002,1139516820744839325),(1004,1008927823371681944),(1006,113261979877526),(1007,16711950549),(1008,6936791017816621072532),(1010,25635856415),(1011,579387977797812130688010534940),(1012,1053968768722395188),(1014,1044962120566096035),(1016,1053941277240696884),(1019,2941271),(1022,113262516822174),(1023,37782068115726906278977561),(1028,8707903658013849297071),(1032,195720318378052),(1034,196819494387791),(1035,140754200305817),(1036,1603407919570575428),(1038,210019607298107),(1041,1053968770869878868),(1042,210019607330998),(1044,8634085152667758051421),(1046,196819762864166),(1048,837759151493054619),(1050,8781695141206379839646),(1052,23958667314),(1054,8560262142083442729029),(1056,3615841092413986062361),(1058,30830375736082308503060484),(1060,569483248557709473859642834972),(1062,23575750731575332442406918),(1066,107603696140611235883851812),(1068,255037108223340089959562477572),(1069,8560190066895072034968),(1070,11363464597822077575204),(1072,131405465313438),(1100,102766516906484831129141302),(1101,76170148956027783652507772),(1127,873797844787806359),(1166,138555110015085),(1167,3121509),(1168,9445746381770938777753),(1169,14462598659850004201478),(1170,1582191371073917402547305542893572),(1171,210014103363639),(1173,22971398560786951849508868),(1174,14499483139698522718212),(1175,70730646787455875231064122),(1177,1044962119962255526),(1179,70729244816918810414506040),(1180,3481957),(1181,59380205125682),(1182,1531327239546437717),(1183,3481959),(1184,1630363545428901930),(1187,1630371791967707210),(1188,195720318345252),(1189,1603335349118509092),(1190,3383655),(1191,11363757331797856657444),(1193,136904701649112),(1195,3383358),(1197,22952075343),(1198,196819494158374),(1199,16712007873),(1200,7181492274),(1201,3137879),(1202,1121520016569147545),(1203,3383375),(1204,140754200305865),(1205,139101912703165),(1207,1711436584387829820),(1208,3383679),(1210,3416405),(1211,12581008259530182959129),(1212,463924642386853910),(1213,107597534220988089853354004),(1214,2924885),(1215,196268530368532),(1216,16980484252),(1217,1067481769648562348),(1219,1153027620096778400),(1220,495452590436851762),(1221,136904298799297),(1222,3416445),(1223,140754200232137),(1224,1013416031648293024),(1225,140754200305877),(1226,120960573808661),(1227,138554371817629),(1228,990910679573176515),(1229,20737441842),(1230,1153027620230996128),(1231,25636036639),(1233,3416373),(1234,25636249679),(1235,136904701575361),(1237,117110606307481),(1238,3137889),(1239,15385719593237757984960),(1240,12282150975),(1241,1071984270166646953),(1242,106115422937238),(1243,1121517267789979801),(1244,188421),(1245,3137917),(1246,9445872504002122948784),(1247,195729781760005),(1248,102767992781118716714647644),(1250,37782326334113491792052260),(1251,10921224623562902765576),(1252,960756323050346804231322861572),(1253,25636429903),(1254,15906726044),(1255,139103322218668),(1257,11585118260682169860122),(1258,11585118262331840045082),(1259,106115422920868),(1261,1855551773201891388),(1262,441403346721996850),(1263,2941285),(1264,3383639),(1265,50583239704596),(1266,255041340459950029028301619241),(1267,573502),(1268,6912811070),(1269,8486511182489587089510),(1270,1860043277530087462),(1271,3383366),(1272,25636069431),(1273,1153027620231151785),(1274,196819964190793),(1275,139101174407316),(1276,8301953673608906055849),(1279,8302025743848065999008),(1281,8560329682332281020552),(1283,1153049062788407472),(1285,1022570512747494066972065398790),(1286,196269000269892),(1287,486442642000486473),(1288,563008783803654212),(1289,563009333626634290),(1290,1531270607449530393),(1291,27808430049859721188638745),(1293,22952075337),(1294,486442641530626068),(1295,1531274456545533977),(1297,186923151433801),(1298,126458804101314),(1299,1531270607113986073),(1301,12752183335),(1302,767586904140674781940600422438),(1303,188021186420761),(1304,12148047933),(1305,53880029634585),(1306,8302025743848065999007),(1307,208915598762044),(1308,3383318),(1310,16980582632),(1312,13208332681418425950249),(1314,52178243255081260602010120081843200026),(1316,1603350193397932105),(1318,1540287702308937753),(1319,495455339551563849),(1320,9445746397716005167305),(1321,226506643882020),(1322,414377898653687833),(1323,127558852468905),(1324,22951682073),(1325,229255489667109),(1326,25568927769),(1327,7121298999746992791705),(1328,83419239239165634297397269),(1329,50583239704644),(1331,56631023542345),(1332,15705358435),(1333,1008908583192756275),(1334,242661940067096226279310377001),(1335,3449191),(1337,3137847),(1338,4058747620857481674793),(1339,93090424309049696622772249),(1340,3440750),(1341,1603340847884443689),(1342,954852741670437013),(1344,3121262),(1345,68726859595868),(1347,1711436584052023349),(1348,22952468550),(1349,32439351566358),(1352,12654718653737749102600),(1353,60480052543558),(1354,60480052543561),(1355,17181909223),(1356,25637544127),(1357,886435798775182818832452173879),(1358,127006345191599),(1359,230905831235613),(1360,25569280050),(1361,16711876801),(1363,139102986444973),(1364,6577242162),(1365,864774695164502069),(1366,1724175665335251888982071854546948),(1368,267415602438437107638873694244),(1369,32644797429120939409686569),(1370,486442641530626098),(1372,3615976216346933764137),(1373,1531277205324603421),(1374,954870333856481429),(1375,981894675970039877),(1376,12986944727637813682245),(1377,17181909161),(1378,486445390779555913),(1379,196823789396038),(1380,106115154305177),(1381,1035928530884771990),(1383,128655746375789),(1384,9445804952208547520681),(1385,1720480623255535726),(1386,229254751543349),(1387,127006345191593),(1388,9445804952206936907949),(1389,70125372288515545213763736),(1390,8781695137907845111984),(1391,16711688361),(1392,116561185939540),(1393,8560262138234816569415),(1394,25636462695),(1395,136902687924377),(1396,68726859587676),(1397,954846689523851287),(1398,1711436585126076507),(1400,130857454854215),(1402,77379554359468630784475293),(1403,315282214042779673),(1404,1121523865665151129),(1406,8302025743848334434464),(1407,1116976277048746039),(1408,1153051262549876912),(1409,1711436584387518493),(1410,193528073035808),(1411,129208187412551),(1412,1121523865665216705),(1413,9445746397716005101728),(1414,1153049062922641584),(1415,9445602263833278390425),(1417,614086269754247216448298090689),(1419,130857387499718),(1420,67707815756635976940814472),(1421,227055728287797),(1423,117110941851805),(1424,1860092211704004706),(1427,114855037250882571191722069),(1428,2801815),(1430,60479716704306),(1431,414381199201615892),(1434,229255087087669),(1436,186923151433805),(1437,193134968324319696343904960528),(1438,1585320401322893343),(1439,7181221938),(1440,60479716679733),(1441,1582216135013560243774555336785924),(1442,495449839040389170),(1444,188180185373013794954013704196),(1445,1751954682080706564),(1446,12544222869319833788441),(1447,136353670561861),(1448,15121510078609214046209153087049875460),(1449,1071984270166646959),(1450,1711436585126027349),(1451,571692156717827249231937126173444837261316),(1452,77379960363497330633670832),(1453,562164749229097570219611947317471586861060),(1454,1612347497383387177),(1455,140754200207513),(1456,3407934),(1457,6577176626),(1458,11363460092572981370921),(1459,8560329690579020873890),(1461,25636069407),(1462,9445737374571684036767),(1463,1531277205727518793),(1465,16644915299),(1466,129208187412678),(1467,22951682067),(1469,7139648368661107307413315910828036),(1470,1603340846676647972),(1471,12986944717192318984224),(1472,1720568578212331599),(1473,105010743230514),(1474,9445746381771072995481),(1475,1878069770264944690),(1476,195721459228708),(1478,1585320401322631193),(1479,188185324230183448801647394820),(1480,15975132599651529965590),(1481,954862637811957911),(1484,22951747615),(1485,25638387743),(1486,8560099994902725992584),(1487,94569275646117),(1488,2801671),(1490,136904701550745),(1491,136355147202671),(1492,9445795942808658911405),(1493,1135006073419169829),(1494,228705801035831),(1495,9335124487766290473153),(1497,9445795929614049476777),(1499,8781713156156255903913),(1500,106663500767381),(1501,107212988154007),(1502,24092655638),(1504,824258248886763667),(1505,123709890928812),(1507,9445800424966601416864),(1509,7084387493902797480028),(1510,103915929772194),(1511,9187437914944326279304),(1512,1139541561568665773),(1513,127007486189734),(1514,269893900405549592242462785540),(1515,106115422937254),(1516,145655974592827369775372087065332959723524),(1518,8781713152306824356016),(1519,112163139592373),(1520,9335115477816645787817),(1521,8781695141206379913374),(1522,1878069771338784859),(1523,846782118740426741711540191236),(1526,113262651236535),(1528,9445809449759787311264),(1529,15503646889),(1530,1040440376715141278),(1531,855784545655709849),(1533,136351656140851),(1534,846776247359185044),(1535,918840439003775129),(1536,8560329694428586860680),(1540,1135019818724311220),(1544,70124818827633892575674504),(1547,959372836052836505),(1548,1116991667460038697),(1549,1013424828077023413),(1555,1153051261945897136),(1556,112163139526820),(1557,1053968770869780564),(1559,1540357530626621524),(1560,9445795929614452351152),(1562,7859231815839272689813),(1564,77379849651506592546889925),(1566,927842140230459543),(1573,210022426263744),(1575,7181492297),(1577,14020390289414376366172),(1579,136904298733721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f408bc5b51529 0x183c53480f31166 0x3ce51e85730ace 0x3cc47b815911b9) (w 0x1c51e856701b2 0x19045af88f681b3 0x3640038a3d0ace 0x5b63208b5e81e7)) (q (w 0x7e61d381f91481 0x2394445823f1169 0x28f42b9857502da 0x36607980d9000e) (w 0x3ce51e857311a9 0x183c534823111bd 0x28f42b380f3074e 0x5b6141868481e7))) (q (q (w 0x28f42b380f311b9 0x2f0408a83d081e7 0x19643218b9f05a6 0xc940ab8637055e) (w 0x28f42ba89f702b2 0x3cc32086070c22 0xa0c33b40d981b2 0x228429988c701e7)) (q (w 0x15cc2b388e511ee 0x184c06c8007147a 0x4563f48a94800f 0x29a408a80f3125d) (w 0x166c5a140f38ace 0xeac5b280eb14f6 0xa0c59687550da6 0x5ec58d8a9305be)))) (q (q (q (w 0xf04438889f118a 0x203c3e98889108e 0x3642b9857501e6 0x184c3078a6916be) (w 0x19040038a3d0ace 0xdc4126826281d7 0xe8c3e6820d0412 0x2cfc35586bb0eaa)) (q (w 0xa0c0b68ad51636 0x24440e2803d05be 0x224443c88cd114e 0x29a4075881f11d6) (w 0x184c003860f16be 0x15d42b3857301b2 0x2f62003c641147a 0x2c9c46d40d987d2))) (q (q (w 0x22a2075c8e311ae 0x3ce43d8903169a 0x23e20abcaab1139 0x21ba079c90b01e6) (w 0x29620acc8d7143e 0x230a118c5150f2e 0x5e43ec423f926e 0x12131c36b06c6)) (q (w 0x2d0445642f7806e 0x230a195c13311a6 0x2c820ddc4e70376 0x174c3ca88df0a6a) (w 0x12544a9439991c6 0xbdc00286190732 0x2aac11f43998c22 0x8fe44e84e71162))))) (q (q (q (q (w 0x1fb40eac23d03a9 0x8fc0f880d71406 0x15bc30c83990086 0x280a11fc2f7000a) (w 0x8fa06bc0d703aa 0x126435941d595be 0x26342e9832a847f 0xdc0f38ad30f4e)) (q (w 0x186430885b301fe 0x3fe56f81d5000a 0x184427389af16c1 0x1411f8adf0c32) (w 0x15bc07f89b303aa 0x124c35940ff800a 0x18e4539807a83ab 0x22c444e886f01ca))) (q (q (w 0x55e0ab88b0847f 0x167c37187a9133d 0x236c0728a5d00f6 0x202c42188df10de) (w 0x8fc45882810036 0x184424588e302ae 0x7540eb81f1113a 0x35a00dc6b301fe)) (q (w 0x18640dd40d78ade 0x238c567855f0b66 0x184400d87ed01ae 0x1acc24780430ade) (w 0xdc56f80ff03aa 0x1d643a38b888037 0x2a543d487a7113e 0x35e2cc8a690c72)))) (q (q (q (w 0x99a0abc4930c11 0x34c58c41bb891e 0x99e25c8a0e847f 0xcae14081c50d29) (w 0xca138c97d04e1 0x1d3454f899f04aa 0x25d4393897112ce 0x2cf410040338e46)) (q (w 0x18f412a81a70c4a 0x1c9c4b8874d0f36 0x132c0c8872312ea 0xee625e8a828733) (w 0xe9c29d878f086d 0xf4604a86ea8783 0x18a213c7311435 0xd941b1815b0482))) (q (q (w 0x173c41a415b8842 0x37408f442b8016 0xf3c46c411f8166 0x3de00880f6886f) (w 0x4e207ac01101e9 0x4c09c40118022 0x27604e807c8027 0x1f2098c13100f9)) (q (w 0x14ec061407d819a 0x33614484048187 0x229a09cc00707ad 0x28c3954115822a) (w 0x1f940c740a392ea 0xd9c135800a831f 0xebc0cd844316da 0x169c2d789811306)))))) (q (q (q (q (q (w 0x117c2bb80170bf6 0x50459743d784fe 0x18842d18bd50296 0xa4c3e5883f0c4a) (w 0x25c44cf44058986 0x130c00388d2893b 0xb0426ac8c514ce 0x231c46688c31192)) (q (w 0x2e340964505800a 0x1d4435384a9099a 0x1eb402d87050f92 0x133625c87a90f4e) (w 0x101410a86550dfd 0x234c3a7879b153e 0x954340800700b6 0x201c266899f1396))) (q (q (w 0x233429987cb107e 0x16e15c88cb0972 0x16c461898b09a9 0x232428288c710da) (w 0x231a02dc8cd000a 0x2334461898b09aa 0x1d4a10ac0051192 0x1a2c0fa44058c9e)) (q (w 0x19bc0dc864f1586 0x14cc20288c50716 0x16c4578505119a 0x85446588c70972) (w 0x16e46180051192 0x31a0fac7330901 0xb7c5dd80f5013a 0x38c0a482d10212)))) (q (q (q (w 0xcd40b5868d02ca 0x1c9431e86750cfa 0x10c40fa87a9153e 0x17043aa86991492) (w 0xe9c54a83a513de 0x221443688c5007a 0x2b7c5af822b1196 0x201c46186890c9e)) (q (w 0x118c29987cb107e 0x1c46988cd00b6 0x29044ef8430818f 0x2b7c4918885125a) (w 0x2a7c0d38825133e 0x20fc403874f0f52 0xe9c06388af0f96 0x14cc54a85c1074a))) (q (q (w 0x856466800711a6 0x29bc243858503c1 0xe9c1d282150e66 0x233429987cb107e) (w 0x230a0f0c0c7115e 0x133624782158e92 0xf3416e8be7058d 0x77c3e5883f10da)) (q (w 0xf3416088c2879b 0x1b8c3998a6f03ba 0x20921e6c8cd115e 0x78446287a90456) (w 0x22141e6805b018e 0x16c0f088c5099a 0x19344c741e1818e 0x14cc0fc88c4879b))))) (q (q (q (q (w 0xf3446680c7115e 0x232c02d848b110a 0x232c245821503c2 0x100a02dc05b03c2) (w 0x1cc4242895b01c6 0x286a063c3a70e16 0x31a0f0c4bd0e5e 0x1e8c08640c78b72)) (q (w 0x7e606f80b708d2 0x16c2b3895f1185 0x8560c080f480b7 0x7dc1e6c2cf05a6) (w 0x13362b3895e8807 0x17ea26ac48b12a5 0x2672282c27d178e 0xe5a28cc19d0ca6))) (q (q (w 0x5f40094397883a 0x5f400840af815e 0x89c4eb4011815e 0x441808261036a) (w 0x9641a189b5059e 0x11542f84011862e 0x9f403140af8ad2 0x2f7c1b283630336)) (q (w 0x166443d417d8ca6 0x2b2c34480aa844f 0x30a41b581cd0342 0xdc030832104fa) (w 0x3d4169441d8c9e 0x108a2afc1d1173e 0x114c23784711862 0xacc614868b06aa)))) (q (q (q (w 0x2a8c20e855f055e 0xd2c005864f152e 0x7b4533441d8692 0x11be47e881708a7) (w 0x23e2238c59911d9 0x125c4ff455f8b32 0x169e2cc890a8adf 0xd565ef83550739)) (q (w 0x11821cec3150be9 0x9dc2f944618832 0xc543de83150016 0x9f45e145b78ca6) (w 0x173e027805a8b73 0x24422e9cadf159d 0x174c2a645db8b32 0x174e2d98b168a9b))) (q (q (w 0x278a165c5cb0595 0x133456745e58986 0x176c2f6c61d123a 0x9fc22f8bb28bb7) (w 0x299c2ed46078ca6 0x17b400284170986 0x157e30e891d0abe 0x182630e84051239)) (q (w 0x157e304855f08e1 0x2d7a306ca1b0bb5 0x107416746298c9e 0x171c0eb81df0872) (w 0x29a42cb85750aae 0x18a42ed83a70bda 0x181430e891d0abe 0x193c3068735127e))))))) (q (q (q (q (q (q (w 0x11c220ec61d123a 0x187448e841d0456 0x2a8c48e441d8abe 0x75c01c460d8c3a) (w 0x1fc40138af70b8e 0x124c0218227083a 0x24742af860d074e 0x176c30484710c3a)) (q (w 0x10e41a185648073 0xe9c2a6805b0072 0x11c4306848b0b4e 0x157c20e87f10c12) (w 0x17b4534861d123a 0x89e56780398bb6 0x94e2ab82530aa5 0x235446e811711bd))) (q (q (w 0x2a8c5d283ed14d2 0x1d8c063441d8926 0x1d5c2aa40c7807a 0x8ac62788b28873) (w 0x22c43278a971176 0x147c06b4471917a 0x271a06bc5b50c72 0xd0c3af82cf0cda)) (q (w 0x27ac0e2855505be 0x23ac01e834f114e 0x2b7c11580d710f2 0x257c2b3841d0d12) (w 0x28c445440d788e2 0x151c53d86230372 0xe9c4f787550f2a 0x89c06b891111da)))) (q (q (q (w 0x257c2b38a690456 0x224c08b888881af 0x159c53480d71122 0x35e4af822b15be) (w 0x12f41db85891425 0x1ea44cf859e822f 0x25f4408434f8f36 0x10761c5859908ca)) (q (w 0x2a28fc2dd1081 0x12f416b454d832e 0x154e0dd800485af 0x606280010141) (w 0x2865f68a9d0015 0x11da2abc38b1021 0x2f3c11f447781a2 0x69c389423f8926))) (q (q (w 0x25c43a8879d0c7a 0x157e3aa875d1272 0x1d5c4ba81510a91 0x1596548848282a3) (w 0x11ea2cfc39f0901 0x37c4924397872e 0x185c02d45c781c6 0x168c2d2892a8bb7)) (q (w 0x159c35f424d849a 0x143c57184808bdb 0x2d52304c46506fe 0x2e1c3d3460d9376) (w 0x126e24d86088c5f 0x182654e8c3d05a1 0x17341b48053036d 0x190613b8653033a))))) (q (q (q (q (w 0x1fcc3db8537081d 0x274a207c2830e6e 0x1a9c364812f035a 0x19402386f1081e) (w 0x1cdc4c6862d00ce 0x1504154440f8506 0x268c39b840f0172 0xc24261898d0c5a)) (q (w 0x103e4c68a870506 0x26343168615044d 0x190e2b58ad08a83 0x193c3448ac3013d) (w 0x124c247885a8cab 0x19663a4857504fe 0x103c425865510bd 0x1ed4480440f9086))) (q (q (w 0x26341848b3511ee 0x18740f68a868cab 0x19be3288a968cdb 0x19564c6866d0caa) (w 0x187432a8437150d 0x28544374437931a 0x182c24a849911aa 0x3ac46b85670c9a)) (q (w 0x25d430e829305ca 0x3ae21b8005131a 0x3ac21b866f0009 0xc2430e86d681d7) (w 0x3ae0758437131a 0x2232038c071025d 0xaa400082df1586 0x268c184828310ba)))) (q (q (q (w 0x223221bc4630de2 0x10dc0dc81c50cb2 0x198432786cb0d1e 0x15043ed88d90cf2) (w 0x25bc075840f020e 0xc24312840d1606 0x263431682270afa 0x71432c888e886f)) (q (w 0xb7c11744958372 0x8bc561888e845f 0x236c327849510ba 0x3ac4d18309086e) (w 0x8bc3ef80ea845f 0x8be2ba843e81d7 0x10de41387eb1249 0x2634316828314b5))) (q (q (w 0x275403881ac887f 0x1cdc097816f089e 0x18b437882830172 0x88c261898d0812) (w 0x1aa434786cb0002 0x41c11986610cf2 0x7420786f10506 0x18940a6862d081a)) (q (w 0xc24154898d0612 0x18b4113857d1346 0x2722000c283131a 0x405a88271696) (w 0x74075840f0e6e 0x18940a6862d081a 0xa0c18482a9131a 0x14c1c140019346)))))) (q (q (q (q (q (w 0x115c58085f9161a 0x252038c19d0b9a 0x4be08d811d092e 0x36a000c43f0001) (w 0x1e0c092847b02c2 0x20fa06dc0d31356 0x159c42f414d8c2e 0x23410341618d7e)) (q (w 0x532048c1c50122 0x75c04886bb081e 0x20dc307886302c2 0x20fc30c884e8123) (w 0x58601b885e829b 0x1cac0a640918122 0x44434d8975081e 0x1354417884b017e))) (q (q (w 0x159c046808f15f2 0x132c37686ae8223 0x5345d2884a829b 0x6b462b8852835b) (w 0x6b642182df105e 0x16640d681111085 0x11c03280910fce 0x124034804b00ce)) (q (w 0x43c21c869a8223 0x23404780d701ca 0x19c03480470fce 0x20bc024804b00ca) (w 0x53442581ad02ae 0x1664421811110a6 0x19c02380650fce 0x20dc02480690096)))) (q (q (q (w 0x2360b085670122 0x217c046800710c5 0x2461c88474811b 0xc0430c81530025) (w 0x7f41e98bb904c2 0xac416782d10362 0x27b43844013855e 0xb4a087c3c9074e)) (q (w 0x1c240eb89e11512 0x14cc1e4810f074e 0x21243028573108e 0x1a4023804b011a) (w 0x193c03280670092 0x43c42341119086 0x14cc088883b03be 0x11c025808d1092))) (q (q (w 0x194033804900d2 0x214c118882e808f 0x24c2b98b090582 0x44441d8047011e) (w 0xc9c4ff40479086 0x11e023885e8093 0x7c456b85711265 0xf5c2d6896a8097)) (q (w 0x13ac57e40658c0e 0x1a622b800a80cf 0x149a046c1b903dd 0x1a2047c457161a) (w 0x194c1b385f9032e 0x20cc56f884280d3 0x2ce2023c85f008e 0x2b7c46d409389a6))))) (q (q (q (q (w 0x23f41f18a62821f 0x7ac5e6411183da 0x17e20a6c2170432 0x2e1a0a9c1a3086a) (w 0x22644e08ae10502 0x1c482416183da 0x6b62bb8ad08347 0x2b2a0f5c2830dfd)) (q (w 0xba431e41ef8156 0xa2c28e42078952 0xc45de895c842f 0x202a111c02f005a) (w 0xa118c49304a2 0x2fc4bd40038282 0x1c244f08ba084a3 0xac018838b078e))) (q (q (w 0x28dc2e1402b9026 0x2bdc49682010eee 0xdc54f8801020e 0x69c11886390ff2) (w 0x1ccc4c6874f0f52 0xc424387610e62 0xbc035802d0f62 0x20ac2b3806f00da)) (q (w 0x207c26a881b000e 0xae023802b0446 0x15b4302864f1015 0x88c40f802b101e) (w 0xb618a8be28057 0xac413402f9592 0xc65b6852e8057 0x18f2035c19d0add)))) (q (q (q (w 0x122036c4830576 0x1322024c19d0c96 0x1be06989ab0642 0x40a024c4970091) (w 0x40e0158255153e 0x69e31e82bf0905 0x80653e8abd1771 0x2344489835b117d)) (q (w 0x8c65fd88d08447 0xb4c16788170429 0x98624b8ada842b 0x23f409983e30a91) (w 0x11c10f42bf9712 0x11c338421f8056 0xe0e023892c86b7 0x19e21c8c0470ce9))) (q (q (w 0x11c33043c7808e 0xac02380748793 0xac023866280eb 0x11c015867c87af) (w 0xac0238680881b 0xac0238922881f 0x10e60158656886b 0x2d5a21fc02b0cbd)) (q (w 0x196a227c0470056 0xac17044758056 0x11ee015884c85c3 0x125601580470d59) (w 0x2d0a0e0c0470381 0x1542269c0470056 0xc1228ec02b008e 0x2162182c0470056)))))))) (q (q (q (q (q (q (q (w 0x11c36a452f808e 0x11c39245418056 0x11c01581bc8aa3 0xac023801e837b) (w 0x11260158448803f 0x15be015804716b5 0x50e01580470285 0x15d601580471415)) (q (w 0x1c6232ac04717a9 0x11c37d4657808e 0xac5a546598056 0xac0238b508cb7) (w 0x19860238b8e8cbf 0x198e023802b0e25 0xa2336c0471675 0x11c1cd4029808e))) (q (q (w 0xac0238aac8737 0xac023810a8cdf 0xa9601582a48217 0xa36023802b0519) (w 0x28e01580470145 0xca1ccc0470731 0x11c38040338056 0xac06c46718056)) (q (w 0x11c1a740d9808e 0x11c126434f8056 0xac02380c6849b 0x11c015855e818f) (w 0xac02385c68abf 0x19d60238b488b8f 0x85a023c047086d 0xb74164402b8056)))) (q (q (q (w 0x17f45c8421781ca 0xb7451789790e72 0x10de1d381df01ca 0x239233cc40d06b5) (w 0x19f64458873086e 0xe6a340c43906b5 0x1ea425484a713e2 0x21a21cdc73f0f36)) (q (w 0x103a348c89f086e 0x29044464693887e 0x28bc39a893f15be 0x239c31483a710ea) (w 0x40a34bc9010a66 0x1cc43a687a714b2 0x2d8c39b8683067e 0x1ab614085330d53))) (q (q (w 0x312081c74f0205 0x6a415182a70622 0x103c33f868d087e 0x18f412a81030576) (w 0x2dea062c0e70502 0x1d4458182d70976 0x3143d387ad131a 0x161436d848301d2)) (q (w 0x31614084bd0d52 0x1ea431282d70549 0x1cc4399898d0e9e 0x21dc3dd84bd018a) (w 0x118c247849310e2 0x1f3c399839a818b 0x4b2073c0e50906 0x1ab444e416582ca))))) (q (q (q (q (w 0x22fa0d4c4bd11ba 0x1e02151c8951832 0x28dc48d42a58462 0x12ee1138620854f) (w 0x10d20b1c0d102c5 0x13d4040468d8e2a 0x1aa619280cb0c6e 0x18dc27b827d04c5)) (q (w 0x1f423c46ad9302 0x13dc31a8bfc88f3 0x1a341f7463581a6 0x1f41e98bba87df) (w 0x87410d80d887a7 0x8764b584e88437 0x83e1758583041d 0x79620786b703c9))) (q (q (w 0x2362274cadf11b1 0x228a2c1c6050c9e 0x1a5c46c468d806e 0x160e2b985828d2f) (w 0x299c1cc868d1201 0x14343ed890703da 0x239c0d1838b08c6 0x89a346c2b90b06)) (q (w 0x160c47346af8c2e 0xdc48081df0452 0x1a3445b84e9111a 0xb0455f81908b07) (w 0x295446c88750066 0x1a3445b85831146 0x1434231890703da 0xd3c31c4583800e)))) (q (q (q (w 0x1d543ac89710d1b 0x1f6c48180d70aaa 0x13a444681a3120e 0x52418285c28d67) (w 0x18f431c820504aa 0x1b043ab869f0e22 0x1b443bb87af0d76 0x41c581836f0706)) (q (w 0x241c3ed879b0f52 0x8ac473803d0346 0x13a444682df038a 0x15f43278b5f10ea) (w 0x5262c188f30d66 0x93453d85ed1201 0x824106800903ae 0x5243ac86bd0cfe))) (q (q (w 0x1f6c0e282df0d66 0x21d401e81a3120e 0x13a4446864f16be 0x160c479822b11ce) (w 0x22dc1a180128013 0x228c01b83170d2e 0x13a446c822b0012 0x279a004c58311e6)) (q (w 0x10c4524874509a6 0xe944f7855f0f2a 0x1f6c11588e7074e 0x2402d858311e6) (w 0x2404274888d0a66 0x23640d18907006e 0x13a4004805b009e 0x1d6c43a40098a1a)))))) (q (q (q (q (q (w 0x159c47388f315f2 0x13a4446805909aa 0x22dc0eb8bd68027 0x4c4808b5d105a) (w 0x23fc2aa8755129a 0x241c274888d0012 0x52648188d90c26 0xac44c580b307bd)) (q (w 0x228c46c83170d12 0x2447f84170292 0x1a2a0a4c6170c26 0x193424887df102e) (w 0x262c1e888748413 0x253c15482df0166 0x2364181800911fe 0xa0c274888d038a))) (q (q (w 0x68c483814900b6 0x239c1b98900841b 0x2be416088f30ace 0x1a2447f424d92ca) (w 0x25a447343058012 0xb7c18288f304a2 0x1b6449c824d10ea 0x223445181c5041a)) (q (w 0x23fc46c865109d2 0x544385420d8012 0x124448085330046 0x205c43a84e9111a) (w 0x262c473838b0ca2 0x2364106868911e6 0x21d2011c00911fe 0x239c4f282df18ae)))) (q (q (q (w 0x23cc00488ff1316 0xa0c274888d060a 0x16c0d189070612 0x4c48041498292) (w 0x4e00488ff0292 0x262c48086a311cd 0x23cc00988a30922 0x8c00488ff060a)) (q (w 0x11541f0401391b2 0x54c2ae40238766 0x1a020a4c27f0ad6 0x10d2060c0b90182) (w 0x25fc5be41538d8e 0x57c15841a38716 0x7f2106c06317be 0x25dc23441fd8362))) (q (q (w 0x94631488e2849b 0xc164d2840d0859 0x11fa1b9caa311c5 0xb4c16783b3866a) (w 0x24fc515895c87a3 0xb4406e84870e6a 0x7d43d4863d066a 0x24541b9848f07aa)) (q (w 0x10dc44b43d58d0e 0x2454128887f028a 0x23c41ea88c10d0e 0x94411588e284a3) (w 0x4cc41c82be84a3 0x185407f43d59232 0x10dc01b891481ff 0x23f443f8331115a))))) (q (q (q (q (w 0x51444b88c104a2 0xa041ea433191e2 0x159c4568bab16ea 0x299c1cf8915006e) (w 0x230447e81ed0222 0x126412888f1028a 0x13a088c3730662 0xdcc1988499028a)) (q (w 0xdc088861900b6 0x4461288111000a 0xf5217bc25105ed 0xa0c07f8bab0c2a) (w 0x186402d82f7115a 0xb9430d42f784a2 0x1e9c12b433185ee 0x72448a42578ec6))) (q (q (w 0x4440f3813311e2 0x120c08f84688393 0x126408fc9e10cd6 0xafc0f687550eba) (w 0xf8c4568bab1572 0x254099891905ee 0x94447e81c9112e 0x44471413391e2)) (q (w 0xcc446982f70222 0xafc099889a857f 0x109a099c1c904a2 0x24541f1853302a2) (w 0x546478825111fa 0x11a419a89570e45 0xacc5c980b305a2 0x44412888fd07c6)))) (q (q (q (w 0x150438b83408393 0x27437c8939087e 0x1c8c39483a10a72 0x11a412684b3157a) (w 0xab4116805d00b6 0x1e4c0e886170166 0x4c1f187ef0806 0x23f443f857d05ee)) (q (w 0x225c2a788f104a2 0x444099815103ce 0x226a04ec1c90372 0x276128809d028a) (w 0x4463aa811f0eb9 0x444305856710a9 0x2741f184990c9a 0x446478825111fa))) (q (q (w 0x298c48a839f0485 0x23c408881ed14ce 0xbdc12888fd07c6 0x51404a8bab0266) (w 0x11bc32684528223 0x94447e8037122a 0x44404e82f711e2 0x119c09f84a8813b)) (q (w 0x1c143d48727098a 0xe1408541118f4e 0x25d43d4846508ce 0x156a085c7310e66) (w 0x1c04ec09d0ae6 0x4ce309809c823f 0x51623180fd0839 0x51430c8a6b1275))))))) (q (q (q (q (q (q (w 0x118c0f188e9006e 0x51648585350b4e 0x1448480fd14cd 0x23a40a2815188c6) (w 0x159c5838a62828b 0x78c0a288e902a2 0x3f623180fd08c6 0x236c07e84cd0009)) (q (w 0x101446d40fd88c6 0x132c20840fd81fa 0x22c20a2c29301fa 0x2b9c265886f01ce) (w 0x39e56f80fd0026 0x22720a8c96314b1 0x39c0028adf006e 0x126c44c40e788c6))) (q (q (w 0xa4c2bc84cb13e2 0x3ac3d3874d0e62 0x1b7c3cd872708c6 0x72602d80fd01ce) (w 0x5820a2cae70289 0x18e43d487a70e4e 0x193c16084330b66 0x15e430e84cb04fe)) (q (w 0x72430c80e70526 0x39c0a280fd08c6 0x2e4196884481cf 0xedc44e840b0f36) (w 0x26e45ba82270976 0x42c2408483073e 0xdc5e586190026 0xef407e854f0996)))) (q (q (q (w 0x89c1dc40b98ada 0xe7c3578664828b 0x18e40d3811682c3 0x1ccc4b8889901e6) (w 0x12ec3cd87950e4e 0x4c0b08b75044e 0xb04027805b0c32 0x3f423184cb006e)) (q (w 0x2e605c856d01ce 0x12ea073c6170b9d 0x3f426580f38c2e 0x4f41828512822f) (w 0x1a94054812d009a 0x5bc29984350d06 0x129c25488dd085e 0x1d4431c863d04aa))) (q (q (w 0x1e543cf89710df2 0x132c02d81170f36 0x118c0028013077a 0x2a620280fd0172) (w 0x207446e87cf0cad 0x3f405c84050152 0x1c9c51188d48153 0x112205cc4cb0f52)) (q (w 0x59c11b82550f9e 0x12a428886210c4a 0x1c9c37c874d0f36 0x2354511872312ea) (w 0x18f208bc0b90996 0x160c30c84e70172 0x2e607e80a9022e 0x186408bc6cf00b5))))) (q (q (q (q (w 0x118c00280370172 0x4f654084ba825b 0x5a40fd81b50b29 0x171435f85f104b6) (w 0x188425d859715be 0x39a0b0c64f0ace 0x288c459416795be 0x1a0c361828c82d3)) (q (w 0x15d42178589081e 0x27c41dc863d04aa 0x59c1138169133e 0x1c9c4b886f9094e) (w 0xdc0b0879b0f2a 0x2e405484cb0a9e 0x2e607e812d0026 0x132c30b8a2302f5))) (q (q (w 0x3f44f8805b0c72 0x1c9c3cd80f282c3 0x132c4f8805b02c2 0xa04189416181fa) (w 0x14cc37e868302e6 0x288c3e988eb078e 0x12a42008141046e 0x1c143108625094e)) (q (w 0x1ea43d38727131a 0x58607e84cb02c2 0x954254816f0869 0x25c437c83830c7a) (w 0x2a7c1d285a30b4a 0x14cc3bf87230e4e 0x1f1c45988bb02d2 0x4b400980b902c2)))) (q (q (q (w 0x2a605480fd0996 0x12a40b7842f0ce1 0x18f431c8255094e 0x19d205cc9710df2) (w 0x28c28887a70fca 0x2c0c1f688d5070e 0x1c8c3e78b4d02b2 0x118c31282370e96)) (q (w 0x3f426587950c42 0x28c49e889c8147 0x1c8c3ca86250606 0x2a415c84cb0172) (w 0xc0c49e40a381fa 0x1c8c3ca862518a6 0x11d2096c0fd0996 0x16241ba85750a7a))) (q (q (w 0x4ac17784350f02 0x2dac25384a9085e 0x1be431e863904aa 0x28c172812d12e2) (w 0x28e3e780fd0996 0xdc02d80ff009d 0x28c2c180050c32 0x1e6a051c0fd08c6)) (q (w 0xc0c05987b501de 0x15cc30e82af0566 0x257c2b380050026 0x97c3d340ef88c6) (w 0x7f416783350c7a 0x14440c4852b01de 0x193c30e84cb00f2 0x14009857315be)))))) (q (q (q (q (q (w 0x2a4051895f0ace 0x3ca03cc0fd08c6 0x13c02d80b90f2a 0x159c002801300f2) (w 0x132c051895f15be 0x2a415c80fd08c6 0x2092051c05900f3 0x227402d80eb0f4e)) (q (w 0x3be54b80048153 0x3ce03c864d102d 0x3ba07eca870bb5 0x3be03c864d08c6) (w 0x1c7c1c1830d0bb5 0x1ed420385a50796 0x1e6c26d84bb16aa 0x119439487270e1e))) (q (q (w 0x21a4440838b007a 0x28c28687c3113e 0x1e43268ac301e6 0x3fe07780130986) (w 0x4c26180fd0975 0x288c50f887081fb 0x28c07e879b0e4e 0x3bc00984c301e6)) (q (w 0x3c409040ef81fe 0x57c29840f3832a 0x22240de88ea81fb 0xe341c580b7017a) (w 0x1c9c232820b070a 0x2d54205879b0eb2 0x19ba07fc4c308c6 0x2f434188b30516)))) (q (q (q (w 0x14fc1c585a5016e 0x26fc23384650416 0x28c23187590e4e 0x14205bc0130986) (w 0xe2c232872313c2 0x4c261881711aa 0x28c3268463000a 0x2aa028c0790922)) (q (w 0x118c02887dd01ea 0x3bc32688171586 0x146041808700f2 0x2f6292845d0c01) (w 0x2f42fb859701fd 0x28c0288aa304ee 0x4c32688171586 0x3bc03c8491000a))) (q (q (w 0x10ec09e405188c6 0x130c04180510b66 0x124423180050026 0x854055405180f2) (w 0x124410481fd05a6 0x20e32688171586 0x1ed430b820700b5 0x2dc39f879b0f52)) (q (w 0x181404180ff044e 0x205c56180a300a2 0x1400984c30c9a 0x118c07780790922) (w 0x1e6306863c80a3 0x1f3425383a907dd 0x1be44f781dd102a 0x20e299894d13c2))))) (q (q (q (q (w 0x1682051c3371081 0x14446b40b78156 0x237a077c7df017b 0x235430b88dd189e) (w 0xeec077809f00b6 0x1ea412a8670813f 0x1cc4399818b01d6 0x7840d489e905c6)) (q (w 0x237446d82931436 0x27c249886f11aa 0x27e077805111ae 0x236c04f86190011) (w 0x224412400981de 0x3ac39887a7090e 0x23541d3800900b6 0x14446b81bb11ba))) (q (q (w 0xd842f483648013 0x27e13f89208113 0xc9a075cbd1139d 0x2fb40be40ff8c92) (w 0x129a090c45d08ae 0x6aa096c3e70982 0x1464250413d8502 0x194c1b241598c0e)) (q (w 0x5860ce83170686 0x5e40cd87fd03d1 0x194c4fc8bdf130e 0xc020b3c45708ba) (w 0x1a0c22741698a0e 0xb84203865482df 0x2a7c28786210c4a 0x62e3a7879b0f52)))) (q (q (q (w 0x1440cac0071181 0x6a65af81a7916a 0x6a60d4864f1161 0x39a0d5cadf1161) (w 0x22d4238803709aa 0x6ac00388c100a2 0x6d6028811e81cf 0x5c425b844b0211)) (q (w 0x18f42068b8d0fca 0x7d41bf87a90aa2 0x1a64384843103e6 0xe942e087550e96) (w 0x14cc1d38a9513de 0x6a443587c7007a 0x39c45d81ab1106 0x22c2073c8b9034e))) (q (q (w 0x69c07388b30456 0x39c34481a681cf 0x792073c1951162 0x5c6299895d04a6) (w 0x261c56881790629 0x2020cac27f06c6 0x19820d3c27f06ee 0x9fc2e6414b8296)) (q (w 0x151c14f86228353 0x4e00989048357 0xd8c5f6826f184d 0x11e20dec08104fe) (w 0xd5c04c81c99332 0x194c57e8527037a 0x26604084eb0242 0xd840d081770b41))))))))) (q (q (q (q (q (q (q (q (w 0x168c1c1417797da 0x7860cb8364837b 0x26020f1c34504b9 0x194c0758637075e) (w 0x8742f7837883d3 0x7ce22e8653175e 0x7cc4c085eb15e9 0x17da0f9c65303d2)) (q (w 0x11742d6852d06ba 0x194c0f9896b09e2 0x194c585821c83e7 0x246048847883eb) (w 0x249a0fdc0350b41 0xa1c21f42078cb2 0xfac1f386808413 0x8de02d88d08417))) (q (q (w 0x235a121c0510265 0x184c04e805115c2 0x2e43ca84ba849b 0x4c0f682518572) (w 0x26d41e74253813a 0x96e30c801301ba 0x16f42dd816b0ce1 0x96c2b2800d04ea)) (q (w 0x2394439803d05be 0xb943268969102e 0x934028888b0572 0x94447c8613013a) (w 0x184c04e805104a6 0x3617286190026 0x344508011079d 0x274028801304a2)))) (q (q (q (w 0x185c17286190c26 0x463ca8624801b 0x5ae006868901dd 0x2e2126caed11b5) (w 0xae417288db097a 0x5ac357824d0f2a 0x185c06b40b98026 0x4cc05c800d0572)) (q (w 0x104c2ca400d8c32 0x1dc24140b98842 0x394062886880ef 0xe408f40c58916) (w 0x23e445085350656 0x39c570888b0c2e 0x90c46b8037001a 0x1a0c29a887a8073))) (q (q (w 0x2274140873314b2 0x4c113824d0f36 0x185c00680e7013a 0x5ae01c81d50c26) (w 0x5aa0eaca5910d1 0xe200dc6170036 0x2b7c00d816b89aa 0x2964433401b806e)) (q (w 0x93630c80128487 0x236c4d380c500ed 0x185c41485350072 0x229400680e70502) (w 0x1c04e8037097a 0xe40ab84a502d6 0x55c01c40c58ace 0x15540ea40398ace))))) (q (q (q (q (w 0x2e041eb877d0b86 0xee44cf82550486 0x6c2a7800d01ce 0x25c43cd87330eb2) (w 0x18843cf87510f2a 0xdc003809d018a 0x155444740398072 0x1c04e890b114a)) (q (w 0x1d640b5801b0072 0x27406286210f36 0x93430b8037000e 0x185c11381328037) (w 0x54c110401b8036 0x31608c81a08073 0x185c46f85b50289 0x27446d801b11ba))) (q (q (w 0x293208cc013000e 0x4dc43787a90e66 0x4642a9812511aa 0x39c46e889d11ae) (w 0x14400d8617001a 0x31208cc007013a 0xcd41b2830102ea 0x26c2a3875512ae)) (q (w 0x6e41588a69044e 0x185c4eb83171546 0x2b7c003809d0036 0x2d7c34840c58c9e) (w 0x229c45088810456 0x46456f864f018a 0x14400d800d01ce 0x19f2062c007013a)))) (q (q (q (w 0x1a2457088f71316 0x14400d800d01ce 0x4660628c57023e 0x39c44381df0ccd) (w 0x6c46e800d0c2e 0x235a099c119024b 0x47c0288119045e 0x222a062c133018a)) (q (w 0x30ac41188f714ea 0xa0430b896515c2 0x6c077800d01ce 0x466062811f00a2) (w 0x39c47b80590cf9 0x47c028801b001a 0x2d742eb40598232 0x19ec49f822b1536))) (q (q (w 0x39c140861714d2 0x3140778059001a 0xcaa02cc01b023e 0x1644488a69044e) (w 0x314006861701ce 0x2b8202cc01b023e 0x14432880591326 0x2202cc11f01de)) (q (w 0x6c309809d15be 0x4960928119818a 0x2d7c474862b10ed 0x23d4447853b0456) (w 0x6c30b89091216 0x3407380c50502 0x274028811900b2 0x166092864f0c26)))))) (q (q (q (q (q (w 0x1b8c3d4817b0c71 0x185c0728027058e 0x31416c82810036 0x8ac00680e703be) (w 0x313c4384027824a 0x8ac5af802710f6 0x9e092864f0c2e 0x1b8447282c11459)) (q (w 0x23e461587370782 0x6c30b81df004e 0x27402881250502 0x3407382d90c26) (w 0x1ea43464027818a 0x4f40ec86928267 0xb64140807b01c2 0x161405a83a30dc6))) (q (q (w 0x1a74399810d145e 0x21e401e80e50266 0x23dc1158b5f11d6 0xb6401389110fc6) (w 0x6c006861701ce 0x184c04e8051018a 0x9e02c81250c9e 0x219c52687330265)) (q (w 0x1efc1158b5f1112 0x9c44888931116 0x34073801b0c2e 0x27406280510232) (w 0x164092864f0c26 0x6e30a8012801b 0xbe2013c0ef023d 0x9c46d40598252)))) (q (q (q (w 0x2d6308801280f7 0x2b2a062c0010f4d 0x272070c79307a6 0x86c2c540ef817a) (w 0x18d44db41198b1a 0x1ccc0c5412596be 0x12f43e788d51436 0x1ec46e86150026)) (q (w 0x1ee04e80370526 0xe9c0738ac707a1 0x237443788d5149a 0x6ec307807a826f) (w 0x1ec30780ee80f7 0x6d40dd88d680f7 0x1ccc537813681df 0x1ec01b8c4b0f52))) (q (q (w 0x49406d407b81de 0x9c11f8493012a 0xfb404e80bd00f6 0x2a203dc07b000e) (w 0x2272054c07b001a 0x1c04e807b0012 0x1c054809c8013 0x9c027800903ce)) (q (w 0x26006805b00f6 0x22013c56f0ea9 0x2a2c02d407b95be 0x21c407282dd001a) (w 0x6ec073807b1112 0x42054c0090c52 0x12f41fe83030106 0x6c40098c29055e))))) (q (q (q (q (w 0x13c0708615079a 0x16c43880d70afa 0x2a415c850d001a 0x2224475809d0012) (w 0x46004862900f6 0x44041c4cd0011 0x46004822b000e 0x440dd868911d1)) (q (w 0x101400440118012 0x2a40da88e48153 0x421340118022 0x2294484860f013a) (w 0x2a6008800d00b6 0x43988a1b0021 0x2f6006805b023e 0x2405e868911ed))) (q (q (w 0x1a2445040bd836a 0x6d400480a9017a 0x36e32780088153 0x223c04e8001018d) (w 0x3402d810f000e 0x242c5af88770022 0x6d447a88a51212 0x452063c0db0152)) (q (w 0x2f445388a90a76 0x2a600880a9018e 0x2a4286800d022d 0x98c31b40a98012) (w 0x20e04180a8817b 0x315c328808b0429 0x7ba045c0830012 0x20c03d800918ae)))) (q (q (q (w 0x22e04180370116 0x1aac526803711ed 0x2bac16e82c50dce 0x22c073832f0512) (w 0x144439807b1116 0x3402d811f18ae 0x1ee00480830022 0x1d3c3d482eb05c1)) (q (w 0x1cc4399898d0e0a 0x7b43eb88f5185e 0x27400280510026 0x16c03d8007006e) (w 0x20c00883bd001a 0x344f8805a800b 0xf340eb822880a3 0x1ea402880e701c2))) (q (q (w 0x193c5618a1b0e66 0x1401b80110c52 0x10a2008c0090106 0x6c42ba82af0f2a) (w 0x15f439983cd0f9a 0x39c06b818b01c2 0x24243f184d9097a 0x16c00888791122)) (q (w 0x193c5618293001a 0x1a24003809d0c52 0x1404180370026 0x185406b40518012) (w 0x1c04e8009000a 0x1364448400780a2 0x2b0c006805b10f2 0x20c01b86290c9e))))))) (q (q (q (q (q (q (w 0x4400380050012 0x1e4e685f0800b 0xf72004c3d70ef9 0xfdc455400d88b2) (w 0x2342008c00511de 0xde00288bf15fe 0x14603e839708f1 0x29434286b50951)) (q (w 0x143a02dc483014e 0x2f941db874d07fe 0x185c11b407b8b46 0x22e002857a8107) (w 0x21f204ec0051225 0x1445540a7800a 0x31e00288fa8153 0x128a06bc0050941))) (q (q (w 0x1447740db800a 0x39e002891a81c3 0x245a077c005117d 0x1424f410f800a) (w 0x45e00288e0822b 0x243208fc0050fd5 0x1444a4125800a 0x1160028044826f)) (q (w 0xd3209ec00508d9 0x145894145800a 0x55e002827282a7 0x2d3a0b5c0051239) (w 0x141664175800a 0x6860028b7282f7 0x11a0dac0050445 0x141184047800a)))) (q (q (q (w 0x75600282a48377 0xa8a0f3c005054d 0x140ac41ed800a 0x160028ba682b3) (w 0x4a062c0c513e1 0xc5415541ef896a 0x5e60bc819e842b 0x1920a3c489028d)) (q (w 0x14c0ad40658c96 0x2be2e580ae82b7 0x1822011c5690045 0x84337419f97da) (w 0x3262b880c88043 0xf6210dc7b30b8d 0x74060422184c2 0x3063248560803b))) (q (q (w 0xba111c35906a9 0x194c038402f8ad2 0x8a62bb81a680e3 0x1ea115c36f0cc5) (w 0xfc4009407b899e 0x8c626e8012845f 0x4a11fc4df0025 0x138c009424389c2)) (q (w 0x94e280801284a3 0x4a12dc5030025 0x4d4009425d87e6 0x97e2728012826b) (w 0x13e2009c3f90025 0x129427e4261894a 0x9be252861a84c7 0x652139c4a50a15))))) (q (q (q (q (w 0x57408e41958ad6 0x68420a411d86d6 0x12b20aec0ef046e 0x1c142fe858f05e6) (w 0xa3c32f42758ce6 0xa2638287370952 0xa361d4838514c5 0x1c1414483eb094d)) (q (w 0x160402c86588513 0xa7e093867880b3 0x15fc25582a38252 0x8da152c5bb0b7a) (w 0x313c04e42a78c26 0x2d12159c10f055b 0xa0c5c142bf8376 0x2f44d580a906c6))) (q (q (w 0x9f430982370a6a 0x43c324863709ee 0x161c25742c1800a 0xbc425742c585f6) (w 0x1dc417580d90b22 0xcec0b686830d6a 0x2a41418b2d0672 0x165c00282c1064a)) (q (w 0x167429a8125023e 0x184c11b80b5021e 0x5b60b580c7022e 0x217415482df14c1) (w 0x1a3c2c887710cfe 0x49c17883c901b2 0x265415440d98506 0xb063ac867f0a92)))) (q (q (q (w 0x364379873f0589 0x2fcc09b81c50582 0xce419b833b01de 0x166c29a811f165a) (w 0x36614180c70b3a 0x134c02c82c10de5 0x14d415284bf06b6 0x16ec141859d0b36)) (q (w 0x49c2694059838a 0x522160c2fb05ea 0x1ad402c8137035a 0x16ec2c082c10dee) (w 0x2a414180d90b66 0x165c1818631064a 0x16742cd8125023e 0x184c11b80b50c92))) (q (q (w 0x11ac1604059818e 0x3662dd8581054a 0x47c06c8b8306c5 0x2d42ce859b0a6a) (w 0x9f425b8613046e 0x19242cb863709ee 0x250427f84a681b3 0x92c0e981a50416)) (q (w 0xbf40958129081a 0xd6c11b810f09a6 0xba431f4149823e 0x1dbc35a87ab0956) (w 0x5241f489410eea 0x2cb20a4c237021e 0x134c31f41a585ce 0x1dbc3d3859107d2)))))) (q (q (q (q (q (w 0x6940a486f50de2 0x12dc05a810f0a6a 0x192431b84f704fa 0x184c11b83070526) (w 0x4e45964149823e 0x13d408785350292 0xbf20a4c6490c6e 0x134c3a181290d9a)) (q (w 0x16ec2c082a50cb2 0x364183835b0292 0x2d42ce859b023e 0x12dc0638613046e) (w 0x43c0b680590c6e 0x5ac08b86490b2e 0x2a44d580bc81b3 0x13dc13e80d90293))) (q (q (w 0x43c0b680590c6e 0x31c0b586490b2e 0xa0c0a440d9822e 0x18dc27b827d01b2) (w 0x184c11b816d00b2 0x165c06381170c92 0xb4a02cc16b021e 0x1cc40308b9f1652)) (q (w 0x12dc0af828904c2 0x3b431b8195016a 0x47c32483250562 0x6ec14180a908c6) (w 0x36629a811705ca 0xcd41678025173d 0xa2403087a70c7e 0x2d425b815f04c2)))) (q (q (q (w 0xc9415880ed0c6e 0x36400281170c92 0x47c0dd82830152 0xb94231810f0a6a) (w 0x52616f80a681b3 0x57e29a817301dd 0x2d8a0b6c6490c85 0x1aac24180dd1362)) (q (w 0x36429a815f0d0a 0x166c2ce816b00b2 0x118202cc597021e 0x5b45f086370b96) (w 0x176206cc649063a 0x164153415f8c92 0x93c01c405982d6 0x5ce33b80e08073))) (q (q (w 0x1a0c3d48581124d 0x4a4103835a834b 0x69417e82f50282 0x1b342ce859b023e) (w 0xcdc34187a90bfe 0x3bc08781a1016a 0x29a0d2c1bb046e 0x6940b541d385b6)) (q (w 0x89c30980e6834b 0x94c29641a5834a 0x9a42fb420788ae 0x57c0b5424b84ee) (w 0x37403b424f8b2e 0xa0c00580c105a2 0x2b2405480ff0a56 0x8dc329831f033a))))) (q (q (q (q (w 0xb7c2ee40c18c26 0x2a41818b1b038a 0x3ac09b84fb0c6e 0x115c613844304fe) (w 0x29c30982370ca6 0x9cc0c182d081ff 0x30405a80ff17da 0x117412582ce8183)) (q (w 0x5ac0d080c081ff 0x30602c81a50b2e 0x564053865d026d 0x13c42968527033a) (w 0xc0c329896b08ba 0x2c6c369816b08c6 0x30402c85970506 0x5aa0acc1a517da))) (q (q (w 0x5660ac8237063a 0x2a4125c32502d5 0x3fc2e8415982b2 0x2fb432981f312d6) (w 0xc64275824e81ff 0x65c18a424f80b2 0x14b40f980ff04c3 0x2fb4329845d1812)) (q (w 0x3fc10e816a81ff 0x165c02c81a50182 0x5aa07fc0c7049e 0x16407f821d89da) (w 0x6840ac824b018e 0x1642ef816a81ff 0x30e421e842282b3 0xd744b589bd03e6)))) (q (q (q (w 0x14b40b5872102f2 0x3fc22b815902a6 0x30402c86530b2e 0x94403140ff88c6) (w 0x3fc2e44159847e 0x1640b589cf04fa 0x7f405582d282f3 0x27dc07681cf14fa)) (q (w 0xd2411b81eb0152 0x67405384630686 0x65c18a809d0a76 0x7ae14182a68157) (w 0x148c0f480ab06c5 0x273c279827d02f2 0x69408784b702d6 0x3fc06080590ca6))) (q (q (w 0x2ac31b816a8157 0x3fc2cb80590ca6 0x165c0fa816a8157 0xab207fc0c100b2) (w 0x43c0b581f3062a 0x31c0608a5101c2 0x3fc0cb86530156 0x14240b540c180b2)) (q (w 0x165c07f80c106ae 0x87405580c700b2 0x16602c80ab018e 0x93411b40ab822e) (w 0x18402e82628183 0x2e7c1e681d080c3 0x45c27d80a881ff 0xe740ff416b85be)))))))) (q (q (q (q (q (q (w 0x15dc13f808708aa 0x7fc2e580c8810f 0x8e42bb827f04d2 0x6dc1fd81f482f3) (w 0x26042ef845d06a6 0x194c4b58329063a 0x4d425b8162834b 0x178411b8621018e)) (q (w 0xc0c1508309131a 0x4d631e80550f4e 0xcdc1b08319046d 0xca45874163866a) (w 0x17406884c8836f 0x9e4123892080bb 0x1d5c4c681aa83d3 0x7ce30781a08357))) (q (q (w 0x2a20fac0010105 0x8620e9c0ef03a6 0xfc2bb8b9d048a 0x260432481b683fb) (w 0x1d4458241b784fe 0x15ac18a87ad0bf2 0x273409282b30c7a 0x2c3c0c48193066a)) (q (w 0x7f4070836b06c6 0x45c0f681d304fe 0x121c0c48b7e8433 0x18f419a82bb133a) (w 0x1e7c39989710ea2 0xc0c311879b0f2a 0x39c07085970432 0x9fc0fe8125036e)))) (q (q (q (w 0x45c0f681d301de 0xdc426884948433 0x1d44243810f1582 0x16a43ac873312e2) (w 0x1e7c15d833d067e 0x1540b1879b0f2a 0x3e4181835f0c46 0x6dc073811f0b2e)) (q (w 0x7f409280e10712 0x74c07780a904fe 0x86610c811703da 0x1e9c4e681a10355) (w 0x22419a863d026a 0xefc3b985150312 0xcd44f341358b2e 0x49410c81350112))) (q (q (w 0x9fc0fe80e101ce 0x74c0f681b70152 0x1a0c0994089822e 0x273408781a10267) (w 0x39c08f80890332 0x2a41408125036e 0x45c0f681d301de 0x10d41d184868113)) (q (w 0x18f412a83830576 0x25c424e81071606 0x1d343a58733131a 0x39c08f80890e9e) (w 0x4940708389036e 0x3bc054827f03fa 0x22608b81ed03a6 0x19c029847700c5))))) (q (q (q (q (w 0x6742e6848d03d2 0xdfc0ba80890ca6 0x74c08b827f03fa 0x174031408983da) (w 0x1760ce848d00ce 0x1ff410980f71799 0x61422b85e3023a 0x2bf42f3853100c6)) (q (w 0x194c0f48519033a 0x3de13f85cd00a6 0x286c2fc856b0139 0x2bc41e2411d8a2e) (w 0x2e742a2803b013a 0x47429684470bc6 0x8dc000870b0e62 0x3844cb831b0b26))) (q (q (w 0x3dc029819d01ce 0x194c0f4805d018e 0x9fc0fe81b70b9a 0x3bc05482810112) (w 0x3de0e9811703da 0x277408ec4c3040d 0x273419981a103c6 0x14c02e80c701ee)) (q (w 0x67428c85cd03d2 0x2a4140827f0ca6 0x74c0db80e701de 0x176044811703da) (w 0x18ec19e833f0929 0xd3c083836f1606 0x1d644b887510f3a 0x20443aa875d1272)))) (q (q (q (w 0x165c07c80ef021e 0x22407380a9023e 0x74c0db805d024a 0x20a02ec11703da) (w 0x6640b180550612 0x3bc02e85a9139a 0x39c054827f0b2e 0x45c0f681d3036e)) (q (w 0x2260bc81ac80bb 0x21e0648085010d 0x2eb207bc4c30035 0x69428c41358002) (w 0x6ae1a38a5e8333 0x6b61b7891f1491 0x7a607780c50151 0x49425e899f0205))) (q (q (w 0xbfc28c41038f52 0x74c0f681170352 0xb5c2d18b7a8433 0x26345f287511606) (w 0x3a403687a70f5a 0x12f408f81030e66 0x7a411b8219024a 0x3bc05481d301f2)) (q (w 0x3a60f980e680db 0x3642d98b45046d 0x3bc054828102da 0x17403680e701d2) (w 0x27206cc11703da 0x4607780d90022 0x440ce81990351 0x1b407386490112)))))) (q (q (q (q (w 0x7b408b805d03a6 0x302410381e28023 0x1562036c653047e 0x1e9c54c40d9857a) (w 0x1b418c82370002 0x14640d280e70152 0x74c0d4819d0022 0x121a074c11703da)) (q (w 0x2741d3895d057a 0x194c07780e90c86 0x1cc402e860701c2 0xc6411b80010ec6) (w 0x69407380a900da 0x6a40ce80110a32 0x3a608b81ed03a6 0x642081c01b0155))) (q (q (w 0x6c0d041918066 0x6c08741a58022 0x7ce008801a83d3 0xa04092811f0265) (w 0x4ce054816d01ce 0x1ccc53780d9090d 0x1406cc3a714f2 0x7cc0878133013a)) (q (w 0x17407781ed022e 0x4ce07081a501d2 0x3840d280d901dd 0x7ba0b6c1330b66) (w 0x267420c818502fe 0x64c13f85fb16b2 0x8dc18181aa82ff 0x192407381350c46)))) (q (q (q (w 0x19cc2c583e502fe 0xc5431c87a7131a 0x1640b6809d0ad6 0x1740e980ef021e) (w 0x7b408b827f0152 0x16cc0d280e90022 0x36404e416d8266 0x4cc2d9816d0b8a)) (q (w 0x3660d280ef01c2 0xc6428a81891821 0x4d43d682370ea2 0x6c00241338c72) (w 0x111c22d80e70266 0x7fc04485f50c92 0xfc043857702f2 0x1740e980ef01b2))) (q (w 0x7b408b827f0152 0x4607481250022 0x17d422d841902ad 0x9fc321856b0ca6) (w 0x5d8726 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,144292685089085652271178129526584483397636),(2,15705358447),(3,9445804951658791829660),(4,201765618565150),(5,13825851550),(6,70125999495830099249889416),(7,1058472919314014374),(8,12215287865),(9,113813078171738),(11,1071980419862765737),(12,32644797429122588878479401),(13,1925210),(14,25692477869176789232009237),(15,2804202359321729925138),(16,3136257265096450080786),(17,1040450275071565960),(18,1139516821349040297),(19,7241092607957234299239755202125828),(20,29319587333386306624626692),(21,1787965339641208836),(22,1044962120633344158),(23,1040442027794686105),(24,5192853996842175023676933530714271),(25,12581242461555823927320),(26,873798943896756375),(27,102266796441698),(28,23576378033471526839533598),(32,11275534473),(33,13423018121),(34,34638576132137),(35,2877989338365145890834),(36,1139534414273323161),(37,127007083389097),(39,123157383282747),(40,7969952816527339593890),(41,15906611389),(42,68726725001276),(43,210030746722351),(44,15705055341),(45,1540284954805231635),(46,4827797863190965579454572249129129),(48,1135028616360730715),(49,13691617436),(50,1139534414273323177),(51,8302007727800557510816),(52,589329584699282791707719368878),(53,1013430875927879833),(54,5111724355102468926712053778088026),(55,1013427027100213401),(56,8560302673929797238937),(57,127558851878951),(58,222656339492894),(59,6577078294),(60,563009333156814910),(61,68725987041357),(62,959373385405841557),(63,8744797139563191902377),(64,959378883769442473),(65,1925178),(67,71335146658354815309258905),(69,128108541313192),(70,1040437628137422885),(71,77379812758017345347772592),(72,8117540287063193460898),(73,186925366026317),(74,13423149193),(75,905329640121639065),(76,68010047306135569387921577),(77,11476992165),(78,1884262),(79,9445746381770938720409),(80,1040444776573755550),(81,3615827581615103950873),(82,22951452691),(83,1245208),(84,1474612),(85,1917037),(86,116558635663509),(87,1153051262482768073),(88,4612172440176251281444),(90,2072666),(91,524948843457978860660499693720),(92,1071985918763180202),(93,3136275286093304504340),(94,633901773380077441266581110936),(96,737338),(97,13355929156956256428111),(98,68723436609589),(99,1736788),(100,8523323614090923155609),(101,9335119981415266427049),(102,1396148323836420121),(106,1139541012148355253),(107,119311240331416),(109,123159866572952),(112,1638472),(115,2064508),(117,9335124481718238183617),(118,139101174407332),(119,1490998),(121,8302007711304795758728),(122,89620802109591),(123,129201005633621),(125,11363613216609780801565),(126,77379554463061315939442837),(127,824253301084430488),(129,893018),(130,104465886994595),(131,208915598319661),(133,188572418924629),(135,1917034),(136,210562584322077),(137,65289669037080275546824840),(138,123159866671256),(139,192),(140,60149798141751235799932432834730622980),(142,633893310308967749163816820821),(143,5),(144,1013424828076974261),(146,1835104),(150,1558304301049880653),(151,8301791525877895577748),(152,873787398823321755),(154,563010430520713269),(155,1376296),(156,139101912506431),(157,208915598368813),(158,1711470125062791260),(161,856682013125904759553542963218),(162,100067638968382),(163,8301994212603360493704),(164,83566709350441),(165,22971841336692315527487492),(166,70126220784689843377873032),(167,13355938164705535516714),(168,25703145497),(169,68010268698600098332475585),(170,127558852468899),(172,123709890592858),(173,1153051811567378622),(174,8633913996086480404518),(175,1139540462862344379),(176,8301904130714000335001),(177,7527140873569340743735),(178,10404679761800655495186),(179,8301976191606438830216),(180,7010609527555322216599),(181,76473265967258952471486489),(183,2170460491647080107710288478224388),(184,886396200846194710691126198302),(185,109958075793458),(186,14228717637),(187,554659404400850506356599685272),(189,77379554490089514263117976),(190,1013422079297962165),(197,15495828025201933058052),(199,1720533389544751128),(200,37782510945685360888700952),(202,9445795942257896423593),(204,626465669077050234838394863769),(207,1040444776573755545),(208,1917027),(209,486435493899436052),(211,71032952232058290110374057),(212,1013416031648293017),(214,563003836001263689),(215,128451984121095870547787811),(217,102266259726501),(218,15436562614),(219,1139541010806022297),(221,12483739699),(222,14499703851815465615364),(224,237712598388891330329757057028),(228,8117540287063461896354),(229,1040437628942753955),(232,94569275629730),(234,227061634875490),(237,1612349146650714147),(238,196819493969961),(240,9445746381771073093791),(241,113262651236539),(242,23576045938032805247467550),(243,208924121587772),(244,868442),(245,16978976819),(247,999920077112557658),(250,229263945998389),(252,3136252768093288423432),(253,7600932362811199471775),(254,8744662013431287980185),(256,954848893111296149),(257,927847638392750233),(258,1477234009393668104),(259,9445746396615620690010),(260,14647012061241271402500),(261,264946674236677399775751061508),(262,995407680788406444),(263,436899195593662489),(266,127005875314846),(267,11437260579116140511257),(269,2877989338365145849879),(271,104576031414278394913054724),(272,70125999509340898132000936),(273,71939794062624465360494773),(275,15704498285),(276,71032915257498752328835241),(277,114852564986300248021753860),(279,113813212455002),(280,123709890928730),(281,27984830499),(282,1603350193397997645),(283,1523770),(287,123709890863194),(289,139103322218586),(294,1531994),(296,123709890469978),(297,123710025097306),(298,3129391),(299,1873598057682919527),(300,869297544702107805),(301,123710024704090),(302,112713566543962),(303,121510330736730),(304,1076487319635632289),(307,3984938126017167007817),(310,71939609532131683140452521),(311,138554170097755),(312,1535786851125076009),(314,1032474637709154357225894404147),(317,1044934630963486856),(326,56631023542339),(332,229256563875893),(334,12544168813477774123045),(335,1845892415550198023570510305255428),(337,225328664007592532174134534148),(339,2072634),(341,130857387352233),(346,9445651806178898305184),(351,6863008511031851311159),(357,15503843529),(369,843855),(373,1558298803491528733),(374,1720435534754897963),(386,14093677305670188515358),(394,16040911006),(396,112163139592379),(399,1139534413736353945),(424,129208119910569),(425,113812272791734),(429,1747438439814627332),(445,9445804951658791968973),(446,130303403532450),(448,195717969240100),(449,1769956437951479812),(451,1531292598487588937),(456,1783467236833591300),(460,309514329408746016172709158916),(461,126941823159935687920615428),(470,102266125508775),(473,12819030086),(476,563010433809391707),(486,100616455348376),(513,127005875265688),(516,1711436583582212125),(518,213860246470686),(522,3615841094063320653862),(525,1153052362061488304),(530,229254349152282),(531,27918131273),(533,8671014676764122529950),(536,1603350193733214249),(538,215509513912350),(540,1751936541212688388),(541,16040943774),(543,1787965338231652356),(550,1513254010252525640),(552,70126220865768382243831944),(570,1769950939722170372),(573,2877899259225504448536),(600,873798943896707223),(605,208922913775708),(617,23576857671343687828996100),(619,37782326334113491792052244),(620,32439284342809),(631,1067482319404376277),(637,9335115474518916210869),(642,77379812681441306530390176),(643,10403119255),(644,1139540463198052540),(652,1013416031782510745),(653,77379554481075717200683161),(654,215509514051643),(655,3615841091863894630425),(660,123709085286556),(661,1153027619761283232),(663,31132459499919444575141892),(678,1013423178809458849),(682,1603350194001715241),(683,1603340848153141321),(695,8376907545761727842980801274142724),(719,2801863),(720,113262651170966),(731,8707908164913152401566),(732,1013431426489000113),(742,1013416031648350361),(745,127007083511919),(746,831994841859101120185189605401),(751,1139534415615500477),(754,562999986905202708),(769,4612100382032457539620),(771,1062973220608024745),(790,1711436585125765173),(791,1724947382934347826),(793,117110136406169),(800,8302030243049109840025),(801,9445804952208480411817),(802,1396149973036736537),(813,213861655527428),(820,187473309761572),(821,3514709),(822,23576045938027306682605586),(825,3416427),(829,28454961202),(833,28253634610),(834,28723396658),(842,59380204978212),(848,3547417),(852,77380587548286189078749353),(854,633901772937306043901650632856),(863,129208187412646),(877,22951878729),(878,3547445),(884,3547447),(887,3383611),(892,3383643),(898,3416411),(903,3481929),(912,1013431975439507609),(915,3449173),(917,1531292598890307604),(921,3449175),(923,27985199154),(925,12281438231),(936,3514721),(939,3416421),(940,3449189),(946,24092983358),(950,3383659),(951,3481963),(960,27716763698),(962,229260322119787),(965,8523409182484178960520),(969,99517077930132),(978,11363757331797856657449),(983,91889283015429224472543240),(986,1711436583985127484),(988,186923151433795),(996,229254751510547),(1002,1139516820744839325),(1008,6936791017816621072532),(1019,2941271),(1023,37782068115726906278977561),(1028,8707903658013849297071),(1032,195720318378052),(1036,1603407919570575428),(1046,196819762864166),(1048,837759151493054619),(1054,8560262142083442729029),(1056,3615841092413986062361),(1058,30830375736082308503060484),(1072,131405465313438),(1127,873797844787806359),(1167,3121509),(1180,3481957),(1181,59380205125682),(1183,3481959),(1187,1630371791967707210),(1188,195720318345252),(1189,1603335349118509092),(1200,7181492274),(1203,3383375),(1205,139101912703165),(1208,3383679),(1210,3416405),(1216,16980484252),(1217,1067481769648562348),(1219,1153027620096778400),(1220,495452590436851762),(1222,3416445),(1224,1013416031648293024),(1227,138554371817629),(1229,20737441842),(1237,117110606307481),(1238,3137889),(1242,106115422937238),(1246,9445872504002122948784),(1250,37782326334113491792052260),(1253,25636429903),(1254,15906726044),(1255,139103322218668),(1261,1855551773201891388),(1262,441403346721996850),(1264,3383639),(1265,50583239704596),(1272,25636069431),(1273,1153027620231151785),(1274,196819964190793),(1275,139101174407316),(1276,8301953673608906055849),(1283,1153049062788407472),(1286,196269000269892),(1288,563008783803654212),(1289,563009333626634290),(1291,27808430049859721188638745),(1293,22952075337),(1294,486442641530626068),(1295,1531274456545533977),(1298,126458804101314),(1299,1531270607113986073),(1305,53880029634585),(1306,8302025743848065999007),(1308,3383318),(1314,52178243255081260602010120081843200026),(1319,495455339551563849),(1320,9445746397716005167305),(1321,226506643882020),(1322,414377898653687833),(1323,127558852468905),(1324,22951682073),(1329,50583239704644),(1331,56631023542345),(1334,242661940067096226279310377001),(1338,4058747620857481674793),(1339,93090424309049696622772249),(1342,954852741670437013),(1353,60480052543558),(1354,60480052543561),(1356,25637544127),(1360,25569280050),(1363,139102986444973),(1364,6577242162),(1368,267415602438437107638873694244),(1369,32644797429120939409686569),(1370,486442641530626098),(1372,3615976216346933764137),(1373,1531277205324603421),(1374,954870333856481429),(1378,486445390779555913),(1380,106115154305177),(1381,1035928530884771990),(1388,9445804952206936907949),(1390,8781695137907845111984),(1394,25636462695),(1396,68726859587676),(1398,1711436585126076507),(1408,1153051262549876912),(1409,1711436584387518493),(1419,130857387499718),(1421,227055728287797),(1423,117110941851805),(1430,60479716704306),(1440,60479716679733),(1449,1071984270166646959),(1454,1612347497383387177),(1456,3407934),(1457,6577176626),(1459,8560329690579020873890),(1461,25636069407),(1463,1531277205727518793),(1467,22951682067),(1472,1720568578212331599),(1474,9445746381771072995481),(1476,195721459228708),(1484,22951747615),(1485,25638387743),(1487,94569275646117),(1492,9445795942808658911405),(1499,8781713156156255903913),(1501,107212988154007),(1505,123709890928812),(1510,103915929772194),(1513,127007486189734),(1518,8781713152306824356016),(1519,112163139592373),(1522,1878069771338784859),(1526,113262651236535),(1528,9445809449759787311264),(1529,15503646889),(1530,1040440376715141278),(1531,855784545655709849),(1535,918840439003775129),(1536,8560329694428586860680),(1547,959372836052836505),(1549,1013424828077023413),(1555,1153051261945897136),(1556,112163139526820),(1562,7859231815839272689813),(1575,7181492297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457609 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x84410985770085 0xac406b80fc8113 0x155a06bc06317fe 0x3840638175141a) (w 0x27206cc0ab021e 0xb240eb81df17a6 0x120c16e87390dd2 0xc5c4c880e5026e)) (q (w 0xd0c0f1814501de 0x294a074c0a7066a 0x12407040fd9636 0x82c13a4049989e) (w 0xa4414787a70222 0x3a411b863f165a 0x2ac08f8367066a 0xa9a074c0c70afa))) (q (q (w 0x1db4088c14f05da 0x204449d875512e2 0x14ec22083db06fe 0x4ce2da857d0156) (w 0x25c43b681110f01 0x9240dc89490eaa 0x148409985d104ca 0x8b413e85af01d2)) (q (w 0x13b44e785df01d6 0x2ac29d84b70486 0x117c32385b50afa 0x27402480650082) (w 0xc0c00c823681d3 0x18dc0af816b0152 0x19409b864709f6 0x2a407f8c288033)))) (q (q (q (w 0x184c11b80370506 0x16b455380650a76 0x2ac02480a70032 0x27407489610afa) (w 0x16d429d89888033 0xa0c11b404981c2 0x3a627d815f0152 0x6ec0908b1f01ad)) (q (w 0x66c0f580a90c26 0x3a44c085ad0652 0x1263238aa70092 0x12dc2768ac5018d) (w 0x2ac00c80e10092 0x8da00cc09d0afa 0x87a024c0ef057e 0xcec2c68119098a))) (q (q (w 0x1a0c596876f0e7e 0x15f4055811f0cf6 0x16e45c240d7818e 0x123403340e980d6) (w 0x27d404e4067833a 0x97403e40ff800a 0x35606a85088223 0x170a08cc2850411)) (q (w 0x96c00540098012 0xabc0e789ce8267 0x8414e8548828b 0xa742a5414f850e) (w 0x55e3ab89750e6e 0x14d42ce81c30a8d 0xae3dc802a82bf 0x18fa0b5c39f0441))))) (q (q (q (q (w 0x11ea0b6c4830e76 0x143c2888305009a 0x51427d404d9702 0x51608b83250196) (w 0x24e40eb808d0a95 0xd9a046c67b082a 0xd2c1b4417983c6 0x64087417f832e)) (q (w 0xa0403b4019822e 0x1220c4c0a701ca 0x5d449d41938c26 0x4e42bb89bc834b) (w 0x9fc3248b2d02e6 0x45c3078005013a 0x2042d680bc8273 0x9fc32483251356))) (q (q (w 0xa0c09c40bd822e 0x2fcc00c80bd0152 0x184c11b860f0342 0x2f62a781388033) (w 0x44024807302b9 0x2f404e856b0d52 0x6407781bb066e 0x6843248613046e)) (q (w 0x2a200cc1170c1e 0x2c0414189810faa 0xd0c5f68b2d046e 0x25ac012836b066a) (w 0x293c0708577137a 0x16413f86490b6a 0x9608b860f021e 0x6840128bf30139)))) (q (q (q (w 0x9600c80c70c1e 0x183c08785b50325 0x2a4519802880e7 0x190c0db80cb014e) (w 0x192409281930b66 0x3bc0638117023e 0x27a014c073013a 0x289c053819d0332)) (q (w 0x2a414086850cd6 0xa4032814502ea 0x940778073013a 0x183c0d08019018e) (w 0x35200cc1170c92 0x3f2012c117064a 0x4dc0e2860f00b2 0x68415381170032))) (q (q (w 0x35a014c60f0152 0x19604e80050a76 0x19244d58b1f0d59 0x2e7a039c117064a) (w 0x64167836304fa 0x45c07683250c92 0x140138948817b 0x99c07082cb013a)) (q (w 0x6e40d080bd17da 0x43c02c811f01da 0x45c05a84b90c1e 0x184c0638125046e) (w 0x43a013c02900e6 0x7640d7405980ca 0x4ac0948047003e 0x87c25384a907d6)))))) (q (q (q (q (q (w 0x16ec39f812d05d6 0x124341867b0b7a 0x184c25c81bb046e 0x9c077811f016a) (w 0x31c0928019026e 0x9e30781a1021e 0x9e01380730051 0x1960f181e10015)) (q (w 0x29dc070806b014d 0x2c6c3aa86d31296 0x2872039c1c50506 0x172c56540b5852e) (w 0x29f455e88cf01d6 0x2f44fb812117da 0x13cc08b831f0032 0xdf45cf83cc817b))) (q (q (w 0x2a9c18f801901da 0x2f605e811709f6 0x2f4065c4d901dd 0xc7c0128237014e) (w 0x45c00c81370c26 0xb4200cc0270052 0xec40fb842b006a 0x2c5c35f8b5317da)) (q (w 0x962e285690596 0xa141438845128d 0x1c8c50b89e30eda 0x2ec0e2872b0986) (w 0x562013c0bf05be 0x9c12d817b0a0a 0x16cc18a834b032e 0x932013c6530a9e)))) (q (q (q (w 0x3411b839f0bca 0x260c2d88073083e 0x9c2fc85f104fa 0x2ec070856908be) (w 0x194c020813705be 0x29c05f80e7023e 0x640d0810f018e 0x9fc0bf8214801b)) (q (w 0x179412d40278ca6 0xd40988197030e 0x17c40fb842b139a 0xe7c1d886bf16a6) (w 0x2c5c2b4845f17da 0x2ec2e280e10596 0x9c09b800d05be 0x2a406380a7017e))) (q (q (w 0x3600c865301ce 0x45a014c6170155 0x6840c4400d801a 0x71407b8a1680e7) (w 0x2f600c828101ce 0x8da05fc31b02f1 0x115c0cd80bf0ffe 0x5c2fc89cd02ea)) (q (w 0x4dc13f856b0c86 0x194c03985c5017a 0x31c05380ef022e 0x3400880e70152) (w 0x9c09b400d8032 0x17142cf8b1680e7 0x2c6c36987a4817b 0xd0c0ad80ae817f))))) (q (q (q (q (w 0x356329806b033e 0x4dc05f8237022e 0x2aa205fc01901ce 0x24e42a5837f02d6) (w 0x2fc07782810cf6 0x117c2b48137038a 0x8c0648116817f 0xfe24b80bf007e)) (q (w 0x2ec0d2829b0161 0x2ac06380e7038a 0x2fe00c80e10342 0x8541558a9917ed) (w 0x23411b40c983e2 0x27c03681630632 0x194c0ce827f0a32 0xa044ee81170986))) (q (q (w 0x2fc09b80c901de 0xfc0ba81570f4e 0x31c05480e7001a 0xfe00c81a10156) (w 0x8dc1848b1b13b5 0x45c03580d5096e 0x692036c01901ce 0x4403680e1016a)) (q (w 0x3405581a1007e 0x42a01fc0c70152 0x1b600d80bd0986 0x236554883d13b9) (w 0xfc063806d01cd 0x12dc08e406d8032 0x119451c8722816b 0x374078800b016a)))) (q (q (q (w 0x194c0ce852b0236 0xa05ac351012a 0x12a425382a9014a 0xe0426185fd0a72) (w 0x1b7400d86db1296 0x168c4f086f91272 0x1c8c394872d0b4a 0x2d405984690346)) (q (w 0xd4409b81c5022e 0x3842be80e7023e 0x187c0d240038032 0x31c0738ab914da) (w 0x2ac2052c01901c2 0x2d60e285a5061e 0x742d182710125 0x29429c8537016a))) (q (q (w 0x38406380e70176 0x3a00ec01902ea 0xb0c1e281d7073e 0xec00086e10e16) (w 0x78c0a68447046e 0xdec03881630bf2 0x67413f8519013e 0xa042e280e70ca6)) (q (w 0x45c00c856b0152 0x3bc140801d026e 0x3840ba80030022 0x2a4006803f00da) (w 0x10240a74003818e 0x26341198737020e 0x289a006c75712ea 0xe1433681c50cd2))))))) (q (q (q (q (q (q (w 0x14bc023848502e2 0x47c1408285050e 0x8d41ad400f8a66 0x1e6c3aa81070812) (w 0x103400786830f02 0x1d8c3d38b9b00ae 0x47c171800d0e62 0x6404e853301ce)) (q (w 0xc3c0e380b0801b 0x31c00680a8801f 0x9fc0fe40038006 0x5fc0478860803b) (w 0x5c13f82cf02b6 0xee32983430c0e 0xfe00d810b0179 0x2aec358818f0a21))) (q (q (w 0x132c5098119143e 0x25c43a8854b070a 0x1e543cf87590e4e 0x2ac0d084bb0f36) (w 0x494265811f007e 0xfe0e2801901ce 0x76025801d010d 0x39c09284cb14a9)) (q (w 0x74053806d8032 0xfc09b804b01de 0xc054800d0152 0xae41cc400d818e) (w 0x38407380a9023e 0x64200ec019024a 0x39c09284cb00da 0x2a400e80ef0032)))) (q (q (q (w 0xc063800d02ea 0x15a42f84003822e 0x9dc005400d88be 0xc540118add003b) (w 0x12240358a350082 0x2bb4126403f8ad2 0x117c5d48bc28097 0x1b63298569007e)) (q (w 0x165c11385c5176d 0x95400440718ad6 0x25c431c89671736 0x65c018400993c2) (w 0x91c12085f9062a 0x117c01f806d1786 0x309a018c4890ad2 0x2f0c5f685ab04fa))) (q (q (w 0xfe390806b01d2 0x17c42f984570039 0x10ea00ec6530876 0x1b62448017146a) (w 0x194c04f80670631 0x181c277806c810f 0x2962d281bc80db 0x2714377813f1489)) (q (w 0x2c0c268879509ae 0xc2414185a5014a 0x2d45508622816b 0x2dac03a84350d96) (w 0x1d8c3d389cb00ae 0x8dc14180010612 0x14cc05480e7023e 0x6fc0f240758032))))) (q (q (q (q (w 0x272c416805716d6 0x2acc3b187a70162 0xa0c0008309026a 0x2d600c85b080af) (w 0x265a05dc01901cd 0x640f340bd8032 0x32600c826e817f 0x15a00cc01900c1)) (q (w 0x8dc03a85990b6a 0x93202bc0a90176 0xa430b80050772 0x15e05d809d00ae) (w 0x3140278bf301dd 0x12a027c0a90176 0x1e02014c0bb0052 0x4dc5f980ef0502))) (q (q (w 0x1e6c3ca87590aaa 0x185c08781a10052 0x2ec02b804f046e 0x43a025c1250152) (w 0xa0c55040578c2e 0x2a405d8237027a 0x40228b6080c3 0x3ea03ac1370106)) (q (w 0xa0c08f81c11336 0xf0a06ac0a9046e 0x111c06a86030a86 0x27d41d385b317ba) (w 0x118c13f860701c2 0x168c2d285970a1a 0x43b185330e16 0xc025824d046e)))) (q (q (q (w 0x18f206ac0bb0152 0x1e9c06a8137008a 0x2a412682370002 0x16fc26940d58176) (w 0xa0c5a084c716c6 0x2ec08f823700c2 0x35430b85330152 0x27405d85a50b46)) (q (w 0xa0c550862c80c3 0x18404180bb0a66 0x1d2030c0a9013a 0x1ca038c0bb00e2) (w 0x31402a80ef008a 0x11605480bb0612 0x2a403080710106 0x2b9404e40618096))) (q (q (w 0x9b40344071821e 0x191418c823b066a 0x29c20d80ef016a 0x9fc2b58bf30c86) (w 0x194c0548003010e 0x11406040698096 0xa643d380ab00e2 0x12c05480bb021e)) (q (w 0x1be4105814280e3 0x1d541888285050e 0x7142aa80b10d2a 0x11411b8069026e) (w 0x9542d980050b76 0x684038863d0c72 0x1e9c37080ab001e 0x12c05d810f0532)))))) (q (q (q (q (q (w 0x3e03080a9023e 0xd8c0bf80f51799 0x2fb45c2808905aa 0x19c15a404584fe) (w 0x45a025c343033a 0x122401d400f801e 0x11643080448077 0x18f44e58aa10455)) (q (w 0x14cc14180010f4e 0x1cdc14a80be80c3 0x43c57287a7131a 0x2ec03082370c2e) (w 0x3c04e8533023e 0x2f72030c1250152 0x12345f8853100a6 0x6745f684570006))) (q (q (w 0x3c0088519013e 0xfa034c65304fe 0x1431f403f8ca6 0x194c074803f066a) (w 0x7406889cc807f 0x22c07f80f30246 0x1e9c01f80e1012a 0x12c11b80010ec6)) (q (w 0x3c0088003091a 0x1a432980a90176 0x608b8061033a 0x4413f817f0089) (w 0x5ba00ec00f0ca6 0x12dc118815b066a 0xa0c184801d011e 0x15dc01d810f046e)))) (q (q (q (w 0x1b400b86070912 0x9fc08f80bb0022 0x45c32982df026e 0xc054800f014e) (w 0x2ec0fa8426803b 0x313c087403b8152 0x74070803b007f 0x184000809d0a66)) (q (w 0x2e2448f80288003 0x13c11b8617021e 0x2a409280bb038a 0x40088bf3026e) (w 0x14c2e6401d801e 0x115c13e8ad90a62 0x34418a800b00c6 0x19c04a812301e6))) (q (q (w 0xc2958031091a 0x740138653033a 0xe00780110002 0x4dc00181490151) (w 0x40078011004e 0xa4c000c117003a 0x3e25e818a8007 0x165c113843b0bed)) (q (w 0x484329817f0023 0x52c395401d8002 0x262013c0030f6a 0x122404840298912) (w 0xc007403b8002 0x11612e81ee801f 0x12e211811108f9 0x9440be820717d9))))) (q (q (q (q (w 0x4329805f0336 0x94c41881ee809f 0xc343134053810a 0x74411e817680bf) (w 0x55452b82af0596 0x186000802f0ad2 0x295c0208023016d 0xbc08a856902aa)) (q (w 0x1fc30340238002 0x2642018c0010062 0x5ea033c01704c2 0x1a6329819704b6) (w 0x18c005841f08a1 0x2b7405e827704fa 0x1b62b483150b6e 0x1c6000856b034d))) (q (q (w 0x18c03e83f50b29 0x202456c8793044a 0x194c03781210806 0x1ce0008b1f0b8a) (w 0x28203ac9ab0001 0x4840a9825b04a6 0x33c29440878002 0x60412d811b02a6)) (q (w 0x9f410383650016 0x194c2e6819d04ee 0x20400040898002 0x17e263805e811f) (w 0xb41658c0103f5 0x184201804117be 0xb60008569005e 0x12c2017c6530061)))) (q (q (q (w 0x2fb410185a1020a 0xd4c135854c8063 0x45ef89f91322 0x246129813280c3) (w 0x5645ef827d0b99 0x14ac048852d047e 0x40908653033a 0x14c05687e08133)) (q (w 0xd74005822f03de 0x564031817b00d2 0x194c13b827d0122 0x2e0008099009e) (w 0x5640448c1b02a5 0x1bc13b827d0122 0x6410640538002 0xac2044c00100de))) (q (q (w 0x28940a38bdf186a 0x194c528803b002a 0x44c03e403b8002 0xac45f681cd08e6) (w 0x13ac190817d1852 0x484244803b1786 0xa4000403b8002 0x10ec4e685f68053)) (q (w 0x1ce4e680728143 0xd41c783b10f15 0x2141a585a102fa 0xd6000802500da) (w 0x12a042c1cb0001 0x17d42d983b904be 0x204000845b072a 0x15ac03f8229044e)))))))) (q (q (q (q (q (q (q (w 0x12e000808504fe 0x403f805d0101 0x23c12f81c880bb 0x89c02e85b30772) (w 0x146000807100a2 0x281c18a818502a5 0x6a45ef845d0836 0x15ac04b806f0a32)) (q (w 0x176000865304fe 0x2038c30300e9 0xc5c00040818642 0x2a61588000811f) (w 0x2056c2b70001 0x33c00040b1855e 0x2de0698000816b 0x205ec3230001))) (q (q (w 0x2c7c00040bf8f26 0x31612c80008183 0x2067cbff0001 0x305c00040d197be) (w 0x3563c2800081a7 0x206bc27b0001 0x1fc0004097812e 0x39e319800080ff)) (q (w 0x203ec07d0001 0x5f400040e98446 0x3b6106800081d7 0x2078c0030735) (w 0x584000406f80de 0x3d6090800081e7 0x2001c0030315 0xc0c054400182ce)))) (q (q (q (w 0x26d404d816881ef 0x26e04780b10686 0x43c00280d504ad 0x6d405d809d0036) (w 0x26b428740fb849a 0x1c7428e844d0c7a 0xa3c1d4843908ea 0x1a0c240805b1436)) (q (w 0x14cc00782e30e66 0x2ec08f8125097a 0x43c0028ae880b7 0x1c9c00740fd8176) (w 0x3fe05d811f16de 0x2ec092807b00b5 0x16e07d809d046e 0x41652c8733001d))) (q (q (w 0x12f407e861700b5 0x16e05d80fb024a 0x30407080a1007d 0x194c07a817f0052) (w 0x274299803704fe 0x12014c05b00de 0x22c54a85b3000e 0x3d4060803b01c2)) (q (w 0x1bc02086530a66 0xcdc28f4007813a 0x4dc00380ef0376 0x14cc03780a70052) (w 0xa611b805b013a 0x10d407080a51569 0x17040938129002e 0x12425485b30b7e))))) (q (q (q (q (w 0x1a0c39f84c3046e 0x2ec08f85330376 0x17c18583908077 0x1e5421f80930c4e) (w 0x15bc148828f0e46 0x10ec146810f00b2 0x740bf80170b66 0x9fc533803b01c2)) (q (w 0x16c329809d0a66 0xa406384c3046e 0x7608f80bb01f6 0xc405880e9059d) (w 0x8940d983ad002a 0x67429580890172 0x16a407640158ca6 0x2b2421d4015802a))) (q (q (w 0x17c0104015802a 0x1d543ca84311032 0x142b78291051e 0x14cc08780ab00b2) (w 0x2ec04e80c70986 0x6400a4021823e 0x5622f86530a36 0x120c09484250e61)) (q (w 0xa44147821b008e 0xa7a018c0bb0986 0x38c1c684a90862 0x1dc4ee873f0eaa) (w 0x170401886830f02 0x130c14685330b7e 0xee05d811f013a 0xfe19c876503b9)))) (q (q (q (w 0x1dc49f81db0435 0xeac01f80310cf6 0x29c146803b1526 0x27406384c30a66) (w 0xa8c25440318176 0x170439f8431046a 0x12434187550b7e 0xc400a81bb03aa)) (q (w 0x4dc53380e10042 0xa406384c3003a 0x3ec04e8533046e 0x5605d811f00b6) (w 0xd0c07781510c7d 0x27cc00280a7066a 0x23c3298617013e 0x85c19f8038803b))) (q (q (w 0x1ba4218858d0186 0x1dac14587570ce6 0x145ae8a750ec6 0x77c30b810f0156) (w 0x1bc053800701de 0x7409b82e50a66 0x27407d805b002a 0x1d945ae40078176)) (q (w 0x3cc1b280ef066a 0x8609b808f033a 0x31405482011369 0x1fdc52c4029811e) (w 0x29c01480ef16ba 0x185c08780050042 0x5400e8137000e 0x45c04e805b0ca6)))))) (q (q (q (q (q (w 0xb4c1cf83b2800b 0x2045cf8bf5059e 0x39c5f980bf1592 0x1e05b800500ea) (w 0xcdc081807100a9 0x1c07780d3046e 0x3dc31240158176 0x12f44f887a7131a)) (q (w 0x1bc09280b7002a 0x1c07780d3046e 0x142003c1170176 0x494042804b01b6) (w 0x1c08b80bb000a 0x57c0c684d2802b 0x1e6c06e87590212 0x18f419a822b05a2))) (q (q (w 0x1a6c38587a7040a 0x43c0d080d5035a 0x7605d811f007a 0x37c368801f0f5d) (w 0x144424183830202 0x1d2c35c87330276 0x3c03d820f0f2a 0x15f400d84bd0012)) (q (w 0x3841b6803d003a 0x2fc01680b300fa 0x29c002854f0806 0x4dc0928237000e) (w 0x32c05d811f002a 0x4dc11b8007014e 0x182007c117002a 0x194c5db85fb08ba)))) (q (q (q (w 0x15ac13f8bf300fe 0x560078117000a 0x141c5dd81830089 0x111200ec2d101d6) (w 0x2442e583b50026 0x8c400e834917da 0x322009c0f5000a 0x2fc03e801300e6)) (q (w 0x1c00280c10806 0x29c0658015001e 0x5409b8237000e 0x2fcc04d400f822e) (w 0x3c08b8005000e 0x414126800e8027 0x3bc0928007014e 0x4e05d811f0026))) (q (q (w 0x100c1b1827d03a1 0x145f983430162 0x65200ac08f000e 0x15a00ec00500fe) (w 0x2cc05681b91712 0x4dc16e803d021a 0x1ce43ab86a1003a 0x3bc0728a590e62)) (q (w 0xbc04780e1002a 0x1c05380050ca6 0x45c05d8013001e 0x1c0118004800f) (w 0x31c50881e8801f 0x3c009c175024a 0x21a007c0bb000e 0x28401a80d9096e))))) (q (q (q (q (w 0x100c005804102fe 0x13c07a809917e6 0x140078653049a 0x18bc4f8400b800e) (w 0x132c07782370376 0x6c45b3400f8176 0x3c04780ad0ac6 0x119c24080b3073e)) (q (w 0x25c00180330e66 0x49426580ef01f2 0x142b48007018e 0xa00ac11f0176) (w 0x540538a590e66 0x494265800b01de 0x2ec08f8007018e 0xe05d80070026))) (q (q (w 0x1c8403586410121 0x6840d2401388be 0x54c12d80110142 0x3440dd845d047e) (w 0x14c2e6808f017a 0x1402e8013012a 0xc329800b000e 0x260c03440118176)) (q (w 0x5c3038081062a 0x6c008800700ce 0x28a009c003000a 0xb7412682370376) (w 0x6c0d08013026e 0x44053800b01de 0x56403483148027 0x9fc00080d70bf2)))) (q (q (q (w 0x194c00380050ad6 0x1c741c385d4802b 0x1b9432d89750e1e 0xcdc06688410dc2) (w 0xf40fc82370376 0x1c06380ef05ba 0x4dc126811f0176 0x3840ba8043002a)) (q (w 0x143400880a70026 0x45c003800b0006 0x119400487228007 0x31c00184c30a9e) (w 0x2ac01281750b32 0x2e05d8007000a 0x14012817508c9 0x1c06380030986))) (q (q (w 0xe7c2e940118176 0x1ccc002848102da 0x18843ca89710f36 0x2ec00380c70986) (w 0x1c2ab80c68027 0x4408787590016 0x4c07040118e4e 0x130c310879b0022)) (q (w 0x2c00380c70006 0x9a005c1170176 0x3c00482e50f2a 0x153c09280f10e4e) (w 0x31c00184c3000a 0x16942cc80ef000e 0x2ec08f800b0b46 0x119439380f08013))))))) (q (q (q (q (w 0x3bc06380030986 0x194c00681750016 0x2ac2e285970012 0x47c05d8007000a) (w 0x418a85f88013 0x6a44c38043032e 0x194c002856b04fe 0x1d343d3804c8003)) (q (w 0x2f945cc833d14b2 0x130c03c80ff0216 0x2407780c70006 0x2ec00381250016) (w 0x15a41bd80ce801f 0x142e2800d0b56 0x1364041400d8ca6 0x5c09b800d014e))) (q (q (w 0x3c00580ef0b8a 0x23c032400d800a 0x2344c181bb015e 0x1ac24b80190c82) (w 0x2c00380c70986 0x142b480030ca6 0x340d0800f08be 0x1a9c0b240118176)) (q (w 0xac254806d027e 0x1c143e480410e56 0x1cc403b806712ea 0x29640728a33011e) (w 0x68400880a7006e 0x31c2618005001a 0x3c00580ef000e 0x1608f80bb0006)))) (q (q (w 0x68c03183fd003d 0x4dc13e80b3016a 0x67400085cd025e 0x29c06e83030282) (w 0x120c5bb84a90c4e 0x278437c879b14b2 0x298c39187270742 0x14070817508ca)) (q (w 0x1c06380030986 0x3c005800901de 0x1170176 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h41 h43 h44 h47 h50 h52 h58 h59 h61 h63 h64 h92 h107 h114 h120 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457609 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,(R u6 Z1915 6),Z3095⟩,⟨⟨(R u71 Z310 71),Z4032,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1220 57),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3385⟩,⟨⟨Z533,Z4134,Z533,Z533⟩,(R Z1475 u89 89),Z2410,Z3610⟩,⟨(R u71 Z729 71),(R u50 Z1696 50),Z2704,Z3833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3968,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1025 u5 5),(R u70 Z1951 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4052,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1281,(R Z2273 u107 107),Z3439⟩,⟨(R Z578 u92 92),Z1518,Z2474,Z3696⟩,⟨Z787,(R u43 Z1748 43),Z2762,Z3879⟩⟩,⟨⟨⟨Z188,Z3988,Z188,Z188⟩,(R u70 Z1099 70),(R u71 Z2003 71),(R u120 Z3301 120)⟩,⟨⟨Z440,Z4075,Z440,Z440⟩,Z1339,Z2334,Z3514⟩,⟨(R u6 Z641 6),(R Z1555 u32 32),(R u50 Z2548 50),Z3739⟩,⟨Z856,Z1806,(R u63 Z2824 63),Z3906⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4010 u60 60),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z2059,Z3327⟩,⟨⟨Z480,(R (R Z4099 u32 32) u60 60),Z480,Z480⟩,(R (R Z1398 u32 32) u60 60),Z2358,Z3574⟩,⟨(R u70 Z679 70),(R Z1634 u92 92),(R Z2643 u113 113),Z3784⟩,⟨Z913,Z1850,(R u120 Z2896 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z975 u52 52),(R u6 Z1923 6),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4036,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),Z2260,Z3412⟩,⟨⟨(R Z549 u44 44),Z4141,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1488,(R (R Z2433 u107 107) u127 127),Z3652⟩,⟨Z739,(R u50 Z1705 50),Z2712,Z3840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3974 u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1054 u69 69),(R u7 Z1965 7),(R u125 Z3186 125)⟩,⟨⟨(R u1 Z385 1),Z4058,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1294 u58 58),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3446⟩,⟨Z596,Z1523,Z2483,Z3712⟩,⟨(R u1 Z802 1),(R u43 Z1760 43),(R u120 Z2782 120),Z3883⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3992,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,Z2016,(R u120 Z3305 120)⟩,⟨⟨Z450,Z4081,Z450,Z450⟩,(R Z1347 u59 59),Z2340,Z3521⟩,⟨(R u6 Z648 6),Z1565,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3756⟩,⟨Z872,(R (R Z1824 u44 44) u52 52),(R u120 Z2836 120),Z3910⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4016,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3335⟩,⟨⟨(R u43 Z493 43),Z4105,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1431,Z2362,Z3579⟩,⟨(R u7 Z691 7),(R Z1638 u92 92),(R u120 Z2679 120),Z3791⟩,⟨Z926,Z1866,(R u120 Z2900 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z998 u92 92),(R u70 Z1938 70),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4042,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1235 57),Z2264,Z3422⟩,⟨⟨(R Z553 u44 44),Z4153,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1500,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3658⟩,⟨(R Z763 u32 32),Z1721,(R Z2726 u61 61),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),(R u7 Z1977 7),(R u125 Z3194 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4064 u32 32),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u125 Z2305 125),Z3471⟩,⟨Z607,Z1531,Z2487,Z3718⟩,⟨(R u65 Z821 65),Z1775,(R Z2804 u114 114),Z3895⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3998,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),Z2038,Z3309⟩,⟨⟨Z460,(R Z4087 u60 60),Z460,Z460⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2345,Z3546⟩,⟨(R u70 Z661 70),(R Z1584 u127 127),Z2606,Z3762⟩,⟨(R Z894 u114 114),Z1836,(R Z2858 u127 127),(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1164,Z2158,Z3372⟩,⟨⟨Z506,Z4111,Z506,Z506⟩,Z1442,Z2369,Z3591⟩,⟨(R u7 Z703 7),(R u1 Z1653 1),Z2683,Z3805⟩,⟨Z933,Z1880,(R u120 Z2906 120),Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,Z3962,Z35,Z35⟩,(R Z1003 u92 92),(R u70 Z1946 70),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4048,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1274,Z2268,Z3432⟩,⟨⟨Z566,Z4160,Z566,Z566⟩,Z1509,Z2467,Z3666⟩,⟨Z777,(R Z1743 u114 114),(R u50 Z2758 50),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u71 Z1994 71),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z431,Z4069,Z431,Z431⟩,Z1322,Z2330,Z3508⟩,⟨(R Z628 u69 69),(R u63 Z1549 63),(R u57 (R u50 Z2497 50) 57),Z3724⟩,⟨Z845,(R Z1796 u107 107),Z2819,Z3901⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4004,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),Z2048,Z3318⟩,⟨⟨Z469,(R Z4093 u32 32),Z469,Z469⟩,Z1377,Z2353,Z3568⟩,⟨(R u70 Z673 70),Z1617,(R Z2620 u59 59),Z3778⟩,⟨Z900,Z1846,(R u120 Z2891 120),Z3918⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1200,(R (R Z2166 u105 105) u122 122),Z3378⟩,⟨⟨Z527,Z4118,Z527,Z527⟩,(R Z1452 u61 61),Z2377,Z3596⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),Z2693,Z3823⟩,⟨Z942,Z1889,(R u120 Z2910 120),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u6 Z1918 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z311 71),Z4033,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3386⟩,⟨⟨Z535,Z4135,Z535,Z535⟩,Z1481,Z2412,Z3613⟩,⟨(R u71 Z730 71),Z1698,Z2706,Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3969,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1027 u5 5),Z1952,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4054,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1291 u58 58),(R Z2274 u107 107),Z3441⟩,⟨(R Z579 u92 92),Z1519,Z2476,Z3707⟩,⟨Z789,(R u43 Z1751 43),(R u50 Z2770 50),Z3880⟩⟩,⟨⟨⟨Z189,(R Z3989 u32 32),Z189,Z189⟩,(R u70 Z1100 70),(R u71 Z2004 71),Z3302⟩,⟨⟨Z442,(R Z4077 u32 32),Z442,Z442⟩,(R Z1344 u59 59),Z2335,Z3515⟩,⟨(R u6 Z642 6),Z1561,(R u50 Z2560 50),Z3741⟩,⟨(R u50 Z858 50),(R (R Z1820 u44 44) u52 52),(R Z2829 u56 56),Z3907⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4011,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),Z2117,Z3328⟩,⟨⟨(R u43 Z481 43),(R Z4100 u32 32),(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1400 u32 32) u60 60),Z2359,Z3575⟩,⟨Z682,(R Z1635 u92 92),(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z916,Z1851,(R u120 Z2897 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3953 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z976 u52 52),(R u6 Z1924 6),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z315,Z4037,Z315,Z315⟩,(R u57 Z1231 57),Z2261,Z3413⟩,⟨⟨(R Z550 u44 44),Z4142,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1490,(R (R Z2434 u107 107) u127 127),Z3653⟩,⟨Z746,(R u50 Z1707 50),(R Z2721 u61 61),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1056 u69 69),(R u7 Z1968 7),(R u125 Z3187 125)⟩,⟨⟨(R u65 Z396 65),(R Z4060 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1295 u58 58),(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨Z599,Z1525,Z2484,Z3713⟩,⟨(R u1 Z804 1),(R u43 Z1763 43),(R u120 Z2783 120),Z3884⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3993,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,Z2022,Z3306⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,(R Z1348 u59 59),Z2341,Z3524⟩,⟨(R u6 Z650 6),Z1566,(R (R u50 Z2566 50) u58 58),Z3758⟩,⟨Z873,(R (R Z1825 u44 44) u52 52),(R u120 Z2838 120),Z3911⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4017,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1156 71),(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨⟨Z495,Z4107,Z495,Z495⟩,Z1434,Z2366,Z3581⟩,⟨(R u7 Z694 7),(R Z1639 u92 92),(R u120 Z2680 120),Z3792⟩,⟨Z928,Z1869,(R u120 Z2901 120),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z999 u92 92),(R u70 Z1940 70),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4043,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1269,Z2265,Z3424⟩,⟨⟨Z554,(R Z4155 u60 60),Z554,Z554⟩,(R Z1502 u32 32),(R (R Z2459 u47 47) u64 64),Z3661⟩,⟨Z771,Z1724,(R u125 Z2728 125),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3981,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R u71 Z1988 71),Z3198⟩,⟨⟨Z421,Z4065,Z421,Z421⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u125 Z2318 125),Z3472⟩,⟨Z610,Z1532,(R u57 (R u50 Z2490 50) 57),Z3719⟩,⟨(R u65 Z824 65),Z1778,Z2806,Z3896⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3999,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),(R u120 Z2040 120),(R u120 Z3310 120)⟩,⟨⟨Z463,Z4088,Z463,Z463⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2346,Z3563⟩,⟨(R u70 Z664 70),(R Z1586 u127 127),(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨(R Z895 u114 114),Z1837,(R u120 Z2887 120),Z3915⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1187 u32 32) u56 56),Z2161,Z3373⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1445,Z2371,Z3593⟩,⟨(R Z709 u47 47),(R u1 Z1656 1),(R u120 Z2690 120),Z3806⟩,⟨Z935,Z1883,(R u120 Z2907 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3963,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,(R u70 Z1947 70),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4049,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1275,Z2269,Z3433⟩,⟨⟨(R Z574 u92 92),(R Z4165 u60 60),(R Z574 u92 92),(R Z574 u92 92)⟩,Z1510,Z2468,Z3670⟩,⟨Z781,(R Z1744 u114 114),(R u50 Z2759 50),Z3876⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R u70 Z1093 70),(R u71 Z1997 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z433,Z4071,Z433,Z433⟩,Z1328,Z2331,Z3509⟩,⟨Z633,(R u63 Z1550 63),(R u57 Z2499 57),Z3733⟩,⟨Z847,(R Z1798 u107 107),(R u63 Z2820 63),Z3903⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4005,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),(R u120 Z2049 120),Z3319⟩,⟨⟨Z472,(R Z4094 u32 32),Z472,Z472⟩,Z1378,Z2354,Z3569⟩,⟨(R u70 Z674 70),Z1621,Z2639,Z3780⟩,⟨Z902,Z1847,(R u120 Z2892 120),Z3921⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u120 Z1202 120),(R (R Z2167 u105 105) u122 122),Z3380⟩,⟨⟨Z528,(R Z4120 u60 60),Z528,Z528⟩,(R Z1453 u61 61),Z2379,Z3602⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),(R Z2697 u114 114),Z3824⟩,⟨Z945,(R Z1901 u69 69),(R u120 Z2911 120),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z973 u52 52),(R u6 Z1920 6),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z312 71),Z4034,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3388⟩,⟨⟨Z538,(R Z4137 u60 60),Z538,Z538⟩,Z1486,(R (R Z2429 u107 107) u127 127),Z3620⟩,⟨(R u71 Z732 71),(R u50 Z1701 50),Z2707,Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3970,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1958,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4055,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1292 u58 58),Z2276,Z3443⟩,⟨Z580,Z1520,Z2479,Z3708⟩,⟨Z792,Z1752,(R u50 Z2771 50),Z3881⟩⟩,⟨⟨⟨Z190,(R Z3990 u32 32),Z190,Z190⟩,(R u70 Z1102 70),Z2005,Z3303⟩,⟨⟨Z443,Z4078,Z443,Z443⟩,(R Z1345 u59 59),Z2336,Z3517⟩,⟨(R u6 Z644 6),Z1562,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3746⟩,⟨(R u50 Z860 50),(R Z1821 u44 44),(R u120 Z2833 120),Z3908⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4012,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3331⟩,⟨⟨(R u43 Z484 43),Z4102,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1428,Z2360,Z3577⟩,⟨Z686,(R Z1636 u92 92),(R (R Z2646 u113 113) u123 123),Z3787⟩,⟨Z919,Z1852,(R u120 Z2898 120),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3954 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z977 u52 52),(R u6 Z1925 6),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4039,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1232 57),Z2262,Z3415⟩,⟨⟨(R Z551 u44 44),(R Z4144 u60 60),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1491,Z2435,Z3654⟩,⟨Z752,(R u50 Z1710 50),(R Z2722 u61 61),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R u7 Z1971 7),(R u125 Z3192 125)⟩,⟨⟨(R u65 Z399 65),Z4061,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R (R Z2301 u41 41) u61 61),Z3469⟩,⟨(R Z601 u5 5),Z1529,Z2485,Z3715⟩,⟨(R u1 Z811 1),Z1769,(R u120 Z2793 120),Z3885⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3994,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),(R Z2034 u56 56),(R u120 Z3307 120)⟩,⟨⟨Z457,Z4084,Z457,Z457⟩,Z1365,Z2342,Z3540⟩,⟨(R u6 Z651 6),(R Z1582 u127 127),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3759⟩,⟨Z876,Z1828,(R u120 Z2839 120),Z3912⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4018,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1158,Z2154,Z3339⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,Z1439,Z2367,Z3582⟩,⟨(R u7 Z697 7),Z1640,Z2681,Z3801⟩,⟨Z929,(R Z1874 u5 5),(R u120 Z2902 120),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3958,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1001 u92 92),(R u70 Z1941 70),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4045 u60 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1270,Z2266,Z3425⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,(R Z1505 u32 32),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3663⟩,⟨Z772,Z1730,(R Z2749 u113 113),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),(R u71 Z1991 71),Z3200⟩,⟨⟨Z424,Z4066,Z424,Z424⟩,(R (R Z1320 u89 89) u122 122),(R Z2324 u105 105),Z3483⟩,⟨Z616,Z1534,(R u57 (R u50 Z2493 50) 57),Z3721⟩,⟨(R u65 Z830 65),Z1784,(R u63 Z2817 63),Z3897⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4000,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1130 7),(R u120 Z2043 120),(R Z3313 u127 127)⟩,⟨⟨Z466,(R Z4090 u32 32),Z466,Z466⟩,(R (R Z1373 u92 92) u123 123),Z2348,Z3564⟩,⟨(R u70 Z667 70),Z1615,(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨(R Z896 u114 114),Z1839,(R u120 Z2888 120),Z3916⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4023,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R (R Z2164 u105 105) u122 122),Z3375⟩,⟨⟨(R Z522 u107 107),Z4115,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1450 u61 61),Z2372,Z3594⟩,⟨(R u71 Z714 71),(R u1 Z1659 1),(R u120 Z2691 120),Z3808⟩,⟨Z937,Z1884,(R u120 Z2908 120),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3964,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,(R u70 Z1949 70),Z3158⟩,⟨⟨Z368,(R Z4050 u32 32),Z368,Z368⟩,Z1277,(R Z2271 u107 107),Z3434⟩,⟨(R Z576 u92 92),Z1511,Z2470,Z3689⟩,⟨Z784,(R Z1745 u114 114),(R u50 Z2760 50),Z3877⟩⟩,⟨⟨⟨Z161,Z3986,Z161,Z161⟩,(R u70 Z1095 70),(R u71 Z2000 71),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z434,Z4072,Z434,Z434⟩,Z1330,Z2332,Z3510⟩,⟨(R u6 Z635 6),(R u63 Z1552 63),(R u57 Z2503 57),Z3735⟩,⟨(R u50 Z849 50),Z1799,(R u63 Z2821 63),Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4006,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u120 Z2051 120),Z3320⟩,⟨⟨Z474,(R Z4096 u32 32),Z474,Z474⟩,Z1383,Z2356,Z3570⟩,⟨(R u70 Z676 70),Z1627,(R (R Z2641 u113 113) u123 123),Z3782⟩,⟨Z905,Z1848,(R u120 Z2893 120),Z3922⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4029 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u120 Z1204 120),(R (R Z2168 u105 105) u122 122),Z3382⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,(R Z1454 u61 61),Z2380,Z3603⟩,⟨(R u71 Z723 71),(R (R Z1687 u105 105) u113 113),Z2700,Z3825⟩,⟨Z947,Z1905,(R u57 Z2927 57),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z974 u52 52),(R u6 Z1921 6),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z313 71),(R Z4035 u32 32),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3390⟩,⟨⟨Z539,Z4138,Z539,Z539⟩,Z1487,(R (R Z2431 u107 107) u127 127),Z3651⟩,⟨Z735,Z1704,Z2710,Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3973 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1962 7),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z382 1),Z4057,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1293 u58 58),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3445⟩,⟨Z590,Z1522,Z2482,Z3710⟩,⟨(R u1 Z798 1),(R u43 Z1754 43),(R u120 Z2781 120),Z3882⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3991,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),Z2011,(R u120 Z3304 120)⟩,⟨⟨Z446,Z4079,Z446,Z446⟩,(R Z1346 u59 59),Z2339,Z3519⟩,⟨(R u6 Z647 6),Z1563,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3749⟩,⟨(R u50 Z863 50),(R (R Z1823 u44 44) u52 52),(R u120 Z2835 120),Z3909⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4015,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3333⟩,⟨⟨(R u43 Z490 43),Z4104,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1430,Z2361,Z3578⟩,⟨(R u7 Z688 7),Z1637,(R u120 Z2678 120),Z3789⟩,⟨Z925,Z1860,(R u120 Z2899 120),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,Z978,(R u70 Z1935 70),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4040,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1234 57),Z2263,Z3417⟩,⟨⟨(R Z552 u44 44),Z4145,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1499,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3656⟩,⟨(R Z760 u32 32),Z1720,(R Z2725 u61 61),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),(R u7 Z1974 7),(R u125 Z3193 125)⟩,⟨⟨(R u65 Z405 65),Z4063,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3470⟩,⟨(R Z602 u5 5),Z1530,Z2486,Z3716⟩,⟨Z814,Z1773,(R u120 Z2794 120),Z3886⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3997,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),(R Z2035 u56 56),(R u120 Z3308 120)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2343,Z3545⟩,⟨(R u6 Z653 6),(R Z1583 u127 127),Z2594,Z3760⟩,⟨Z882,Z1830,Z2844,(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4019 u32 32),(R u7 Z294 7),(R u7 Z294 7)⟩,Z1163,Z2156,Z3341⟩,⟨⟨Z503,(R Z4110 u60 60),Z503,Z503⟩,Z1440,Z2368,Z3589⟩,⟨(R u7 Z700 7),(R u1 Z1647 1),Z2682,Z3803⟩,⟨Z931,(R Z1875 u5 5),(R u120 Z2904 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1002 u92 92),(R u70 Z1944 70),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4046,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1272,Z2267,Z3427⟩,⟨⟨Z560,(R Z4159 u60 60),Z560,Z560⟩,Z1508,Z2466,Z3665⟩,⟨Z775,(R Z1742 u114 114),Z2753,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3983,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),(R u71 Z1993 71),(R Z3210 u122 122)⟩,⟨⟨Z425,Z4068,Z425,Z425⟩,(R (R Z1321 u92 92) u122 122),Z2329,Z3501⟩,⟨(R Z627 u69 69),(R u63 Z1547 63),(R u57 (R u50 Z2496 50) 57),Z3722⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1794 u107 107),Z2818,Z3899⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4003,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1132,(R u120 Z2045 120),Z3317⟩,⟨⟨Z468,(R Z4091 u32 32),Z468,Z468⟩,(R (R Z1374 u89 89) u123 123),Z2351,Z3566⟩,⟨(R u70 Z670 70),Z1616,(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨Z898,Z1841,(R u120 Z2890 120),Z3917⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4024,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u120 Z1198 120),(R Z2165 u105 105),Z3376⟩,⟨⟨(R Z526 u107 107),Z4117,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1451 u61 61),Z2374,Z3595⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),(R u120 Z2692 120),Z3820⟩,⟨Z939,Z1886,(R u120 Z2909 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3967,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1022,(R u70 Z1950 70),Z3178⟩,⟨⟨(R u1 Z370 1),Z4051,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1280,(R Z2272 u107 107),Z3437⟩,⟨(R Z577 u92 92),Z1513,Z2471,Z3690⟩,⟨Z786,Z1746,Z2761,Z3878⟩⟩,⟨⟨⟨Z187,Z3987,Z187,Z187⟩,(R u70 Z1097 70),(R u71 Z2002 71),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨Z437,(R Z4074 u60 60),Z437,Z437⟩,Z1334,Z2333,Z3512⟩,⟨(R u6 Z638 6),(R u63 Z1553 63),(R u50 Z2547 50),Z3737⟩,⟨(R u50 Z854 50),Z1800,(R u63 Z2823 63),Z3905⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4009 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u120 Z2054 120),Z3321⟩,⟨⟨(R u43 Z478 43),(R Z4097 u32 32),(R u43 Z478 43),(R u43 Z478 43)⟩,Z1389,Z2357,Z3572⟩,⟨(R u70 Z677 70),Z1629,(R (R Z2642 u113 113) u123 123),Z3783⟩,⟨Z907,Z1849,(R u120 Z2894 120),Z3923⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4030,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1207 120),(R Z2169 u122 122),Z3384⟩,⟨⟨Z530,Z4132,Z530,Z530⟩,(R u125 Z1458 125),Z2381,Z3606⟩,⟨(R u71 Z726 71),Z1693,Z2703,Z3830⟩,⟨Z950,(R u6 Z1909 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
