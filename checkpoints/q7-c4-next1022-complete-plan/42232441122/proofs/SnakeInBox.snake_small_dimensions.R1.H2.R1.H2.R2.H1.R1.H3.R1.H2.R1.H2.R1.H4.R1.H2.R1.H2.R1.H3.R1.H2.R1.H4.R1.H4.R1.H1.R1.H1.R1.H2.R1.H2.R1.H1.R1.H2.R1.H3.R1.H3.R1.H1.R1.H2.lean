import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2108727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644374568) (lf 155653) (lf 155653)) (lf 129205167055019) (lf 121510330785989) (lf 17249018097)) (node (lf 1319057) (lf 103916265447603) (lf 995415378645057692) (lf 3506487)) (node (lf 1261025489527685140) (lf 851282596235411612) (lf 15638257833) (lf 3285391)) (node (lf 2214830105) (lf 1663051) (lf 8855513644349823500462) (lf 12483354682))) (node (node (node (lf 1613957) (lf 126456051843126) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 119311441748119) (lf 3227913)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 140202699612375) (lf 3457347)) (node (lf 120409073885339) (lf 140200551866543) (lf 1071986469458690250) (lf 3359103)) (node (lf 3557138469) (lf 14027432139) (lf 141303419314385) (lf 17046757502))) (node (node (node (lf 630801) (lf 128657088397396) (lf 630801) (lf 630801)) (lf 11745452199) (lf 136903762026649) (lf 3227927)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 193520355475488) (lf 3539285)) (node (lf 85837127663781805736280084) (lf 4765294659) (lf 15906726061) (lf 12080685108)) (node (lf 127005338443943) (lf 7449862223) (lf 140754200363192) (lf 14630920282))) (node (node (node (lf 1302673) (lf 131956831289446) (lf 1302673) (lf 1302673)) (lf 797232803100295312) (lf 1810525) (lf 3506473)) (node (lf 84022336846697872777953286) (lf 855786745484361882) (lf 1612349146650951718) (lf 3375461)) (node (lf 6375596055) (lf 15503909063) (lf 69826438291535) (lf 16107217008)) (node (lf 128105521160357) (lf 14027448525) (lf 17181802684) (lf 117657945423896)))) (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 990910679573217428) (lf 3195139)) (node (lf 1543675923) (lf 846777897163571364) (lf 8523604059) (lf 3195197)) (node (lf 101715094462601) (lf 4228341791) (lf 1117024664621465768) (lf 3441009)) (node (lf 88521290514576) (lf 129206509478091) (lf 1974385) (lf 14362402902))) (node (node (node (lf 581639) (lf 139650191573046) (lf 581639) (lf 581639)) (lf 1433647) (lf 999917878962176150) (lf 3260685)) (node (lf 46732801122323) (lf 101717107974313) (lf 140202699579599) (lf 3342661)) (node (lf 120409073868947) (lf 860289795624386718) (lf 1071985919098699946) (lf 3506559)) (node (lf 98967590576260) (lf 14027432133) (lf 9445818464107209818288) (lf 11275477032))) (node (node (node (lf 1679505) (lf 119861129461846) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 122610379350227) (lf 3473689)) (node (lf 7822122132367603810436) (lf 11584834534455803985946) (lf 15772475619) (lf 3473751)) (node (lf 14832345243) (lf 46734412128323) (lf 1957999) (lf 12483338298)) (node (lf 1035923583082487942) (lf 16040730831) (lf 1040491) (lf 15704662122))) (node (node (node (lf 1433735) (lf 16644915306) (lf 1433735) (lf 1433735)) (lf 12282405043) (lf 51133398294605) (lf 3309867)) (node (lf 118209782161559) (lf 4094124061) (lf 131407277777095) (lf 3506533)) (node (lf 12819112095) (lf 14564335815) (lf 140203907735787) (lf 17046741118)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 1720444884026638398) (lf 131951596797976)))) (node (node (node (node (lf 1089541) (lf 128654940913716) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 1761367) (lf 3416479)) (node (lf 10403094675) (lf 846777897163456660) (lf 6376054815) (lf 3375425)) (node (lf 7969822186296669536392) (lf 8523341879) (lf 131407546245323) (lf 3539313)) (node (lf 2886000675) (lf 128656686547147) (lf 62129722499121) (lf 15436144742))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 14564384981) (lf 3211535)) (node (lf 46732801187861) (lf 136901614297257) (lf 1144036915530088606) (lf 3342667)) (node (lf 1286173) (lf 1144019320927797406) (lf 62129722712109) (lf 1187845)) (node (lf 30239724216359) (lf 15906611405) (lf 1859763) (lf 12215001142))) (node (node (node (lf 1417373) (lf 16644751446) (lf 1417373) (lf 1417373)) (lf 3288719401) (lf 121510733439131) (lf 3277083)) (node (lf 30238247673875) (lf 103916399648923) (lf 23891640356) (lf 3318163)) (node (lf 12684861589) (lf 14295867589) (lf 62129856929839) (lf 14362386518)) (node (lf 1333091880732508196) (lf 14966972615) (lf 876603) (lf 2031761))) (node (node (node (lf 1695919) (lf 17047683198) (lf 1695919) (lf 1695919)) (lf 12282388627) (lf 12839352759550854397980) (lf 3424565)) (node (lf 118209782210711) (lf 11658617006051033448476) (lf 1071984270166999206) (lf 3424615)) (node (lf 14966579355) (lf 15638143173) (lf 140203907735727) (lf 10201653272)) (node (lf 8560118009301034107016) (lf 14698569875) (lf 140203773386943) (lf 100066832859176)))) (node (node (node (node (lf 565253) (lf 102266795671606) (lf 565253) (lf 565253)) (lf 12684992683) (lf 188022797295638) (lf 3547567)) (node (lf 12013723795) (lf 170427993604118) (lf 69825364451415) (lf 3506497)) (node (lf 10404368998033204142098) (lf 96114251522628260181950494) (lf 130307900137643) (lf 3195259)) (node (lf 3557072931) (lf 6241787981) (lf 1657386792527724592) (lf 16107233392))) (node (node (node (lf 11342651529) (lf 139650460008506) (lf 11342651529) (lf 11342651529)) (lf 91277957943850287122169894) (lf 14564384921) (lf 3391763)) (node (lf 99516339626131) (lf 136901614280857) (lf 6376005665) (lf 3391829)) (node (lf 6241394717) (lf 175926021685296) (lf 7584194605) (lf 10201636888)) (node (lf 56628540137507) (lf 5302214727) (lf 141303956185273) (lf 14228267092))) (node (node (node (lf 253969) (lf 131956025983066) (lf 253969) (lf 253969)) (lf 7583703085) (lf 999920078253867162) (lf 3375401)) (node (lf 47832447000599) (lf 855787295844221098) (lf 1892455) (lf 3473761)) (node (lf 1302559) (lf 56630687948871) (lf 69826572574799) (lf 15436128358)) (node (lf 101716168335525) (lf 1712209) (lf 17248919741) (lf 98966247473176))) (node (node (lf 270353) (lf 169328817643556) (lf 14832853197) (lf 3359031)) (node (lf 7896026205551422750854) (lf 12685107373) (lf 136905372803303) (lf 3391851)) (node (lf 1318945) (lf 1044949476048404616) (lf 140203773485263) (lf 12080701492)) (node (lf 10994736881380318609451) (lf 186923151433748) (lf 140203706269886) (lf 119858042454056))))) (node (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 102266259734699) (lf 121510599237781) (lf 141304291852528)) (node (lf 1450129) (lf 103915996995733) (lf 1826911) (lf 3522871)) (node (lf 1261021641035644936) (lf 1564735) (lf 16712081641) (lf 3342703)) (node (lf 2214830105) (lf 12175256455500821782594) (lf 9372026984762365821102) (lf 14227767303))) (node (node (node (lf 73735) (lf 128655075131446) (lf 73735) (lf 73735)) (lf 15906218149) (lf 122610110881943) (lf 3178765)) (node (lf 1220629) (lf 828762948696850582) (lf 122610245099679) (lf 3490115)) (node (lf 102815008776339) (lf 140200551866527) (lf 1071986469458690218) (lf 3383707)) (node (lf 99517413531813) (lf 13758980293) (lf 9445818464107210014928) (lf 10200743953))) (node (node (node (lf 9887797121271134814212) (lf 131955623329876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 16711884953) (lf 3375385)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 1585318752055590944) (lf 3359063)) (node (lf 10805813403) (lf 5033730115) (lf 16175177933) (lf 12214255621)) (node (lf 127005875314855) (lf 14027448523) (lf 140754200232120) (lf 15435874321))) (node (node (node (lf 1433745) (lf 16644882534) (lf 1433745) (lf 1433745)) (lf 1080961229026328720) (lf 6241869909) (lf 3522857)) (node (lf 100615582834835) (lf 1548349) (lf 196819494158374) (lf 3391845)) (node (lf 6375858207) (lf 127008023109831) (lf 69826438291503) (lf 2031621)) (node (lf 101716705222793) (lf 16174948557) (lf 17181671612) (lf 119856968712216)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 3020251173) (lf 972894631594852500) (lf 3219847)) (node (lf 1812127763) (lf 846777897163571348) (lf 6376087583) (lf 3277117)) (node (lf 119309428007063) (lf 8523341883) (lf 1925227) (lf 3457393)) (node (lf 88521290481808) (lf 129207314784459) (lf 62129856946257) (lf 14630469639))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 972895731106496662) (lf 3293453)) (node (lf 29139004497941) (lf 101717107974297) (lf 140202699579551) (lf 3211591)) (node (lf 837756402579759250) (lf 1144019321196298414) (lf 1941613) (lf 3539327)) (node (lf 1368103) (lf 14832771277) (lf 9445818464106941382832) (lf 12080021521))) (node (node (node (lf 1286277) (lf 126458199326806) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 122610379350219) (lf 3490073)) (node (lf 7822230220957683957892) (lf 105016045559987) (lf 15705358563) (lf 3490135)) (node (lf 10805813397) (lf 5704818755) (lf 62129856929895) (lf 14227767301)) (node (lf 1035927981531652230) (lf 13893198023) (lf 1040475) (lf 16107044881))) (node (node (node (lf 1695879) (lf 139653681234026) (lf 1695879) (lf 1695879)) (lf 12550840499) (lf 51133398294557) (lf 3457327)) (node (lf 100615985488019) (lf 33539064504349) (lf 127008828350631) (lf 3539301)) (node (lf 14966595743) (lf 15638143175) (lf 140203907735783) (lf 1187847)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 141304358887647) (lf 16644243480)))) (node (node (node (node (lf 73733) (lf 131953475846196) (lf 73733) (lf 73733)) (lf 7315365933) (lf 52232641372183) (lf 3449251)) (node (lf 12013707411) (lf 1499191) (lf 8523604047) (lf 3408193)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 131407546245291) (lf 3252619)) (node (lf 1306066984232058915) (lf 1679437) (lf 1657386792662171728) (lf 15704342535))) (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 136903762043093) (lf 3244303)) (node (lf 83418980732527781374738436) (lf 136901614297241) (lf 1144036915530023070) (lf 3211601)) (node (lf 4093878299) (lf 4228358193) (lf 7315742797) (lf 1089553)) (node (lf 56628003282983) (lf 8707854109071898132676) (lf 1728691) (lf 12482723857))) (node (node (node (lf 1679517) (lf 139652339056726) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 121510733373595) (lf 3490077)) (node (lf 47830433718291) (lf 103916399583387) (lf 23891312676) (lf 3375457)) (node (lf 14832345237) (lf 116561924366468) (lf 69826572574823) (lf 14630469637)) (node (lf 1333088032240467976) (lf 16040714439) (lf 745531) (lf 17046683665))) (node (node (lf 927837191354318982) (lf 12550824083) (lf 121510733455565) (lf 3473717)) (node (lf 6715326495144419672198) (lf 103916399665325) (lf 1044962122311188646) (lf 3457383)) (node (lf 12819095703) (lf 15637979273) (lf 140203773485287) (lf 11274616839)) (node (lf 1400875) (lf 1744981) (lf 140754603065566) (lf 102265856147496)))) (node (node (node (node (lf 1122437) (lf 116560447045686) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 188022327394326) (lf 3383707)) (node (lf 14161207443) (lf 105015777091735) (lf 52232909938719) (lf 3522881)) (node (lf 10404369013426501156891) (lf 105015911309487) (lf 131407411962059) (lf 3219847)) (node (lf 29140078370853) (lf 7315529805) (lf 132507192107241) (lf 2031623))) (node (node (node (lf 6198790635083801870468) (lf 117661971955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 136903762043033) (lf 3195157)) (node (lf 117108525670547) (lf 136901614182553) (lf 6241787937) (lf 3424597)) (node (lf 4093878293) (lf 175926021685280) (lf 13429734148749316948012) (lf 11274616837)) (node (lf 56628540203047) (lf 6375989323) (lf 141303956054201) (lf 14362001425))) (node (node (node (lf 385041) (lf 16644784218) (lf 385041) (lf 385041)) (lf 7583703081) (lf 999920078253801626) (lf 3408169)) (node (lf 47830836371475) (lf 855787295844221082) (lf 61029808136231) (lf 3490145)) (node (lf 6375612447) (lf 12027736546106338197510) (lf 69826572574767) (lf 15704342533)) (node (lf 101716168335497) (lf 7583965263) (lf 17248788669) (lf 100065759117336))) (node (node (lf 401425) (lf 169328817643540) (lf 14832853149) (lf 3408183)) (node (lf 1253401) (lf 12685107357) (lf 16175145191) (lf 3441003)) (node (lf 2214846489) (lf 1044953874094915720) (lf 140203773485231) (lf 12214255623)) (node (lf 102816082665643) (lf 186922681532436) (lf 17249067257) (lf 126455112319016))))) (node (node (node (node (node (lf 548883) (lf 100067638165556) (lf 548883) (lf 548883)) (lf 128654538801323) (lf 121510330671253) (lf 3162371)) (node (lf 1712273) (lf 103916265447573) (lf 6376087639) (lf 3359035)) (node (lf 1261025489527685128) (lf 4228341815) (lf 136905372803241) (lf 3375473)) (node (lf 270365) (lf 12175328519692063703115) (lf 9372026984762097385646) (lf 14228185172))) (node (node (node (lf 188423) (lf 131953610063926) (lf 188423) (lf 188423)) (lf 15906349229) (lf 122609976533143) (lf 3195149)) (node (lf 29138736029715) (lf 855785096552431766) (lf 140202699612367) (lf 3178821)) (node (lf 120407194820755) (lf 140200551833775) (lf 1071986469458493610) (lf 3441023)) (node (lf 94569275629700) (lf 14832738507) (lf 9445818464107210014896) (lf 10201735192))) (node (node (node (lf 1286289) (lf 16644735060) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 1117012018962530456) (lf 3408153)) (node (lf 117110136348821) (lf 1531963) (lf 193520355377184) (lf 3408215)) (node (lf 10537361557) (lf 1450199766641705027) (lf 16175177901) (lf 12214902838)) (node (lf 127005875364007) (lf 14027448519) (lf 136904768684216) (lf 15436226662))) (node (node (node (lf 1695889) (lf 139653412798566) (lf 1695889) (lf 1695889)) (lf 1080961229026295952) (lf 6241869901) (lf 3162411)) (node (lf 118207768879251) (lf 4094124085) (lf 128108608643271) (lf 3424613)) (node (lf 10805829787) (lf 1035945575865442438) (lf 110621361574202983892762670) (lf 2031749)) (node (lf 128105521225897) (lf 1080978823360118928) (lf 15839494332) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 119858847760436) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 990909030104334484) (lf 3227907)) (node (lf 1234000593027235859) (lf 828761849185206420) (lf 6376054863) (lf 3309887)) (node (lf 6789122479188201341064) (lf 4228309039) (lf 13355938164705535279146) (lf 3482023)) (node (lf 2617548835) (lf 129207314800843) (lf 62129856946225) (lf 14630838362))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 999917878962077846) (lf 3326221)) (node (lf 46731190542357) (lf 136901614297269) (lf 1144036915530088654) (lf 3162443)) (node (lf 981871590655615122) (lf 1144019321196298398) (lf 7584194667) (lf 1089543)) (node (lf 30239321546787) (lf 14832738501) (lf 9445818463007429755056) (lf 12080783412))) (node (node (node (lf 1417349) (lf 128657222615126) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 122610379350171) (lf 3522841)) (node (lf 7822230220957885309060) (lf 105016045559979) (lf 7315431461) (lf 3539287)) (node (lf 12684894365) (lf 5704884293) (lf 69826572574827) (lf 14228168788)) (node (lf 1384489) (lf 14966972619) (lf 1040443) (lf 16107315312))) (node (node (node (lf 1433759) (lf 16644964464) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 6241820749) (lf 3375413)) (node (lf 118208171532435) (lf 4094074925) (lf 131407143297191) (lf 3359079)) (node (lf 10671579287) (lf 14564253833) (lf 132507192058031) (lf 1187975)) (node (lf 8560118005452542083208) (lf 14698602707) (lf 141304358887615) (lf 139648178307096)))) (node (node (node (node (lf 172037) (lf 16644472884) (lf 172037) (lf 172037)) (lf 11879686315) (lf 188022797295686) (lf 3482023)) (node (lf 14161191059) (lf 170428463505446) (lf 8523603999) (lf 3440961)) (node (lf 7969822190145161560200) (lf 8523341855) (lf 130307900334283) (lf 3449251)) (node (lf 1351717) (lf 5167996997) (lf 1657386792662171696) (lf 15704580202))) (node (node (node (lf 9739988966106397196292) (lf 131953878499386) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 119311441764505) (lf 3293455)) (node (lf 99516071190675) (lf 101716973658265) (lf 1144036915261587614) (lf 3342673)) (node (lf 2214830101) (lf 4228358177) (lf 7315742765) (lf 1187973)) (node (lf 56628540153895) (lf 1695823) (lf 15168323762) (lf 12483436602))) (node (node (node (lf 1679533) (lf 126458467762266) (lf 1679533) (lf 1679533)) (lf 7583703087) (lf 122610245001371) (lf 3391779)) (node (lf 30238650343447) (lf 105015911276715) (lf 195720318058532) (lf 3408225)) (node (lf 14832607389) (lf 1630279) (lf 62129856897103) (lf 14630821978)) (node (lf 1333091880732508168) (lf 16040845519) (lf 1702429935492874298) (lf 17046839422))) (node (node (lf 1187857) (lf 837769598330101906) (lf 14832853205) (lf 3506485)) (node (lf 7895918115861830975622) (lf 103916399665309) (lf 1071984270166769830) (lf 3506535)) (node (lf 14966579351) (lf 1044953874766020804) (lf 131407411994831) (lf 11275395112)) (node (lf 10994520702001000833058) (lf 51132995510293) (lf 140754603065534) (lf 116559507521576)))) (node (node (node (node (lf 1220741) (lf 117659958689846) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 1540282755446259734) (lf 3178761)) (node (lf 12013756563) (lf 105015642742935) (lf 69825364418591) (lf 3547567)) (node (lf 102814874558611) (lf 105015911309471) (lf 131407411962027) (lf 3309947)) (node (lf 3020234789) (lf 6241755205) (lf 141303419347177) (lf 2031751))) (node (node (node (lf 237585) (lf 119860995244116) (lf 237585) (lf 237585)) (lf 12819243183) (lf 16711885013) (lf 3162391)) (node (lf 117110136283283) (lf 833265998702641304) (lf 193520355475536) (lf 3473749)) (node (lf 6241361941) (lf 175926021586976) (lf 16175177963) (lf 11275378728)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 136904835801273) (lf 14362484822))) (node (node (node (lf 647185) (lf 139652607492186) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 990912328639266970) (lf 3424553)) (node (lf 47832446984211) (lf 855787295844155546) (lf 196819964190790) (lf 3514795)) (node (lf 2080595991) (lf 14430101703) (lf 69826438324327) (lf 15704563818)) (node (lf 128105521160359) (lf 7583965261) (lf 15906611389) (lf 102264782405656))) (node (node (lf 663569) (lf 169328347742228) (lf 14832804045) (lf 3424567)) (node (lf 18143619768341) (lf 12685058221) (lf 16712016103) (lf 3506539)) (node (lf 2214846489) (lf 1044953874766020744) (lf 140203773452495) (lf 12214919222)) (node (lf 129204361732267) (lf 1531274456545656852) (lf 17249067249) (lf 128654135607336))))) (node (node (node (node (node (lf 548899) (lf 102266661453876) (lf 548899) (lf 548899)) (lf 128655344107691) (lf 990910679573217476) (lf 3187075)) (node (lf 1204243) (lf 103915996881045) (lf 6376087631) (lf 3473723)) (node (lf 1261025489527668744) (lf 4228341807) (lf 16712016041) (lf 3408241)) (node (lf 270361) (lf 120410416455883) (lf 9372022478413690945710) (lf 14362001415))) (node (node (node (lf 319495) (lf 16644489270) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 999917878962176198) (lf 3244301)) (node (lf 46730922074131) (lf 855784546461073558) (lf 140202699612319) (lf 3195205)) (node (lf 120409073901723) (lf 140200551833759) (lf 1062978719843958954) (lf 3473791)) (node (lf 98967322140804) (lf 15906480331) (lf 8892402629997261095088) (lf 11274616849))) (node (node (node (lf 1417361) (lf 139652204838996) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 1794139) (lf 3424537)) (node (lf 6641530511650192507012) (lf 4094124075) (lf 193520221159456) (lf 3424599)) (node (lf 12684861595) (lf 1613893) (lf 1080994218401956012) (lf 12482723845)) (node (lf 819750800968704134) (lf 14966989007) (lf 1153058409375531192) (lf 15704342545))) (node (node (node (lf 1302663) (lf 131957099724906) (lf 1302663) (lf 1302663)) (lf 1080961228892078224) (lf 6241869853) (lf 3195179)) (node (lf 118208171548823) (lf 4094124077) (lf 128108608643239) (lf 3457381)) (node (lf 10805829783) (lf 15637995717) (lf 132507192090855) (lf 17046683653)) (node (lf 128105521160329) (lf 14430150867) (lf 2089087) (lf 128653061865496)))) (node (node (node (node (lf 9798992004) (lf 126455917625396) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 990910679573102740) (lf 3350935)) (node (lf 10134659219) (lf 846776247694688404) (lf 8523604055) (lf 3350935)) (node (lf 7969714099905612644488) (lf 4228309023) (lf 131407546245347) (lf 3506545)) (node (lf 2885984291) (lf 119860593524939) (lf 62129856716849) (lf 15435874311))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 999917328870719638) (lf 3162383)) (node (lf 46732801155093) (lf 101717107875993) (lf 1004422578034032798) (lf 3195211)) (node (lf 981886983952629915) (lf 1144019321196232862) (lf 62129722712141) (lf 1106053)) (node (lf 56627600613411) (lf 15906480325) (lf 1859795) (lf 12214255633))) (node (node (node (lf 1679493) (lf 131955757547606) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 121510733439179) (lf 3162395)) (node (lf 1237015) (lf 105016045559963) (lf 23891640388) (lf 3178845)) (node (lf 14832378013) (lf 11953868503918561476612) (lf 62129856929871) (lf 14362001413)) (node (lf 22542605918217) (lf 16040714443) (lf 876635) (lf 2031633))) (node (node (node (lf 1695903) (lf 139654083887216) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 6241820701) (lf 3391797)) (node (lf 118209782145171) (lf 4094074909) (lf 1071984270166999238) (lf 3408231)) (node (lf 12819095707) (lf 15637995657) (lf 140203907735759) (lf 10200743943)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 141304358756543) (lf 98967321215016)))) (node (node (node (node (lf 303109) (lf 139650057355316) (lf 303109) (lf 303109)) (lf 11611234469) (lf 1540282755446259734) (lf 3514795)) (node (lf 10403111059) (lf 170428463505430) (lf 52232909938767) (lf 3473729)) (node (lf 1269787) (lf 69823216705591) (lf 130307900334251) (lf 3187075)) (node (lf 2751766563) (lf 5436448837) (lf 1657386792661942320) (lf 16107044871))) (node (node (node (lf 9740061023700435124228) (lf 16644522042) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 16711885015) (lf 3326223)) (node (lf 117108257235091) (lf 136901614280873) (lf 6376104017) (lf 3375445)) (node (lf 4093911069) (lf 4228259873) (lf 7584194637) (lf 10200743941)) (node (lf 56628003266595) (lf 5436465223) (lf 141303956185305) (lf 14227767313))) (node (node (node (lf 918828892453732484) (lf 128657491050586) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703017) (lf 999920078253867210) (lf 3211559)) (node (lf 47830836387863) (lf 105015911276699) (lf 195720318058532) (lf 3440993)) (node (lf 8117414157133615939732) (lf 56630687883331) (lf 62129856897071) (lf 15435874309)) (node (lf 1333091880732491784) (lf 8781650092566125297862) (lf 17248919773) (lf 92369177608216))) (node (node (lf 139273) (lf 1482805) (lf 121510733455517) (lf 3522869)) (node (lf 7896026205551489900678) (lf 12685107381) (lf 1071983720075411622) (lf 3539303)) (node (lf 14966841503) (lf 972891882010476680) (lf 131407411994799) (lf 12080021511)) (node (lf 10994736874783114616866) (lf 186923151433796) (lf 140754602934462) (lf 117659019165736)))) (node (node (node (node (lf 1351813) (lf 119858981978166) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 1540282755446259734) (lf 3211529)) (node (lf 14161240211) (lf 855785096552530086) (lf 122610245099727) (lf 3424579)) (node (lf 120407060603027) (lf 140200551866551) (lf 129207851638955) (lf 3416479)) (node (lf 3557105701) (lf 7315628109) (lf 141303419347153) (lf 17046683655))) (node (node (node (lf 368657) (lf 126458065109076) (lf 368657) (lf 368657)) (lf 16040468655) (lf 14564368537) (lf 3211543)) (node (lf 99516339658901) (lf 1116994424628740248) (lf 1585318752055590944) (lf 3490133)) (node (lf 6241624093) (lf 175925887369248) (lf 15906726093) (lf 12080021509)) (node (lf 100617059377319) (lf 7449731143) (lf 140754200363224) (lf 14630469649))) (node (node (node (lf 9961593105864873607174) (lf 128658296356966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 999919527894007962) (lf 3457321)) (node (lf 47832447049751) (lf 846779546229620890) (lf 196819964190758) (lf 3539297)) (node (lf 4228112407) (lf 15503843527) (lf 61030076833839) (lf 16107044869)) (node (lf 101716168319113) (lf 12396716465226540220432) (lf 17181802716) (lf 116558433779736))) (node (node (lf 1187977) (lf 1387141674136010772) (lf 14832803997) (lf 3473719)) (node (lf 13745439023113) (lf 12685058205) (lf 136904835915945) (lf 3342701)) (node (lf 270367) (lf 1044953874766004360) (lf 140203773452463) (lf 12482723847)) (node (lf 129205167038635) (lf 119311307530389) (lf 141304358969585) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ce095800b00ad 0x13ca43ac0c30815 0x3a421548778386 0x21ee318805e90f3) (w 0x17c304871b0c61 0x6e40dd887d8012 0x22061b0842690ff 0x115a43bc5b110ed)) (q (w 0x15a441c38d094a 0x17d2442c5410a7e 0x17ec2f948878bf6 0x222e0ca84d09113) (w 0x1c8c33c488d8a56 0x181438b8622911f 0x224e00488918086 0x137a44ac6050011))) (q (q (w 0x182c31248978a96 0x1896318860b8086 0x3a318c5fb0bed 0xbec442489984e6) (w 0x227623c80569137 0x224244fc3f1001d 0x1ada448c0090342 0x2a41fc48a18c36)) (q (w 0x229626485b49147 0x229e308866f04f5 0x22a628985eb0bc1 0x1b0a455c5170b69) (w 0x10641fc88a19142 0x22be06c80af115b 0xa5a458c1b50529 0x185437348b381b2)))) (q (q (q (w 0x22de0948458916b 0x22e616d817708b1 0x17e245dc3eb0b69 0xfe245ec3230956) (w 0x1c3437948bf8146 0x137c461c67f1183 0x37443f48c5852a 0x17f42f948c781be)) (q (w 0x134a465c56f1193 0x7ec16e48cd868e 0x16cc1688458919f 0x23461d385de85a3) (w 0x1bb4469c7230cb1 0x67c26f88d583a2 0x15a46bc25b036a 0x17ca46cc3a70436))) (q (q (w 0x92c03948db8bfe 0x15fc1e9807291bb 0x23761e988dc91bf 0x23861f384330851) (w 0x1bb2468c3a511a1 0x239633688e38e46 0x10dc27985af0855 0xa8a473c36109fa)) (q (w 0x16aa474c269055a 0x10c421548eb8ad6 0xd6420a48ed87ce 0xd842794497892e) (w 0x1b1c38a872491df 0x10541e084dc91e3 0xd8447643c186b2 0x5c00a827c91e7))))) (q (q (q (q (w 0x1a1630d868491eb 0x10ba47bc271001d 0x1c8c39048f98942 0x23f645a867291f7) (w 0x171247fc27d09a6 0x1c7c35c4901856e 0x1afc36e86749207 0x1af2483c27d120b)) (q (w 0xfec484c6e70e1a 0x243630b86be9217 0x243e13482a90545 0x244638f866f04f9) (w 0x13c233bc6190ced 0x223c33649138a92 0x6400a83fa922b 0x24662b585f4922f))) (q (q (w 0x117a48dc1d30e75 0x197a48ec49f071a 0xab4150465f8c2a 0xfec3a5491f84d2) (w 0x248e46084de9243 0x1d7a492c2f705b5 0x75c3ab825b09f2 0x249e00b8013036a)) (q (w 0x2402494c1770661 0x1c5434a492b8a0e 0x193e38b864e925b 0x19e4497c7230d21) (w 0x24ce1a884069263 0x192a49ac5030b7d 0x223c32c464b8dba 0x15a49cc295126f)))) (q (q (q (w 0x1c7c371493b8a8a 0x24fe38f866e927b 0x5c00985071235 0x250649f86929237) (w 0x16fa4a1c2ad0b85 0x91c039494589f2 0x252649f8644928f 0x54009810704fe)) (q (w 0x23ec369494b802e 0x253e1b084ee929b 0x12a44a8c57d0be5 0x255649e865a92a7) (w 0x255e137831f05b5 0x137a4acc1c309e1 0x154c26e495b8aa6 0x24ee2a1893a92bb))) (q (q (w 0x257e00c801709a5 0x17a24b0c6110dc6 0x24b432e49638926 0x197638a865c925b) (w 0xb82331c6190cc5 0x25544af49658252 0x25a615685c492cf 0x25ae35c871f0da9)) (q (w 0x61c08389610c89 0x41a4b0c0150026 0x4a422f496d830e 0x25c62d8852292df) (w 0x25ce30a86e712bd 0x183e02f860f0c6d 0x246a31bc71b0d11 0x238c370468992ce)))))) (q (q (q (q (q (w 0x259e12d81d69237 0x74a4bac2210519 0x23a43a14927924e 0x1cec3ab81ab036a) (w 0x1a2649584fd0d12 0x1af24bbc7230d85 0x1b1a4b9c91712e6 0x1c8c37049798e2a)) (q (w 0x25f647e827e92f7 0x249a4bfc71f0cb5 0x236a493c0170026 0x10ec2e249818ad2) (w 0x186c36184149307 0x11044b9874a930b 0x18044b3875e930f 0x9f433786110cb6))) (q (q (w 0xae415d873f0e76 0x1cdc00b80150026 0x17124b3c76312c2 0x258439b89898886) (w 0x1104490498b8ec6 0x259e4b3898a9243 0x1af430a86e709a5 0x16dc06786889317)) (q (w 0x1cfa344c76312ce 0x5c00a868911fe 0xae42e046898032 0x16fc35f892092cf) (w 0x1cfc13e86750c2e 0x6400b801512ce 0x263615c85c29243 0xaec3a189270e75)))) (q (q (q (w 0x18442e1865b0566 0x263439f827d0cde 0x5c00a8921130e 0x1d8c4b087370d12) (w 0x248630b86e88d13 0x13c2493c1ab0529 0x25fc33744fb89f6 0x261e1af84ee92ff)) (q (w 0x4aa44ec47b1139 0x115c217809708f6 0x1e224c7c3ed08be 0x26460168031085e) (w 0xd4a2b6c56d0b55 0x23441c74993875a 0x265e0e181ee932b 0x178c2f0847f1275))) (q (q (w 0x266e1f484589333 0x1ab24cec3a306a5 0x23f426846ad8e2e 0x24761f6891c933f) (w 0x1f324d0c0af04f5 0x181c44a49a38b5a 0x242e48584ce912b 0x1e944d2c0af07f1)) (q (w 0x17243ea49a78886 0x26ae31180429353 0x23aa4d6c5d10f69 0x23ae04280830bfa) (w 0x13424d7c5c90f91 0xb9413c49b18a56 0x26d615881ca9367 0xcea4dbc1870209))))) (q (q (q (q (w 0x26ee0c389b985ca 0xcf24dec5cf0f81 0xa5a4dfc17f061e 0x7c24e0c30f01be) (w 0x1db428381eb136a 0x1364041807f00c6 0x270e0ca87d1136b 0x2716108820d067d)) (q (w 0x271e3e488eb1351 0x614312c62500bd 0x2ac0c181009393 0x272e0c3833e8157) (w 0x133a304c71b0c11 0xd541bc49cd8dc6 0x185c365841b139f 0x1fc06c82990d02))) (q (q (w 0x10dc3de87a5010a 0x1f3429689cd068e 0x70c15d87b1138e 0x13fc0f581f10356) (w 0x1fc4e187c50fa2 0x270e0ca87c90106 0x26b24e6c5fb0bbd 0xbdc4d649d184d6)) (q (w 0x177a4e9c289135b 0x274414684030c02 0x275e27c88ea93ab 0x224a4e9c9d113a5) (w 0x1cc403a80a7015a 0x26b414749d98ed6 0x2404380c913a2 0x10c31186070c0a)))) (q (q (q (w 0xd2c4ec83f908de 0x110c3dc87a5069a 0x1d40228735087a 0x6543e4876b0e62) (w 0x1eb40cb819d0d72 0x18164e187a9033e 0x20c295852d1345 0x16f42678607810a)) (q (w 0xa32311c7c90b76 0x268e4e883fb0146 0x14ac29689d50f99 0x190a4d6c7c9099e) (w 0x4144eac6790e46 0x18042e049db852e 0x26b43dc49dd89f2 0x181431187c91346))) (q (q (w 0x1eb437186b9032a 0x18164e187a9033e 0xa24148826d0191 0x133a311c0450e6a) (w 0x14ce29989a3869a 0x1f424d6c26d001d 0x6d427146058c0a 0x277e18282969387)) (q (w 0x61c08049e181b2 0xab4134828893c7 0x1f3444b87c493cb 0x7c40d5850509fe) (w 0x279e041807f03d2 0x1f542fb84a11379 0x36418183110f7a 0x1e940d58299052a))))))) (q (q (q (q (q (q (w 0xac415d81eb0f62 0x20c03f819f0f52 0x26f62de85bb032a 0x28c4f4c2f7051d) (w 0x27b621b87d093d7 0x1ef406c89eb13c5 0x19140ca826b13da 0xae43d282ad0f62)) (q (w 0x184433d89bd0f5a 0x27ae3e887c90c0a 0xa5c06c84370f79 0x1e944f587b5060a) (w 0x1eb415682b90f62 0x184433d87c9137a 0x1eb24dec7d10c0a 0x279c3d4819f13a6))) (q (q (w 0x184437787d1137a 0x18163e481950c0a 0x26f630986e509a1 0xffc048839108b9) (w 0xbdc06680c70806 0x17442e787b50f82 0x19402480450e6a 0x186434d43ff8f92)) (q (w 0xffe07d83fe8c33 0x177a34dc4cb0b69 0x17f42f049d38bfa 0x27ae1c8845e93cf) (w 0x13424f6c9a90f91 0xfe435e86150dce 0x27c62a385e093df 0x9b42da89d70995)))) (q (q (q (w 0x100c06680c9012a 0x17ec2f085e30a8e 0x12402380450e6a 0xffc07d89ed0fa2) (w 0x27ce0be84c487ff 0x19b24fac2b70b81 0x110c3e849f78e46 0xffe1ff89f98f4a)) (q (w 0xa8a4fdc6010c0d 0xfc409549fd8562 0x28064bb866c93ff 0x20c03f82b1132d) (w 0x28162a484dc9407 0x151c47585ab0f8a 0xd1c1bc83550bbe 0x1af41fc83fb08c2))) (q (q (w 0x1b9c30d86150dda 0x11c30384d10dc2 0x214041807f0092 0x10f43dc86050f92) (w 0x181e4f685fb13da 0x1af41fc84610bbd 0x14b426886e70c2a 0x16dc28187cd0a8e)) (q (w 0x11c21e87b90c0e 0x181e30287c90092 0x1eb44e881a50519 0x11c39a8507134e) (w 0x1af42de83ff0f92 0x274623086e70c2a 0x1ee2503c4850979 0x151c2ef89d1087a))))) (q (q (q (q (w 0x140c2db80470092 0x282628187cc93a3 0x1f244e884d10a5a 0x96c2ca49d18c0a) (w 0x283615b87a91417 0x27ee29689fb0f99 0x10f4507c35306f1 0x1f142a484dd06aa)) (q (w 0x1cd42ff88eb0b56 0x214041807f0092 0x1b8430d86ed13da 0x18144e889fb09a2) (w 0x28343d648eb8f92 0x14f42d449fb934e 0x284604280830ad2 0x18417b89430651))) (q (q (w 0x112c1c74a1380c6 0x285603280490a4a 0x177c50a82cd0405 0x11c2fa85f30bc2) (w 0x280413d4a1580c6 0x285e06c80af0832 0x286630d86c30831 0x287635b8a1b81b2)) (q (w 0x11439a80950195 0x1db404d80f4943f 0x36420c4a2180c2 0xfe4482827a9447) (w 0x1ec2512c0af120b 0xa2c3d64a27855a 0xa5a514c0a3015e 0x36418286170d02)))) (q (q (q (w 0x28c4564a2b8d96 0x1142248480915b 0x22b43de44498092 0xae408a48ad819e) (w 0x22b43e8894301ee 0x20403f80610eda 0xb842b98204915b 0x1f143ea87b50bea)) (q (w 0x6d41818311060a 0x18c0238299052e 0x185c3658418945b 0xaec3d48a2d0d02) (w 0x23c04b8099022a 0x1843b687b101f2 0x33c3de808100fe 0xacc0658114945b))) (q (q (w 0x11439a8a2d01c6 0x402516c08100fe 0x1ae40c386110c8a 0x1e94517c0af07f2) (w 0x17ec45687ad145a 0x18406784b50fa2 0x1ee4241846100ca 0x28b60c384c0915b)) (q (w 0xfe435c86110daa 0x67c13e4a31815e 0x1afc30b86751467 0xaec05187a907f2) (w 0x1fc51887a5021e 0x130251ac7b90102 0x1064361861b0da6 0x1e9451bc0d9030e)))))) (q (q (q (q (q (w 0x1eb44a182b90f62 0x18425a85fb146a 0x1ef4241846100ca 0x67c26948ad915a) (w 0x1fc1bb8347146b 0x9fa51cc355010a 0x22b42e14a3b833e 0x22b42fd84b4915b)) (q (w 0x22b63e8806500c2 0x28f63b68735001d 0x12439a8365141d 0x21403f80650eda) (w 0x105445083f6941f 0xcfc1718a28947f 0x185c35c869907f2 0x130436a86db0c22))) (q (q (w 0x61c3d487cd04b6 0x1e942de85070a06 0x185e3dc8443141e 0x3dc05782ad0f59) (w 0x27442e0810b0f4a 0x28f41ff86070142 0x1f442fd8617114a 0x11843dc80610eda)) (q (w 0x12bc22688ad0906 0x3de224806100ca 0x42e36586dd0d01 0x1eb43d88a1d134d) (w 0x2612224c26d04e2 0x1124007498586aa 0x1db439a84430f4a 0x11263dc87bd08c2)))) (q (q (q (w 0x1f42520c1b909bd 0x22b424180f70892 0x3de0328061096a 0x1482224c0e90225) (w 0x14f42c348ad8992 0x290e38a86f08b0f 0x1f0233ec7150cf9 0x6d426f4a458b96)) (q (w 0x292628387a9148f 0x1e92525c0af04f9 0x1712526c2b9145a 0x10dc1be4a4f886e) (w 0x21403f836109fa 0x294e44c85b494a3 0x137452ac8e30d6d 0x3c05080a307f2))) (q (q (w 0x1cd41aa84251132 0x29541fb4a578eda 0xddc1be83471492 0x10dc042807f14ae) (w 0x1f142a98a510f8a 0x17343da87b914a2 0x72252ac7d10faa 0x9bc15082a70562)) (q (w 0x17a42e683030f6a 0x137437886130e4a 0xd4c1bb8355084a 0x10dc52887c50aa6) (w 0x18c3b680490e6a 0x1f54241808500fe 0x29662e687b494af 0x29543d88a570fa1))))) (q (q (q (q (w 0x12041f68461089a 0x295607b8049008a 0x20c30084f90b55 0x175c2d34a57810a) (w 0x169e04280830b56 0x1ed43d8826f05b5 0x17a42e683030622 0x297630087d094b7)) (q (w 0x14f404280830b5a 0x298621d898c94bf 0x27b452f85030fa1 0x120252aca550f9a) (w 0x11407b8a550942 0x173c3e440f78092 0x12843e085fd1422 0x25ee4bd867894ab))) (q (q (w 0x6d40cf829509a2 0x298e0cf84d094bf 0xa3a532c3470815 0x15242fa4a67817a) (w 0x137c535c30314d3 0x29b633c86ed052a 0x29be1818a690b29 0x2812532c0a314c9)) (q (w 0x1f241bb8a1506aa 0x134c295852d068e 0x21403f819f14c6 0x19b430d86ed0bf6) (w 0x185633986150dce 0x292412d8a6b0679 0xab43d287b1030e 0x1a4c30a87ad131a)))) (q (q (q (w 0x19bc30d86110dda 0x299a30ac5fb0cda 0x184400786e3111a 0xcf42f0826b0d26) (w 0x1cd41818a130652 0xab403180610eda 0x1782308c5fb0b86 0xcfc50682e30a56)) (q (w 0x1bb430d86910e0a 0x18442fa854909be 0x1ec40c381b504b6 0x1f344c682ad0f4a) (w 0xb62308c5fb0b86 0x17843da851304de 0xaf413c82e305ca 0x29b230dc7ad01f6))) (q (q (w 0x6d4337c1d111a6 0x1e9415987b1111b 0x7342fd825b0c36 0x19403185f10b02) (w 0x1ed230dc7c50f9a 0x22343d8831f1366 0x67c30d85f504b6 0x1f3430a86110f5a)) (q (w 0x1f142fd85bf0b86 0x1ea2308c43314a2 0x16fc30886158a0e 0x3dc3e885fb0866) (w 0x152c26e461194aa 0x22360cf82788c37 0x19403084750965 0x198c0eb48d381ee)))))))) (q (q (q (q (q (q (q (w 0x184630888d29367 0xb6a469c0c30229 0x1c8c3824a0d84d6 0x18423a84ae94ab) (w 0x3de30880f700ca 0x1062308c679052d 0x11044694679819e 0x234e040807f0572)) (q (w 0x29c63b687351131 0x1342539c1291479 0x19c413d4a758a5a 0x27aa309c6130146) (w 0xf9c44049eb8252 0x29e636e86da94ef 0x137253dc5cb0fa9 0x1054364870d0de6))) (q (q (w 0x120421e87d094fb 0x17a53fc0450092 0x231c14a46338c66 0xb8c2f04a81852e) (w 0xc4408582969507 0x29d2542c0d91446 0x109a543c7c90c0a 0x22641014a8987ce)) (q (w 0x2a2e386870a9133 0x1f32546c7270b2e 0x43c3d24a8f8aa6 0x234c3d64a91819e) (w 0x17ec53d48d38f4a 0x141c1be4a7b8f82 0xaec3d44a938f52 0xce40c3825b0f4a)))) (q (q (q (w 0x161c2d64a958676 0x20c03180650b4e 0x2a2c34b4587810a 0x250c52487b08b4f) (w 0x1b943788a630f5a 0x282a54bc5070f52 0x1ea454b87150e12 0x1f143e685bf0a0e)) (q (w 0x1c543788a48952f 0x2a5418f86950f62 0x17841718a130602 0x11c0228a970a56) (w 0x1f143e685490606 0x17dc2e185bf09fa 0x27dc53646f18be6 0x67c3d881b504f2))) (q (q (w 0x284c18087ad063e 0x1f143d485e105c6 0x1bc42b585050b36 0x1f542fb85bf0be6) (w 0x11c0228a7b148a 0xca2378ca7f01ee 0x14f43e449f785ee 0x20c2a4855d0b52)) (q (w 0xd941be4a45810a 0x21403f876d00ca 0x29ee46086c894db 0x29fe2fe856b0be5) (w 0x1f4254ac0ef001d 0x25c16d46f18de2 0x2a6e4ae87c49533 0x23da54ec5730be5))))) (q (q (q (q (w 0x17ca47bc7350eda 0x28164ae87d5140a 0x1f2254fc09d0255 0x154c2a687c50992) (w 0x2a8e28f82e09543 0x1f24007812908be 0x1db42e685c90f6a 0x148a552c5b10e6a)) (q (w 0x1a0a44cc5b51132 0x1c8c30846838d3a 0x29de2188a768c23 0xa5a553c51f08bd) (w 0x2572554c33b1262 0x140c3e682971186 0x1ec43e28355019e 0x109c18885bf14a2))) (q (q (w 0x1ef41f687d10852 0x2aae3d880f70de2 0x29442c28899135d 0x1cd43b68065154a) (w 0x1f541f68063008e 0xcc455585d70c02 0x1ef43e8806300c2 0x22663ea80f70de2)) (q (w 0x2262552c7150c8d 0x1bc41f68429152a 0x1cd43b687bd01ee 0x160428d845e9133) (w 0x16fc274850314e6 0x1942f98329084e 0x10a42e1829b00c2 0x1ef407b85f707da)))) (q (q (q (w 0x1f4444c85fb0de2 0xa6c1948a5300c6 0x22642fd85f70b86 0x18439a876d0852) (w 0x1ef41f680f700c6 0x1f4421b87d10de2 0x17dc4f648998f7a 0x18415682f70652)) (q (w 0x110c3d24a5380c6 0x178452987ad015e 0x11c02486070a8e 0x1ee44e880f70b82) (w 0x26a2529c6f108ea 0x1f245298a738bf6 0x1b924e8c9d1138e 0x29cc2df4a538e2a))) (q (q (w 0x2a5613785b494e7 0x27464e88a730f91 0x2742555c909099d 0x1c5435d49d189fa) (w 0x1cd43b689ac955b 0x1c8c361841a935b 0xd543d286b701b2 0xdfc1bc8443134e)) (q (w 0x26b43d6808500fe 0x1241a988f70f62 0x11842da87b90e6a 0x13f44e884c91132) (w 0x10524d6c6f108ea 0x1c9438a86c7139e 0x227a4e8c08500fe 0x26b444fc7350eda)))))) (q (q (q (q (q (w 0x9bc15349ad8de2 0x154c2f987d4955f 0xd541bb4ab18a92 0x1662559c08500fe) (w 0x2ade2958ab584b6 0x29ca55cc50314d9 0x161a539c7c90a06 0x161e30089ad0a06)) (q (w 0x161c50888eb14e5 0x22244d445878c02 0x18c03287c90b02 0x33c08687a49353) (w 0x130452680a301fa 0x1b1c36983f90832 0x1c8438a87230d76 0x2936040807f0e4a))) (q (q (w 0x178416c84511155 0x1ec417b826f05b6 0x173418183110f6a 0x154c2308a4d0bd2) (w 0x1f542c3848f0f9a 0x1f1437884750f72 0x185a455c899135a 0x17a418887b104de)) (q (w 0x123c3e685530822 0x11d423085870faa 0x22644d687c50de2 0x1c5435d89a68c2f) (w 0x185c52c4a4d8e4a 0x1f5445587ad149a 0x118407b85871352 0x26b437884750f72)))) (q (q (q (w 0x1ed4094800e8c2f 0x1cd43b68a5b0b9a 0x154c3788899091e 0x26b43e285870f9a) (w 0x130407e87a49157 0x1b4c1fe84430832 0x1c8c1a386bb0d8e 0x1c9439089d10e2a)) (q (w 0x185c2ed85b71156 0x11d43dc87d5091e 0x3f623088990de2 0x281230bc1870675) (w 0x1f142c387cd0bf6 0x134235dc0f7135a 0x6bc0e789d90a72 0xd344f184df020a))) (q (q (w 0x104c1bc85070f52 0x1fc35d835506ae 0x61c32386e5010a 0x17ec55884430f4a) (w 0x1ee42c387cd01fa 0x22644d687c508ea 0xfdc1a386f101ee 0x1bc423084750f72)) (q (w 0xb8c1348a288c8f 0x16f452486170f62 0x269c1bc87a50f5a 0xfe41aa83470886) (w 0x1fc34a84dd07ee 0x222c31146bb810a 0x1eb429582ad0c47 0x185c17182e50bc2))))) (q (q (q (q (w 0x1b6c3da86dd0d32 0x61c3d884c1063e 0x191c22187a51446 0x1aec38a86e50d8e) (w 0x118444c84750f72 0xc0c4d687c51562 0x3f42fd80f70bee 0x191e2c387cd0de2)) (q (w 0x65412d89b50f51 0x178429584d10b2a 0x110c3d2861705c6 0x1c3434987070dce) (w 0x191c35c86bd0e3e 0xc0c4d687c51562 0x3f42fd80f70bee 0x188a323c5870f9a))) (q (q (w 0xb8c2f0852b13f6 0x269c3d287ad0c2e 0x1ae438286910886 0x1bb438f87230dc6) (w 0x11d43dc86470dde 0x161c3e68ab108c2 0x17dc18189ad0f8a 0x3f42fd86f101ee)) (q (w 0x1afc4908a3881fb 0xd1c28383f70f52 0x29f41aa8ab306fa 0x21403f848f0aa6) (w 0x28c0578a908c47 0x1ae436483f90836 0x1bbc379871f0e1a 0x2ac41a98ab309ba)))) (q (q (q (w 0x12431187d50bf6 0x1ee4040807f0e6a 0x17842958a968c47 0x17ec2fb8ab11426) (w 0x2aca323c7cd0f8a 0x123c2a98a7d06a6 0x188c3d686470faa 0x3dc39a804908c2)) (q (w 0x3f444c86f108ea 0x161c3e689ad0f8a 0x3f618f82a681ef 0x1f422c3c98b07ed) (w 0xbb413c462381ee 0x103235cc19b0c8f 0x24ea35dc01d0042 0x216a35fc01d02a2))) (q (q (w 0x23f413c46db887a 0x18be38b862e8dc7 0x10ba372c95503a5 0x1e7403946e782e6) (w 0x67c3718a628de3 0xc9c25585f68de7 0x1c8e37987a88e43 0x20c2ff85ab0a0a)) (q (w 0x10dc2df488b810a 0x222c490c59b1157 0x274c29582f70f5a 0x104444c85e305c6) (w 0x17fc490488b8bfe 0x9a40e482a29243 0x284c19485bd0846 0x178c03180610eda))))))) (q (q (q (q (q (q (w 0x141418084111132 0x17cc2fa8a570b56 0x274c2f1888b1242 0x11c04180851132) (w 0x1162ff8411008a 0x1022211c3ab0bbd 0x9ea2d5c3e70866 0x10dc49a476d9292)) (q (w 0x74010840a9117 0x248625488ca9133 0x24d62b883210be9 0x222a4a3c02f128d) (w 0x11e41c849558bfe 0x5bc4c5c45908be 0x26442b88073134f 0xfb42fb85f31302))) (q (q (w 0x1142ff84110942 0x6d446240459242 0x24862e98856918b 0xa524c8c50513e9) (w 0x54406449a9860a 0x16fa4d6c28d0512 0x5dc19749b58bfe 0x14c02a830093a3)) (q (w 0x13141db841493b3 0x77c1bf43b7891a 0x11f402b41df83c2 0x24bc36141e188fe) (w 0x1b0e0c38a230676 0xcae196806d0655 0xcb60b9817711c1 0x8940a388d100ad)))) (q (q (q (w 0x178c4cd892f88ae 0x151a4f1c3e908ea 0xa7a4fdc05300a2 0x27c34d4a058386) (w 0x17c317861c813f 0x28a624784189427 0x1bb251cc5cb1079 0x1b1c20c46ed94aa)) (q (w 0xfb42da46c78e2a 0x295625085f8949b 0x171252dc2731531 0x9ac16c4a738a0e) (w 0x141c21b85c69523 0x2a6612082e0952f 0xb62558c5490bf1 0x23c45114abb842e))) (q (q (w 0x2af606c87de91e3 0x44a55fc4610981 0x13ba560c0390886 0x432561c54906aa) (w 0x110c2e34ac58072 0x141c2e045c78a0e 0x1a9e38d86a6958f 0xb62564c0a304f5)) (q (w 0x25c416c4acb8402 0x1826304800892e3 0x1c2e385870d0db1 0x18ae02186d10c55) (w 0x8de11b82350529 0x2b3624183d90989 0x812567c4830bed 0x18bc02f4ad18436))))) (q (q (q (q (w 0x2b4e0ff82d88c5f 0xb6a56ac8850bc1 0x52416d4ad782e2 0x1be638f86f895b3) (w 0x1172338c7150ce1 0xfb421345198a32 0x2b7626484f695b7 0xe3426485750a41)) (q (w 0x2b861c6845695bf 0x98a571c26f1409 0x68c1024215842a 0x2676010899c95cb) (w 0x69a573c3a30721 0x7c0d241a7803e 0x2ba600f81a8834b 0x7221a9c02106a5))) (q (q (w 0xbc0e541c9805e 0x62604081888397 0x332131c08304c5 0xb407c40cd803a) (w 0x71e01781c681f3 0x3ca07ac02d01e9 0xc446e40f3805a 0xee015803a91bb)) (q (w 0x99a0c5c0810315 0x20c13242678106 0x986041826084cb 0x322065c01d0195) (w 0x7406340c9803a 0xf9604283e4818f 0x264a1b2c03106c9 0x13fc50149938042)))) (q (q (q (w 0x28462fe8a109407 0x6a210ac0830429 0x4c01b41a9842e 0xf7e03e83de806f) (w 0xd3a01ac0130069 0xa41ad434f8032 0x6f601381bc86b7 0x2ca070c02501c1)) (q (w 0xc446f40b3802a 0x2496135892491bf 0x171a560c2bb1581 0x17ec50a45c78576) (w 0x2ae621e8ab8942b 0x27a4f5c3f113d5 0x9c43f409d813a 0x21fe01288c6813f))) (q (q (w 0x10a004c60d0011 0x189c021460d8c52 0x10e31680428c4f 0x23202fc63500bd) (w 0x194c0a0408d8c72 0x64e32a81928283 0xd1211cc66b0471 0x1a7c1a246298d46)) (q (w 0xd1635083448c5b 0x175231ac71d0ba9 0x1c3411c45d58e32 0xd1638683448473) (w 0x50231cc6dd0d95 0x1b7431441418dba 0x193634e864c8c53 0x64a046c71f0119)))))) (q (q (q (q (q (w 0x1c5431641938e3e 0x18f638b863c8c5b 0x18ea329c7170cc9 0x1c6c333463b8e36) (w 0x199638d86ae8cab 0x18822eac71b0ba9 0x1c4c32046218e26 0x2638980088c83)) (q (w 0x17a306c7010c19 0x1a3c021405f8da2 0xb6016800e8087 0x3a035c06b001d) (w 0xbc007402b8056 0xc6018800e805f 0x3a033c067001d 0x1e34007406980d2))) (q (q (w 0x19ae3c0800e8ccf 0x3a347c775001d 0x1dc4007469d8f22 0x1a863bc800e8d3f) (w 0x3a351c795001d 0x1e7400746af8f42 0x1b463be800e8d97 0x3a36ec785001d)) (q (w 0x1e6400747018f12 0x360068072801f 0xda039c72f00e5 0x8c01a40378046) (w 0xde03b8036806b 0xea01ac0770069 0x8ec10a403b8036 0x6a600f81a8842b)))) (q (q (q (w 0x1ca015c01b0055 0x1d5433340738e6a 0x199e3a4866a8477 0x1a72335c73d0d1d) (w 0x1ce434f468f8eb2 0x1a7e3a086a08d3b 0x1aba350c75d0d45 0x1d9436546a38ed2)) (q (w 0x1b2e3a286d08d5f 0x1c02368c74d0db9 0x1d8400746dd8ea2 0x130c3858598801f) (w 0x1c360ce84d08e03 0x6d40ea8a230069 0xa5449883388e27 0x1c5e18281b50e2b))) (q (q (w 0x1c66290821b0a51 0x171238dc3050671 0x1c7e21e871d89fa 0xa3414582210349) (w 0x1f6415988048e5f 0xc401784f68eab 0x7c00e82908ee3 0x1de6029812a8eeb)) (q (w 0x22ea3bec0ef0541 0x54c203478184da 0x36440f47858816 0x2c13a47898fc6) (w 0x1e460d282908f1b 0xa623cac17501f1 0x3d23ccc4190216 0x19c25a479d82ea))))) (q (q (q (q (w 0x1bc25647a180d6 0x7414644ad8962 0x1b425a44b1803e 0x2bae1ea8585118f) (w 0x200c43289c31051 0x2bbe0b8812a95db 0x10aa578c3d106c9 0x80a579c031005a)) (q (w 0xf3457ac5290e32 0x5c40964af780e2 0x107606c841c95f3 0x2bee1ee83db0c49) (w 0x2bf61e383d106f9 0x217257fc1fd0a49 0x2122580c853090a 0x2c065808489091e))) (q (q (w 0x2c0e2e685cb105d 0x202a446c2e51119 0xfda582c80d090a 0x177a583c46d069a) (w 0x174c42e4b098a56 0xacc2e04b0b8b9a 0x2c3e12d8716961b 0x1f063e0800d0475)) (q (w 0x2c4603e80790989 0x21ba589c4fd0b7d 0xacc2e14b1584b6 0x182a58cc441162f) (w 0xc5c14b4b1b8a62 0x2c7e12d8338963b 0x272a590c1550901 0x3a41504b2384b6)))) (q (q (q (w 0x6cc0d7887c964b 0x2ca60748428964f 0x24fc2698a6504f9 0xacc4144a65927a) (w 0x2cae4e5871b0fda 0x1892596c19f14c9 0x16fa597c7c30f1e 0x10c37f4b318866)) (q (w 0x241c4d2453b8a76 0x23f413e46ff815e 0x245648a888c9667 0x182a59ac64d0ded) (w 0x13ba59bc46f08da 0x10f42044b398ace 0x2bba59dc3e908ea 0x15c468845d0122))) (q (q (w 0x1aec4f18b3b02a2 0x178c2ef822507d2 0xf3457349e388ea 0x177c497845895df) (w 0x67c26b492f8bc6 0x14dc1ee8592967b 0x2d06006802e967f 0x1f5442389e310e1)) (q (w 0x2d0e58582c50b9a 0xcea5a2c0b104f5 0x2d261728b4782fe 0x185c5a5c94104f5) (w 0x94c57d4b4d815e 0xdfa129c5950b26 0x110c5894b4f886e 0x2d4e21b8b1296a3))))))))) (q (q (q (q (q (q (q (q (w 0xff21a4c34907ed 0x21ec4d58b37069a 0x8d40e843fd8c5e 0x1ec0eb422f845e) (w 0xd84215423580ee 0x9c43514b558872 0x2d66182882896af 0x74a5adc2e51699)) (q (w 0x2d7631081af006a 0x2a44d58627112a 0xd2c10483f90162 0x134c230889d069a) (w 0x22d432f890d0bbe 0x1bcc33986750a56 0x2c4c432819f111a 0x1f4c3cf87670886))) (q (q (w 0x1da43ea82e501f6 0x2d7e2e6880310e2 0xb8c29e8b151395 0x269423085e30bbe) (w 0x19d449f890d0d26 0x2d7c3f680af1466 0x17342e8880310d6 0x74258acb431616)) (q (w 0x2cdc1a44b438cb6 0x21ec31980091356 0x2cdc4d24b5f8c5e 0x26ac1a4860896c3) (w 0x2d8e17185e28693 0x2b40834b6588c2 0x204c2a9880e96cf 0x2dae2e6881696d3)))) (q (q (q (w 0xd2443d4b15962a 0x132427843498c5e 0x19d4325810296db 0x2dbe07481108207) (w 0x21ea5b8ca790981 0x4625b9c163091a 0x1a7a045c15d0116 0x2ca208cc7ad001a)) (q (w 0x244063415d87da 0x67c0e94b75828a 0x13141cc84c096ef 0x2dee0b8845c96f3) (w 0x2825becb7508b9 0xc2c4dd4b7f82e2 0xfc413885b49703 0x2e1605883f89707))) (q (q (w 0x2dec22b4b8788de 0x16ac5ba899a96f7 0x2e2e29c85949713 0x2c7a5c6c3c507c9) (w 0x10dc4404b8f85ca 0x2e462eb84569103 0x44a38ec4430e39 0x253a5c9c0e90876)) (q (w 0x1f457d4b9589fa 0x2e661d1845c972f 0x2e6e1f484750811 0x2e761f38431080d) (w 0x2e7e25e815b098d 0x1b7a5d0c5cd10e1 0x18843134ba38c32 0xa9433c8852974b))))) (q (q (q (q (w 0x1fb40bc83031726 0xce401981ab1052 0x1c6c4e5833f1656 0x25dc34981d703a2) (w 0x19cc336893f0cbe 0x96c172819f111a 0x2e9e401860110de 0x14dc29c860b16e5)) (q (w 0x12e45c9859910a6 0x20a43f68179030a 0x2cac19c80330466 0x74438d89cb067e) (w 0x2a2c32f869303ae 0x67c4468673127e 0x21bc172825b174e 0x1d9c58a8ba10c02))) (q (q (w 0x173440187d30f3e 0x2cae0d784de962b 0x2daa5c9c1870679 0x11a41fb4b15962a) (w 0xd3429b8b3c88d3 0x2e9e02186b4967b 0x2ea601480250835 0x165a5d5c19f0469)) (q (w 0x29d25d6c07d00f6 0x19cc45a8a75833e 0x2ec61128300975f 0x1b32045c64f0115) (w 0x40c39b464f8c9a 0x54009868911ea 0x63c10581f6802b 0x63e1a384068207)))) (q (q (q (w 0x7de00e8021081d 0x9ea105c5b115e9 0xac40f648f5814a 0x8cc14c4af58386) (w 0x58c43d4bb3852e 0x5b40794163877a 0x12a42be85f8976b 0xa43058162976f)) (q (w 0x2ee6156829e82c7 0x224259cc4c91671 0xc7c16c48918332 0x23c18e80f49777) (w 0x2ef615688e9053e 0xa5c5d9830f0c5d 0x2f0649e8706977f 0x63c2674bc39416))) (q (q (w 0x90c568418f8b5e 0x7d2568ca0d05be 0xb820c8c2310322 0x19ea118c2db0432) (w 0x2f1614b88a7914e 0xb6a5e3c4631349 0xebc02b4bc98606 0x178c2ef82f905f6)) (q (w 0x21aa5e5c9e308ea 0xbfc02b4bcd8b9e 0xd6443e4bcf85fa 0xf141b24bd186ae) (w 0x2f56281837e97a7 0x106c53dca7b09c5 0x2f66061828a97af 0x6842684bdb8572)))))) (q (q (q (q (q (w 0x178c07b889c97bb 0x5a40864bdf8eea 0x17dc125832902e6 0x6240864be19112) (w 0x1da45f08795094e 0x9a42e1843b0b9a 0x6c00e84b10e92 0x11e407b80570016)) (q (w 0xae45ef82ff05ee 0x2f8e0b5818897bf 0x2f8421d8795021a 0x170c00e801b0016) (w 0x5a42fb410d8bf6 0x2f962e8875c97c3 0x2aa60c380d91551 0x2aa45f3c4370db9))) (q (q (w 0xb8c2fd85c30016 0x1e343ba8749060a 0x18e45114aa98e8a 0x2fa606c82970d02) (w 0x2fae2d984331131 0xc0c2fa857b0a8d 0x130436f86190676 0xb8c026804f030e)) (q (w 0x120423185e30bbe 0x8ec0398beb0e9a 0x12844aa84ab0952 0x17ec025804f0016) (w 0x9ac3334bed8906 0x2bc182874117df 0x19343418101052e 0x5bc1944bf18016)))) (q (q (q (w 0x8ec165824b08b2 0x120c24288890bee 0x17ec2f185b30016 0x434554869c97e7) (w 0x12c005878d0502 0x2aa6221810e821b 0x1b325fac01d0036 0x3640c38a2317e2)) (q (w 0x1e545f18bf50d3a 0x2fcc08682cb0bee 0x1d34025800b0e8a 0x178c3a885b30d76) (w 0x9bc18046bb8bf6 0x178c35d826917e3 0x1aee026804b0bf6 0x1d225f9c3cd08b9))) (q (q (w 0x1da41378bf78b9a 0x2f8c22c4bf98d76 0x2fee2d9818902ca 0x1e5407c816d08b1) (w 0x8ec5fd8bf50b66 0x1ce4025800b0b96 0x2fe43a2848f150a 0x1aee35d87690ea2)) (q (w 0x224a5fac25b0cd5 0x1da25fcc34d0696 0x5bc22f4bfb8b9a 0x15bc5fec39100e6) (w 0x236c4c085f70ae2 0x2ff246dc5b3009e 0x17dc2b9857d0afe 0x120c24787690be6))))) (q (q (q (q (w 0x236a5fec5b3009e 0x144422f48db8bfe 0x1bc0b785e10b02 0x236c2d98329021a) (w 0x17ec2fb88890496 0x2ffe1e7845e91b7 0x236c193807310e6 0x1cd4026804b009e)) (q (w 0x17ec2fb824b0b66 0x2ffc03948739112 0x92c439832305ae 0x17ec44485f717fa) (w 0x123c24287690476 0x236e2d9800b0906 0x17842b785790a8d 0x13c19182cb00e6))) (q (q (w 0x17dc444824b009a 0x10f444c42cb8bf6 0x21cc5ffc48117fb 0xb2c2d9804b009e) (w 0xc9c08689f090e7 0x15cc2be856b00e6 0x17dc12582cb10e6 0x17ec026804f1112)) (q (w 0x12942e9823a8597 0x1a72439c7490016 0x1d143c68bdf17d2 0x21cc03984af064a) (w 0x236c026830302ee 0x1aec00582cb0bf6 0x15ec5f2478d8ea2 0x17d41ea874900e6)))) (q (q (q (w 0x1aec16585fb0f1a 0x1e342538bfe8f1b 0xb2c2d9804b009e 0x15cc2fa478d8d76) (w 0x27c62d98bfc90e7 0x22bc39c8be31551 0x1d143ca89f10e9a 0x1e34135826f0d3e)) (q (w 0x12c00e801b0596 0x2c46d86bb08c2 0x154c46b42cb8ea2 0x140c27e800f0d1e) (w 0x19ac22185bf0016 0x2f7c15d87450d3e 0x1e36026800b0566 0x9bc34f88af0e89))) (q (q (w 0x1d124f8c00b04d6 0x19aa5efc269150a 0x9d437f82b1033e 0x1a744f88bdf0d3e) (w 0x236c230800b0f1a 0x1d34027804b0902 0x1e364b584c084eb 0x13c1bd8b8d06fd)) (q (w 0x16e45c6c0210036 0x9d430085bb17bf 0x2f962e5823a84eb 0x1aec13a8be988ea) (w 0x1d4416587690016 0x2c5f486ba84eb 0x2fda5f4c2cb0ed2 0x236c221869d13e2))))))) (q (q (q (q (q (q (w 0x11845f4800b0e9a 0x1d4416587690d76 0x4440b381888597 0x28c439c89f1822a) (w 0x176c3a687750d3e 0x9d416585c30816 0x2c35d846111b6 0x12c010801d0036)) (q (w 0x1d2213ac7510b66 0x172c3b442cb8ba6 0x1340258bf08d77 0x1a5419c42818502) (w 0x236e0cf825b137a 0x2dba38dc25b0e35 0x135a5b7c01d0036 0x6d40e84b339666))) (q (q (w 0xacc3a2825b17d3 0x19dc13e80af0e72 0x9d45f5874d0cc6 0x2ffe12d81d097e3) (w 0x1d1433981b50cbe 0x1784171828104f2 0x2fc43758a630a56 0x19ac347800f033e)) (q (w 0x141c27e85030b86 0xa060058275086e 0x10ec5f8c2bb0b85 0x9d414088aa9803) (w 0x22ae0cf88fe8503 0x9bc0e881b50e89 0x2c5433986670cbe 0x1a3c0cf825b04fa)))) (q (q (q (w 0x9dc28384fd0cd6 0xa042fd8601001e 0x2fac3a680af0016 0xa043008b8d04ea) (w 0x62247fc275086e 0x6c08a811101ce 0x2f7c5f5c04b003a 0x180447f87390876)) (q (w 0x2e32140c2750502 0x17ca47fc5bf0c02 0x137c3b4854917da 0xa5433f88c112b6) (w 0xae434e8275036a 0x1d141358749060a 0x19ac47f85b904d2 0xa043a0800b056e))) (q (q (w 0x2f7c27e875897bf 0x222c3b04bdf91fe 0x9d447f85b917be 0x1da213ac275086e) (w 0x1dd4135810d17ee 0xa043a0826904ea 0x7400d89f0821b 0x2f840c442758096)) (q (w 0x5c416e428197c6 0x434357477582ee 0x2a0c13c410d8016 0x2f7e188829491ff) (w 0x199a5f0c2010a45 0x2fb6365830b04de 0x1652323c1a10c8d 0x10a25fbc255046e))))) (q (q (q (q (w 0x4ec1fc4c038872 0x4d41fc413b827e 0x4ee09d833b0272 0xe661cb839907ed) (w 0x4de19e81370671 0x2d224b1c55912c5 0xf2c0394b498612 0x301e06f8418980b)) (q (w 0xe0a604c35909b9 0xf9c44c43438686 0x1a2e306868a9133 0x11d4605c3e90819) (w 0x303e010801d181b 0xbb40b14c1197ca 0x106420d846d08de 0x269413d82971766))) (q (q (w 0x240c49f888f12ee 0x2bc08086450c86 0x3640c387330022 0x2afc2ef41638e8a) (w 0xb8403682050a26 0x199c1ea8af9095e 0xc0c18285f70bea 0x17ec34186d7052e)) (q (w 0x10643b486cd12f2 0x303c11d8485150a 0x104406c81630da2 0x434026804b0016) (w 0x2262026c1870e8a 0x113424041638866 0xb6c2fd85e30bee 0xc0c18886670ed2)))) (q (q (q (w 0x9ec14b82e305ca 0x1914321893f111e 0x434025804f0202 0x1d3405781870e8a) (w 0x2c02686dd02c6 0x1cc12282e09827 0x128425484ab15f2 0x1da42fd85f50bee)) (q (w 0xc0c18283110cce 0x1d14086804b0016 0x16fc28382bc982b 0x305e07d82770b86) (w 0x21ec262894d12c5 0x128c039822915f6 0x10ac21483d10906 0x118c59b823b07da))) (q (q (w 0x1ccc39680110016 0x63412a8348929b 0x9f414a8963067a 0x19c433e88fb0c32) (w 0x1b5c36986df155a 0x1d14399872d0022 0x10a41f6823a831b 0x63426084830912)) (q (w 0x33c06a80d1129a 0x3c05781871826 0xbb42fd87690c02 0x305460b8b4d05de) (w 0x13436e81630e9a 0x1b7421b87450016 0x288a026c00b009a 0x240c4d240d1890a)))))) (q (q (q (q (q (w 0x2c02686ae81ab 0x6362e7875c809b 0x3e23aec4ff0b89 0x2c088811502ce) (w 0x199a0b3c01d0036 0xc144dc494d85b6 0x2bee1778b449373 0x2d16100832105c1)) (q (w 0x2f92609c24b0661 0x25743474be587da 0x2f965f28428982f 0x2fac00782bb17e9) (w 0x1abc005843b12aa 0x2c33e86950672 0x306621d86ae97eb 0x2fd414b80cf021e))) (q (q (w 0x1d1400e801b0016 0x1aba5fac04d0e72 0x6240058bf5182a 0x10d444c4bf58096) (w 0x237456d8480886b 0x17ec44485f70bc6 0x2fd417187650876 0x10d40258735009e)) (q (w 0xb82027c04d0e72 0x2d140c644358402 0x2be408685d30cce 0x8ec25480730096) (w 0x13e005804f0942 0x1aba0c6c2ed04f5 0x180444547358016 0x23142a987611133)))) (q (q (q (w 0x132415d868f0cd6 0x1cd421d85b517d6 0x172411d86a107da 0x1ce4086800b0b96) (w 0x13c3b48311009a 0x2f8c5f2404f8e8a 0x12c00d801d021e 0x1ce402780e70016)) (q (w 0xb8c4a648c5809a 0x434005833b1372 0x17ec357494d8e8a 0x2be62fb800b15b7) (w 0x12c5f188c50ed2 0x6c00e810f02d2 0x13c026873901ce 0x13439c800b1832))) (q (q (w 0x1ce42218764809f 0x5944a648c5809a 0x5e40c48169129b 0x2fae17182da97cb) (w 0x2fd617689c504f1 0x43a106c20d0671 0x6c14b80cf17ca 0x13439c804b003a)) (q (w 0x17ec1404be58e8a 0x5cc31842818096 0x2c02780f90f2a 0x7400d8aa90e6a) (w 0x1cd4140804d0e72 0x18c6462810e8503 0x6c005818901f2 0x13439c804b003a))))) (q (q (q (q (w 0x5cc3184795809e 0x13439c801b003a 0x622318c79502d2 0x33c0878179129a) (w 0x19f431c86950832 0x12c00e801b0d02 0x1d14188804d0e72 0x1d441408769091e)) (q (w 0x18c64628631009e 0x21ec33586b9166d 0x1d941db84c10576 0x19c44bc8a790e9a) (w 0x8ec34a8699181e 0x17a42e5823717ca 0x1ccc39680110016 0x5e44e08167091e))) (q (q (w 0x18c414b80cf021e 0x1d4414087690622 0x6c00e8745009e 0x136462804d0e72) (w 0x134395861917c9 0x1da418888c50c62 0x2512026c7450502 0x239c36e404f8c02)) (q (w 0x1a740da80d90eb2 0xa3415b82b90cd6 0x43400e800b003e 0xa5c067804d0e82) (w 0x1abc3a282950356 0x185c34e41678016 0xa3414782b905c6 0x59c33e86950eca)))) (q (q (q (w 0x43400e800b003e 0x199a0b3c04d0e82 0x7c0b3830513d2 0x1d14086801d0016) (w 0x27a2026c04d0e82 0x76086801d003e 0xcfa0b3cb710d31 0x164626382818b22)) (q (w 0xce2318c10b0835 0x6f234cc2330456 0x3a416141bd8cae 0x134086829f054e) (w 0x1d160e482a68caf 0xa9a3cac3030c2d 0x2bc08048c58356 0x91c0e4494d830e))) (q (q (w 0x2f9630c86c09553 0xc7c2fc4c0f8672 0x306611e8262982b 0x6c00f84ff15e9) (w 0x434258401f809a 0x13421d8b6e8963 0x2dbe242841895eb 0x189260dc5fd0bed)) (q (w 0x170a60ec313062a 0x307e39a85fb087a 0x2c60f8c110ed1 0x40459a895c9823) (w 0x13f41aa80cf0d1e 0x10dc1bf83770852 0x12241ec823b07da 0x2c26084c70906)))))))) (q (q (q (q (q (q (q (w 0x305a59ac0210036 0x1714213835509ca 0x3c46084370016 0xc6c6024c178016) (w 0x199c150842f024e 0x1a5c0808b81019e 0x116422b8c170c92 0x1a7c05786010906)) (q (w 0x2bd434e81870962 0x8ec1f685b508c2 0x2c608874d08c6 0x1bba602c10d009a) (w 0x1a3c0cf895d1222 0x141c27e83550cd6 0xf6421b837f06ee 0x6c59a8c05098a))) (q (q (w 0x2bc300800f0042 0x30443a684b10d3e 0x2c57a869d030e 0x1d6400f873c966b) (w 0x6ac19e895b04b6 0x33c15082a30606 0x2a9452186190202 0x61c59a86d70dbe)) (q (w 0x43457a869d015e 0x1a7c0268c110e9a 0x2c300800f0962 0xbb412a83fc803f) (w 0xc0c30b833d12c6 0x40406780d70542 0x2ab455288fb0c32 0x4436b86d30dbe)))) (q (q (q (w 0x13408687330e5a 0x61c0578601001e 0x12c434f8a3108de 0x7c3a8848f0016) (w 0x2e5a57acc110e9a 0xcf459ac2ed04aa 0x61c39680110c2e 0x1d6427e8378980b)) (q (w 0x290c20a895b06aa 0x6ac602869512f2 0x35c15082a30606 0x434010801b019e) (w 0x123c258869f009a 0x28a2602c00b07b2 0x131460281010c9e 0x61c518846f15ea))) (q (q (w 0x3c258869f015e 0x30443a6800b0c02 0x7e00f8751091e 0x9d639c844304e9) (w 0x110c2e1401f803e 0x2f9a602c01f15eb 0x40432189771452 0x61c057800b019e)) (q (w 0x141c27e8aa897cf 0x1a745f382a10546 0x7c2e185c1180a 0x134608874d021a) (w 0x7e00584b10d3e 0xc0c18f8b5b0e91 0x1e742fb4be7809a 0xa842fd85c3086e))))) (q (q (q (q (w 0x1d3408680fb17ce 0x12c434f804d1822 0x9d400f87690016 0x1a7200fc00b0d5e) (w 0x2c06780e9129a 0xc6c0394275809a 0x17d2039c04d063a 0x14ac47f44b18492)) (q (w 0x301607882a691ff 0x43403680f10e89 0x2a640e44745809a 0x195e26c810d0cae) (w 0x1d340578beb04fd 0x195c15981630d3a 0x1340868277033e 0x195e005866b003e))) (q (q (w 0x58c34e8bc70e99 0x19d448687650566 0x13400e869f0cae 0x1d14096823b003e) (w 0x12e005804b09b2 0x134025831f0d75 0x17da025c00b0476 0x12c16546578606)) (q (w 0x1372025c00b0476 0x10a41aa829b1562 0xfb402684a1084e 0x7c33988c117f6) (w 0x1d244468765086e 0x1aee15686ae8597 0x19ac02582cb0e82 0xb2e005801f009a)))) (q (q (q (w 0x13418f84a115f1 0x24423a2c04b0596 0x231426f4749833e 0x19143778275118b) (w 0x58c3a680af0e92 0x19ac086869d0586 0x436005869f009a 0x576026843902b9)) (q (w 0x7c0ae801d0219 0x10ba0aec2cb0096 0x1cc14d8a9986ba 0xfb4026801f02ba) (w 0x1aba0aec2cb0096 0x134086829b8566 0x127c039800b003e 0x74165804b02ba))) (q (q (w 0x2b345ea40738596 0x1b5413a84370852 0x61c05787490c8a 0xacc0b1869d0e9a) (w 0x1d8400e869f0eca 0x8400d80730aa6 0x134005866b003e 0x1da4165804b07da)) (q (w 0x6740e8401d8e8a 0x126c20c404b84ae 0x2ff439a407381ae 0xde2086c00b0da2) (w 0xd541ec83770b7a 0x8400d8415098a 0x17ec567415d803e 0x574247876917ce)))))) (q (q (q (q (q (w 0x61c3a486c50daa 0xacc34f869d015e 0x19ac00f804d055a 0x743a8810d0016) (w 0x17e2086c00b0d5e 0x13743b4854917ce 0x5742098483091e 0x1b5437781870202)) (q (w 0x2bc3a486450d8a 0x1a7c00e87510cd6 0x1cd4159869d055a 0x58e005804d003e) (w 0x11840fb85bb0bbd 0x1b5c53184c10a56 0x19ac3628979127a 0x1a740c382ad0d3e))) (q (q (w 0x13400f87350566 0x8ec00e8751090a 0x4340b186d107d2 0x96c00741f78016) (w 0xdec32e850303a2 0x2c9c0ae843d0dae 0x34c06b835506ae 0x7dc24b8b6f082a)) (q (w 0x6c0088187090a 0x1d44399872d0042 0x67c159869d003a 0x13439a82ad0d3e) (w 0xfa411d866b003e 0x2c08681630da2 0x7624284148023 0x44086c2b10d5d)))) (q (q (q (w 0x46005804d003e 0x2c026810d003d 0x6ac5b6410d8e7a 0x165c0e886a10a92) (w 0x1d64005825b14ea 0x1d820aec19f0022 0xdfc1ec815d009e 0x1c1c32d80210036)) (q (w 0x9f433988b51222 0x3ec0e682c309fa 0x443ac801f04ee 0x6e057810d033e) (w 0x6c2dd89b10bbd 0x19cc45a89a508c2 0x3ec0e682c304fa 0x4340cf801f04ee))) (q (q (w 0x4340cf8907015e 0x10f4027401b815e 0x13e0b680f48043 0x8421e84fd1719) (w 0x1d64357800b0da2 0x46005801b0022 0x1aea00dc5fd0be9 0x13400887410016)) (q (w 0x29ac19c4011803e 0x2462010c25b1416 0xa6c39c410d8bfa 0x2c026801f0022) (w 0x13242bb8be08017 0x7e06c81008023 0x224a026c19904f9 0x13440aec19d032e))))) (q (q (q (q (w 0x10640ad810082c7 0x8bc26f415b81ae 0x83c30541f78366 0x95e593887b03a2) (w 0x9d620d83bd0831 0x5740b181f704ad 0xd341a5889084af 0xb0e24784bc8537)) (q (w 0xb2e24e83150bd1 0x9ac1dec5cd0ccd 0x123c54244138d46 0x127e1f283768937) (w 0x54c1a985e30b76 0xadc0d2828f018a 0xbfc018802b00d6 0x24941de46bb8016))) (q (q (w 0x104c35d828b028a 0x19c03486a30662 0xbfc29e853f0a82 0xbc4748a3d110a) (w 0x6921dec00b005a 0x104e145828f056e 0x9ac35dc5d30ccd 0x22740a9823b0826)) (q (w 0x15041de85fb0bc6 0x2c51e888505fe 0x154c3b8868e877b 0x15cc27b472d8a92) (w 0xef435747338992 0x1cd62e786a0877b 0x1cb239cc1490259 0x100c1bb472d8016)))) (q (q (q (w 0x100e0a98481080a 0x279c39ec5cb0d45 0x1aea3a0c4750476 0x8ec51e81e105f2) (w 0x1d063a0800b08ea 0x4aa3a2c31117d9 0x1164168874d828e 0x180435747518b66)) (q (w 0x2bca3a0c7410bbe 0x180c25a87598866 0x2c2d9806700d6 0x1d442ef874115b6) (w 0x1d4600580670bca 0x1cf23b0c21f04c5 0x1d4411d86af0bf6 0x17ec351473d8bbe))) (q (q (w 0x2e4c17187450bc2 0x130436f8619067e 0x96c087869d030e 0x10f41be85070cd6) (w 0xc401584850806 0x8ec230800f005a 0x1ac3a083e508ea 0x11fc033847d0312)) (q (w 0x1d62201c00b0e7a 0x1b7239ec00b0b66 0x100e357873d0806 0x11fc56a87350475) (w 0x28f42eb85dd08ea 0x31a39ac00b0806 0x101c206843f0506 0x16cc2a389fb06a2))))))) (q (q (q (q (q (w 0x24f42674283844a 0x1ac2cf83e48e7b 0x2e4a2cfc00b0806 0x1a8c335825b0e8a) (w 0x186435785fb0a0e 0x167400784cf0dd6 0x1a742f1859f06fa 0xc401580c102a2)) (q (w 0xebc1a384090a56 0x100c2d98735080e 0x2fbc063459d8016 0x62435181130b9a) (w 0xb401585fb0b72 0xdf4357800b00ce 0x221414185e30b3e 0x101c1d7859d1276))) (q (q (w 0xc40158a3d0812 0x2c39a84030b66 0xa0c21e86ae8507 0x100e5b1827a8507) (w 0x41c5b0861f006d 0x16760578187031a 0x226a2cfc0750e62 0x2c44247358016)) (q (w 0x15e00580568e83 0x22723a2c00b11b1 0x2c49d47518016 0x1d9600589988eb3) (w 0x7823b4c00b1359 0x2c57941e18016 0x1dc60058770910b 0xba018c00b0061)))) (q (q (q (w 0x2c035402f8016 0xb6005802c80d7 0x1e82033c00b00cd 0x2c03447a18016) (w 0x22460058b4080d3 0x2b52449c00b125d 0x2c5e7489b8016 0x2e0058bca913b)) (q (w 0x201a312c2590c49 0x203c4028813161e 0x152c40848d98fde 0x24660a880c69223) (w 0xa7c151817301e9 0x11bc260492f8b66 0x11b4161493b830a 0x3434e499987ba))) (q (q (w 0x26c3ce469d8f4a 0x25ae4b583f8935b 0x266a4d8c0b11276 0x13ba535c3e917e6) (w 0x5c26b4ab18062 0x5d40794acd8032 0x1b2a567ca7711e6 0x13c256ac7b1001a)) (q (w 0xbfc2f14adb8382 0xbec3ac4af38e82 0x4b257cc5e30bbe 0x55402b41438286) (w 0x10cc2034b278762 0xae401d4b4187ce 0x9cc3654b61856e 0x183e307870296c7))))) (q (q (q (q (w 0xbd617982f500ad 0xa82381c26b0512 0x2a42554c2a31552 0xac42e04a9185ee) (w 0x22325c6c50516db 0x10224cfc19f133e 0x172c3e04bcb8186 0x10541a98ab2979f)) (q (w 0x23c07c4ab38092 0x17925eac1150226 0x1845ea4be185a6 0x3e25eac08100fe) (w 0x29742a34be78136 0xb8c02485e30bca 0x2fae02384c90c46 0x19408c88db0c29))) (q (q (w 0x14ac171806300c2 0x151c28785f50606 0x11c2c480490b7e 0x185607b85e30bbe) (w 0x17d430a82ad13ed 0x178c2ef85470a1e 0x18c03080470092 0x18562c485c301ee)) (q (w 0x1ec450586ed1491 0x1f1415b82ad0f52 0x16fc30a8a089493 0x177c29e89ae8c2b) (w 0x282630a87d501ee 0xd54531891b12b9 0xd4c28383770f52 0x1f14042807f07e6)))) (q (q (q (w 0x151c2648a490232 0x1f5455080470092 0x3dc2ef852b0c2a 0x16fc2e18a090f9a) (w 0x2fb6032806300c2 0x141c33b8a3b0f51 0x10240c780a30dd6 0x292408c8bed0f72)) (q (w 0xb8c29585470992 0x1f3455085e30bbe 0x11c03280491412 0x3dc2d7806300c2) (w 0x18543ea85c30b7e 0x1856094845c831f 0x1f040948aa308b9 0x1942f485cb0606))) (q (q (w 0x16c42d7806300c2 0x25c51e4a09947a 0x10a424487c108b2 0x194241848f0f7a) (w 0x28ee2d7806300c2 0x1f242e68a090f69 0x2a6a504caa10b92 0xdfc1bb84e506aa)) (w 0x2822272c08500fe 0x28ec27288c10e4e 0x9cb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696116740),(5,9445854482457324724368),(6,927837191354343568),(7,16107323504),(8,1062978720179380399),(10,10200981509),(13,140203907727550),(14,188022595969094),(15,10330568524683647590420),(16,911220592425490498433657045033),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(26,17716936713),(27,17717067785),(29,92369178460297),(33,15089778950057228369924),(34,1148554810352165079),(37,162730741145638),(38,169328347734036),(39,963855542610223250),(43,112161730035856),(47,14942214005766452543494),(51,1302674),(52,1433746),(53,1695890),(57,1540281106178498585),(69,1751949734949642263),(70,1878015339741216787),(78,128658296758419),(79,2089281327771555914135819929124868),(85,1261037034668236822),(89,10182981046451145187346),(99,810733705035423890),(100,954848893111279762),(101,954862087519248530),(102,954862087519273109),(104,1540281106178695193),(106,1878051627853062169),(112,10256632915856673923090),(121,819742003801809042),(122,963857191877664914),(123,16711917713),(124,963870386419851410),(126,9408681751339450286230),(129,1342130966160039973),(133,2810167),(134,140203907670206),(140,927840490963058740),(155,175926021586973),(157,1531399800871174173),(160,129660688624812113319378964),(161,981873240057274514),(173,12618834002143833432084),(174,1541626550355567458638367574507524),(177,59152836500852785484785768382091804676),(179,176477925244960),(196,10805821596),(197,10805821592),(198,169328347815956),(199,1153058409039986833),(200,1342104577746755623),(201,1878024136908111907),(210,11544101029),(211,12080971941),(212,12080996517),(222,14462490573459618586658),(227,100067236446375),(228,126455515512999),(229,126456052433063),(239,7969930296329575407781),(240,121510330466448),(251,13209201878893743906852),(261,8781708636061336756398),(262,1441185969645920293),(266,16107577515),(279,1333126515751460900),(280,855786745484386458),(282,162730472669201),(283,170431751839791),(284,128452426897000134244384806),(285,14630928474),(297,500914421684394344904658361086213282119684),(299,267919925828286292564210884132610034374600720658776068),(304,97318457409704),(305,131953275027628),(306,131953275027624),(307,131953275011240),(314,188022327468054),(320,11806425173860825923616),(321,14295654546),(333,1724175668055445663579429754945540),(353,1585336893997506640),(357,1720444884026581023),(360,8191345281054270775475),(378,918838240383246480),(405,139650796044470),(406,1121514519010992287),(417,12175256455500821782597),(418,1914070528260866115),(420,31057935743269785079670584613980085083178251894788),(423,1459212463857246274),(425,14228750533),(429,1468229558850871362),(434,126458200178887),(460,186922681638989),(475,1585455091161882656),(478,130307899957394),(480,1612476689999913039),(495,1513271052884099148),(498,131955422773452),(510,462798143642073377909074563627525817286660),(511,128657424294033),(513,1387249437482852372),(521,9187325324955051458708),(526,12617996332615760011289),(529,140753327759565),(538,8670825501388973662362),(548,65289927187904618030112904),(564,1531273906789916740),(587,1540287703517159503),(589,69824827285529),(591,72543519098171279722184840),(598,139652943790294),(600,1153061705091506343),(626,68614657803407919250661489),(637,1085498367583994022),(652,71637525772793750729613466),(665,195720251088973),(669,277331515939561721611654660100),(694,77380144830941916288123055),(707,50583239688228),(712,106397278551261228938264608),(718,6896781920933711296620748312018948),(719,841892324332998663333975752729),(723,3023169),(725,1121517267924459668),(739,140754199847065),(746,1769983929903431738),(770,128657424261157),(771,1121524964639514644),(772,14499438098204019703812),(773,14499483139698522718212),(774,14794631044877875544068),(775,13540261456164526620678),(776,227053312335894),(777,231457197359157),(778,8117553796212875288723),(779,175926021685273),(780,3547457),(781,1612350796187099206),(784,3252489),(785,1810577),(786,18776927656592718544963001768453652484),(787,14610163604140780027908),(788,1932084926770348099),(789,14942204997467551956996),(790,1896056129751384131),(791,14351918195407746891782),(792,170979897163798),(793,14610172612439680614406),(794,1819523525804507194),(795,3219773),(796,3514711),(797,3219733),(798,3186967),(800,3252503),(803,20669964333),(805,3514649),(806,3547417),(807,2810137),(809,3186987),(810,3219755),(811,140754602934335),(814,3449129),(815,3481897),(817,3547433),(818,3219787),(819,12483444794),(821,11275485224),(823,633902372935392136912942972964),(824,3449141),(827,3547445),(828,188026622558295),(830,3449143),(833,3547447),(834,3383611),(836,188421),(837,11695578040494670872580),(839,15436234854),(844,175925887361063),(845,128658297209010),(846,927837191354384408),(847,12080791604),(848,15704670314),(849,17046847614),(851,3219781),(854,3187019),(855,2031762),(860,169328347815977),(861,12483444827),(863,1085497815008977040),(865,3468379733113864380441),(867,231453506592790),(869,12215009334),(872,14228275284),(877,119861331796058),(878,14362493014),(881,196266852524068),(882,1607807609510068232),(883,8191322758108935610527),(886,3023207),(888,1117005968963780752),(889,59377654865961),(892,3416427),(895,414377898519330841),(896,34156139324222143325405216),(897,7527113856371033145488),(901,3023201),(902,195720317870121),(905,6937317024745032777343607339614249),(906,279256165937184806),(907,3800299527601094262825),(908,1071985919098699949),(909,11806425146921314607145),(910,136904701313177),(911,136904701550776),(912,1153061706769293471),(913,756684459239505973),(918,1017893788658311279),(919,828761849185239188),(921,1148547113099509926),(922,1067482316988178576),(924,995415375020777618),(926,27985281092),(928,130307899752592),(930,1067464723593920656),(932,229251731496980),(934,851282594758877330),(936,121510733119632),(938,9187311813598091051032),(940,132507057225872),(942,1121523315305283753),(944,131954080358574),(946,1153054010053722256),(948,64079857656643871470452882),(950,154485410668564),(952,130857387704466),(954,1004406083547381919),(956,923340188796805266),(958,7932955736791659724947),(960,124259109609619),(962,972894631594852509),(964,8043600154838470156311),(966,187473041522720),(968,6936804533563573993620),(970,175934678728729),(972,423386197419933718),(974,1004420374849577106),(976,139652943757458),(992,981897980142665818),(1081,1153061708111863998),(1082,7969952822025031950489),(1083,8560329690579088072873),(1084,7969961829224420925593),(1085,14462598659850004201478),(1086,1582191371073917402547305542893572),(1087,2089303614319446410256819423412228),(1088,1121523315708190930),(1089,9408897944465281007823),(1090,118761685926034),(1091,140204444598462),(1092,140204444598494),(1093,140754200436951),(1094,169328750534697),(1095,3383607),(1096,927837191958413456),(1097,9445732885817544294544),(1098,14351864145614343290884),(1099,1612350796187099174),(1100,16712081623),(1101,1153050709840855184),(1102,112162871091344),(1103,14698569873),(1104,2810197),(1105,1531274456545533971),(1106,129208120131762),(1107,170978085085204),(1108,9408915967110395953323),(1109,37386952450068),(1110,1071986469458731210),(1111,28413151353713248679927833),(1112,1396172513494884393),(1113,1396163717401862169),(1114,3481957),(1115,8191345281055680061587),(1116,544759813722670512407171031194),(1117,124259109585043),(1118,1148548761293119647),(1119,186926976696405),(1120,3481959),(1121,2941239),(1122,108205871442513919176720487),(1123,1144036915261587631),(1124,140203907727582),(1125,140203907596495),(1126,23892369444),(1127,7010609527555657932954),(1128,17181548747),(1129,1121513414934822936),(1130,1616818657256849444),(1131,4169459613245909671977),(1132,594280738954618922648581144628),(1133,4169450583507002105897),(1134,1076469725167599760),(1135,9408915964909761839248),(1136,1121518367436087446),(1137,3383655),(1138,2941237),(1139,1121523315238027414),(1140,1121496924677259414),(1141,1121528814071652497),(1142,118211795796118),(1143,1044962122311327910),(1144,1724930340168327193),(1145,127008023158934),(1146,1387141674135920659),(1147,12282388625),(1148,9408825884121859932310),(1149,3383679),(1150,2924853),(1151,1387249430033768484),(1152,1121523865061073065),(1153,3416405),(1154,414377898989232148),(1155,187470289600532),(1156,2924885),(1157,59379332710420),(1158,3514709),(1159,824258248953872534),(1160,8633886936558853742644),(1161,1044962122310926447),(1162,170978017976361),(1163,22817710085),(1164,851279295821291666),(1165,2941285),(1166,1058466323385409690),(1167,1121500773102297238),(1168,128657491050555),(1169,233653603721254),(1170,104466155479194),(1171,170435509993527),(1172,1144036913717887150),(1173,136903694655657),(1174,2629929),(1175,64685316704144714168991890),(1176,2629943),(1177,990910679573217485),(1178,1153061708514156719),(1179,2548009),(1180,163281637924902),(1181,193520355418141),(1182,3416421),(1183,3416373),(1184,2629941),(1185,1153058408301519029),(1186,1153058409979633880),(1187,927846537807249552),(1188,2531609),(1189,270245116848054277),(1190,1261054628464893974),(1191,1071984270166999255),(1192,1153061707843354831),(1193,1153061707843297487),(1194,140204444623063),(1195,1148521271623344282),(1196,8781695141208057634985),(1197,1612358493171146790),(1198,1612358493171146822),(1199,2916357),(1200,204805),(1201,1720444884227842110),(1202,8080529691030267969683),(1203,1153058409375244441),(1204,1121523865061089461),(1205,194069977014292),(1206,153933305774088),(1207,8191340772507713495187),(1208,71939794188723605458084010),(1209,696325),(1210,6973698021711395790996),(1211,3383639),(1212,3449175),(1213,2924855),(1214,1607818055877165076),(1215,2531625),(1216,1148554810352296158),(1217,1121523864993988761),(1218,227062506569815),(1219,1071984270166999247),(1220,136904768422041),(1221,8634076146023964197018),(1222,1153058408301502617),(1223,67103463630901187827941534),(1224,1153058409979224233),(1225,14832795845),(1226,140752119775435),(1227,70126220762173494508462216),(1228,12987079847172446527565),(1229,999920078253891738),(1230,14228742341),(1231,59377587757097),(1232,1387155418501259289),(1233,195720318197837),(1234,1531274456545533977),(1235,70730351788228314702274719),(1236,170428262178854),(1237,14315015698961427202052),(1238,1004420378809008279),(1239,15704662143),(1240,423388948212391965),(1241,1950085029682249736),(1242,1148554810352271576),(1243,153933305790472),(1244,1441184320042999840),(1245,1441185969578876953),(1246,28253716516),(1247,175925551824927),(1248,170430141227039),(1249,1612345296145539113),(1250,175924880646176),(1251,1085496168627888273),(1252,1582216129875072058551673668288516),(1253,175925887369241),(1254,140204444582108),(1255,1044949475913695303),(1256,1144036913717919918),(1257,140203907711196),(1258,2547993),(1259,1148554810352263313),(1260,112712626946228),(1261,2287643980713353723912),(1262,136905372786872),(1263,170428262178838),(1264,1396163717200535577),(1265,9445854482457324634256),(1266,1121499673590669476),(1267,140203907711164),(1268,842272648067317908),(1269,70730351788226115544768659),(1270,17047568529),(1271,486439342995439636),(1272,7969822187946138304648),(1273,1585318751249883161),(1274,1153058409375244457),(1275,7047507516554327998622),(1276,14563811352),(1277,131957302050973),(1278,9187302805307043135638),(1279,8080624266071344644251),(1280,2810165),(1281,1121523313090568337),(1282,8523251547150365376681),(1283,1585317652476911696),(1284,115460791585878191459147870),(1285,1657386792662171689),(1286,855787295844245658),(1287,1044961571750183057),(1288,140203907702929),(1289,9777125665127778091014),(1290,9408961004756809900177),(1291,28412966877251568434323481),(1292,227055460081686),(1293,1860038328989442073),(1294,1535779155818766361),(1295,954879131560091793),(1296,963886328935800977),(1297,1540282755446136857),(1298,414377898989232153),(1299,1121498024188715062),(1300,188025011888150),(1301,1544782504903761945),(1302,193520355475481),(1303,414377898519240726),(1304,423388948212391961),(1305,169328347783188),(1306,195717633581097),(1307,423388948346626073),(1308,119860995547220),(1309,8375812720139145568351),(1310,1196177),(1311,3468402264857574424644),(1312,1612349146650828835),(1313,3449191),(1314,9445818412972603465831),(1315,1612349146650828841),(1317,1387155418031357977),(1318,124259512541362),(1319,136904768676024),(1320,136904701567121),(1321,3449189),(1322,1148548761561784510),(1323,1121528814340202641),(1324,12483436671),(1325,855787295843999891),(1326,17248952465),(1327,3984960624771434192937),(1328,1153058408234393753),(1329,195720317935657),(1330,15385557452105359728676),(1331,7859159751647963676819),(1332,140754602672239),(1333,990912328840634522),(1334,1044961571884417169),(1335,111230621285991657998114864),(1336,12550824081),(1337,136903694680233),(1338,1603343596931948585),(1339,127008492937429),(1340,3514721),(1341,188573156950054),(1342,495452590168531014),(1343,140203907670238),(1344,51509674140279809521464314398301536260),(1345,17181802557),(1346,572008835561480217),(1347,1603410124768157809),(1348,999917878962200774),(1349,3481969),(1350,1724940787072499760),(1351,1080943633685667943),(1352,104466155479210),(1353,75263602201308092527869992),(1354,124258908332215),(1355,1153058408234418345),(1356,999917328870793366),(1358,1153061708111864030),(1359,837767947586076827),(1361,71032767638504118662086810),(1362,3449113),(1363,71032767724088456044175514),(1364,8486331036855090610326),(1365,22885007428),(1366,3449173),(1367,855786745819873430),(1368,1071984270166999186),(1369,12618545840494809432151),(1370,1657386792527724585),(1371,1657454962584191017),(1372,9187564042675753230481),(1373,7010609527555859259557),(1374,7822104082230603603991),(1375,193528878317600),(1376,1121489226686472342),(1377,1044962122310475847),(1378,6789163015433339715732),(1379,140754199969961),(1380,169334790389813),(1381,8670825501939333480623),(1382,23891640325),(1383,8523364153083900919954),(1384,71637488735172821102510234),(1385,8670825501939333480621),(1386,927841590474686518),(1387,8228103644170304241823),(1388,8154316667875466035357),(1389,8781695141208057569449),(1390,1071985919434211494),(1391,1062978720179642575),(1392,8670969634721743126735),(1393,8523251548799699968169),(1394,8633891473697612832933),(1395,128656686538949),(1396,12081004709),(1397,9372026984762097524950),(1398,108208232837426736717086790),(1399,128657827389637),(1400,126458804224199),(1401,9445800448058358931600),(1402,140754199969945),(1403,8781708649257959547066),(1404,1153054010523476112),(1405,169330495365149),(1406,1044957723593662600),(1407,8781713157803979694253),(1408,139652608213087),(1409,14631256191),(1410,981902378591313972),(1411,22817710157),(1412,17181671533),(1413,17047437371),(1414,1153058409375260825),(1415,4169428064409286533161),(1416,23623090193),(1417,140754200355032),(1418,139650057699387),(1419,1153058408301519001),(1420,1153058408100192409),(1421,973055027054585144357029019652),(1422,1396185707433091094),(1423,1441214007326769193),(1424,995415378645057725),(1425,1441214007192395801),(1426,7932955736791659724953),(1427,1067474620406661264),(1428,8191327264458147291289),(1429,1612349146650714147),(1430,15385557452105359728681),(1431,4665206772184756009858194104090628),(1432,1153058409375523029),(1433,486426146708422676),(1434,2292112849937077314198357474852868),(1435,14499559723433250127876),(1436,1085496718383702214),(1437,136903896244372),(1438,13134590733973505613865),(1439,202317723713613),(1440,1121517267924459716),(1441,1873523836016967716),(1442,9408897926320587399322),(1443,175926021685279),(1444,175925820301343),(1445,176475643224084),(1446,382840057213919257),(1447,9187523502032366895240),(1448,140754200354969),(1449,140754200355031),(1450,1040449725516685462),(1451,139650259116158),(1452,1144014369366466619),(1453,382840057146810393),(1454,119996808533136885667880984),(1455,3791242392715865111832347824879312316426928132),(1456,1121498024188706953),(1457,102816552476726),(1458,17180631101),(1459,10330559504839807803400),(1460,8855473082259450224692),(1461,139650056806452),(1462,1153058409375260841),(1463,188022595969046),(1464,235851553144864),(1465,118478235595455469220659206),(1466,98966449619093),(1467,1333094629511577608),(1468,193520355352608),(1469,990912328639266975),(1470,66499000698575873895497877),(1471,67405362877754689415446675),(1472,1441221703706779673),(1473,124259512279187),(1474,1531274456545533981),(1475,186922681409565),(1476,616561243064661787781352554648),(1477,1657386792661680173),(1478,1153058409979240617),(1479,11806425148020826218537),(1480,9482693929058885583050),(1481,175926021586969),(1482,1121527164602958039),(1483,279798931323641768027426439172),(1484,8117553796213076697242),(1485,120411020501140),(1486,120960709206212),(1487,193520221159455),(1488,17047683131),(1489,2892097),(1490,9777116656828877504516),(1491,12433447803443052937220),(1492,22951944199),(1493,162731278016529),(1494,202317723713553),(1495,1391674414445535273),(1496,1067457028019355804),(1497,170427993677846),(1498,819740354534367378),(1499,1148544913002586302),(1500,9187334333254019203238),(1501,9408686257138436554922),(1502,5050849886170114468884814239039637),(1503,117579473290159396143366150),(1504,3023205),(1505,1607847196761096233),(1506,2287666511357753344020),(1507,1531273906789720089),(1508,846779546229489727),(1509,8117540287063797440665),(1510,139653681234011),(1511,981897980142665855),(1512,17115575191167699038926681480905146372),(1513,126458200203463),(1514,7969957311330068406417),(1515,463918595072901142),(1516,7859159753297432559769),(1517,9187437918794227794073),(1518,195720317935661),(1519,170432825581606),(1520,1062970470889250971),(1521,14966595740),(1522,2793793),(1523,963886330949124247),(1524,10920936392637465042980),(1525,127008827908157),(1528,1153058408301404313),(1530,1441321209106374688),(1531,13578199816264370020399),(1532,1724175665335251888982071854546948),(1535,1333127614860410916),(1536,1153058408234295449),(1537,999917328870350998),(1538,7932955736241568268447),(1539,1540282755446136863),(1540,1612349146651091023),(1541,990912328840544404),(1542,120410819035284),(1543,187470893776944),(1545,1144045709810909342),(1546,1148548761762881719),(1548,131954214576300),(1549,140203907596478),(1550,2576059161281805723769204740505604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108727,get4 s2108727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc27285fb0fa9 0x1241f98353031e 0x139430087cc89cb 0x12cc21444e5831e) (w 0x2a6e300818e9493 0x25740cf83551525 0x1c945298a4309a6 0x17ec3ea8a3b1412)) (q (w 0x1f1451e80bd0232 0x1fc031806100ca 0x10241a3818f010a 0x1ee42038a9b0f9a) (w 0x63e2d780f709ca 0x1ea453a819f12f9 0x2ba42758beb03d6 0x1f2405e837d0232))) (q (q (w 0x63c2648a3d09fa 0x10240518a9b0f9a 0x11c03284e50f72 0x20c03f806300c2) (w 0x63e07b85af010a 0x27b4272c5471399 0xb8c13f44eb8992 0x21c2db829b0bc6)) (q (w 0x181c2648a3d141e 0x2694057846f07f6 0x1ee421b84430f4a 0x1bac4868677087a) (w 0x1dac03a87310dd2 0x298a4bec18f01ee 0x141c2db87a91612 0x63c07b843d141e)))) (q (q (q (w 0x2a1c264843712fa 0x63a4bec18f12fa 0x12427549ed886e 0x13ae2c480f7008e) (w 0xd5421e835306f1 0x28243928a4312ba 0x16dc2fd87d5091e 0x3dc042807f0092)) (q (w 0x1ef427587c5031e 0xbdc52c4a0993da 0x1eb407b8a090bc6 0x141c5544a3b92fa) (w 0x170422e8097147b 0x17d419482ad095e 0xef451d87d51112 0x151c28a850f05ee))) (q (q (w 0x12450485df0bc6 0x18c030804700ca 0x162407b85b10b5e 0x13ac4f6897d0f5a) (w 0x132427c89c689d7 0x283a287c4eb0f9a 0x63c21b897d8a06 0x10f428784eb0f9a)) (q (w 0x2e9c1ef418f831e 0x4a416f4135826a 0xa9c0ee82a089d7 0x63e0c787d083bb) (w 0x1302107c20f0671 0x23c3b4417d82fa 0xa04262428d851a 0x1da612d833e8a1f))))) (q (q (q (q (w 0x22ca4e3ca6f0671 0xfc445b49ed8622 0x35c24e8418916f 0x28264748330893b) (w 0x7a2312c2550c49 0x2f520f4c4ff0396 0x1e92507c2bb0886 0x1ef42478a0f150a)) (q (w 0x29c42da4a0f8f62 0x172c3da87c107da 0x18c03080650b9a 0x1f445078a3b831e) (w 0x296629e85de941f 0x154c3e68a5d1489 0x71c27e84f094bb 0x16d2537c18f00c6))) (q (q (w 0x283c5374a71913e 0x29743e285490fa2 0x1f343008a4494bb 0x18dc43d4a458aa6) (w 0x6740cf81b105e2 0x23ec2688bdf12c6 0x1c142e68a530cfa 0x179429585950e12)) (q (w 0xcf419c817f05c6 0xc443b58075026e 0x96c52e86230f62 0x1ef20ceca0f0f52) (w 0x23ec2f4848f14a2 0x1ec4188819d0d22 0x159c4d7419d94ba 0x6743e6456794ae)))) (q (q (q (w 0x1a0c5ef419d8ace 0x18de0da84df0dee 0x1f424d7c5391355 0x297431b87c5033a) (w 0x6763d88a0f0f52 0x1f043de826f1499 0x17342e5848f0f6a 0x18c03080650bd2)) (q (w 0x2c543da4a0f831e 0x1f3252bc26f04d2 0x1794300852b1416 0x2c7c3e64a5d8bc6) (w 0x188c52e82e30ace 0x1cac30c87271516 0x159e0ce8a0f0fa2 0x159c3d48a030fa1))) (q (q (w 0x9a45dc4567833a 0x11b412b859e8e4f 0x1e94518849d01a6 0x2acc47484430232) (w 0xfcc51480cf1276 0x18c030873100ca 0x123c0ce876b00ea 0x67c5c988d28b3f)) (q (w 0xd1c3d484d304b6 0x1f3453683770a0e 0x167c3dc8ab9087a 0x1ef43e2808500fe) (w 0xd541ac83570356 0x29e430c84dd09be 0x197433889791486 0x1cac5298aad154a)))))) (q (q (q (q (q (w 0x123c2f487250e52 0x1f143e88a3b0f7a 0x227c3e045678ace 0x18c03080650b96) (w 0x674137818f0b6a 0x159e2b3830b0f6a 0x2a3a2cfc61f0069 0x159a394c7c51572)) (q (w 0x1c7244fc7d1148a 0x227c3e288d38566 0x1f0244fc19d0fa2 0x1b5c260846314e2) (w 0x13bc1aa841512f2 0x18c030806509fa 0x1f32507c48f031e 0x283c3e2855312fa))) (q (q (w 0x1f442a485e714ae 0x61c208819d0ace 0x227e3dc889f0f4a 0x280c4beca450f89) (w 0x6742b387d1113e 0x13f445d8ab0913f 0x1ca45018a57031e 0x15240ce85e7113e)) (q (w 0x67620887d10ace 0x159c2a4818f1729 0x25f43e8819d0f7a 0x16d20cec7d10ace) (w 0x15ac27d456784d2 0x1ca62fd85be89f7 0x22ee21e889f89fa 0x13924bec19d0faa)))) (q (q (q (w 0x12427e84f10ae6 0x1f5427d8623008e 0x1652272c18f033a 0x13943e844fb8a5a) (w 0x106c3de4a0f8356 0x222251dc35506c2 0x183c2b24a458906 0x183e25785f28acb)) (q (w 0x14b43e485731429 0x1f260ce87d50a56 0xdfa4bec97d0fa1 0x12427e860706a6) (w 0x1f44024c08500fe 0x181e4be87b9015e 0x19b44bb8a450829 0x1ee40cf80af04fa))) (q (q (w 0xd5452887bd12fa 0x63c3e884fd09de 0x6743ea86070ae6 0xa640858a3a942b) (w 0x280c51dc7b101b2 0x13bc50a87a9148b 0x1f4452884fd0f7a 0x1f540c786070ae6)) (q (w 0x2912303ca0f033a 0x285652887bd141e 0x1f5415685fb0b81 0x13bc51d84fd033a) (w 0x181c3d68a0f031e 0x28ee52887bd09fa 0x139603181c709c9 0x291613482ad0e5d))))) (q (q (q (q (w 0x28c30387ad09ca 0x1f5451d85730092 0x1352024c97d033a 0x3641a3829912f6) (w 0x28543d8860506f2 0x1fc0248a031256 0x181c3d68a0f010a 0x1f2452887bd09fa)) (q (w 0x28ec2b989d70f9a 0x1263e8819d0faa 0x170451e84211441 0x9a415689430b6a) (w 0x21602480fb031e 0x1ef43d482b7152d 0x19f454588b31416 0xcec2a486950d2e))) (q (q (w 0x1ec44fb83050bea 0x18417b87b5010a 0x178c171852b00c6 0x1f5431185fb0bbe) (w 0x72a042c187033a 0x7aa210c04900c6 0x1356041807f0a0e 0x2b1c26a82b10841)) (q (w 0x298c26887a9032a 0x18c03080650232 0x17ec2ef80850a56 0x6743ea86230fa2) (w 0x135628189b48843 0x6743ea8a1111d6 0x108621087cd0fa2 0x1f42272c26b0b69)))) (q (q (q (w 0x18160ce87d50bf6 0x16ac3de8bd10839 0x9ec05180af0f72 0x2b1c15887b1061e) (w 0x1dac03a87310332 0x1b844bb80490f8a 0x1bac33b88f50c0a 0x9e40cf87a90842)) (q (w 0x18c03080650232 0x120c19f822d0cee 0xb8c19d83030bee 0x18640c386230bc6) (w 0x1f5421087d10dd6 0x1702024c605033a 0x1ed42cd8305144e 0x12404282f70f9a))) (q (q (w 0x61c19d83030bea 0x1f442ef85e305c6 0x181421086eb0c32 0x1260ce87d50c46) (w 0x5fc03ac30f0675 0x8b63158634810b 0x23e220ec90307ed 0x30c147442187da)) (q (w 0x188e21f84088c0f 0x1792178c68b05e1 0x7a40f8463585ee 0x20c03f80630576) (w 0x1c8c3e880490f4a 0x46447b804715d2 0x14ac032806300c2 0x17ec2f182e30bbe))))))) (q (q (q (q (q (q (w 0x1f4407b819d0faa 0x20e02489f8808f 0x1e9404185fb1319 0x6743ea87d10092) (w 0x18142ef4047808e 0x20e3e880f70a56 0x1e940f4c4431319 0x1e92302c7d10092)) (q (w 0x1a2e3e880490b8e 0x26f434a87090041 0x20c34587a9033e 0x1f5407b85e305c6) (w 0x181408c87d1033a 0x19403180610f9a 0xfa42cd860e8043 0x1941ff8a1f0b7e))) (q (q (w 0x11c0c785b500c2 0x255450880f70bbe 0x1f440ce87d50042 0x2c5c5f3810e80c7) (w 0x1fc030806311d6 0x16d402487a50102 0x25545088047031e 0x1f440ce87d50042)) (q (w 0x11c475898c808f 0x1243d280211422 0x17ec0ce87d50fa2 0x860ce87d50fa2) (w 0x2382023c1ab1225 0x2aa2024c5ab011e 0xa7a030c269051a 0x16d2031c26f063e)))) (q (q (q (w 0x5fc4e4406587ce 0x20632686c080ff 0x1a4c4e540838202 0x251a07bc25b127e) (w 0x343b8418f8042 0x25c027419d8042 0xffe4c3819c809f 0x166e010800d0d1d)) (q (w 0x2ed2302c4c90d41 0x904101460f812e 0x1c8e1378bba8d17 0x2cba398c3d515ed) (w 0x9bc5de476b8eae 0x1ea60148bd08f4b 0x57214dc0170535 0x9c43be415d802e))) (q (q (w 0x14d629a8bdc8efb 0x2b54017802d054d 0x1eb601084ab001a 0x9243d8c0211121) (w 0x1ee60cf86fe8f6b 0xd4a3dec17311b9 0x1f161bd837d0752 0x4023e4c8a71165)) (q (w 0x2bc0c388b313aa 0x92c2c047cd81b2 0x1f562bd85f48fa3 0x224625485790be5) (w 0x2e3a3eac3250fa9 0x442453c88d1282 0x6240c5814b0072 0x23ae0df829e8223))))) (q (q (q (q (w 0xe861e183a107c9 0xf0e4098911101d 0x23d6010800d0059 0x4aa47bc0970255) (w 0x23e622f84570292 0x1fca488c1730651 0x17344034913833e 0x25ee0bf8b96928f)) (q (w 0x1f624becb15100d 0x78c01d498781b2 0x15bc2f941e38042 0x275e01c84449393) (w 0x27de19383250231 0x2a024fcc5d11021 0x173c4084a038782 0x28462e5880c941f))) (q (q (w 0xb7a50ac35d084d 0x5bc22c4a1f8242 0x289e2e588169443 0x205a510c1771441) (w 0x5b447b4a3b8b92 0x28f62bf85f891ef 0x23ba528c0ef054d 0xf2c1c748ef8a02)) (q (w 0x16bc0ba8b7e94af 0x54c1454a5d8b62 0x8417b889b0bc6 0x8457985de94db) (w 0x11ec44e889a94df 0x2162538c02108f2 0x216a540c8350ba6 0x2a16134828b055a)))) (q (q (q (w 0x1efc0ae808913bd 0xd2c1a685d30f16 0x19f420e84d107f2 0x1a543498a53155a) (w 0x1fe4182825b1726 0x174c15c82b70fc6 0x2a1c5638790950f 0x1184542881f10b6)) (q (w 0x54c09885410a56 0xb142f0853d1502 0x29c444d847f107a 0x2a1601085d314de) (w 0x17d4543c2430405 0x1fe2547c5690a4a 0x2845878285158e 0xc9c0b9816f103e))) (q (q (w 0x14941258579001a 0x132411d8855150e 0xb8c16285af0b62 0x2a1c2934a938042) (w 0x1f8a549c2c51526 0x2c3c36187f90b8e 0x247c424881f060a 0x15ec3e081750956)) (q (w 0x17d424183d510aa 0x2a0454985f710e6 0x22741d282e3151e 0x174c54282fd0bba) (w 0x29bc53882c51616 0x2a1c2924a858042 0x174c542885a951f 0x199a542ca6f14e2)))))) (q (q (q (q (q (w 0xcea549c021001a 0x1f740c383f917ca 0x199c05080a3016a 0x2a1c29385af0b62) (w 0x9645c54a9b8606 0x5cc0b78a9a9543 0x2a3c12585791526 0x22741d282e308c2)) (q (w 0x20e417e81e11056 0xbdc5378a711606 0x2a6e0108a850bc2 0x80a558c2b9106d) (w 0x2ace2938521048a 0xfe43ee8a1d1031 0xa1405a82a1105a 0x29740ba84ab0146))) (q (q (w 0x120c1ea857b001a 0x16c42fb85f50cce 0x20ac41c8a9b1566 0xbdc0f083a51606) (w 0x11842f082fd113a 0x845428a6f14e2 0x137c053809e943b 0x1b2448188c107f2)) (q (w 0xd5c1ac8a230d8a 0x7640e44a5d94fa 0x9a4153828f0516 0x2ac4562879083b3) (w 0x297640c8a5d0fba 0x1ecc2fb817503b2 0x76641881590e8e 0x764193817314b9)))) (q (q (q (w 0x5643a387b3090a 0x2a5c41b41d99062 0x27c26f4a5d8f22 0x10dc2d984289537) (w 0x17dc0b988370826 0x2a4c0ec882d0956 0x11842a485790ae6 0x53c0a985410bba)) (q (w 0x29c45818839105e 0x28743a0847f1056 0x7660108a8514de 0xf341058413106d) (w 0x17d42f981771526 0x54c2a085dd03b2 0x1d045388b031072 0x845428a6f143a))) (q (q (w 0x10dc5b0837683b3 0x14a44ce8a5714ba 0x177441b84130b62 0xec41f2847f02a6) (w 0x17cc2578541150e 0x15ec2fa806d00e2 0x29c4581883903b2 0x29bc50e87410a7a)) (q (w 0x1faa0ecc021150a 0x297641388511166 0xef2542c6e1111e 0x1342558c021001a) (w 0xc8c5588891150a 0x21c2542c3030a56 0xad4542885b0b96 0x6540d284130552))))) (q (q (q (q (w 0x283416f828f0486 0x54c0ec826b14da 0x17743a085410292 0x845378a71143a) (w 0x177618885e883b3 0x9e250ec249038d 0x19dc14a81d10666 0x1b84375888f0cc6)) (q (w 0xcce0da819f09a6 0x2b5a372c6e509a5 0x9142fc4a6d82ee 0x3ca542c32105b2) (w 0x52447b4ab1811e 0x117c21084571573 0x2ba61e78ad787da 0xa8c27987bd09e1))) (q (q (w 0x10e407947bd8042 0x148a579c427085e 0xea57bc0210e82 0x13f41bc83750886) (w 0x88c1484b2f8042 0x8417a4b7f844a 0x2e2e1f780f285eb 0x7825d3c31110dd)) (q (w 0x1ed415341e18042 0x1ae43054bb58bea 0x129425386f09773 0x88c14746f18042) (w 0x8444e85e11777 0x11dc2398056977b 0x14f429244738042 0x1126157844897a3)))) (q (q (q (w 0x1ec4006803109e9 0xd7c27a4bd58042 0xb640b7873897cb 0x8439a4be785be) (w 0x1d0601087408e6b 0x237202bc02100ad 0x8401d48dd8042 0x1d1601087448077)) (q (w 0x1d4246fc02111bd 0x843ac47518042 0x1d9601087648eb3 0x3235fc0210d7d) (w 0x844f1400d8042 0x224e010889293c7 0x227244dc0211135 0x84005489d8042))) (q (q (w 0x2be60108af88017 0x2d82381c0210e05 0x845934b618042 0x188e05b86228043) (w 0x17dc12283d50019 0x28ec4084b278bea 0x2fae0d68bde9477 0x83a106c2110419)) (q (w 0x17f457c420f8426 0x1d9417c81e08427 0x214a109c5fd0426 0xbe402b4bed8b96) (w 0x15fc2fa4bef85f6 0x150e2a1889c97e7 0x2e4a5fdc5e30bbe 0x26fc5cb4bfd84b6)))))))) (q (q (q (q (q (q (q (w 0x177c23e889c9823 0x255c4184c178bc2 0x135260fc2e305ca 0x150c60b44d5887a) (w 0xbc4974c218eca 0x17442e7882e9847 0x10f415885c4984b 0xbe45694c278a0e)) (q (w 0x2a262198a8895a7 0x30a615982b10075 0x30ae19c894104f1 0x15a616c3f10d1d) (w 0x30be22b81210716 0x1162618c3e91336 0x70c1514c2f985e 0x17d42b788f49867))) (q (q (w 0x3644a64c35926a 0x30e613686a2986f 0x30ee0e28325053d 0x23aa61ec50109e9) (w 0x17e2475c2690552 0x8741314c3f8af2 0xda131c1ef03da 0x2e5a620c62f0c3a)) (q (w 0xaa46194c4385d2 0x3436e4c4584d2 0x9a41548a04988f 0x10bc1f780669893) (w 0x13b625580f109da 0x312e2bb857511e9 0x1a8a5b3c18116cd 0x1e341fc4c4d801a)))) (q (q (q (w 0x313e077802c8f1b 0x3012628c7b509e5 0x29440164c05864e 0x15f45f24c53854e) (w 0x31a62ac50117cb 0xa9a063c40b0f0a 0x10c450a4785837e 0x9ec4a48100942b)) (q (w 0x15c400d4c578146 0xc0c5c7883098b3 0x3176177833e98b7 0x9c400681c514a1) (w 0x314e0e28c5298bf 0x314c2d8803109ed 0x12ac2548c5f038a 0x29b410c820498a7))) (q (q (w 0x317e0b8826f05c2 0x318653a852d1785 0x3082631c2710505 0x12a447a4c218bfa) (w 0x319653b88f30956 0x30f2633c99d06f1 0x25ec19e4c3d86c2 0xc66346831892f7)) (q (w 0x17e2148c1a30521 0x30e4147468d8ae6 0x29ac573845c98d3 0x9ac4f44c6b87d2) (w 0xbf42a285e093d3 0x6cc2af84de98db 0x5b404b80f898df 0x287e17a8a1e98e3))))) (q (q (q (q (w 0x1a3a639c09f0529 0x1cb42a9854d0c0a 0x1cb617d80568c0b 0x297263ac2cf0bc9) (w 0x31d422d4a5d8cf6 0x31e65f785e498ef 0x32263dc6190dd5 0x31f6144828f056a)) (q (w 0x214263fc6030bbd 0x172442f4c81891e 0x123c4274c8390ca 0xadc1444c8590de) (w 0x32262e48868990f 0x20d44098b5b0fd1 0x32365ad88149917 0x1fec4188b8f101d))) (q (q (w 0x32461b88408991f 0x116a649c1450255 0x2ff264ac17702de 0x17bc2ef4c978c32) (w 0x148a64dc45b1933 0x266a64ec24b0486 0x31aa64fc17702de 0xfc40344c7598ea)) (q (w 0x324e0488c929943 0x328e41c85d110d5 0x1734652c5c91065 0x115c64c8ca39946) (w 0xd4a653c99d1942 0x1aa3bcc00d0ef2 0x129422b8ca987e2 0x32ac3bc8c9a9957)))) (q (q (q (w 0x329c651899d192a 0x329e0da88969937 0x117409488850f41 0xfb41f887a0995b) (w 0x17bc4ce8371195a 0x31de4ce8c770bbe 0xad41454c9b9936 0x32c604b80f4995f)) (q (w 0x2e6a659c913100d 0x31ac6498cb586e2 0x2b9a65bcc9b193e 0x31d465b4cb980d6) (w 0x1c41944c759936 0x20b451187dc9937 0x25864b08736996f 0x67265dcba1106d))) (q (q (w 0x10ec3074cbd8b06 0x299a65fc42f084e 0xfc430a4a6784da 0x330600683cd0c2b) (w 0x22dc65cccb908ad 0x92c57f8a8e9987 0x331e02a8ab2998b 0x1de422e83530b5e)) (q (w 0x1545474cc9933a 0x32a422b83d506a6 0x267464a8cc51992 0x23b464c84b4998b) (w 0x1024649808f1336 0x1c4034837106ce 0x31d46628c9f07d2 0x11646498c909933)))))) (q (q (q (q (q (w 0x17bc1974c9187d2 0x327c64c85df1922 0x116263acc75198a 0x32660b7806707e2) (w 0x2b861f88ae10019 0x15a63bcc7718e9 0xbe417d82cf1732 0x31d463b83e90bca)) (q (w 0x2e6617a828e859f 0x31d60a4816f0255 0x1ba448683f71089 0x11d44c982ce98ef) (w 0x23dc22f42cf859e 0x33160508066993f 0x322665c4751325 0x333614782890556))) (q (q (w 0x20ac667c5cd108d 0x205c51887ec99a3 0x20e266ac84719a7 0x9b40334cd7962a) (w 0x24c45fe4cd98b6a 0x14841ea858499b7 0xe342c24cdd8896 0x32740ff85230a4e)) (q (w 0x2e661358b988b0b 0x2212662c5b11989 0x33862da8cdf84e6 0x89a671c1ff0a4d) (w 0x1aa672c243047a 0x1574433496f92de 0x153442f455d90c2 0x2b9a2aec55d0aa6)))) (q (q (q (w 0x339e22b8c9100de 0x2212674cccb13a5 0x1ec41534ceb8efa 0x20da676c00d005a) (w 0x339c4ce4cef8b9a 0xd5c20a4ce788ae 0x33ce0b88c9299e3 0x206a67acc6b1736)) (q (w 0xaac4d64317862e 0x26b62d982a7053e 0xa9a674cce91945 0x149422e824111ee) (w 0x19a67bc99d1992 0x33e622c8c910122 0x33ce22b8cf308b9 0x2b5267dcc4f0855))) (q (q (w 0x4940334cfd8c6e 0x10ac047888499ff 0x6e2b4801a9a03 0x32ea681c3111031) (w 0x6e1678ce90036 0x32c2674c3cf15cd 0x6fc14f82a7055e 0x26746634cb199da)) (q (w 0x1a2a663c4c906a6 0x312c29184f703fa 0x109c47984a311ea 0x672625c4c915be) (w 0x17ac39985230482 0x132456f8873094e 0x9c40334ced8d1a 0x15ec0fe85229a0b))))) (q (q (q (q (w 0x342667c84089a0f 0x80a57fc57b15fd 0x2bac25a852500e2 0x11745bd88f70856) (w 0xd4c4ce805300aa 0x173441842039326 0x34362e688349a17 0x149a687cd0b0aa6)) (q (w 0x21a2688c521048a 0x139c2da4d138ba2 0x2a7c1338207049a 0x14c02a85010afe) (w 0x33cc65a83530ef2 0xb3c2528ae708ba 0x81e6658ce70036 0x81c665801b18fd))) (q (q (w 0x99e2e887e6840f 0x14c22e809d0255 0xdc467a8353133a 0x81e6658ce7040e) (w 0xd9c6258ced0969 0x2b7c6638c9106e2 0x139e1038ccb059e 0x209c3f583050d85)) (q (w 0x624087883710a2 0x15ec67b85e505c6 0x80c25284a11992 0x33cc54f88f70906) (w 0x2674029845708ba 0xb2101cccb06a6 0x261c40546c3811e 0x9ec49f8a5c8ef3)))) (q (q (q (w 0x209c3578623060a 0x1b0c0ee8837102a 0x17ac10c8af70b62 0x54430183010942) (w 0x3244171889d0146 0x17941a88b9b0bbe 0xdc41b983670406 0x6c16784e70a12)) (q (w 0x2062101c2071996 0x288c3f64207996e 0x3743d443679052 0x2e6c2538cf889cf) (w 0x80c5bd899d06e2 0x6c2ef86031996 0x344c41b401b9996 0x26742d78ab30407))) (q (q (w 0x6c1f4835300aa 0x23de182881a8037 0x15a4c3c3f100cd 0x2976006811f1a0e) (w 0x1fd256fc7690ff5 0x21ea625c7df1646 0xaa41444c7f9692 0x3042044cb584d2)) (q (w 0x331e0b6845a996f 0x331a640cc8110e1 0xc2c4184cc782ea 0x2d665ac88389993) (w 0x20ca673c0970059 0x23d41524ced8b9a 0x318c2da4cf58f62 0x33de0da89a898c7))))))) (q (q (q (q (q (q (w 0x16cc22e8b7b153d 0xa2415c80c8953f 0x67c2c34cf9851e 0x1fec446880e9a2b) (w 0x278c4c985de9a2f 0x1ff268cc01b0bf6 0x346e411885f161e 0x31ac573806f1925)) (q (w 0x201268ec3e919e6 0x20a268fc7ef148e 0x21944378803161e 0x1b0c5544d219072) (w 0x34962a986369a47 0x3182463c071118d 0x34343f988070a9a 0x328a676cb1519da))) (q (q (w 0x1cba559c5af1566 0x34642838ab319e6 0x2a7c17e85df0b72 0x179417f889d0746) (w 0x2aa217ecccb0036 0x33ac25a8d0502ea 0x20c41998818953f 0x2a7c46c8b150fe6)) (q (w 0x13f46798d09079a 0xd4c1f48b9b0a0e 0x180417182fd13b2 0x177c2f285b70b72) (w 0xd1c00d8d191996 0xbf631a801b859e 0x2aec5cc4a9f9326 0xeb4202847305ea)))) (q (q (q (w 0xb3c1358a9f05fa 0x1da43fe42fd8036 0x36404143ad90ce 0x1da65d388248107) (w 0x1a403580671979 0x2ace1f886ae953f 0xccc41449cd939a 0x208a55dc803102e)) (q (w 0x172440887fd0666 0x2e9e1508c831576 0x32c0c4811501ea 0x4546638ba6822b) (w 0xd1c4e685df0b72 0xfc41f685b3059e 0xdc4029899d09fa 0xbf4559850706e6))) (q (q (w 0x2b5208ac3e906a6 0x30b433582a70666 0xbc016806b00ce 0x141c08a8d110d3e) (w 0xfc455984fd133a 0xd1c2d785b307d2 0x1aba08ac2fd059e 0x6c4ce82fd8c2a)) (q (w 0xf441ea84f686e3 0x31ac09486ae86e7 0x16d21b8c01b06e2 0xbe42f249cd84e6) (w 0x45400d8c2f174f 0xe8c0908056985b 0xdc2641c45708b2 0x2d146604c2d985a))))) (q (q (q (q (w 0x32f625382730252 0x1174675c2d30a4d 0x34241d18bee9a13 0x16c422a8aa29a13) (w 0x45468482fd08ab 0xb3c00d8371185a 0xe8c65642cf8bca 0x177c02b85fb0b6e)) (q (w 0x45400d82fb05f2 0x1f9a167c5e5059e 0xdc6411884d142e 0x320a1d1c5ff1269) (w 0x6c2f282cf05f2 0xf542d4401b822a 0xbd416c4115878e 0x21044a687e6859f))) (q (q (w 0x67c3fa45a99022 0x285c3f449359012 0x2a8e421884f104a 0x6a616c3d50b05) (w 0x9a4666401b9996 0x233e17c88ce995b 0x204a666c17f10f5 0x34263ff88431a2a)) (q (w 0x1fd44208c611011 0x329c4618cf69a23 0x200c43588291072 0xb42164d1590ca) (w 0x85c1674d198062 0x33e2167cb9904d6 0x8c217ac2f504d6 0x20e2693c5b308a2)))) (q (q (q (w 0x2d62694c8330b92 0x28d440a4d2b8616 0x90c1024a359002 0x11ca506ca0d05be) (w 0x9bc5b14d2d8462 0x34be00686ae96c7 0x13aa698c4730819 0x12944e444eb84e6)) (q (w 0x330666088b69393 0x1162699c8e504f5 0x3146984d35823e 0xdac2144d3187d2) (w 0xfa443a436b885e 0x1ea269bc43f10eb 0x2f46054d3981a6 0x302c21f8b749a77))) (q (q (w 0x2c4177827e9a7b 0xeee1dd83429a7f 0x2cdc6a0c185098d 0x351610b81a49a87) (w 0x182c1788b4710f5 0xece1c583b2968f 0x138a617c751185d 0x15a6a3c029004e)) (q (w 0x158c26f4d4983fe 0x4846a441b38366 0x17926a4c2db05b2 0x2b4c3964d4b913a) (w 0x82409a472d9a92 0x1d441fc84c1097a 0x34335413588c2 0x1e403d833c9a9b)))))) (q (q (q (q (q (w 0x354601a81d69a9f 0x1aba618c4731861 0xf7c4f94d5389d6 0x158460449f390f6) (w 0x182c35a89f29813 0x80400646b58086 0x7fc6a949f38946 0x68c1134d5385f2)) (q (w 0x9ac50f80569aab 0x34640728428943f 0x356603583909aaf 0x7fc67185b105bd) (w 0x112c2268d5b85f2 0x22dc3574d5d8ea2 0x354e6778d530ea2 0x357e29e8d5d18f1))) (q (q (w 0x357c1d985a10bbd 0x33bc29e801b1aba 0xfa420345a19aa6 0x357626589cc9aa7) (w 0x302a2d0c5a11911 0x1d6435f814718d6 0x11d43b28a590bbe 0x7ee0fd82d8828f)) (q (w 0x116a35fc90914c5 0xb6a3b2c45713fe 0x1b8c26949ff8486 0x7fc27586a28dc7) (w 0x10fc5e54d5f8ea2 0x16862d088709ac3 0x11ca611c3f11845 0x29c45374b7f96fe)))) (q (q (q (w 0x358e1818a9094e3 0x359665780bf0e81 0x359e13582f70c6a 0x287a6b2cd650bc9) (w 0x308a28cc1210a32 0x1d042f24a1f87da 0x35ae18882969ad3 0x2fba6b6cbef1a19)) (q (w 0x11ec2f14d6f8716 0x168430185e10e82 0x2fbc23c85de9ae3 0x35c43018cef0e6a) (w 0x35c621f840699df 0x35ce23c8bef0bc1 0x14826bac1ff09d5 0x35de1d083e50792))) (q (q (w 0x11641b580970e99 0x2dd4635474d87da 0x2826bcc4091aa6 0x9c4077836b089a) (w 0xa6c2674d7b87da 0x1cd42f14d7d89a2 0x36063a0847b1aff 0x168664485a119dd)) (q (w 0xebc1d38cf31815 0x178c2ef82f7113a 0xa6a644c47507d2 0x16844384cef8152) (w 0x162c5cf887a8b43 0x6dc26f4b9f8aae 0x137c1158594836f 0x8ae4608a8b0aae))))) (q (q (q (q (w 0x10e468c80e506d5 0x11141bb4d838942 0x361e072802c9b0b 0x280a6c4c00d0da1) (w 0x230444789770696 0x362e25085f29407 0x13aa698c0511a61 0x2a9e2d78129154e)) (q (w 0x302a6c6c5690be5 0x61c00f4d8f9926 0x12840b9836a9b23 0x365619285f49b27) (w 0x2ed2696c44d1a59 0x30d6137831f186a 0xc946cbc9c91a5d 0x33dc4134d99864e))) (q (q (w 0x3676248809e9b37 0x80c6c6c5fd1b19 0x112c52c4d9f8b42 0x344c6d0c24317a2) (w 0x20dc6cf86f10be2 0x344a6cfc5a10bfa 0x31643784da39b1a 0x168441b8d9f1b46)) (q (w 0xc841918d969b3f 0x31626cbc5fd0bee 0x365c3788da38642 0x266a6cbc5a11b3e) (w 0xe9422f4d8f9b1e 0x270e46189c29b3f 0x363a6cdcd9b10c5 0x16042fc4c919922)))) (q (q (q (w 0x11640b6836a9b4b 0x2ba447a416d87da 0xfb46c9836b11ba 0xd5c43f4ae98496) (w 0x2ba657485f69b4f 0x94a6d4c38d0e31 0x1dec3d788230a96 0x297403442538fe2)) (q (w 0x1fcc5f4881894bb 0x36ae67f845e97d3 0x36b6037806d0b01 0x11d422c8cff1921) (w 0xb944094c9187d2 0x36c60d18cb49b5f 0x33926d9c7510bb6 0x14543a885db0346))) (q (q (w 0x25c526845908be 0x2954488802d04da 0xca26daca7106d6 0x68c2fc8db799ca) (w 0x2d40f38d849b73 0x19c136828f0512 0x36e403783e506ca 0x175c2ed81a30036)) (q (w 0x29c42d0875108f2 0x36161828ad483cf 0xc9c0c788f5121d 0x36cc2fc8883064a) (w 0x113c38c490f94e2 0x1482227c5af0ea2 0x1f6a38ccd4b0716 0x36e640d8805134a))))))))) (q (q (q (q (q (q (q (q (w 0x16c428d8c9f03b9 0x336428d8daa83bb 0x34f669e8d52993f 0x2fa26d5c38b0ec9) (w 0x20c441a87f304b6 0xf0c27d881297d3 0x36ee19385f889f7 0x17e26c9cd9314a9)) (q (w 0x1bc64d4dbd864a 0x36fe2e888229937 0x3706425854b109d 0x1f9a6e1c5d10d41) (w 0x1ffa6e2c84d1166 0x21846e3c82519ee 0xe461e783909b93 0x1fca6e5c5d10ff9))) (q (q (w 0x373e41a8dcd9416 0x373a6e8c5d110cd 0x20c441a88330a96 0x38c6498ac49ba7) (w 0xe343f5845f055e 0x2054697818916b6 0x20dc4878dbb1b7a 0x19cc501866c921f)) (q (w 0x2b22501c2790b0e 0x33fc3608cc50cee 0x33946db83f71222 0x21445018195099a) (w 0xb945ad87eb1b06 0x1f3c3cd8763102a 0x209c1818845106e 0x14246da81e69223)))) (q (q (q (w 0x280a0f3c5a11922 0x35f463b8ac98536 0x2444672c9050162 0x2d6c3f58d8310a2) (w 0x209c0f3881505ca 0x176c1818087121e 0x1d8c2f985f90d5e 0x142441b87cf0f36)) (q (w 0x324442288631b2e 0x150423d84610b42 0x22c164490f8ea2 0x223c34289ab13be) (w 0xfdc26786b70a6e 0x22e172830518ee 0xb9448280b11592 0x79c4288305102a))) (q (q (w 0x36ec6c98087104e 0x341c0f98d2f0d5e 0x111c4878da915ee 0x21b43e7879b0ec6) (w 0x211443188371b2e 0x11ec23085a11922 0x79e3a885410412 0x1a166dd8dbd1a5d)) (q (w 0x26ac04586530205 0x241450180b10536 0x1634491408b860a 0x2461586730372) (w 0xfd41a5829b04f6 0xd5c1a286868b1b 0x66408180090592 0x26ac329858d0dc6))))) (q (q (q (q (w 0x14dc045846f0c4e 0x31dc6be4103860a 0xf044e0862e8593 0x1b84471888f12ee) (w 0x11bc23689ab1afa 0x824182810319ca 0xc0440a822910a2 0x21c08f82e30e9a)) (q (w 0x1abc2f28d4b1a5e 0x111c28a85f91932 0x21b43e7879b0ec6 0x3244422850b10c6) (w 0x209c1c58381022e 0x20dc2d08d970d0a 0x33fc52e8d2e8207 0x24140548ce4822f))) (q (q (w 0x1d0408f86ae868b 0x11644418103022e 0x16840f384570716 0x3740548bc48207) (w 0x40e5598102822f 0x20da0f3c0b119dd 0x40c689458d8ba2 0xc145ad4103906e)) (q (w 0x1fac42288270d0b 0xdac073847501e2 0x16d20b6c83702da 0x34bc19381dd1a0a) (w 0x77623d857b0af2 0x133412a8c0f07ed 0xc1408b8a030116 0x11d442281dd104e)))) (q (q (q (w 0x1e6c3b1844708c2 0x14dc29c850b0f9e 0x214441b881505ca 0x137c47186908117) (w 0x1a1e12a81bb0672 0x22c22c81250d5d 0x5b42bd85791a5e 0x365c284886d102a)) (q (w 0x15ec2bc8d2f10c6 0x34ba045c1030b42 0x16842bc857b193e 0x243e67f84588e9b) (w 0x22e081874d0115 0x77441383050689 0x1d8c2308475108a 0x205417287cf0f36))) (q (q (w 0x34ba0eec851106e 0x7742bd8579121e 0x365c284881502da 0x15ec2bc8d2f10c6) (w 0x1d3404581030b42 0x22e1018ab30206 0x117a081cb371145 0x34ba0b6c4571572)) (q (w 0x11d444941dd9196 0xc5c415434587d2 0x9a46918a44862f 0x24c467b45a1855a) (w 0x224e68588648e9b 0x291a488c5791525 0x21ba376ca0b0dda 0x1b0c39749238b9a)))))) (q (q (q (q (q (w 0x297601688e89407 0x15762ae854b10d5 0x127e018806b093d 0x17dc2f98c9b0fa1) (w 0x210c51287e89573 0x211c51287ec9593 0x2f16686886e944b 0x17cc3ea83271221)) (q (w 0x96c61549118bee 0x150e2a185e2981f 0x1804636875117f5 0x31de2e6882897f7) (w 0x118430583bf173d 0x351c5768a471a9e 0x1a542f2895f12b6 0xba449e88c114f2))) (q (q (w 0x19fc340867d05c6 0x33dc58783050cf6 0x14e429b8c77036a 0x17344014aed8a56) (w 0x30466088ab498ef 0x19f4545822b0d2a 0x33dc17382e90cfe 0x1d9c3cf88291a42)) (q (w 0x2bb4648c5cd04b6 0x349440c4aed98ee 0x2bb657688390fe6 0x22c5fd8bc50b42) (w 0x327e64a87649937 0x352a672c5070115 0x339464d43b38766 0x33962e688649937)))) (q (q (q (w 0x2f12449cc9b1125 0x2c5a64dc08b0a06 0x3845144b178886 0x23ec4bb88a30596) (w 0x75c32d86591206 0x189c3108641006a 0x28c44d88209069a 0x123c23087510b0e)) (q (w 0x30ac29c8c1c8c83 0x26c41a68c1d8de6 0x33fe12d848f0b0e 0x33fc237846d1839) (w 0x2f045314c1d84b6 0xb8c2f2852b1b9e 0x29f41ac8641183a 0x32cc2a9848f04b6))) (q (q (w 0x1ecc416877f0fe6 0x25f458a8cd70e8e 0x20c2320c58919a2 0x30763208bc1962a) (w 0x33460778031084d 0x30741f6836b086e 0x326c14988930116 0x2f021b5c08b0a0e)) (q (w 0x22c2818c9b15da 0x22c283836b1126 0x224e6928bc486d7 0x2c543f988191782) (w 0x210c3b48c8a95db 0x33fe0778aa89937 0x1d4444e82230bc1 0x27ec64f4d0788f2))))) (q (q (q (q (w 0x327e2fd85f70bbe 0x7a455c82ad00c1 0x1f441e78c9f1a0e 0x2fec53888890bee) (w 0x186045836b0bf6 0x22740308cb51571 0xf3c64f84791a0e 0x22245fd8a710fa2)) (q (w 0xdac04585fb0bee 0xfc41c8845e80c3 0x342e281808a8723 0x3434e8b5b0da1) (w 0xc0c488857913ee 0x24462fb83270496 0x1fba4fbcc8b1085 0x2bc1334c8b9416))) (q (q (w 0x1c246458d8387f2 0x137c3778a431206 0x31d422f892f0356 0xe426c9cd1108c2) (w 0x14b4408409d813a 0x137c37789031b06 0x24bc0d584611b26 0xe466888c7508be)) (q (w 0x202c3fb8c611099 0x203c5a687e4925f 0x11e404e8ae90722 0x34443e883cf193e) (w 0x24442fb830313ee 0x17ec0308d0b162e 0x22c1b588890a92 0x201c63088329b07)))) (q (q (q (w 0x307c4074d938fe6 0x27dc6c983911b06 0x31d457483030a92 0xf3c64f8479013a) (w 0x18458b89110fa2 0x17ec2fb8d0b1112 0x2b2204ec36b0116 0xe4641a88131b5e)) (q (w 0x332c04e85bd06ed 0x1f441e783c9193e 0x2c5c46e803b1222 0x342c03085f7064e) (w 0xdac04588890bf6 0x204c48a8dc6813b 0x16f63ff883510c2 0x96c48ac19f1855))) (q (q (w 0x123448183489593 0x1ea426e8a7d0dde 0x290447282788693 0xd2605883490332) (w 0x1fdc08b8687120a 0x1dcc3d387f50fe2 0x345a472cac90e76 0x2394564cc8f1282)) (q (w 0x303a472c8d90b7a 0x236447287f31966 0x1d4444d820905c6 0xc0c2a4846108f6) (w 0x92c19481591572 0x222457485bd0bee 0x17ec0308d0b013a 0x116a030c08b06d6))))))) (q (q (q (q (q (q (w 0x17ec44485df0a22 0xca40b780610a23 0x2ae42fb88890496 0xdac68585fb013a) (w 0x174442f40618116 0xd263438348813b 0x186045850700c1 0x20b441d8b5b0fc1)) (q (w 0x6c3a08d1c86d7 0x10244cd8407028a 0xfa44f184750b6e 0x28c2045c08b00c2) (w 0x20ac3ee8687891e 0x2c5466b897d105a 0x22fe45f828a91b3 0x322472c2bb0b89))) (q (q (w 0x19fa064c091028a 0xb9c5d24ae98456 0x1d345fe4c0f806e 0x307e49889e08e9b) (w 0x131a63ac3050fb5 0x24442f94c8f972e 0x342e15d85c09223 0x21ea68bc55710f5)) (q (w 0x96459b4d1d9382 0x1a4c1db833f10f6 0x19d449f897714f2 0x241418483070cda) (w 0x61c0578b5b1342 0xcc4e743b785ca 0xfdc082841b068e 0x1a04481864b0c72)))) (q (q (q (w 0x61c06c89e10cf6 0x1f2605787c8939f 0x99a55ecabd1075 0x1de655e877916b6) (w 0x206c4028b5b0fb5 0x192c2e885a89b07 0x360c3bc82970d02 0x1f743e688188b53)) (q (w 0x16a4415882d100e 0x16fc2fb83030886 0x36344aa808b0bf6 0x370c54945a997f6) (w 0x16a4193800d0ef3 0x17dc1258d8d1392 0x2ae42d4c8890bf6 0x24c44594d978bf6))) (q (q (w 0x20243ef8daf9376 0xdac4054db59076 0x36d66da881a86d7 0x1f943d1876f0691) (w 0x543e48117120a 0xd244e787d88693 0x27dc1b58db51b06 0x201c1a488189b07)) (q (w 0x27dc6c1836b1056 0x226c10482e30886 0x11e423d875107ca 0x5640b7851108c2) (w 0x15246cb85790652 0x22242fb824b0606 0x17ec2df85a9086e 0x264c64f43498116))))) (q (q (q (q (w 0xf241bc8889079e 0x170461485a90fa2 0xd2419388dd0116 0x24442fd85f71112) (w 0x17ec0458349161a 0x29c41568ab88693 0x17ec2e085a90692 0x126c40c43498116)) (q (w 0xf2641688390fba 0x2892288c3491945 0x11841e48b6b0b9a 0x17845fd888b05c6) (w 0x16a63008a590a7a 0x18042d484430b7d 0x2e3458688d88b53 0x2964230888b0b52))) (q (q (w 0x22c3008bfb0a22 0x2d6c40b48d98692 0xedc43749118fda 0x1e7c3e987ed102e) (w 0x27da512c8530ece 0x289441c49f78616 0x33442144ab9908e 0x369c26f4b0d886e)) (q (w 0xf2264fc7e50fb6 0xe9c2a34cd18b9a 0x1f7c4f0881a9b07 0xaec4c44d979076) (w 0x22c66b8ab91b4f 0x303a55cc34911b2 0x41409d833b17fa 0x240c3258695160e)))) (q (q (q (w 0x36433d86810cfa 0x20e45ac882913c2 0x303e0c387d30ece 0xe844ce85150765) (w 0x16842da8db308ae 0x303c15682691846 0x2364437884710a6 0x1fb42888ab914e2)) (q (w 0xae44c443b38692 0x22c55c83b31b6f 0x27de4fb88348767 0xb2c2f4823307f9) (w 0x230447d818d12b6 0x19243218903127e 0xde401981070c8a 0xd6422b83a1133a))) (q (q (w 0x29f4230846f06aa 0x123c0c380af1462 0x1dfc41687dd100e 0x17343a387b31056) (w 0x154c32082b11846 0x1f92119c29313ee 0x20fc425880f076e 0x20c43ab878f0f86)) (q (w 0x22c4fb8cd10466 0x8ce1d9834911b2 0x2f043f988930c81 0x8cc6d38bc5162a) (w 0xecc1a488d90116 0xe2c44e828a8467 0x36cc22c84570192 0xab41348c230b42)))))) (q (q (q (q (q (w 0x17721a4c51114e2 0x20642a9848f11e2 0x1734418882d0fba 0xecc46c8d0d0692) (w 0x22c1198db70466 0x147c04c8a4c8467 0x176c2eb82271a32 0x78c0ef84590ea2)) (q (w 0x30a408482bd0c1e 0x5b41d0899d169e 0x10dc21485c50b7e 0x2364288823307da) (w 0x26741bf41df8116 0x17140b68b610742 0x77c1f684370852 0x77e04588d90466))) (q (q (w 0x306a0f1c5d11081 0x344a119c5fd1b32 0x6ec26f434983be 0x20da288c55f0767) (w 0x2e822afc1df0692 0x157e0ef855f1b1a 0x158e18985630bd1 0x157e0ef855f106d)) (q (w 0x1f3c3cd852d1af9 0xf041c2464190da 0xd5c4bc8a430c5a 0x105424683848c5b) (w 0x21ea1c2c6390c52 0x137434c86298aaa 0x2d241c286f509c6 0x22541ab862d0d2a)))) (q (q (q (w 0xb944d5860b0d5a 0x14dc23682c8870b 0x6840cc8cef070a 0xb26172827b04f2) (w 0x18b62ab869909bd 0x2d2429c89ab0c5e 0x1a4c6be83c1160e 0x22d44608977121a)) (q (w 0x19cc3368675127e 0xff2164c2e50592 0x1ab60d084cd0456 0x134429c862d07f9) (w 0xf041fd8b490d5a 0x23044bb890d0d26 0x19b433a893f116a 0xb24054827b0ce6))) (q (q (w 0x218c3e7879b0ec6 0x21b4172884510a2 0xfee28584470593 0x13020dbc557036d) (w 0x1ab6248862d82fe 0x224e058846f1209 0x2054172834907f6 0xd262af81df108a)) (q (w 0xfee03c807b067d 0x22522afc4b90679 0x182c4d5887b036e 0x861128020836f) (w 0xd0a0a1c1650285 0xe541dd4165872a 0xe5623a8d528687 0x28521ddc2c51a55))))) (q (q (q (q (w 0xfac31148d987ce 0x23c665e88b68c47 0x2b5a2aec4d90ab9 0x118c5034a4d8942) (w 0x2ae62d78cc4940f 0xb3a56bc1771931 0x9ac56842cf80aa 0x26c623789b095a3)) (q (w 0x2ef23d6c4a90f59 0x1b462f4b4980aa 0x2ef62bf8c52969f 0x2a7a506c26b1419) (w 0x11d469e4bc18b62 0x308e1388cfe978b 0x15a24fc02b093d 0x2b340b145198a32))) (q (q (w 0x1ad658886b482c7 0x31ca566cd4f168d 0x2d1e14b80df01ba 0x14a464e83a714ad) (w 0x63c27b819d0486 0x21cc4a985f30956 0x30a62b98d8b0992 0x1572528c27114a1)) (q (w 0x15046ad455d8b12 0x2d3e0bb8b4e98a7 0x2f025dec3251779 0x179c6764bc184e6) (w 0x20dc13b834898bf 0x14e45ee434983be 0x182c59b8b8497bb 0x243a59bcb0717ba)))) (q (q (q (w 0x1312639c6af07e2 0x228c6be4c99972e 0x331647b8db4997b 0x19d42ef8a79157d) (w 0x1fd4379888d0a56 0x1f7c0c38cc5171a 0x2afe30082e504ee 0x26d628184431369)) (q (w 0x334630085051a15 0x333c24189b5157d 0x33b62e88370957f 0x15a43a8825f0b49) (w 0x2e346768a590a7a 0x1f5a12fc5ff05ca 0x169617289a1111a 0x2964295899f1b95))) (q (q (w 0x2c1c09a4ced8bbe 0x1054588835919da 0x19d44bb890d14f2 0x97c2c485a50cda) (w 0x4d62ff8503002a 0x1f8462c83031699 0x120c1728135188e 0x2afc4da84a7094a)) (q (w 0x16a465141358692 0x18045c6850504bf 0x4d609a8277162a 0x97e2818b1704bd) (w 0x20643e689b50fb9 0x2a4c62c8303064a 0x32922d4c4a5094e 0x1804518846114b2)))))))) (q (q (q (q (q (q (q (w 0x2c22336c82b1072 0x97c3ee4abf88c2 0x20ac30085a90cda 0xd242418135105a) (w 0x97e2838b6c826b 0x1fd462589411119 0x331412f85a985ca 0x1fd2336c5fb04ee)) (q (w 0x2c5c2e388f7114e 0x210c667866d0bf6 0x1a5459b8c7e8cdb 0x19ec33e893d1206) (w 0x25061ac8357168e 0x240c3418b371a39 0x155436286cd127a 0x8a44a08a7d082a))) (q (q (w 0x1dbc34e8c750fb6 0x1dec1db4b098f46 0x2c241728a170f5e 0x561728aa3002a) (w 0x1ffc1c88abf133d 0x1f543f3439184ee 0x351c58883b70d3a 0x23042e88a7912be)) (q (w 0x16943398675116a 0x17ec00a825f0722 0x285c5b288ae802b 0x15ec12f892e8723) (w 0xc142fa881d0a92 0x213c1b58c470606 0x120c2fd8277002a 0x129c25281350cda)))) (q (q (q (w 0x171c2de40158692 0x24246be436b84ee 0xe122d2c537160e 0x9e40f381990342) (w 0xe162d282e504f6 0xe142d2ca010829 0x353411485d11282 0x45c3d3873b0ee6)) (q (w 0x26c41728305161e 0x17d42bd8d1a822f 0x229c4cf83030a5a 0x45c1728ad50fe2) (w 0x45e2fd836b0b8e 0x111c08b85fb162d 0x2c3c2e387f6822f 0x20721b5c2e50bf6))) (q (q (w 0x213c2fd836b162e 0x12942538015022e 0xd2409a866d0906 0x9dc2e68a24802b) (w 0x5d40b58ac0822f 0xe42838afd096a 0x2c5408b836b8886 0x4d43368277002a)) (q (w 0x169c4e540158692 0x1f543f9825b1ba6 0x206429582e304be 0x2a4c1c885df0bc6) (w 0x20b425284a70bf6 0x120c3ee8a3108c2 0xa8208bc8351056 0xe160bb81751a0a))))) (q (q (q (q (w 0x13c150820b1949 0x2a4c19783cd08ba 0x231c1588a1f070a 0xf241498c1d1072) (w 0x28c4230811715d6 0x120c41a82770fba 0x175443d41179056 0x152c2aa80df0417)) (q (w 0x1fcc0da88d70f32 0x20b43d9877f0b8e 0xe1458b8818870b 0x129c2fd8a930452) (w 0x120c22385e7094a 0x6e42734385906a 0xa5414b84150376 0x1c9433e89791382))) (q (q (w 0x206414bc3110bba 0xf262a987b30e8e 0xa4c41a836b1839 0x45c1c288390792) (w 0x4d400a882d106a 0x561a4848304ee 0x45e2ff85710be9 0x214a09ac9a50fd9)) (q (w 0xe4456a43858b9a 0x26d43f243c98d3a 0xc0c19288210f9a 0x2b22273c83f022e) (w 0x1f5441083050b8e 0x166c13b85d110be 0x1e3c1db87e50bf6 0x21843e188310eae)))) (q (q (q (w 0x12942cd883f09ce 0x20c4672884b094e 0x22ca00ac349002a 0x26843f644e78216) (w 0x19b629e8ca28bab 0x55a453c5070b7d 0x368462c411f823e 0x17f42e888691283)) (q (w 0xb22500c6f10ae2 0x280424189b10ba2 0x20dc1a484471742 0x2ff200ac015108a) (w 0xadc33e87f50d2a 0x259c2e087df1b2e 0x141c3fa42c991ee 0xb2640d82c90dda))) (q (q (w 0xb2419284b10e4d 0x29c4420854b0a5a 0x36245fd85fb1086 0x333c0ef84a5094e) (w 0x27e2164c0151012 0x46408b85711b42 0x129425385ff17f6 0x2fec5b5434983be)) (q (w 0x26fc50943498692 0x18e434a83c10e26 0x1a0433e865f1182 0x12c612d8cf70cfe) (w 0xa9414f827101e9 0x17bc67a8443037e 0x141c12f82b10b8a 0x259e5158a2291ef)))))) (q (q (q (q (q (w 0x1fbc4b385c70fb1 0x46440282290962 0x28063d587771026 0x12c2509c2b7158d) (w 0x1dbc3eb869d0452 0x37446df89670f46 0x28045388a1303d2 0x1bb450987f69403)) (q (w 0x29c4426854b0a5a 0x2804405884f103a 0x4643ea89f89403 0x129425385fb1402) (w 0x287c34d49f98906 0x29c413482ad03d2 0x129c2fd8a0113f2 0xd240ef8483094a))) (q (q (w 0x173460787ec93f3 0x27e4491836b1403 0x540ef82c90692 0x172431b8822942f) (w 0x1c6250fcd150aba 0x2d43d04a2599ba 0x14ac51285b10e5e 0x287c50082b91922)) (q (w 0x2bac463892318ee 0xb241a489f916d6 0xe1450b801503be 0x205a164c01513f2) (w 0x13c22e4349928e 0xf34509836b1b66 0x32a40ba88c711ea 0xd2448f817511ea)))) (q (q (q (w 0x27e40ef88c713a2 0x2c540e48726809f 0x27e446389d1009e 0x13e00a82c903be) (w 0x1bb2164c5fb1425 0x29c4419854b0a5a 0x206416487f30bf6 0xa5a164cbfb106a)) (q (w 0x20d416488390aa6 0x77c241881917f6 0xa5e41687b30e8e 0xc943938249110d) (w 0x77c25284a71526 0x1b24460895a8593 0x247c0d580cf1452 0x231c41c89d10e4e))) (q (q (w 0xa5c5fd88350592 0x54027882d100e 0x29c404e404f83be 0x1cba04ec80f0bf6) (w 0x20c214bc3f90146 0x13c4188ce5013a 0x259c3f3404f802a 0x2ab41fc409d9046)) (q (w 0x1d442a189d28593 0x36aa1a4c5fd18da 0xa2c17f889d18e6 0x324c559845886d7) (w 0xe16134836b18e6 0x150e17f8dab1139 0x23ac1348a030541 0x251e1b287c48e4f))))) (q (q (q (q (w 0x1c9c15584450076 0x129437888eb0a12 0x176c1b547278bde 0x1aba1b5ca710516) (w 0xdae1b589d184da 0xe165388db30709 0x348a4e9c2690e5d 0xdfa4e9c9d304d2)) (q (w 0x161c1a387c517a6 0xe344a349f9832a 0x32b406483f108be 0x11ec2ed89f9051e) (w 0x251e538803b04d2 0x1d941bf805306a5 0xd9403783cb078a 0x21144a383538f8a))) (q (q (w 0x11140308015102a 0xd4a1e2c03b009e 0xd1c485435380c2 0xf740db83790a72) (w 0x3741aa835707b2 0xf0449d86ad097a 0x25dc36a8419082a 0xfe435b890311c6)) (q (w 0x7c403687608ecb 0x150e2f282870a86 0x2fc3a0876508c2 0x1d8c1b580390146) (w 0x1fac436879b0f9e 0x8e23b0c83712ce 0x6d433f82c70aae 0x96c6cd8b0f0962)))) (q (q (q (w 0xc14431879b0f9e 0x1843b04239904e 0x259c3f582b510c6 0x2bfa163c837108a) (w 0x112e22587510bae 0x32845628c7108b9 0xbfc44e8be30716 0xbfe15a89d11aca)) (q (w 0x112c17f80b50d5d 0x8e440082c70de2 0x76441389670fd6 0xd2443685d110d2) (w 0x214400a8815106e 0xaa41c24239809e 0xd4a17fc9d3058f 0x111401d83c508c2))) (q (q (w 0x205416382ff0556 0x1c9c163c04f002a 0x21a40ec83490472 0x5440a88370ba2) (w 0x275400f4239809e 0x72a17fc18713c2 0x68c0f881ed04ba 0x1d0401c85430ea2)) (q (w 0x28c17f87eb017e 0xd4e413883706d6 0xcf41ab8259036d 0x18e434a8b070836) (w 0x29c05689031182 0x19ec33f86810cfa 0x61c4f080d905fe 0x1d8c1a982b50fd6))))))) (q (q (q (q (w 0x21b4431879b0f9e 0x6de41b8827060a 0x2c1c523860b1a2d 0xba417389031182) (w 0x366c587867b0cfe 0x1d8c41381b71002 0x20dc431879b0f9e 0x124403082c710da)) (q (w 0x21a411c8483091a 0x20dc1a488510ba2 0x13c00a8815108a 0x5602788371742) (w 0x2622027c1e704f1 0x1d642f040618a06 0x2be423c847b17de 0x79e00a81b78c02))) (q (q (w 0xb2c3178aa11355 0x1c2439289990ac6 0x8e653e83590dae 0xb1e221850711c9) (w 0x1a413981291689 0x238c0c888968693 0x242c1a186b70a1a 0x199405889b1170e)) (q (w 0x152c43d8b970caa 0x246c6be434387b6 0x7d40c8800309be 0x19a435883830a1a) (w 0x29f4315804306ae 0xf6c1a184911362 0x16542c9825904aa 0x61c052801e86a7)))) (q (q (q (w 0x206c3ef89c1013e 0xd641ab825f0b8e 0x152c30d88971a22 0x20ec3db874b1082) (w 0x27e521867d154a 0x17da052cd730bbd 0x2e5c24182ef0f2a 0xdae0c386ad0982)) (q (w 0x2e5c09e876d0155 0x178c1718617061e 0x1f7c55e836b08c2 0x95412f85c71036) (w 0x1c242ca859304b2 0x27c68886950dae 0x1e0c42188410a96 0x17ec41d883f0e96))) (w 0x13f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696116740),(5,1153058408503091397),(6,113261375897747),(7,16107323504),(8,1062978720179380399),(10,1035948325181489338),(13,129758010237125),(14,188022595969094),(15,10330568524683647590420),(16,15906611389),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(26,17716936713),(27,17717067785),(29,11275534473),(33,15089778950057228369924),(34,1148554810352165079),(35,1044962122310475815),(36,9187478468785342161043),(37,162730741145638),(38,169328347734036),(39,762596756419381987495850934278),(43,13691617436),(47,14942214005766452543494),(48,136905372401817),(49,1148520721666203814),(50,124259244089522),(51,1302674),(52,1433746),(53,1695890),(57,1540281106178498585),(58,1441184869798641695),(63,193141617416390632146481496068),(64,2793753),(65,12581071301676212887572),(66,175925887426591),(69,1049465171914481850),(70,1878015339741216787),(78,70728875746904060782633019),(79,347129391349083768575103479457957431377973),(82,140753327841467),(89,10182981046451145187346),(99,65289853518029061671288978),(100,116558635663509),(101,954862087519248530),(102,954862087519273109),(104,1540281106178695193),(106,1878051627853062169),(112,10256632915856673923090),(121,819742003801809042),(122,963857191877664914),(123,1391674411291320345),(124,963870386419851410),(126,9408681751339450286230),(129,973123632709161347051967086596),(133,2810167),(134,140203907670206),(136,7969822195093500838038),(138,9445818463006825767088),(139,1148554810351927471),(140,927840490963058740),(143,66499000599473590805627027),(154,102768066297849343069823029),(155,175926021586973),(157,1531399800871174173),(160,129660688624812113319378964),(161,119857573224594),(163,140753663385813),(173,12618834002143833432084),(174,188186834760201105790816354310),(177,7220805236920506040623262741954566),(178,1486237360290619461),(179,176477925244960),(182,8191340772507713486999),(190,1585318752055189529),(196,10805821596),(197,10805821592),(198,169328347815956),(199,113262516822174),(200,1342104577746755623),(201,1878024136908111907),(206,8781690634858308944030),(210,11544101029),(211,12080971941),(212,12080996517),(217,1612358492499599401),(219,136905372688571),(222,14462490573459618586658),(227,100067236446375),(228,126455515512999),(229,126456052433063),(236,17181794485),(238,9408956502805509947550),(239,9187514498682141180090),(240,14832804012),(241,128657088217147),(243,9187564042676088783060),(244,140754199945369),(251,13209201878893743906852),(253,7010609527555859275949),(257,16644915386),(259,103371053621283938575827002),(261,2555846080552147868674356565639174),(262,175926021562405),(263,175929175818285),(265,140203907522747),(266,16107577515),(277,1914091971288031279),(278,2555846080552074081696962081587204),(279,1333126515751460900),(280,855786745484386458),(281,9408956502805510316215),(282,162730472669201),(283,170431751839791),(284,4683329373911403457024339679735210781458874372),(285,14630928474),(297,4103655651068417285171717145890723281974296580),(299,267919925828286292564210884132610034374600720658776068),(303,140754199961769),(304,97318457409704),(305,72544109294885952004866184),(306,131953275027624),(307,128653061480472),(314,188022327468054),(320,11806425173860825923616),(321,14295654546),(326,64079857656643871470452887),(328,6936804533563641110676),(331,102765483884312005328994389),(333,210470662604424519479910858758),(353,1585336893997506640),(355,16711491737),(356,231453372358676),(357,1720444884026581023),(359,855786745685713044),(360,8191345281054270775475),(376,188185324230183448801647394820),(378,616558220159672806966648078482),(382,1117013668565434555),(383,391845606865444884),(395,7822257256847622438975),(396,122106156644342787438133278),(405,139650796044470),(406,1121514519010992287),(409,463908148705927209),(417,18179179394489268352492575821831221178609555354830646324281348),(418,140752388317397),(420,1148547112294113455),(423,1459212463857246274),(425,18482006647088249733358734830905612919232347712704101828575236),(429,1468229558850871362),(434,126458200178887),(435,103372529342778942411227223),(437,263426903973913757792095725908940495104138115436036100),(440,4746613740603038102058592031440949),(441,1040455773703495846),(456,77374720835082025093734425),(458,120411020501188),(460,186922681638989),(464,16107839691),(465,1148554810351902895),(470,96722921060260393456730144),(473,1612349146650828847),(475,2292127712471325035389964752306180),(477,139650191056955),(478,130307899957394),(480,1612476689999913039),(481,8855491124149307170868),(484,42539474492158428579916541613581180981),(495,1513271052884099148),(498,131955422773452),(509,21475328017),(510,462798143642073377909074563627525817286660),(511,8781695141208057561246),(513,1387249437482852372),(521,9187325324955051458708),(526,229254349103172),(528,1148538315932745878),(529,140753327759565),(538,8670825501388973662362),(548,65289927183393321821347976),(549,77682892808186039157612719),(551,1071985918763294931),(554,71032767728592055201939643),(564,1531273906789916740),(569,121510733455532),(587,1540287703517159503),(589,69824827285529),(590,1540300897387798553),(591,1080982671516532882),(598,139652943790294),(618,140204444623061),(626,124258908332213),(627,1544782505105088537),(629,986391685037899923),(630,77077839584549566758051999),(637,911196413097328913449830744112),(647,106397278551261229072482336),(648,1612347497383387183),(652,4807512974382910717781675020296364),(665,195720251088973),(666,195720250826797),(669,277331515939561721611654660100),(686,1144042955796766823),(687,1441204112997204016),(689,1720444883556876335),(690,2555858464789129534723152861593606),(691,124258908299445),(694,77380144830941916288123055),(706,42207857228854686786719678552132247725),(707,50583239688228),(710,16644522091),(712,106397278551261228938264608),(717,1035941175671111782),(718,6896781920933711296620748312018948),(719,26306871305),(720,1121522763334852776),(722,169880855437382),(723,3023169),(724,64079267230193384073682997),(725,1121517267924459668),(734,72544035516921255206125680),(739,140754199847065),(746,93096659740932309202206773),(750,1720444884026638391),(770,80272872579183),(771,7859159751647963676825),(772,14499438098204019703812),(773,14499483139698522718212),(774,14794631044877875544068),(775,100065961246871),(776,227053312335894),(777,231457197359157),(778,990912328102273171),(779,175926021685273),(780,3547457),(781,1612350796187099206),(784,3252489),(785,120960574496915),(786,2292105426830165765949484571869188),(787,14610163604140780027908),(788,970579147049783329211019296774),(789,14942204997467551956996),(790,193520355475487),(791,14351918195407746891782),(792,170979897163798),(793,14610172612439680614406),(794,129757137559733),(795,572017632728244265),(796,3514711),(797,3219733),(798,3186967),(800,881488270226925950010522828818),(803,20669964333),(805,3514649),(806,3547417),(807,2810137),(809,3186987),(811,140754602934335),(814,3449129),(815,3481897),(817,3547433),(819,12483444794),(821,11275485224),(822,139654151905466),(823,633902372935392136912942972964),(824,3449141),(827,3547445),(828,188026622558295),(830,3449143),(833,3547447),(834,382838407610933273),(835,4685887373722404691993),(836,188421),(837,102266125508775),(838,1148547113099706558),(839,15436234854),(844,175925887361063),(845,128658297209010),(846,927837191354384408),(847,12080791604),(848,15704670314),(849,17046847614),(851,3219781),(854,193520221216799),(855,2031762),(858,479136183723361989739325511043213493846020),(860,169328347815977),(861,12483444827),(863,187473980727337),(865,1237141),(867,231453506592790),(869,12215009334),(872,14228275284),(877,119861331796058),(878,14362493014),(881,37387422310436),(882,306267317199994888),(883,8191322758108935610527),(886,4169459615997909983273),(888,1148554259388391598),(889,59377654865961),(892,3416427),(895,414377898519330841),(896,34156139324222143325405216),(897,918837140670292132),(901,3023201),(902,195720317870121),(905,6937317024745032777343607339614249),(906,279256165937184806),(907,3800299527601094262825),(908,71939794188743398815129781),(909,11806425146921314607145),(910,136904701313177),(911,136904701550776),(912,1153061706769293471),(913,1148521271623344298),(916,140204444549336),(918,8670956115124821647538),(919,828761849185239188),(920,1058470172212977850),(921,1148547113099509926),(922,130307900022971),(924,995415375020777618),(926,27985281092),(928,15906726044),(930,130305752391836),(932,229251731496980),(934,34155954712648074534395929),(936,14832853164),(938,9187311813598091051032),(940,16175177884),(942,1121523315305283753),(948,1144046258962169919),(949,569483248557709473859642834972),(950,154485410668564),(952,130857387704466),(954,1004406083547381919),(956,8634004070285568098450),(958,968378385838825619),(960,124259109609619),(962,7010587004609718722710),(964,8043600154838470156311),(966,423388948212219924),(968,6936804533563573993620),(972,423386197419933718),(974,1004420374849577106),(976,139652943757458),(978,616558823995375301376735379605),(980,2089303612203088261587729672962052),(982,77077249216667869783638070),(984,113261375971486),(986,131405465313438),(988,414377898519371801),(990,574474002033287802400930152614),(992,981897980142665818),(994,1044953875034456200),(996,26297272802366881110859801),(998,3210116308882340356121),(1000,8855513644349823500479),(1002,1153061708111470767),(1081,1153061708111863998),(1082,8080646798915438813337),(1083,8560329690579088072873),(1084,7969961829224420925593),(1085,14462598659850004201478),(1086,1582191371073917402547305542893572),(1087,2089303614319446410256819423412228),(1088,1121523315708190930),(1089,9408897944465281007823),(1090,118761685926034),(1091,140204444598462),(1092,140204444598494),(1093,140754200436951),(1094,169328750534697),(1095,3383607),(1096,1153061708111732943),(1097,46733271146525),(1098,14351864145614343290884),(1099,1612350796187099174),(1100,16712081623),(1101,140753260478620),(1102,13691756725),(1103,140204444541144),(1104,2810197),(1105,1531274456545533971),(1106,129208120131762),(1107,140754200232105),(1108,9408915967110395953323),(1109,37386952450068),(1110,1071986469458731210),(1111,28413151353713248679927833),(1112,1396172513494884393),(1113,1396163717401862169),(1114,3481957),(1115,999920078253678739),(1116,544759813722670512407171031194),(1117,140204444541141),(1118,1148548761293119647),(1119,102765631471777043826049109),(1120,3481959),(1121,2941239),(1122,108205871442513919176720487),(1123,139652943757487),(1124,140203907727582),(1125,140203907596495),(1126,23892369444),(1127,855786745283059866),(1128,17181548747),(1129,136904701304985),(1130,1616818657256849444),(1131,4169459613245909671977),(1132,122060220833999),(1133,4169450583507002105897),(1134,131404995747998),(1135,1148549312122773662),(1136,1121518367436087446),(1137,3383655),(1139,1121523315238027414),(1140,1121496924677259414),(1141,855784546662473897),(1142,118211795796118),(1143,1040455773166313638),(1144,9408897944465280819347),(1145,127008023158934),(1146,113261375897751),(1147,631424683896026691321376088222),(1148,67103463608383188885553298),(1149,3383679),(1150,2924853),(1151,1387249430033768484),(1152,1121523865061073065),(1153,3416405),(1154,414377898989232148),(1155,187470289600532),(1156,2924885),(1157,59379332710420),(1158,3514709),(1159,999920078253867167),(1160,76773431058011906330050619),(1161,837761893560393765),(1162,279256165802967081),(1163,22817710085),(1164,851279295821291666),(1166,1058466323385409690),(1167,1121500773102297238),(1168,128657491050555),(1169,139654083772475),(1170,104466155479194),(1171,170435509993527),(1172,1144036913717887150),(1173,136903694655657),(1174,2629929),(1175,70730056464659653896028246),(1176,2629943),(1177,990910679573217485),(1178,954862088324022309),(1179,2548009),(1180,163281637924902),(1181,193520355418141),(1182,3416421),(1183,3416373),(1184,633902378027517762805140512943),(1185,1153058408301519029),(1186,1153058409979633880),(1188,2531609),(1189,270245116848054277),(1190,1261054628464893974),(1191,1071984270166999255),(1192,1153061707843354831),(1193,1153061707843297487),(1194,140204444623063),(1195,1148521271623344282),(1196,8781695141208057634985),(1197,1612358493171146790),(1198,1612358493171146822),(1199,2916357),(1200,1245189),(1201,1720444884227842110),(1202,8080529691030267969683),(1203,423386197688508441),(1204,1121523865061089461),(1205,194069977014292),(1206,153933305774088),(1207,8191340772508049162427),(1208,71939794188723605458084010),(1209,696325),(1210,6973698021711395790996),(1211,3383639),(1212,3449175),(1213,53171411944246874040440440586586079236),(1214,1144016572014460980),(1215,2531625),(1216,1148554810352296158),(1217,1121523864993988761),(1218,227062506569815),(1219,14698569887),(1221,8634076146023964197018),(1222,1153058408301502617),(1223,67103463630901187827941534),(1224,1153058409979224233),(1225,14832795845),(1226,140752119775435),(1227,70126220762173494508462216),(1228,12987079847172446527565),(1229,999920078253891738),(1230,14228742341),(1231,59377587757097),(1232,1387155418501259289),(1233,195720318197837),(1234,1531274456545533977),(1235,70730351788228314702274719),(1236,170428262178854),(1237,14315015698961427202052),(1238,67405510600343111440179366),(1239,117269973957713831009583108),(1240,51682751193117),(1241,1950085029682249736),(1242,140204444623001),(1243,153933305790472),(1244,1441184320042999840),(1245,1441185969578876953),(1246,28253716516),(1247,175925551824927),(1248,170430141227039),(1249,1400676113659125801),(1250,175924880646176),(1251,911220592425490498433657045040),(1252,1153061708514418895),(1253,175925887369241),(1254,124258908332179),(1255,574467045765629177733621145625),(1258,2547993),(1259,9150562459341049634953),(1260,112712626946228),(1261,2287643980713353723912),(1262,136905372786872),(1263,170428262178838),(1264,1396163717200535577),(1265,1153058408503091386),(1266,1121499673590669476),(1267,140203907711164),(1268,102816485245076),(1269,70730351788226115544768659),(1270,1396185709312139289),(1271,486439342995439636),(1272,7969822187946138304648),(1273,581899224159214536245994938515),(1274,1153058409375244457),(1275,72543371434133500271255664),(1277,131957302050973),(1278,9187302805307043135638),(1279,6936818042713390014618),(1282,8523251547150365376681),(1283,1585317102452645968),(1284,628948802636715673673136324758),(1285,1657386792662171689),(1286,8633923006042501120154),(1287,128654940790836),(1288,119858848063540),(1289,140754199945385),(1290,999917329072144591),(1292,227055460081686),(1293,1860038328989442073),(1294,131403854708903),(1296,990912328639176863),(1297,1540282755446136857),(1299,139650057068596),(1300,188025011888150),(1302,193520355475481),(1303,414377898519240726),(1304,423388948212391961),(1305,169328347783188),(1306,1603417818866712644),(1307,423388948346626073),(1308,119860995547220),(1309,139653681676340),(1310,1148544913472209071),(1311,3468402264857574424644),(1312,1612349146650828835),(1313,3449191),(1314,1121496924677275796),(1315,1612349146650828841),(1316,628939434384104006163734184086),(1317,1387155418031357977),(1318,9408825884121323061434),(1319,136904768676024),(1320,968378385771577491),(1321,3449189),(1322,1148548761561784510),(1323,119860459299015),(1324,140753663516892),(1325,855787295843999891),(1326,1121496924677259410),(1327,3984960624771434192937),(1328,1153058408234393753),(1329,195720317935657),(1330,15385557452105359728676),(1331,959370086870974611),(1332,140754602672239),(1333,990912328840634522),(1334,1004406083547447455),(1335,140753260740789),(1336,140753260732597),(1337,136903694680233),(1338,1603343596931948585),(1339,127008492937429),(1340,3514721),(1341,188573156950054),(1342,495452590168531014),(1343,140203907670238),(1344,131956026589296),(1345,17181802557),(1346,9408839380075791401135),(1347,105015844110507),(1348,1121518367436087494),(1349,3481969),(1350,1724940787072499760),(1351,71939794188730202729169068),(1352,104466155479210),(1353,927843789497942074),(1354,124258908332215),(1355,1153058408234418345),(1356,999917328870793366),(1357,59485184131470611577680754246361939972),(1358,1153061708111864030),(1359,9372026982013385588882),(1361,4868308207292998783531895990222901),(1362,3449113),(1363,71032767724088454567911571),(1364,8486331036855090610326),(1365,22885007428),(1366,3449173),(1367,855786745819873430),(1368,819742003801809045),(1370,1657386792527724585),(1371,1657454962584191017),(1372,1022404536923504788),(1373,76773504971112083230613572),(1374,7896161310237211942935),(1376,1121489226686472342),(1377,1044962122310475847),(1381,8670825501939333480623),(1382,435574391173376788136621701991142453723140),(1383,8523364153083900919954),(1384,8744810636617776013466),(1385,1058450378587521197),(1386,927841590474686518),(1387,120960977461407),(1388,8154316667875466035357),(1389,8781695141208057569449),(1390,1071985919434211494),(1391,96722551828111107021045792),(1392,71032583247640517277892755),(1393,8523251548799699968169),(1394,8633891473697612832933),(1395,128656686538949),(1396,1400681613767794735),(1398,628946083992490100903961231487),(1399,128657827389637),(1400,126458804224199),(1401,67103316034428399917449362),(1402,140754199969945),(1403,1071985919098437788),(1404,140753663393979),(1405,169330495365149),(1406,1044957723593662600),(1408,139652608213087),(1409,14631256191),(1410,981902378591313972),(1411,22817710157),(1413,17047437371),(1414,1121518367436062903),(1416,23623090193),(1417,140754200355032),(1418,139650057699387),(1419,140754199961753),(1420,1153058408100192409),(1421,973055027054585144357029019652),(1422,1396185707433091094),(1423,1441214007326769193),(1424,995415378645057725),(1425,1441214007192395801),(1426,7932955736791659724953),(1427,9445881488109351452819),(1428,8191327264458147291289),(1429,1612349146650714147),(1430,15385557452105359728681),(1431,9187518994583777738920),(1432,1153058409375523029),(1433,486426146708422676),(1434,2292112849937077314198357474852868),(1435,973128477820549521680449536004),(1436,1085496718383702214),(1437,136903896244372),(1438,13134590733973505613865),(1439,202317723713613),(1440,1121517267924459716),(1441,1873523836016967716),(1443,6287802019077125185725624316198916),(1444,1153021022355955860),(1445,176475643224084),(1446,382840057213919257),(1447,1053964920902049951),(1448,140754200354969),(1449,140754200355031),(1450,1040449725516685462),(1451,139650259116158),(1452,1144016572148334655),(1453,382840057146810393),(1454,119996808533136885667880984),(1455,3791242392715865111832347824879312316426928132),(1456,136901614280841),(1457,12550823990),(1459,1261054626854281224),(1460,8855473082259450224692),(1463,188022595969046),(1464,235851553144864),(1465,118478235595455469220659206),(1466,98966449619093),(1467,1333094629511577608),(1468,193520355352608),(1469,990912328639266975),(1470,66499000698575873895497877),(1471,71637009259452786955165844),(1472,1441221703706779673),(1473,124259512279187),(1474,1531274456545533981),(1475,186922681409565),(1476,616561243064661787781352554648),(1477,7933050311282644942999),(1478,1153058409979240617),(1479,11806425148020826218537),(1480,9482693929058885583050),(1481,175926021586969),(1482,1121527164602958039),(1483,279798931323641768027426439172),(1484,918837140468826260),(1485,120411020501140),(1486,120960709206212),(1487,65139311481449363752120152886060646406),(1489,2892097),(1490,9777116656828877504516),(1491,129757137559725),(1492,22951944199),(1493,162731278016529),(1494,202317723713553),(1495,1391674414445535273),(1496,1067457028019355804),(1497,170427993677846),(1498,633902376736029476273035395222),(1499,1148544913002586302),(1500,973113960970563035043134046212),(1501,8744603467186022228116),(1502,9408879931715770310831),(1503,117579473290159396143366150),(1504,9372026982013385269427),(1505,1607847196761096233),(1506,986405429537308827),(1507,1531273906789720089),(1508,846779546229489727),(1509,8117540287063797440665),(1510,139653681234011),(1511,981897980142665855),(1512,1085498367852232874),(1514,8781695141206715383966),(1515,463918595072901142),(1516,7859159753297432559769),(1517,9187437918794227794073),(1518,195720653479981),(1519,170432825581606),(1520,1062970470889250971),(1522,1148545463832141990),(1523,66801195160903945496641682),(1524,732933047292462043994681458724),(1525,1396185707164540963),(1526,139652338770006),(1527,13691756731),(1528,1153058408301404313),(1529,1153061707843092655),(1530,1441321209106374688),(1531,13578199816264370020399),(1532,1724175665335251888982071854546948),(1533,136905372688565),(1534,1441214007326613529),(1535,1333127614860410916),(1536,1153058408234295449),(1537,999917328870350998),(1538,9408807852129016660127),(1539,1540282755446136863),(1540,1612358492499927119),(1541,990912328840544404),(1542,120410819035284),(1544,4103772696736829536162849495362713705760473092),(1545,1144045709810909342),(1546,1148548761762881719),(1547,140753327792309),(1548,131954214576300),(1549,140203907596478),(1551,1445703313101611033),(1552,140203907522741),(1553,8486470648993630453907),(1554,14631256171),(1555,136903493345449),(1556,1153061708111864023),(1557,279256165802967076),(1558,9372026984762365960366),(1559,8670969634171383144620),(1560,8670969634171584471212),(1561,8523224525002509721750),(1562,77380661380294631497326750),(1563,10330568541177865740313),(1564,139650124898430),(1565,9408879910273146044591),(1566,1071983719336976550),(1567,1148547112495603902),(1568,23575750763100529028571142),(1569,2292112849937298661624139822972932),(1570,1040432131384615062),(1571,963883581633183830),(1572,1040435979809628329),(1574,1144027566728003710),(1575,14429905047),(1576,72241878051680066983215262),(1577,1058456975657246874),(1578,1148544912465404070),(1579,5497399979082294435862),(1581,792351145424765184929977245737),(1582,1441181021038182429),(1583,8855491099960051826815),(1584,508967238213476393),(1585,124259109847223),(1586,1148544913002635438),(1587,8560244127685068505224),(1588,9371792765691207254142),(1589,8634067138824910708890),(1590,140753663074477),(1591,1612347497383321641),(1593,1117014768144310431),(1596,129757137699003),(1597,2924865),(1598,524943402849046212464709173394),(1600,139654621479007),(1601,67103500542408131735937196),(1602,1144046261109653599),(1603,9187325324955051434148),(1604,140752186941621),(1605,111227816989079286699622452),(1606,9150395755226269704217),(1607,58488323954616382545418565677748371460),(1610,990912328102305951),(1611,1950120765219479577),(1612,58488323959568142702560086777344868356),(1613,628946083328407314250417242224),(1614,1062978719843868847),(1615,3992146480557568908460976695281067470172061700),(1616,14698569903),(1617,17047568570),(1619,13208377722364716572713),(1620,14698569935),(1621,1148538865957069002),(1622,64080005239605309669081234),(1623,6936791021115222990996),(1624,529900603504439915668638515355),(1625,837768498012176421),(1626,846777347407683748),(1627,8117540287063797244057),(1628,70730351792736862400454802),(1629,17047683258),(1630,7221379650771100442851810400665606),(1631,75263823593768775060996251),(1632,8117553783566612283539),(1633,70730351792736862400454843),(1635,990912328102043799),(1636,1035930177400258623),(1637,14832853189),(1638,14462598659850205528070),(1640,136905372278937),(1641,76773431058011906934276181),(1642,76774611775747709710614620),(1643,1144016572014461054),(1644,124258908283039),(1645,1400681610680279065),(1647,972895731106406579),(1648,1017932277471658171),(1649,8707921672961711890605),(1651,1269911),(1652,131407344656581),(1653,71335294344902343942168731),(1656,1540287703718486083),(1657,8117553796212875280533),(1658,7600914343464887763102),(1659,1396172513293557801),(1660,616558219569349973360910762130),(1661,972895731106496695),(1662,510086308730547715104307994665),(1664,972895731106496661),(1665,837769594772381754),(1666,12282388639),(1667,1153043015340040357),(1668,72543371407105302752624708),(1670,131953878622320),(1671,1080990366889402479),(1673,16644915259),(1679,108205576281092440699232308),(1680,628946083992490100903155580988),(1682,572019281995685929),(1683,8154447284909244899501),(1684,139653681725498),(1686,67405768890801585246396594),(1687,136353267695774),(1688,986405429537317021),(1689,197366364151828),(1690,8191345281055679815827),(1691,986405429537317017),(1692,17115575191167699038926685329665687556),(1693,8117553797861740028051),(1695,1387155418031357981),(1696,193520221159453),(1697,973127259486741788130101297156),(1698,11476992165),(1699,24025817095),(1700,71032472495102539003814066),(1701,129757137698997),(1702,927837192025522216),(1703,21475344401),(1704,10921661468328711192600),(1706,71333560148283137287602345),(1707,999917878962176153),(1708,128656552321170),(1710,1053968770736283795),(1711,76775460510659522873221246),(1712,990909030104211609),(1713,102816485294143),(1715,8670960609377996054681),(1716,129207381754012),(1717,170432825581590),(1718,1080976073439567984),(1719,1058466322579955899),(1720,990909030104334489),(1722,8670956106328527184019),(1723,8855500134100428792012),(1724,579422437386283572173777305752),(1725,70428083439839257224708243),(1726,881445952104505549421138804742),(1727,1153051812507123899),(1728,1153051812507115707),(1729,1080994218401947820),(1730,7600878309168632029243),(1731,14429659287),(1732,954876382378442836),(1734,140203907703006),(1735,67103500542409780936261790),(1736,1261055728110739476),(1737,70729023446991526161137722),(1738,1153061708312797359),(1739,93699647181460495489728571),(1741,11438098344863561375785),(1742,17115737490068282096683381142187016196),(1743,8191349784655307579546),(1745,140203907309743),(1746,631421964218832994419017760942),(1747,136904768299161),(1748,8781708649257691111597),(1750,1080995317913796767),(1751,3210012724441643393049),(1752,846777347407716521),(1756,102766516906484831129141302),(1758,1148548761762848943),(1760,8855473100950074122326),(1762,93700385060214147364929591),(1764,93700606493217122753052731),(1766,111228038350008171214241850),(1767,111230030679463161708249146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae4d285c70fd1 0xa6c3d385c70f45 0x100a1c2c9a51146 0x13441c2846107ea) (w 0x17ec53184cf1752 0x2ab43388979170e 0x193461b438594a6 0x1b0441287e9078b)) (q (w 0x2ae055825f0b8e 0x5fc24883df097d 0x31bc5dc887b0d66 0x1d7c684834d0782) (w 0x2e1c3ff87cb0f2e 0x238c4bb890d0cee 0x298c37086e90dd6 0x195a055c0ab0ffe))) (q (q (w 0x2a8c3e683df8906 0x97c2e388250fd2 0xfd437987fe87eb 0x2ac23085e305c6) (w 0x2ae2fd886110ce 0x164c12c82550685 0x1f9c3b7854b0b2a 0xfd648b89a50f46)) (q (w 0x100e2a583430b25 0x131a222c7a30fce 0x2f74222818706d6 0x22d41158d4712be) (w 0xfd435b86bd11c6 0xfd62e3836b8d5a 0x1f6c39b80850889 0x190c06b8a18810b)))) (q (q (q (w 0x13141b881070686 0x182c30f8b73006e 0x2bc0c386171296 0x2f5a042c3fb010a) (w 0xdc60148025004e 0x271c12c82550109 0xb8c0e6825f0b8e 0x1184236846f0bc6)) (q (w 0x2161b885fb07ea 0x96c39d84030ff9 0xfec4e3825904aa 0x164c2a587fc87eb) (w 0xccc39d4403956a 0x2fda222c0190e86 0x11141298b9715d2 0x2c5c1fa82ed05de))) (q (q (w 0x100c1b886ad06d6 0x7d40018d7c84a7 0x137c377893d04aa 0x19a41c1850d0322) (w 0xd5c021862b0d62 0x165453e873b04b2 0xb8c1d6854b18c2 0x12dc230846f0bc6)) (q (w 0xf7403e83710976 0x214129840307b6 0xf7c1c840858bf6 0x20843f281918f9a) (w 0x94e2fd825f0b8e 0x178c3b584610d59 0xf7417182ed05de 0x2ad44e385510a9e))))) (q (q (q (q (w 0x94c3fd825b18c2 0x1c24055808510be 0xe1434a86d70df6 0x21604f85fb058a) (w 0x2ab455286710b39 0x41c0b08c408157 0x3542608645129a 0x1d2129c187015e)) (q (w 0x11bc2f18b9705c6 0x9541ed825308c2 0x1c242ca859304b2 0x61c05586950dae) (w 0x97c2e3881d0fc2 0x21346e0892f18c2 0x1d3c3dd8787109e 0x111c04f85fb010a))) (q (q (w 0x2946c0852b03ce 0x367203ac0150bf6 0x9d426f834b014e 0x290c267801f1446) (w 0x3645298aa512f2 0x2b404183f8810b 0x20e0c386ad172e 0x11bc566830f172d)) (q (w 0x96412a83db0106 0x1c2427d8b3f0b26 0x61c04286950dae 0x97c2e388050fb2) (w 0x1cfc3bb87ab1022 0x20e40783c31026 0x73c4e58b6705e1 0x14cc38684df0fb2)))) (q (q (q (w 0x290c30c8b1709a2 0x1c444028a53154a 0x322c12d86ed0e12 0x202440980830fde) (w 0x1eac39f880f1016 0xb1403a88110786 0x2946c0852b03ce 0xb203ac0150bf6)) (q (w 0xa843a8838b0c2a 0x9bc1588ad30e5a 0x17742f4881b0606 0x27e1888b468107) (w 0x98c0c380330209 0x110c18d80cf0fbe 0xac42e2829f0546 0x6ac04f881b04de))) (q (q (w 0x2574604895b06ae 0x1c94552867d1486 0x141c2e488410106 0x154c24787b70e96) (w 0x2f0c53140839086 0xc541778c2a839f 0x1a94354862f0086 0x25746048341069e)) (q (w 0x197452184d303ee 0x14e429b825b14a6 0x31720fbc553039e 0xb2c2b18b97030a) (w 0x1a5438487250b2e 0x96c0e7853903ee 0x154c04187f5126a 0x1e0c4238843091e)))))) (q (q (q (q (q (w 0x20ec41f874b0f6e 0x20e0f38075002a 0x2ac2838da70fd1 0x9d60e687cb0ebe) (w 0x331c07a81bf1981 0xa7c22187510716 0x1714569872d0542 0xc0c3b4826f0562)) (q (w 0xbb435a40f58a0e 0x1fa40c3861716f2 0x3d42f48561058e 0x158c3cb875f002a) (w 0x1d4642886110de 0x1c942e4886703ce 0x21bc13a86950dae 0x1d40418c851362))) (q (q (w 0x6ac5bb40f583ce 0xacc13780350546 0x2ee43f488250c3e 0xd2c05780cf013e) (w 0x2c1c5198a291812 0x19f44bc8a4309a6 0x294c556865d0ce2 0x9d60cf87cb0ebe)) (q (w 0x1d441c58615001d 0x1da41378ad30e5a 0x167c5bb429f8606 0x2c1c52584db0c16) (w 0x24343318677082a 0x1ba437582ed12ee 0x67c53186f30dc2 0xe6c1cf82c28683)))) (q (q (q (w 0x17a41a0820f0a76 0x1c942e48867053e 0x218413a86950dae 0x26c43e5875f10de) (w 0x5407a87ff190a 0x3d6041807503ce 0x83e3e980ab0fd9 0x327a13ac26f13f9)) (q (w 0x2eb214fca430156 0x9d414f8b110e16 0x73426e84df0356 0x33c4bc8a430782) (w 0x83c2478a290aa6 0x294c4bc895f058e 0xd4a107c1cd002a 0xdc43b3886b0a5a))) (q (q (w 0x15745d68b3f0df6 0x1d6c11c429f8e12 0xa7c24785c91362 0x1c241b8855d175a) (w 0x25343278418853f 0xbc18e8cc08587 0xac413a82a1048e 0x364414834184de)) (q (w 0x335423082c3019e 0x95412943538fda 0x94e2c98595096e 0x41c25b80d50c89) (w 0x187c12a80370b2e 0x2bc4d5860b0c5e 0x356248848d030e 0x35423782ef0b21))))) (q (q (q (q (w 0xdc459f82530a72 0x2cda06ac48d030e 0x19141b5c93d1206 0x18bc30e8037020e) (w 0x124406a855710f6 0x2bc0c38353091a 0xdc43b387d30fda 0xb0c39b40d5839a)) (q (w 0x26c458882390d12 0xb1c06a848f0aa6 0x83c34a86d70e12 0x3d41b88075002a) (w 0x2bc2cf40d58106 0x19c45198b3703ae 0x67c5298aad0cba 0x2cfc29c822c841f))) (q (q (w 0x96c1078709039e 0x136c0e8422d9362 0x1bac4bb8663082a 0x333426243538dc2) (w 0x2cf45ee858b0c16 0x155c2aa835314c6 0x67c1b889b1045a 0x8b612d820f0dae)) (q (w 0xcfc1718d5f0bc9 0x73c2cb852b0972 0x3504305435384b6 0xd4c2ab820a8707) (w 0x142c116848d0922 0x83c34a8709053e 0x1d9c3e9880304b6 0x82e1b882c5088e)))) (q (q (q (w 0xa8a107c25b041d 0x1fc43eb826f0566 0xd6404f820f0156 0x123c2a98a7d06ae) (w 0x25e451480cf0cfa 0x27e521895b0356 0x27c107cbab0f4d 0x27e529865d12be)) (q (w 0x8b636b8b110471 0x123c2a989b1013e 0xdc406a89730416 0x3d40418075002a) (w 0x33c1a08820813f 0x28c416180d908c2 0x123c00a82c70fca 0xcdc2cb40d590ca))) (q (q (w 0x2ee430f420b8bd2 0x28cc0eb80af006a 0x294c32e8671167a 0x2e5a14fc25b033e) (w 0x165c50583130a72 0x96c24782cb0bd2 0x1312165c7250e12 0x14e42c5876b02fe)) (q (w 0x5fc1768ade866f 0x187430f862f0c16 0xd063e1878f0eae 0x2bc0ad818d07f9) (w 0x19dc0eb8341006a 0x25dc486864b0cc6 0x134437086e90dd6 0xb2c2ad8559066e))))))) (q (q (q (q (q (q (w 0xa7c34a86d71332 0x26c43e1878f0eae 0x96c0cf8865091e 0x3d404f80d50ff6) (w 0x1f8204fc08300ea 0x369c3dd874f0156 0xd206ac1cd0a0e 0x34fc305861f1496)) (q (w 0x67c12d8b3d03ae 0x19c45ee80d50fee 0x1eec3a78a530cba 0x185436e40d5909e) (w 0x1cb423080f58716 0x20741818a3104de 0x17742f487e1109a 0x154c00a82c70b92))) (q (q (w 0x56e427884b10a6 0x14e45cb83130679 0x18942cb85950972 0x2cfc3c387bb0e9e) (w 0x1254427884b0aa6 0x94a14fc8530926 0x131c16387e10502 0xa7c0c2846f05de)) (q (w 0x212c2a987870f76 0x1c2436b8695109e 0x1c940ad8493039a 0x3d20adc85301aa) (w 0x3d6569872d0ea2 0x3d4181855f0bd1 0x18dc2cb881d04de 0x56c49787f704b6)))) (q (q (q (w 0x35434a87090e4a 0x214c2a98083002a 0x27c427884b00ea 0x82c262408383ce) (w 0x27e39287090dae 0x124c43d8d430c49 0x165c12a809f092a 0x130206ac6d70e12)) (q (w 0x36c00440f58306 0x6cc595862710f6 0x2cf459b8b871452 0x2ab44bc8a4317ba) (w 0x29f41ab835914a6 0x127469c4009891e 0x1fbc3aa81b31656 0x201413782750546))) (q (q (w 0x256c06781ab10fe 0x1eac4bc8a431452 0x36e1ab83590e7e 0x36c36b893b0471) (w 0x205c5b4848f14fa 0x203c40588091026 0x20c3d587770e7e 0x1d600a81e700ea)) (q (w 0x20e2ca85a7067d 0x36e25383230bed 0x75a0adc35709b9 0x18744d580350336) (w 0x46e328811a8307 0x66e18682550679 0x79e2f282e30a1d 0x1b5c34a84610976))))) (q (q (q (q (w 0x8c4102420b8a56 0x2b545b180fc8473 0xb7207ec7b111ea 0xbc52e425388a6) (w 0x2b5c19842759706 0x14fc28c89251942 0x1d446b386350192 0x9ac15b81a30516)) (q (w 0x1614569428185ee 0x9d414081a50446 0x19c198428184d6 0x16d449283f11942) (w 0x27a414482b90192 0x9ac13a82f70502 0x146213ac01500ea 0xa063a886350a7e))) (q (q (w 0x1a4033802d1411 0xa046ba8ad3005e 0x13aa140c26b05ee 0xa7e6a281a50442) (w 0x1d413a85af0501 0x17ec5384275802a 0x16d213ac07504ea 0x3ac48f42cb87e2)) (q (w 0x2fec13a40eb863a 0xb1c064427580ea 0x321c14581a3141a 0x5417b826b056e) (w 0x1446a282f48627 0x9ac50682df00aa 0x18d422884e485eb 0x48467c81a50446)))) (q (q (q (w 0x9d4135831305ea 0xb2c00a807505ee 0x132c00a807504d6 0x13ac67c407584ea) (w 0x27ec3a88d070436 0xbdc2fd85e10bc6 0xf14366427584d6 0x1ee43f642cb9446)) (q (w 0x2b946a242f59006 0x94e1298ce28627 0x29ca19bc3ed19bd 0xa8a1a0c2bb0876) (w 0xa8a1a9c02d005e 0xc7448e8385831e 0xd4c3be812901de 0xcda077c26f0562))) (q (q (w 0xfb41c8c5b5086e 0x2fbc1c58614875b 0x128c19843c18bb6 0x13ac55382db0402) (w 0x10dc44281290782 0x3bc1f683ad0b62 0x360405240ef80ea 0x229a077c0ef014b)) (q (w 0xa8c67e43ad886e 0x1a403386050b76 0x1a8c347806b005a 0x3c442802f0cd6) (w 0x27cc55343c38b62 0x4a41e0891d05be 0x2941f685b10786 0x1d407783ed0722)))))) (q (q (q (q (q (w 0x20144a687da81df 0xf0e4a4894c8723 0xf1603a83ed1109 0xfd6411852d1049) (w 0xfb46ae84370789 0x20c2077c0ef00ea 0x33243f2880f16b6 0x9c4034832e878b)) (q (w 0x29ca1fec2a3054a 0x308c01744038562 0xff607482b307fa 0x25f458a81cf0fe5) (w 0x308c44244458aa6 0x1d41f684370806 0x27c10584c088a3 0x137437a8a4314f2))) (q (q (w 0x1f740c387c506aa 0xf142a98445162a 0x16844fb803b0906 0x77c251840307fa) (w 0x27e03a843701de 0x82e40485a91055 0x128c1fe89f7013e 0x10dc20181df0b42)) (q (w 0x221204fc0ef00ea 0x177c23d80cd1af6 0xf142dc84450a56 0xff44fb820b013e) (w 0x3bc0ef85a10946 0x1d41f684370806 0x100c2d08cd708a2 0x27e03a80ef086e)))) (q (q (q (w 0x336474818f123d 0x17a2105c2bb1305 0xff668785cd1a06 0x1f7c40489bb1055) (w 0x24444234317862e 0xe42222c83916b2 0xd5421580cf1ad6 0x186418b83c512ba)) (q (w 0x1cac552867d1486 0x326c22283fd0e4a 0xfb421b892b0682 0x3bc0ef848300ea) (w 0x18dc40c4317813e 0xdbc08943918fe6 0xcf406781790856 0x2084418825b163a))) (q (q (w 0xe42089ccc90ff6 0x44c1b7c5530b9a 0x1864392867d07da 0x20d2089c3fd0e56) (w 0x171408983c59b92 0x1c9433e8aed0572 0x3bc0ef848307fa 0x1d421d8317013e)) (q (w 0x6546808c688227 0x230427181d106aa 0x6d4171867f0cbe 0x200c6908cf704b6) (w 0x335c432886f1052 0xfb421d81131072 0xc5c04f80ef00ea 0x1fec5fe87e48227))))) (q (q (q (q (w 0xea41f244519992 0x11421d4c37d06f6 0x19f430c83c506de 0x120c1fe87250e56) (w 0x27c08980ef03be 0x1d343f6436f862e 0x219443788291006 0x44c1b7883916b2)) (q (w 0x27e077809f062e 0x2e32077c0af020d 0xb8c37141138c02 0xfb465f845e862f) (w 0x168c11f826086df 0x27fc16f423f8b5a 0x1d444c809e84c3 0xf161978cf4813f))) (q (q (w 0x3a415983851649 0x114621b8a72870b 0x114e018802d085d 0x1f4446e83cf06dd) (w 0x2942fb80db063e 0x77c25085fb1112 0x11403a809f0942 0x1a2022c075013e)) (q (w 0x9cc4b24075916e 0xdbe06482de83bf 0x13ba24eca95038d 0x2b8a258c4f30f6a) (w 0x15042f244b98562 0xb462da8c2f05a2 0xe2c2f28ceb08b5 0xb442d9872d0a7e)))) (q (q (q (w 0x17141b681ee85a3 0x22dc1688a9e88b7 0x7fc12942d1808a 0x2fbc3a8847b0e82) (w 0x16d45e0825388f2 0x11416887511a4e 0xac1d0837885a3 0x22dc22b8cc30062)) (q (w 0xc401583788977 0x332c25fc3e513d6 0x16bc26484bb08f2 0x136e02284ff05a2) (w 0x330c01883a1165d 0x13242d788b708ae 0xc459744e5808a 0x11e466583e513d6))) (q (q (w 0x136c16884c909ca 0x31443b844db808a 0x22dc118875089d7 0xb442d8806b0252) (w 0x13fc25d42d189b6 0x1142d784c909ca 0x139601884b089b7 0x13ee017803109e5)) (q (w 0x2732168c1b705a1 0x19c609450f87e2 0x11ec54f82d515ee 0x16d454a82d708b2) (w 0x16e415142d78a1e 0xbc03380a50662 0x16cc650802d153e 0xb628784fb05ae)))))))) (q (q (q (q (q (q (q (w 0x11216bc24b0b05 0x12fa016c2d1005a 0x132426d84791326 0x11427e8045005a) (w 0x63c46e84f0897f 0x2c7c40144db8962 0x150e6cf89ea8a33 0x153e27a81c3165d)) (q (w 0x1bc168833109fa 0xe8445b899300e2 0x4a422f83cb079e 0xb42d7804500d6) (w 0x150c45b402d897e 0x6dc01642d18252 0x4d609a8846805b 0x13bc27f8ca90939))) (q (q (w 0x1c41b983d107aa 0xb8224ec02d008a 0x143c54f42398472 0x16dc19b44bf808a) (w 0x139425f80a5096a 0x1142da850f005a 0x1276287849d00ce 0xb424e83ed0f41)) (q (w 0x8e224ec1b70a1e 0x12fe036806704e6 0x30b412281df00d1 0x1a412081de89cb) (w 0x13962728bd509ea 0x13940c782d709e9 0x264c2a7833085af 0x1ac0948cc10472)))) (q (q (q (w 0xb5c03883c707aa 0x127426485b1005a 0xd8425a42d7808a 0x11401682d707a2) (w 0x6de0db804509fa 0x10ac2e281090075 0x16bc1b084370f8a 0x49c0bb84be8213)) (q (w 0xb424e84c9036e 0xeac1f2402d808a 0x1ac25d899306f2 0x16bc26480310056) (w 0x22220dbc04509f6 0xc8451e42d78afa 0x127416b800c893b 0x11216bc045005a))) (q (q (w 0xb5c0db84bb89fa 0x9d41e4869e85af 0x15cc2f587c50886 0x36245ea80310056) (w 0x120c0228069188e 0xb416b84a50942 0xf2615b845a84eb 0x2fca22dc2b90e39)) (q (w 0x3419084e58bf6 0xb5c252804504ea 0x9d602284fd005a 0x6dc252806901f9) (w 0x12ec13a8293005a 0x77c2fd8b26836f 0xb413a831f036e 0x27242b58bd4836f))))) (q (q (q (q (w 0x6dc27c85ff0746 0x36a0dbc02d008a 0x6de01681b70bf6 0x13ec27a84c90b05) (w 0xbe018802f00d2 0x70c15887bd1409 0xb5e2bb8ada84eb 0x278a1d1c43d114d)) (q (w 0x246420644bb83be 0x11d464485e30016 0x92c25d84fb87d2 0x2c1ca44bb848a) (w 0x12ec287c4410017 0x17d419089e28977 0x17c44d344bb8976 0x3427d43298652))) (q (q (w 0x16042f984a70a1e 0x2fc225dc4bb028e 0x12941a2450f8882 0x2944f143458976) (w 0x10f44954345868a 0x150e0da87988977 0xae443a801b0b89 0x30c15c8b7f0882)) (q (w 0x153e22083e91796 0x7f60fe825d0499 0x102212ecd851525 0x52e0c4814b029e) (w 0xea20a7c00d0055 0x17ec1a2436586ca 0xc1460f8bfc868b 0x15762fd85c28ab7)))) (q (q (q (w 0x2e64179821705bd 0x61419d42f384d6 0x15865d7888c8abf 0xd1621e889f0689) (w 0x294c268819f1029 0x15de05e82f28ad7 0x20522c1c5fd028d 0x1616434880118c2)) (q (w 0x2ec2112c2251b05 0x1d142f2459193f6 0x2dd460642d385a6 0x305418f8a9119d2) (w 0x115c22c812105a6 0x11722cfc3e908ea 0x115429f852517c2 0x330414185b50e5a))) (q (q (w 0x11d425383e90692 0x2e9a2d4c5eb0bde 0x30c42dbc4750a82 0x11645ba8c0a8bbb) (w 0x49422f45eb87d2 0x18164b687da824b 0x18de492812900d1 0x1426284803b06f1)) (q (w 0xe5e1ce83970979 0xe766a5889d1775 0x7a0b2c3b902c9 0x90415388270eda) (w 0x24640ef8273011e 0x360c0c385e505c6 0x28c22e88cf0fd6 0xe546068bc5087e)))))) (q (q (q (q (q (w 0x2054250885107d2 0xee61a286f10642 0x11d41dc83450405 0x21a417e858c8773) (w 0xee417ecaef068a 0x286c32143b988ea 0xa9c0c38827003e 0x21442418a910482)) (q (w 0xd1437883210942 0x34ec3ce87eb04d6 0x302c05184a11a6e 0xd14434858d068a) (w 0x11d417e84750772 0x11646618bc485fb 0xee617e83e908ea 0x115c69d83a71ab1))) (q (q (w 0xee41f484750c6a 0xc840fd43a785fa 0x364439e864483f7 0x285441380a310a2) (w 0x2b9c3f5859f073a 0x11d422b8d611906 0x21b429683e904d6 0xd441a3834510d2)) (q (w 0xbf61dc82fd074e 0xe9e1f48d710bd5 0x80a1dcc3cb1315 0x29217ec34505fa) (w 0x24c141459f8b52 0x7f22f5c8a50b53 0xc042f7800d037e 0x17942ef81511232)))) (q (q (q (w 0x16a42da851b0a2a 0xbfe17f87ea83fb 0x7f441b882710a2 0x2bc41d080a30a12) (w 0x34c43a08d4a83fb 0x33cc1c585eb03fa 0xe54606843f0b3e 0xbf41a283e908ea)) (q (w 0x7f625384a50942 0xe9a2cfc3250f09 0xd2409543a783fa 0x49c69745a980da) (w 0x19c6c745eb868a 0x34c469d85a90bd6 0xfa44418459074e 0x7f623a81fd05fa))) (q (q (w 0x4aa1d3c3450d5d 0x36ba095c0570b6e 0x21443f58827060a 0x1f722d4c815106e) (w 0x1b1c34a45b79396 0x147c126824f067e 0x32c40df80cf08ba 0x6fe192857b0b3e)) (q (w 0x200451a88fd1119 0x1fac1728187037e 0x2e0c40a883710a2 0x120c1a383e904e2) (w 0x3423a86230692 0x7f41d384a5094e 0x16a41a284a105fa 0x12841a284750c46))))) (q (q (q (q (w 0xe9c253800d0692 0x16a20dfc2fd094a 0x2e6c2bd84311b7a 0x23c4311809115c2) (w 0xfa423a8459121e 0x6fc1d382fd068a 0x11d41de8d4a837f 0x6fc0fe835105fa)) (q (w 0x62c08f8740849b 0x11d46a5889d0c46 0x129c126811f817a 0x6fc0fe835105fa) (w 0x11d4487811e868b 0x6fc1a2824d07d2 0x47e17e81fd06a2 0x7aa0dfc20f0f55))) (q (q (w 0x17e20e0c1c10072 0xee422f41fd8646 0x9360e18be4841f 0x233a08fc583023d) (w 0x133a17ec751089a 0x177a0b2c50d02ca 0x13d21a2c5e30b22 0x9e21d3c41506aa)) (q (w 0x4a413083b985c6 0xd5427b85b100d2 0x19dc0e881ab082a 0x1b8437589770cc6) (w 0xef653a819f04b6 0x131419f858f0a19 0x61c34a86d70df6 0xb8c0e087eb0156)))) (q (q (q (w 0x7cc10a81a90702 0x9cc0ef861504c2 0x200428080690252 0x20543e787630642) (w 0x21b4296811f108a 0x21b440a8851077a 0x120c19082fd10d2 0x20d20d4c57f0942)) (q (w 0x80a0e0c8670ba2 0x78c41541a98352 0x19a40fa816483bf 0xc021862b0d62) (w 0x1be432085350a66 0x152c3e78763127a 0xe436852d10c6 0x6ac43f8aaf104d))) (q (q (w 0x1bbc20c8897019e 0xd643e787630d8a 0x10e2a58a7d06ae 0x8a42238a7d0006) (w 0x120c25088511362 0x218c2a5811f108a 0x5419082c510da 0x12840d48869102a)) (q (w 0xc8431b4165823e 0x30ea0b2c1650406 0x77a0d4c2ad04d2 0x77e08f8165036e) (w 0x206416582c70fb9 0x78e416848311ee 0x198c0e881ab074d 0x96c37086eb12ee))))))) (q (q (q (q (q (q (w 0x78c48987f309a2 0x120c41688070a5a 0x1fc20f1c4fd0afe 0x78a0fac8050ac2) (w 0x17ec4fa41e38ba2 0x59408f804509fa 0x134410882f0842b 0x1b5c19f8b7908de)) (q (w 0x61c51b893d0c32 0x96c36286cd12f2 0x206410387dd0a5a 0x1d1c3d9882d0fe6) (w 0x120c22d82150ba2 0x77c0f181a904ee 0x128425284a7036e 0x78e0b2811f008a))) (q (q (w 0x67c615830309c9 0x1f9a103c25b05ca 0x81c3fe83b7058e 0x1f1c3c9875b1022) (w 0x272103c84d1066 0x20cc10381a908b6 0x128424181e3109a 0x47c0b281b7008a)) (q (w 0x47c0db81c103be 0x368c101409d82ca 0xda42b64165813a 0x91c11e894509ea) (w 0x11408b85ff09f2 0x47c04e857102ca 0x45e4d68566813b 0xc141aa89270e65)))) (q (q (q (w 0x223c4288827082a 0x2e5c55b416592ee 0x26fc40a82e70e32 0x1d8c12d8b8f0e36) (w 0xb5a0d4c3050f36 0x29c20e0c4c90a02 0x2e3c0d488150896 0x20dc182857b0452)) (q (w 0x70440041a98692 0x1c14348893b0352 0x120c41381650da6 0x12841a488370992) (w 0x13c20b2c11f108a 0x15ec26481a98a02 0x22320e0c09d038a 0x200408b88150b4a))) (q (q (w 0xc9456e83550382 0x15ec2418165038a 0x2741a488370992 0x45e250885110da) (w 0x45c2bd85fd1281 0x128408f8015013a 0x136a08bc09d0692 0x132425384a509fa)) (q (w 0xb5a0b2c11f008a 0x21ca0e0c4c909fe 0x47c02281650bf6 0x1bc404ec09d022e) (w 0x6dc3998778822f 0x340188117008a 0x1294253809d0f62 0x96c6a8409d823e))))) (q (q (q (q (w 0x59608f8844822f 0x71657b85d71a69 0x182a0efc4c90a46 0xfc40ef41e385ce) (w 0x17cc41b80691a26 0x27451e849d0486 0x7ec3a841df8afe 0xe84633407580ea)) (q (w 0x8462b888c8840f 0xe4818b870005 0x1d613582f700e9 0xb1453e80030085) (w 0xe431886d0a96 0xd0c5c3890d0df9 0x164c2ca82590c4a 0x21ec1b58707167e))) (q (q (w 0x14b40018491091a 0x1f3c3cd8763058a 0xe431886d0a96 0xc844348075102a) (w 0x8a404e84470692 0x47c00a816503be 0x27410881df0822 0x1d62488c068087)) (q (w 0x17cc12181c51939 0x2e420b2c57b0bf2 0x275c1ba41c58a2a 0x77e4ce83a1040e) (w 0xafc0d187511a95 0x10e41b681ef03d6 0x352c6aa875083d7 0xb440344215913a)))) (q (q (q (w 0x21441a483ed00e2 0x80c114c09d0086 0x91c1b087328597 0x366a168c57b14aa) (w 0xe2c0f5880119b6 0x1abc0b281c50a4a 0x17cc1f684390fd6 0x2954121823d048e)) (q (w 0xb2c168808b0af6 0x21b441b8827060a 0x27402188510422 0x270c6cd42478452) (w 0x276a17ec863104e 0x200401c87eb030e 0x26741bf803305fa 0x10a4067816d0742))) (q (q (w 0xfb408f8355048e 0xc1416582d10116 0x21441148837104e 0x5b604e82110086) (w 0x7145ad82151029 0x10e40b287eb0a12 0x2bcc1d0838b133a 0xb440b6898f084e)) (q (w 0xfb408f884500da 0x20dc41383050422 0x8f404e85f30452 0xb2c2bd8a550486) (w 0x1a20b2c04310a2 0x36f419287b514a2 0x2144036807102ca 0x2222021c09d0086)))))) (q (q (q (q (q (w 0x47c02180450afe 0x15f46974043813a 0x5b6093898a82cb 0x10c0b28127097d) (w 0x25ba0e2c09d0bf2 0xffc1af85af03be 0x27408f850117aa 0xbbc60841df8086)) (q (w 0x236c34a870905da 0x1e6c3b188150ad6 0x846400825b104e 0x27a414480b50581) (w 0x9ac17b86af053e 0x21a42a8852d0422 0x71419181df0606 0xce2108c09d14fe))) (q (q (w 0x85656682f104a2 0x27453f821110d9 0xc8c0ef85848423 0x84404e8a7f038a) (w 0x4ec10682148453 0x2ab430c853309a2 0x282c384871114a6 0x21a440083b50a5a)) (q (w 0x1d8c3cd87cf1a5e 0x9dc1918303058a 0x47c02188450452 0x29fc0e2832303be) (w 0x29fc4368211013a 0xc8c0218165013a 0x49c11c413b838a 0xc7c137857d01fa)))) (q (q (q (w 0x10c09d8293182a 0x2b41fc413b813a 0x4ee09d820282cb 0x16542c983990c49) (w 0x2c6a0e2cbad122e 0xc3443d81c50a5e 0x77e5d6891700ea 0x2de419e82591599)) (q (w 0x96429885948407 0x6ec1868294841b 0x16040fe8d2e8423 0x183408d808c83fb) (w 0x2f7429980dd0152 0x16243e787630c82 0xb142238075127a 0x21144818b87002a))) (q (q (w 0x21ea046c851023e 0x29044e087a90206 0x1a0c106861b0a22 0x1b243668a8b1182) (w 0x1f3c3cd8763011a 0x152c428811f108a 0x23648183b510c6 0x61c04287090389)) (q (w 0xad41fc87eb08de 0x6544f482890146 0x14b437684d11002 0x152c3e7879b0ec6) (w 0x832042c2f704d6 0x6ec5af8a430e12 0xa54002800702b6 0x2112002c54b168e))))) (q (q (q (q (w 0x1e40a811f010a 0x80a042c86300ea 0x12440bf830f1276 0x1e6c3b180070a22) (w 0x1b5c162811f108a 0x1b344bc88c10c32 0x240c04680850d92 0x544318851127a)) (q (w 0x12003c3b5023e 0x2e1c03a854b03be 0x14bc3054005876a 0x14445cb887b0b26) (w 0x2bec042c54b041a 0x1d8c00286c10cee 0x7f41da87cf0f36 0x1d404e80430b12))) (q (q (w 0x21a4431811f108a 0x2d1c5728d62800b 0x1ea4098808718fa 0x1444520815b010a) (w 0xbdc135854b0c36 0x329c4008005102a 0x1b14377870700ea 0x1e6c3b180070cf6)) (q (w 0x218c41388690f9e 0x16240fe83b510a2 0x10c09d811f002a 0x36c0ee4005813a) (w 0x1443680078bfa 0x10c04e811f002a 0x85c10240058276 0x24940908129195a)))) (q (q (q (w 0x25ea03ac2f71522 0x306c2c04085826e 0x1a82046cc15063e 0x6ac0314103801a) (w 0x290c3f58897055e 0x192433987090b3a 0x8ac40085950d7a 0xc2968c6104aa)) (q (w 0x21a442887cf0ec6 0x111c436831f10c6 0x1d440a8549108a 0x27460a8233063e) (w 0x10c002813b002a 0x2a9c1294003823e 0x29403388b70782 0x175c0ff8524800b))) (q (q (w 0xe346548cab185e 0x1203ac5790be6 0x1603a8d2f0646 0x1d60018043013a) (w 0x117a052ccb317d1 0x67208dcc95089e 0x1a342b984c9064e 0x56e2ab83b28277)) (q (w 0x240c49f804f07ed 0x6ac0d48800809f 0x19ec34989a9171e 0x13c2308c72833b) (w 0x24fc13d87cf0f36 0x209c264819d05ca 0x28c05f82fe833b 0x113c38c874102ae))))))))) (q (q (q (q (q (q (q (q (w 0x20520d4ccd9113a 0x21b41c581a9033a 0x47c4228d8d0236 0xc0c2b9883710a2) (w 0x1a34697816f02d2 0x10c264813b104e 0x1d404e811f002a 0xd7c27b411b8006)) (q (w 0xe346d485290d16 0x542b984c90236 0xe08f800300ea 0x5cc0b7820f0841) (w 0x39c601401587da 0x146c092845280eb 0x1aa08dc3ed19b2 0x3961b1842101ca))) (q (q (w 0x34ba092cd5d15e5 0x5a61f6836302da 0x140b4835d03f9 0x191437c850c82d3) (w 0x205416e894d03e6 0x24943f583810bb6 0x39c2a4845f08b2 0xc8c45e812701b6)) (q (w 0x33c08f884507da 0x2534308864281b7 0xe1c3a882f3102a 0x183c558845f08b2) (w 0x2edc07283030fd6 0x209c08f884507da 0x36c0928d2f019e 0x21b429681690842)))) (q (q (q (w 0x1c002886907da 0x1e0018043013a 0x23406dc4ed1809 0x2361378c151a5e) (w 0x3241678a2f1029 0x1d4406780e90fd6 0x115c22f842108c2 0x1404683cf07a6)) (q (w 0x305408f884507da 0x10c04e8007063e 0x21a42c680058006 0x5cc1b08420800f) (w 0xb22046cd2f0d1a 0xa3c072c6950146 0x93c10e826d067a 0x98c0c381eb057e))) (q (q (w 0xdb43f586af0396 0x11e42eb85db0872 0x288421484610ea2 0xfb452a85f302e6) (w 0xc140458d2f108a 0xd5417e8801023e 0x20dc6c68827011a 0x1fac08d8c8c8117)) (q (w 0x21141f6808b00ea 0x20dc1828d2f023e 0x1a1440a408b904e 0x5cc3f58a550236) (w 0x209c045842101ce 0x34bc41b811f108a 0x2bc69984e08117 0x301440a81ab05ca))))) (q (q (q (q (w 0x1d43f58d050236 0x20dc08f884507da 0x3c4210835510c6 0x4ec1938a550a92) (w 0x10c04e8d2f0116 0x1d600380050006 0x1d41c6835d1499 0xe0028003000e)) (q (w 0x206c55e86311b2d 0x3732002c83b1056 0x201c3648a131516 0x14b406c87cd0836) (w 0x20cc41a88190fba 0x169c5fe4007905a 0x273c42640759416 0x1fc2045c2670ba2))) (q (q (w 0x2d6c4028a1300ea 0x1d641283f50fb6 0x177c2f182251929 0x1c03a808b08c2) (w 0xda4181854914fe 0x13a42df8b51000a 0x15cc46f8015064e 0x17ec2fb80451112)) (q (w 0xc0db8355013a 0x16bc47c4005823e 0x53c27e820709e6 0x6dc021800d0f62) (w 0x2742fd895114fe 0x1408f8003008a 0x6dc0218328800b 0x114444857312a2)))) (q (q (q (w 0x17dc0028327023e 0x261c04e80030bf6 0x13fc4fa4003800a 0x1e2b88d94800b) (w 0x17da00ac57f0be5 0xc9409d4043863e 0x15ec6de40758d1a 0x2360018ca28117)) (q (w 0x1a8a04ec003105d 0x39e42e802d017a 0x39c080864f16dd 0x16ec20340e78146) (w 0x151c18983af0512 0x115c3a0821b118e 0xfa427d82d30bca 0xb4090812908ea))) (q (q (w 0x9ac548892505ee 0x46e5fd830316b2 0x1fb41d780e70819 0xbdc23a85e507d2) (w 0x88c02b40e7805a 0x9ac1458703018a 0x1a545528100823f 0x200c5cd8bfd0146)) (q (w 0x39c08f82b70b76 0xb423a8c890bca 0x21bc3f6818705ee 0x2ff462040e797f6) (w 0x192c34a81050336 0x1a0433e848d0922 0x39c41c89e112ce 0x1e7c5fd886f0236)))))) (q (q (q (q (q (w 0x61c06c84110fa6 0x1752073c8290fda 0x211a082c7ed0786 0x20e417281051676) (w 0x1fb40c38c57102e 0x41640b883905ca 0x96c15281c31005 0x21bc5a6833f0606)) (q (w 0x1a4c4ee8445030e 0x11442385d5127e 0x205c41c82e50fda 0x323a082c105019e) (w 0x21bc57d819b138a 0x122c33b86190daa 0x1bfc36089030c02 0x61c2318bc719aa))) (q (q (w 0x1fb4423879f0ece 0xb4222411b902e 0x217408d85be823f 0xadc15888290576) (w 0xadc15d811e824b 0x291a08fc2b1024a 0x1202092c1b511aa 0xc25a413b8762)) (q (w 0x172c437414f895e 0x9d20cec5fb02d3 0x103a0d4c4c909fe 0x30c2ed889d06a2) (w 0x13fc2e041c597b6 0x7760108c168397 0x77e45989d51b21 0x3d20f5c5cb10b1)))) (q (q (q (w 0x3fc13e40f588ce 0x198c33b829903a6 0x74e37086eb111e 0x7f633889a1108d) (w 0x1fb2101c2730505 0xb944dd8519058e 0x28c5cd8b0a840b 0x81434a867104f6)) (q (w 0x18045ac886f05ca 0x205c5ab88390b7e 0x81e21e85b51872 0x18ec04482eb0165) (w 0x187c14c827904fa 0x1bac01a867b0cee 0x134c37281d314ca 0x200c432819f036a))) (q (q (w 0x10f4103850709fa 0x20a441c834707e6 0x16d461c881716ae 0x2ce29b89ae8113) (w 0x2bf41ea81db1879 0x23c0768b9b0966 0x74e56788f314ee 0x81e28286011661)) (q (w 0x8365cd847516f9 0x215a107c3e71109 0xe5210ac5c90b96 0x24c410242258036) (w 0x20a441c8b5913be 0x2062114c86f102e 0x8ae40287db1702 0x1cac33e86191ad6))))) (q (q (q (q (w 0x296c11483fd0e4a 0x102403885db0662 0x5d455880f30966 0x17ec21983e70906) (w 0x2c0c11440f3819e 0x33c2fd80990462 0x83e219820e8467 0x8cc2ed82610655)) (q (w 0x1240768099001a 0x183c2fd8057041e 0x1261a880f311b2 0x12423f86c30b55) (w 0x171415883a3040e 0x141c10584331202 0x2e240ba8ab08093 0x82c0248b9b08ea))) (q (q (w 0x141c2e282b11202 0x98419840498866 0x26619b8bef1a92 0x3b641a895d1061) (w 0xff43928a430b9a 0xb945a5820481e7 0x21bc40b883916b2 0x2dd4577809901e6)) (q (w 0x2e6c10684a30146 0xd442fd843307ce 0x184c34a40998906 0x22417282051572) (w 0x21bc40b883916b2 0x3cc470817107ce 0x238424188ed06aa 0x2fbc10182da8113)))) (q (q (q (w 0xcb41a880890407 0xd5404c84b302e2 0x23b41ae85fb11c2 0xac41d182070092) (w 0x82c21989010b8a 0x2d2c4dc40498a0e 0x20a441c818705ca 0x314c07987ed102e)) (q (w 0xd5452b84830996 0x24c68088e10b6a 0x7840518b75011e 0x102c1ca80c708fa) (w 0x81c1f380491682 0x240410583a30bf6 0x10cc28385c50562 0x171410582b103a6))) (q (q (w 0x10cc1d185fb0a0e 0x226244881e8093 0x207a040c081020d 0x1e2442440938622) (w 0x31e2e688188133 0xeec68140f39052 0x5bc609410796b2 0x28da0b7c2df05b2)) (q (w 0x173441741d388c6 0x81e51c8846840b 0x78a105c5cb0fc5 0x25e451141e385d2) (w 0x172c41442338dae 0x614099833e847b 0x20a4001881e8267 0x1f4a121c48f090a))))))) (q (q (q (q (q (q (w 0x20e2123c7bf0006 0x20a442987ed12ce 0x94650e84f2849f 0x12c2129c9fb0275) (w 0x2ff212ac42502ea 0x7fc57b42598606 0x172c626426380a2 0x96c0cf866e84cf)) (q (w 0x99c3e0427b836a 0xa962e78102853f 0x341a9826f0789 0x1f0215fc2b3136a) (w 0xc2ff8c350d76 0x118c36842c9801a 0x28c402287c1001a 0x1b4402287c10932))) (q (q (w 0x2be2165cc4d001a 0x123c1978a3108c2 0x13e427585b1054e 0x23a408c80310596) (w 0xafc34e88f50f62 0x3436882c9189a 0xafc4458c46857f 0x51c5e742bf8c02)) (q (w 0x51e15f8c4d0c02 0x17fc61a8c250205 0x53c0a389810006 0x51e00682bf041e) (w 0xc401584370f89 0x1f1215fc503001a 0x34018802b0a06 0xb2e2428a368593)))) (q (q (q (w 0x313400187c108c6 0xb24221869d0936 0x2b54623800d0da2 0x13541334147828e) (w 0x5140954267828e 0xfa4006899b0812 0x8ec1f484751972 0x10f41bd835104ce)) (q (w 0xac281814f028e 0xafa095c00d0062 0x4ae006812b041e 0x3444283ed053d) (w 0x249439c85e2828b 0xcfc181825d05c6 0x130436f861917fa 0x120c530869d030e))) (q (q (w 0x1f0410786d108c6 0x23d4216888507da 0x4ac007825b0062 0x2f243334147801a) (w 0x50c4dc833d029a 0x178a0a1c1790312 0x32e065815302a2 0x43c0bc81670285)) (q (w 0x51c08c82bd0196 0x16cc0158d4d04b6 0x83c36884630906 0x3c44283ed0f82) (w 0xc447a842d0256 0x462065c293001a 0x2fc415b869d1462 0x1b4423184830196))))) (q (q (q (q (w 0x22141f687c1041e 0x3401888f5085a 0x512065c1450bf6 0x2d6c34e41438aba) (w 0xe1418186670232 0x1b2c3d680fd11d2 0x16cc0a281430196 0x23d43d88885085a)) (q (w 0x3410786d10062 0xa943e040cb886e 0xc43d880030e66 0x23a408c40fd801a) (w 0x177402241438d96 0x173411d81030cce 0x136400685cb0b92 0x40e0658c4d029e))) (q (q (w 0x166a017c4fd005d 0x34095802f0206 0x40e5188142805f 0x127c1bb853f0845) (w 0x4620a1c0310056 0x29bc29582e311b6 0x4ac00785df0bc6 0x2cb43494145801a)) (q (w 0xb8c12d83390232 0xa0c0f0889b1692 0x264c200840508fe 0x16041818143028a) (w 0x3c2fd88890bee 0xbc065814f0256 0x342838d4d09b2 0x1ec451b8102801f)))) (q (q (q (w 0x32c623848511ea 0x1b4423184430d3a 0xc3e0800d087a 0x3e00780cb805e) (w 0xac00780cb0751 0x36095800d0062 0xbc00680fd0b35 0x3e0cf81d0801b)) (q (w 0x1bfa015c00d1a5d 0x2bf41d4402f88c6 0xd8427e8a770197 0x19c00640fd8866) (w 0x2d4081c06b00d2 0x9ac17b82b90516 0x4ae0a984128233 0x9ac5f3821b00ae))) (q (q (w 0xbdc2f085e30762 0x4ae028812a8287 0x15c56880911691 0xec4135812b1136) (w 0x4ae17b85e10bc6 0xc0a2c4750059 0xbdc2f1812b0286 0x50e06287408257)) (q (w 0x17a42e5855310b1 0x53624d820a828f 0x5340b3c5cb103d 0x21740e987ec829b) (w 0x2c040a68829108e 0x74e5f6884882f3 0xa241458d4506dd 0x207c156829d188a)))))) (q (q (q (q (q (w 0x172c3f188550936 0x28dc411420b84d6 0x14942e4820f8fce 0x11841988071071e) (w 0xbcc204816f0246 0x16ec02a8223042e 0x299c1458413055a 0x5be13583eb017a)) (q (w 0xab4145820b0f49 0x2c04135816f029a 0x2441678412829b 0x40c13582f7124a) (w 0x34ec1408aee82df 0xfa40a288b70c2a 0x40c09585fb005a 0x10242308a368417))) (q (q (w 0xa2c15685bb1052 0x22fa111c3eb017a 0x20a436b82ad155a 0x211c2318a370982) (w 0x21743f681870446 0x9ac17b816f029a 0x82c58081030232 0xa2a0a6c12b0bf6)) (q (w 0x5340e94223855a 0x536105812b0bf6 0xb7c03880971491 0xcb45228d450662) (w 0x2f453384330092 0x4ac2fd826b05ee 0x5bc08183ef0416 0x144240839c8477)))) (q (q (q (w 0x9ac17b841300aa 0x120431a425d8416 0x1e3210dc0550436 0x215423081870912) (w 0x18d43f28865107e 0x86c50687410992 0x28c06480b905be 0x46417b823b04ba)) (q (w 0x16d4105812b0bf6 0x534135810307de 0x2834028821a829b 0x99e13582f705be) (w 0xf5c1aa8a7b0829 0x3ac47480cd0356 0x2c0425681d302f2 0xab422885a0819b))) (q (q (w 0x13642da851d019a 0x86c02b83a50756 0x1d0431a826b05be 0x23c06482670172) (w 0x82c0a6825d012a 0x46409585fb0206 0x10dc21440eb85ee 0x334075833114da)) (q (w 0xe941d585b50a3a 0x86c02b87410c6a 0x23c16f826104ce 0x97406480950172) (w 0x17ec08c826b05ee 0x4ac0a6820b0206 0x1c4198408f82de 0x1542bb812306ca))))) (q (q (q (q (w 0xab45b085b90b76 0x2f411d828b0826 0x53426c816f011e 0x4ac2fd86010206) (w 0x1fe2047c2f704d6 0xc9c01540b9911a 0x1fa42e387fe819b 0x1ff4158882281d7)) (q (w 0x9c14c877a8207 0x12a4015412b804a 0x5ac088414d8956 0xe459480e90892) (w 0xc9c126802a82d7 0x11cc6b0416f864a 0x4d4450836682f3 0x1a401541d390a6))) (q (q (w 0x1b9a033c06700d6 0x118c40f406982ee 0x82e1f8806680d7 0xc427b8069031d) (w 0xac0e3837280d3 0x10ac12a8426831f 0x200c67b8838838f 0x19a10dc8651052)) (q (w 0x2ec033423b916e 0x9362e488568177 0x9560db83ad1601 0x219a12ec5cf0fcd) (w 0x2cd2133c8590b9e 0x185c263833d05de 0x404095896102c2 0x193430c86d504ce)))) (q (q (q (w 0x1b044818187111e 0x3ec05789a50d6e 0x1f8c24287e08203 0xeb458281010b8e) (w 0xc8c01588cb0af2 0x10c2fb824b0606 0x23c23082550be6 0x20ea080c483036e)) (q (w 0x40441e8485075a 0x28dc41d4101836e 0x97c1d687df1036 0x5320b0c4610b8e) (w 0x12ac01542558af6 0x582140c5f717e6 0x254c14041618202 0xc8c190802a8503))) (q (q (w 0xa064a982810507 0xa264068a310fc5 0xa7e66a829d8b96 0x40404784610502) (w 0x6dc0e582bb02c2 0xafe0db829e854b 0x1324439817707fd 0x13fc2b98a9d0382)) (q (w 0x76c4c983788383 0x31544a883d1078e 0xb2619183210056 0x15f40a78171097d) (w 0x70416485f50bee 0x72c15d82a5057e 0x404047846109fe 0x22bc42541c182c2)))))))) (q (q (q (q (q (w 0x202a152c80f0fca 0x2a6a15fca371462 0x2414054804f0dde 0xb8c45487748593) (w 0x29f41ac83570592 0x15240a781591b5a 0xa942fb85f507aa 0x1f8404787d908c2)) (q (w 0x5663b787a30e6e 0xb2649e89031979 0x19ec3628cf1168d 0x14ac541804e859f) (w 0xb4648182c907f2 0xc8401583b5059e 0xa940ac83030646 0x1e8c39b87e108c2))) (q (q (w 0x74c04787d90ede 0x1f643f189b10b96 0x6dc0478461057e 0x70414981610202) (w 0x20120acc5c7075a 0x97c0e0c7db1462 0x40404784610b8e 0xa7a0acc15902c2)) (q (w 0x255410389551802 0xa966688158853f 0x17842d183e317dd 0x97415fc53d0ad2) (w 0x22bc3f185cb03a6 0x283a0e9c1b708c2 0x203424d8817057e 0x6dc04781d30fb2)))) (q (q (q (w 0x202c51887e083a7 0x704230808f03a6 0xa7c2828113054a 0x1184047810102b2) (w 0x295a080c161036e 0x8f440f4113874a 0x5860b4885882b3 0xa720b4ca271019)) (q (w 0xb1c66a8a391602 0x17ec04784611602 0x81a0e0c1b70202 0x74e0db81010bf6) (w 0x323a103c3410381 0x240c30c86d50336 0xbbc17683f90d82 0x100c0448093169a))) (q (q (w 0x1e2c3a98495086e 0x1f8c0578489030e 0x1142044c48910b2 0x46c414825d8562) (w 0x17ec2e5811b90ba 0x23c08081c1040e 0x46c0448289036e 0x18040478461040e)) (q (w 0x7040db81010bf6 0x4042fd816903a6 0x30ca044c1b7011e 0xf2427a410190ee) (w 0x68c1978c190496 0x31240e1828d02e6 0x116c2838269188a 0x23c127811b93ba))))) (q (q (q (w 0x4120b4c71d08a2 0x3354231885d005a 0x5ce1f9871d02d2 0x70642e846319a5) (w 0x2b04088806f06c9 0x44622180390a0e 0x5cc02282c70381 0x114585417387e6)) (q (w 0x23c41c816907e6 0x39a0b4c2b707e6 0x2c0404f871d0236 0x214c04783f302d2) (w 0x211a08dc2b708a2 0x5ca08dc11b0976 0x5a6228811b1602 0x114016871d0209))) (q (q (w 0x4161f9811b02d2 0x41c16181b71601 0x2bc42981df01b2 0x47c41487ed086e) (w 0xfcc08282b10576 0x416283811b102e 0x2ecc4e08bf51931 0x24fc34186190dae)) (w 0x1b14366897908ce 0x217458080d1146e 0x214c06c879f0ece 0x11f830e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089179),(2,1153058409308135593),(3,1153061708514123951),(4,4694479746510668768592991844756125025067646980),(5,1153058408503115989),(6,136903023509662),(7,1333094629981364262),(8,1062978720179380399),(10,1153061707843354799),(13,129758010237125),(14,188022595969094),(15,10330568524683647590420),(16,15906611389),(21,13825851550),(22,1144051209248342203),(23,409874298891960345),(24,1630354),(26,17716936713),(27,17717067785),(29,11275534473),(33,1153061707239088311),(34,136904634491092),(35,1044962122310475815),(36,136903627808937),(37,162730741145638),(38,169328347734036),(39,1032469801194075023383621402630),(43,13691617436),(47,14942214005766452543494),(48,136905372401817),(49,1148520721666203814),(50,124259244089522),(51,146),(52,589329282504820466385971306642),(53,981884780566716470),(57,1540281106178498585),(58,9408897950512796254391),(63,193141617416390632146481496068),(64,1535745066797269000),(65,4169459615995024244768),(66,6490650872100448491264702219862020),(68,1121517817478733993),(69,1148547112495407279),(70,15705268410),(71,16711639221),(73,981884782848458815),(76,8043744286523381202967),(78,140200215527482),(79,1144051209986597076),(82,732933047292462043995487666234),(85,127242578699645023422644228),(89,14315182367881767813124),(92,11364176226488867577909),(93,14295474325),(99,102266796236854),(100,116558635663509),(101,8855482113104178364552),(102,1148531167496429742),(104,1540281106178695193),(106,571695480213794361871858718149395248889860),(109,77077839584549566758142111),(112,10256632915856673923090),(114,176481616232533),(115,628948803669737849247849496663),(117,9445854493995417534488),(118,108207716328594869120974906),(119,10330559516384881221640),(121,139650460467254),(122,1585318751988064281),(123,1391674411291320345),(124,963870386419851410),(126,9187559539625948782728),(128,70126220825224439517225110),(129,9187532492732100952104),(130,1144051205892194389),(131,139650460467263),(132,75264192600717190279889064),(133,2810167),(134,140203907670206),(136,616566683599762400043309670550),(137,121510666264775),(138,9445818463006825767088),(139,10921661504062839095320),(140,136901748498585),(141,1144051206697853054),(143,628939434309916156165611757593),(146,4058747597217511841828),(149,20805238791),(153,175925081907227),(154,102768066568079616644972597),(155,175926021586973),(157,1067474622353146012),(160,129660688624812113319378964),(161,1067482318598742165),(162,1144051209382617275),(163,115461271192207011437330494),(165,972894631594565790),(166,140202699579566),(167,122609909481630),(172,139652607950902),(173,1612350795918270511),(174,188186834760201105790816354310),(176,139654084640880),(177,7220805236920506040623262741954566),(178,1531274456545337369),(179,119858982281270),(181,65289927304998759641194649),(182,70730351788228314702241951),(183,9408884439711833579689),(188,8080633286466282553497),(190,1585318752055189529),(193,64473561576994006739839920486821789700),(196,10805821596),(197,10805821592),(198,169328347815956),(199,69823805015468935696679070),(200,77380660686673759569354777),(201,1878024136908111907),(205,1441214006856900640),(206,1157562009538920539),(210,11544101029),(211,12080971941),(212,9187537021625664159913),(217,1612358492499599401),(219,136903896236219),(222,14462490573459618586658),(223,162739801882641),(226,77682671361683261480124569),(227,574474002033400409435856814278),(228,126455515512999),(229,1153058409308160169),(231,508967238280585257),(236,17181794485),(238,1153043014937452725),(239,391847256132886548),(240,14832804012),(241,14499483149046451929092),(243,871606510430330940701612425248),(244,140754199945369),(245,131956026105968),(250,55012766376999029874057270),(251,4694479746510526752110777150920610963936821252),(253,9408686257138100986029),(254,127248814415261559352107033),(257,959378883568165018),(258,119859250716762),(261,1794259),(262,66196658576722972749758616),(263,70728875746904060782674007),(264,170431214968879),(265,140203907522747),(266,15705260159),(269,93701123002053386583736446),(273,9187325326054764462228),(274,1062977619862683861),(276,628948804444519115293795008534),(277,96720928577719852359213110),(278,571695480213794367312541464811427097264132),(279,1333126515751460900),(280,855786745484386458),(281,1589822351347212313),(282,162730472669201),(283,170431751839791),(284,8633932013241554550938),(285,122060556427451),(286,139650191286326),(287,77380144848956864553386152),(289,100061934182454),(291,8456454161),(294,128657491222618),(295,76774685589762096732553310),(296,72241878051680066446213288),(297,8855504637149964878036),(298,1148549312391405783),(299,267919925828286292564210884132610034374600720658776068),(300,1441256891702648857),(302,136903627563177),(303,140754199961769),(304,846779546229661850),(305,1071985919098577069),(306,131953275027624),(307,131957100593264),(314,75264192600716638376313001),(317,77380660803777245485637673),(320,1153061707843297467),(321,140201558532283),(324,65893098681462652041642069),(328,6936804533563641110676),(331,102765483884312005328994389),(333,210470662604424519479910858758),(353,3468379745757778092054),(355,16711491737),(356,1032474637155720488923407974406),(357,414381199336071193),(359,8437737439180154530426156308627460),(360,1032519367411046230202872102918),(363,8671014676765800259753),(376,188185324230183448801647394820),(377,7527113854721228750996),(378,76772988336154137770762293),(395,103908412661796),(396,122106156644342787438133278),(409,463908148705927209),(418,9445813958307485270196),(423,1459212463857246274),(429,1468229558850871362),(434,72544109502074627628318856),(440,6912925703),(449,973127259744996222755227697156),(450,75263565298804501731590297),(456,56221765983597650670051386),(458,120411020501188),(459,193520355352645),(464,16107839691),(465,140754200207529),(468,8855482109255216578696),(470,140754200223913),(475,2292127712471325035389964752306180),(476,169337474687012),(495,140754601893951),(498,131955422773452),(509,21475328017),(510,115461271246282647860666462),(511,8781695141208057561246),(513,136903694672041),(526,229254349103172),(538,8670825501388973662362),(552,136903627571369),(554,71032767728592055201939643),(557,136904701288601),(564,1531273906789916740),(587,1540287703517159503),(589,69824827285529),(604,9187518984687434784937),(605,136903493329065),(607,1053946778959995034),(621,8560329705973794463902),(627,1544782505105088537),(647,1153058408100077721),(652,96723437271833792643317820),(669,277331515939561721611654660100),(673,3800452665381587591190),(679,1121516718034165913),(685,4169356006265224241177),(687,175926021685277),(689,1720444883556876335),(690,2555858464789129534723152861593606),(707,50583239688228),(718,6896781920933711296620748312018948),(720,1121522763334852776),(731,11806753960271714664496),(734,72544035516921255206125680),(739,140754199847065),(770,10330996419976038088712),(771,7859159751647963676825),(772,14499438098204019703812),(773,14499483139698522718212),(775,100065961246871),(780,3547457),(784,3252489),(786,2292105426830165765949484571869188),(787,14610163604140780027908),(788,970579147049783329211019296774),(790,193520355475487),(791,14351918195407746891782),(793,14610172612439680614406),(794,129757137559733),(796,3514711),(798,3186967),(803,20669964333),(805,3514649),(806,3547417),(809,3186987),(811,140754602934335),(814,3449129),(815,3481897),(817,3547433),(822,139654151905466),(824,3449141),(827,3547445),(828,188026622558295),(830,3449143),(833,3547447),(835,4685887373722404691993),(837,102266125508775),(844,175925887361063),(845,128658297209010),(851,3219781),(854,193520221216799),(860,169328347815977),(863,187473980727337),(865,1237141),(877,119861331796058),(881,37387422310436),(886,4169459615997909983273),(889,59377654865961),(895,414377898519330841),(896,34156139324222143325405216),(902,195720317870121),(905,6937317024745032777343607339614249),(906,279256165937184806),(907,3800299527601094262825),(910,136904701313177),(911,136904701550776),(912,1153061706769293471),(913,1148521271623344298),(916,140204444549336),(919,828761849185239188),(920,1058470172212977850),(921,1148547113099509926),(922,130307900022971),(928,15906726044),(932,229251731496980),(936,14832853164),(940,16175177884),(942,1121523315305283753),(949,569483248557709473859642834972),(958,968378385838825619),(960,124259109609619),(968,6936804533563573993620),(972,423386197419933718),(980,2089303612203088261587729672962052),(996,26297272802366881110859801),(1002,1153061708111470767),(1081,1153061708111863998),(1084,7969961829224420925593),(1085,14462598659850004201478),(1086,1582191371073917402547305542893572),(1088,1121523315708190930),(1091,140204444598462),(1092,140204444598494),(1094,169328750534697),(1095,3383607),(1096,1153061708111732943),(1097,46733271146525),(1098,14351864145614343290884),(1101,140753260478620),(1102,13691756725),(1105,1531274456545533971),(1106,129208120131762),(1109,37386952450068),(1110,1071986469458731210),(1111,28413151353713248679927833),(1112,1396172513494884393),(1113,1396163717401862169),(1114,3481957),(1115,999920078253678739),(1116,544759813722670512407171031194),(1117,140204444541141),(1120,3481959),(1121,2941239),(1122,108205871442513919176720487),(1123,139652943757487),(1125,140203907596495),(1126,23892369444),(1128,17181548747),(1129,136904701304985),(1131,4169459613245909671977),(1132,122060220833999),(1133,4169450583507002105897),(1134,131404995747998),(1137,3383655),(1139,1121523315238027414),(1141,855784546662473897),(1143,1040455773166313638),(1149,3383679),(1150,2924853),(1151,1387249430033768484),(1152,1121523865061073065),(1153,3416405),(1154,414377898989232148),(1155,187470289600532),(1156,2924885),(1157,59379332710420),(1158,3514709),(1162,279256165802967081),(1168,128657491050555),(1169,139654083772475),(1170,104466155479194),(1171,170435509993527),(1172,1144036913717887150),(1173,136903694655657),(1174,2629929),(1177,990910679573217485),(1179,2548009),(1180,163281637924902),(1182,3416421),(1183,3416373),(1185,1153058408301519029),(1190,1261054628464893974),(1191,1071984270166999255),(1192,1153061707843354831),(1195,1148521271623344282),(1196,8781695141208057634985),(1197,1612358493171146790),(1201,1720444884227842110),(1204,1121523865061089461),(1205,194069977014292),(1208,71939794188723605458084010),(1210,6973698021711395790996),(1211,3383639),(1212,3449175),(1215,2531625),(1218,227062506569815),(1222,1153058408301502617),(1224,1153058409979224233),(1226,140752119775435),(1227,70126220762173494508462216),(1229,999920078253891738),(1231,59377587757097),(1232,1387155418501259289),(1233,195720318197837),(1234,1531274456545533977),(1237,14315015698961427202052),(1238,67405510600343111440179366),(1240,51682751193117),(1241,1950085029682249736),(1242,140204444623001),(1243,153933305790472),(1246,28253716516),(1247,175925551824927),(1248,170430141227039),(1250,175924880646176),(1251,911220592425490498433657045040),(1253,175925887369241),(1260,112712626946228),(1265,1153058408503091386),(1266,1121499673590669476),(1267,140203907711164),(1268,102816485245076),(1270,1396185709312139289),(1271,486439342995439636),(1272,7969822187946138304648),(1274,1153058409375244457),(1282,8523251547150365376681),(1283,1585317102452645968),(1285,1657386792662171689),(1288,119858848063540),(1289,140754199945385),(1296,990912328639176863),(1297,1540282755446136857),(1300,188025011888150),(1302,193520355475481),(1304,423388948212391961),(1307,423388948346626073),(1309,139653681676340),(1310,1148544913472209071),(1311,3468402264857574424644),(1312,1612349146650828835),(1313,3449191),(1315,1612349146650828841),(1317,1387155418031357977),(1319,136904768676024),(1321,3449189),(1324,140753663516892),(1327,3984960624771434192937),(1328,1153058408234393753),(1329,195720317935657),(1330,15385557452105359728676),(1332,140754602672239),(1333,990912328840634522),(1335,140753260740789),(1337,136903694680233),(1338,1603343596931948585),(1340,3514721),(1342,495452590168531014),(1344,131956026589296),(1346,9408839380075791401135),(1347,105015844110507),(1348,1121518367436087494),(1349,3481969),(1350,1724940787072499760),(1351,71939794188730202729169068),(1352,104466155479210),(1354,124258908332215),(1355,1153058408234418345),(1356,999917328870793366),(1358,1153061708111864030),(1361,4868308207292998783531895990222901),(1362,3449113),(1364,8486331036855090610326),(1365,22885007428),(1366,3449173),(1370,1657386792527724585),(1373,76773504971112083230613572),(1376,1121489226686472342),(1377,1044962122310475847),(1381,8670825501939333480623),(1385,1058450378587521197),(1387,120960977461407),(1388,8154316667875466035357),(1390,1071985919434211494),(1402,140754199969945),(1404,140753663393979),(1405,169330495365149),(1408,139652608213087),(1409,14631256191),(1411,22817710157),(1413,17047437371),(1414,1121518367436062903),(1416,23623090193),(1417,140754200355032),(1418,139650057699387),(1419,140754199961753),(1420,1153058408100192409),(1424,995415378645057725),(1425,1441214007192395801),(1428,8191327264458147291289),(1430,15385557452105359728681),(1431,9187518994583777738920),(1432,1153058409375523029),(1433,486426146708422676),(1436,1085496718383702214),(1438,13134590733973505613865),(1439,202317723713613),(1440,1121517267924459716),(1441,1873523836016967716),(1445,176475643224084),(1447,1053964920902049951),(1448,140754200354969),(1449,140754200355031),(1450,1040449725516685462),(1454,119996808533136885667880984),(1456,136901614280841),(1463,188022595969046),(1464,235851553144864),(1466,98966449619093),(1467,1333094629511577608),(1468,193520355352608),(1469,990912328639266975),(1473,124259512279187),(1474,1531274456545533981),(1475,186922681409565),(1477,7933050311282644942999),(1481,175926021586969),(1482,1121527164602958039),(1483,279798931323641768027426439172),(1485,120411020501140),(1486,120960709206212),(1487,65139311481449363752120152886060646406),(1489,2892097),(1490,9777116656828877504516),(1492,22951944199),(1494,202317723713553),(1498,633902376736029476273035395222),(1499,1148544913002586302),(1500,973113960970563035043134046212),(1502,9408879931715770310831),(1503,117579473290159396143366150),(1507,1531273906789720089),(1510,139653681234011),(1512,1085498367852232874),(1516,7859159753297432559769),(1518,195720653479981),(1519,170432825581606),(1525,1396185707164540963),(1527,13691756731),(1531,13578199816264370020399),(1532,1724175665335251888982071854546948),(1534,1441214007326613529),(1535,1333127614860410916),(1536,1153058408234295449),(1538,9408807852129016660127),(1548,131954214576300),(1549,140203907596478),(1552,140203907522741),(1554,14631256171),(1555,136903493345449),(1556,1153061708111864023),(1557,279256165802967076),(1566,1071983719336976550),(1567,1148547112495603902),(1569,2292112849937298661624139822972932),(1575,14429905047),(1581,792351145424765184929977245737),(1583,8855491099960051826815),(1584,508967238213476393),(1585,124259109847223),(1586,1148544913002635438),(1589,8634067138824910708890),(1590,140753663074477),(1596,129757137699003),(1597,2924865),(1600,139654621479007),(1602,1144046261109653599),(1611,1950120765219479577),(1614,1062978719843868847),(1617,17047568570),(1623,6936791021115222990996),(1625,837768498012176421),(1626,846777347407683748),(1627,8117540287063797244057),(1629,17047683258),(1642,76774611775747709710614620),(1643,1144016572014461054),(1648,1017932277471658171),(1651,1269911),(1659,1396172513293557801),(1661,972895731106496695),(1670,131953878622320),(1679,108205576281092440699232308),(1682,572019281995685929),(1684,139653681725498),(1686,67405768890801585246396594),(1698,11476992165),(1699,24025817095),(1701,129757137698997),(1703,21475344401),(1707,999917878962176153),(1716,129207381754012),(1717,170432825581590),(1718,1080976073439567984),(1719,1058466322579955899),(1723,8855500134100428792012),(1724,579422437386283572173777305752),(1726,881445952104505549421138804742),(1727,1153051812507123899),(1731,14429659287),(1737,70729023446991526161137722),(1746,631421964218832994419017760942),(1750,1080995317913796767),(1752,846777347407716521),(1756,102766516906484831129141302),(1762,93700385060214147364929591),(1767,111230030679463161708249146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108727 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dd40ef83030405 0xe545cd83510146 0x1fb406c8229023e 0x21bc02488530576) (w 0x141c21e85bf0c02 0x4144238c271052 0x10f42e2811b102e 0x4162838105108e)) (q (w 0x2c0208dc46310b9 0x214c047824f01ce 0x47e18d843481cf 0x149a0b4c3ef00cd) (w 0x5ce2d78523079e 0x2fe20e0c26b05bd 0x19a0e9c62716ba 0x9b403341df84e6))) (q (q (w 0x42e08580d08407 0x36b4103c3d5029d 0x8a62fd85f70bea 0xa2a125c0030901) (w 0x178205fc0bf0556 0x2152136c5df1642 0x1bc5c5428d99ee 0x32c1d48427085a)) (q (w 0x1f54390802a8197 0x4ec2f0429d9122 0x944277413b8bc6 0xc241738c4284a3) (w 0xf540e3429f860e 0x10dc27e83611102 0x2244c88300838f 0x15423e83ab047e)))) (q (q (q (w 0x23211fc60102aa 0x9b4001809f1672 0x87c2d6843d06d2 0x16fc11f805717de) (w 0x18042ef85e102aa 0x30944908832811b 0x1d4429e808f013f 0x205a11fc08d0a8a)) (q (w 0x1afc09a42a585ea 0x110c10a88171006 0x7843a884610a56 0x14f430085bf0a8a) (w 0x27a09ac08d047e 0x1d4401082bd12ae 0x151429e87590292 0x17040468135136a))) (q (q (w 0x17ca010c23f0c02 0x27a09ac5f502ee 0x1d4429e80210112 0x86046854503c2) (w 0x85610a8bcd10b9 0x14f411fc003013d 0x18040108af9011a 0x8ae1158828857f)) (q (w 0x8457c82bf0cd9 0x19a010c08d0c02 0x8fc651408d8142 0x2a432d81d28143) (w 0x1ae457d827d05a2 0x14ea11fc34d033e 0x140c01042bf970e 0xb4605789068043))))) (q (q (q (q (w 0xb4e2f089d904d9 0x2a740bb8731029d 0x201a173c4c910e6 0x20bc41587dd178e) (w 0xa062fd828085d3 0x122443585fb0759 0x215c40884631462 0x17ec08242eb8fce)) (q (w 0x46c42342f5875a 0xd1412982d28237 0x15e42bd802a84a7 0xbfe1888c2a85fb) (w 0x99a183c2e30e29 0x235c40643098042 0x173c3fc854b011e 0xbec04b812c8627))) (q (q (w 0x2ed4122872305c2 0x17d41ea8dad0b02 0x25e137831f0086 0x83a096c8d70ff1) (w 0x17ec23184850b8e 0x1f22107c5cf042a 0x212411487e30606 0x178c17183ad0b8e)) (q (w 0x99c41e83130112 0x207c047880d10aa 0x173c01085fb012e 0xe8a114c09f042a) (w 0x152c09682458bf6 0x25c40f826710aa 0x203410a80210bf6 0x8a404f808f0b9e)))) (q (q (q (w 0x9ec1d187fc825b 0x85401082670bf6 0x8a604f808f1022 0x83c4268c0105d5) (w 0x8a44208857011e 0x27c2fd80971046 0x4b410a885f0042 0x2044133827b0ffa)) (q (w 0x17ec04b8823011e 0x85442f8021013e 0x9642fa412d825a 0x2d443f18c610a92) (w 0x29d437586190bf6 0x83e3fc808f101a 0x13120c8c5fb0321 0xc8c01542298466))) (q (q (w 0x562fb8951002a 0x13d404c81ab0f31 0x83c0e584ff0576 0x99c42b8849103e) (w 0xc7c24182810042 0xc8c01583d10be2 0x17ec09680150642 0x371200ac09f042a)) (q (w 0x2d4442687e70216 0xc7c00a85cf1046 0x17ec09682810606 0x72a00ac09f042a) (w 0x2d4409640998576 0x2102085c2150bf6 0xbc5898233887a 0x17ec09687fd033e)))))) (q (q (q (q (q (w 0x204410a810b0fce 0x96604f808f0b9e 0x40c2df81910465 0x9640e681cb09fe) (w 0x2044426810b0fce 0x4b4140808f0b9e 0x40e04f82150bf6 0x1f8c0c886db1079)) (q (w 0x12e404c85bf103e 0x2034424820f09fe 0xa0400a810310ae 0x23c2fd812d04ce) (w 0x5604f82150042 0x231c25a8a210471 0x4a413988b714d6 0x10cc03383e90006))) (q (q (w 0xc65181b7028a 0x5140478d79002a 0xc65181b707d2 0x67c599409f802a) (w 0x1724401886f0a5a 0x22ac3fe41039476 0x3e2081ca3b0206 0x40c0248ac10806)) (q (w 0x4a40938b750312 0xd1c63580a30242 0xfa401084071736 0x328c0a2808f036e) (w 0x27a07cc0150006 0x328c0db80f90882 0xc0200ac0150006 0x27e0a88221050e)))) (q (q (q (w 0x206407cc49b1059 0x1d72085c7dd0207 0x71c4a7412d8562 0x110415d875c828b) (w 0x71e121881c8313 0x13f408481690289 0x72e0bb84da8213 0xe1446e827100d1)) (q (w 0x21e41b18b2902ee 0x1df401840698876 0x1a42d883848063 0x21e41b1803102ee) (w 0x5a4159843b1652 0x21bc6708d0c8063 0x52034c1690876 0x2d52034c0690992))) (q (q (w 0xa04540420f9b0e 0x63a034c0690006 0x2a7417381350642 0x4d6264857310e6) (w 0x2a0400a8873063e 0x17ec04c800300d2 0x3434016816080d3 0xe52016c06910de)) (q (w 0x22d42e58859119a 0x5860cf82790ce6 0x11d45cd80c11ad1 0x7ac0c7c441002a) (w 0x1104437816105c6 0x1a442181890ffe 0x58622d881280d3 0xb40b083f300d1))))) (q (q (q (q (w 0x63c1a88d6c805b 0x21bc2e58859072a 0x226a034c4430bf6 0x177a0b0c5e308fe) (w 0x58417c873503c2 0x2c2de830903d7 0x110c01680690b8e 0x38c554406984ee)) (q (w 0x21bc686826f00ce 0xacc58c84030bf6 0x1a6221802d00d2 0x20d40f485fb1245) (w 0x67442c40e38232 0x38c4098069008a 0x12c15f4119805a 0x22d432f890d14c6))) (q (q (w 0xd3411f86730cea 0xc24285833308c6 0x3ac58b8825036a 0x210c02288590232) (w 0x1d7c071881300d2 0x218407d87cb0f2e 0x25fc025402d805a 0xc42c40698d72)) (q (w 0x30423b840881c7 0x12140718c848183 0x15d41ff40e38822 0x15d41d440eb8056) (w 0x3ae16b80ea833b 0x19a10acb8300cd 0xb43f442218f02 0x1b40a7808a8467)))) (q (q (q (w 0x118c316408b80e2 0x21e0438066847f 0x19a04dc09b00cd 0x244033424384e2) (w 0x9661f580668123 0x19a04ac09500cd 0x2d403341298252 0x2de05b8066816b)) (q (w 0x19a091c12300cd 0x2f4033411d823a 0x2f62b988ac80cf 0x2c3208fc26f023d) (w 0xfa40bc426782d2 0x2fe13480be82f3 0x12fa060c3e90181 0xfa410642718246))) (q (q (w 0x25e0018096841b 0x2ad2040c08107f1 0x4dc042862f0166 0x9f209bc25b137e) (w 0x10e40b542738152 0x12540be416b855e 0x9f6581883882fb 0x13f41b089690195)) (q (w 0xa0621b892b0076 0x20e2143c5cb1071 0x124c243809d813a 0x18bc3678470857f) (w 0xb9e26480a085af 0x20642e3827b0fe5 0x11413e85fb162e 0x112175c8351062))))))) (q (q (q (q (q (q (w 0xe40f842fb8a9e 0x27c180801b043e 0x63c1ca8b9b0e82 0x110406082bb002a) (w 0x171204fc04505f6 0xf7c26040c18882 0x7c634a86d7067a 0x2ffc29c81af17f1)) (q (w 0x29c1a5815d02c6 0x2c1c1fc83f7015a 0x7c45298aad0cba 0x1fcc3ee818704b6) (w 0x1ecc3bf8a1303d2 0x8441a85fb0e8e 0x114417883108c6 0xd3431240ad9056))) (q (q (w 0x242c24582bf03e2 0x2bc0c38a31155a 0x1d043ee82e90262 0x1dfc16982eb0a56) (w 0x20d42fd87470f66 0x11441784630042 0x2b605688071056 0x61c2428b710e1d)) (q (w 0x141c3ee882d1b9e 0x170c2e08443086e 0x1bb4156881882bb 0x152c29687f31b26) (w 0x284c12941639066 0x14b42a5815d02c6 0x20d423180ad1066 0x20bc41880210bf6)))) (q (q (q (w 0x11413e882b008a 0x12407c87dc815b 0x20641c8809f01f3 0x272a04fc0ad1062) (w 0x7dc3ee82e30d2a 0x201c65980b71ad2 0x1fcc2d080bb04b6 0x1dfc21e8c271736)) (q (w 0x11d41f987470f66 0x154c04f80ad002a 0x238c076415d9062 0x134c67d86e106aa) (w 0x2d042d083471966 0x57441680490866 0x20bc1f48475013e 0x20c441a8553050e))) (q (q (w 0x27e0108839015a 0x3b60b081dd14dd 0x170c0b180fb057a 0x10620aec835087a) (w 0x25e40eb827f01fe 0x16dc34a865d0ce2 0x20b4242816105c6 0x250c14e88071966)) (q (w 0x20bc2e1816302ba 0x96c418809f0006 0x3ec056843d106a 0x3fe04f85fb0fe6) (w 0xee20aec5fb013d 0x29432d8161127e 0x26340b188071966 0x1f740ae85c31632))))) (q (q (q (q (w 0x20c4056843d01fe 0x2b41d18021106a 0x6a204fc09f0bf6 0xfb40a240a58486) (w 0x132410a40ad89fa 0x1324056810b01ff 0xc41c809f002a 0xd44d986ea828b)) (q (w 0x14ac30f815d89a2 0xb8c17685e50c16 0xacc12d881905fe 0x1c744038cb30fe6) (w 0x51407d845b058e 0x20e441a87470f66 0x51604f80210006 0x118c236846f105e))) (q (q (w 0x239c416416388c2 0x35ac4e081ab019e 0x26fc34a867d17be 0x6c416b41a9813e) (w 0x1a5433e8bdf0b96 0xb8c0c78b0283bb 0x1dfc0ee833903e3 0x6243f9825b0f66)) (q (w 0x77604f81631056 0xf6c2ac8a8d12c5 0x41c12d81a903ba 0x62415987f31032) (w 0x58c415871f0bce 0xfa458141a9813e 0xab462f84c918c6 0x126c40c809f0e3e)))) (q (q (q (w 0x73401d80fd105a 0x7763ee8589013e 0x1fcc61380490205 0x20ac0d487dd03ba) (w 0x10f4589410382c6 0x20ac45d809e8353 0x2d2c19d41f782c6 0x90c1018107100e)) (q (w 0xfa400a84c90b6a 0x4e409f813d105e 0x58c415809f08ce 0x27c0c480f88273) (w 0x236c3f940f99072 0x201c40c810701f2 0x17946a5824305c6 0x16d41cf839308c2))) (q (q (w 0x20bc1f480150992 0x20e409c810308ca 0x58c415809f03ee 0x3e40ee87f2827b) (w 0x278c09e85d9031e 0x119441781631056 0x7dc41c81390206 0x3e4631881881f3)) (q (w 0x20bc1f480150992 0x20e409c810308ca 0x58c415809f03ee 0x40e010883481f3) (w 0x96420340f981f2 0x964033840c8273 0x27c156871e827b 0x58e38f809e827f)))))) (q (q (q (q (q (w 0x27624d82cb0139 0x162404e80fd1059 0x40c3ee80f9013e 0x2d8409f80fd9032) (w 0x40e04f845b02c6 0x201c65981f105fd 0x8441a825b0206 0x206404f81890fe6)) (q (w 0x27c0d485fb1072 0x40c159871e8207 0x17ec1434103813e 0x5209fc09f0352) (w 0x27c09f882f01fe 0x3f6081803b01fa 0x20b404e8c271031 0x40c3ee80f90092))) (q (q (w 0x261432c40fd81fa 0xd46bb81d7165e 0x51431084790bae 0xbb41a3834d0c4e) (w 0x1ecc65982ff0b0e 0x20d43f9825b04ee 0x20bc00a84c90042 0x17ec41c848f0b96)) (q (w 0x20b407e882b01f2 0x123c4d8809f0e8e 0x16fc15d85fb1072 0x20ac41680fb0b8a) (w 0x2c0a07fc44301fa 0x17ec41c820f07da 0x3fc04f843b0b7e 0x3fc22d880681ff)))) (q (q (q (w 0x10dc08540ff813e 0x17142e085fb1072 0x23ba081c0ff0526 0x32c01d81db05ce) (w 0x8404f843706c2 0x40e08180ff0526 0x3e4081809d1059 0x27c27e80ff0fba)) (q (w 0x2e5401d819c813b 0x13f4018843706c2 0x2ab413a82968077 0x201c36b8269055a) (w 0x3e40c38a310982 0x27440c80fd1056 0x17ec580809f09fa 0x13f42e285c1086e))) (q (q (w 0x27440c88d30fba 0xba207fc447013e 0xac44038cb305a2 0x234c3ee8447055a) (w 0x20ac04f809d1032 0x1324694410381fa 0x40c2e080ff0bf6 0x201a07fc09f09fa)) (q (w 0x2b4134882d0d0e 0x20e4264820b114a 0x3fc4178003002a 0x1f7407e882b01f2) (w 0x27c04e881911a6 0x2cc0d084d6813b 0xe0c5cf409f9356 0x1fa07cc5550b16))))) (q (q (q (q (w 0x1fe25e84c10736 0x20207ec1690855 0x96454a40ff815e 0x173404e41038992) (w 0x1f8c057883c8217 0x16d404a872e827f 0x5162ab8628812b 0x17cc2fa83210299)) (q (w 0x626134822282c7 0x22e20c7c501132d 0xf34015419d824e 0x674130845908ba) (w 0x6861e68528833b 0x3a613780e91551 0x29ac0158ad708a9 0x8ec094811f08ba))) (q (q (w 0x43a0d4c3e9152a 0x43e220814b016e 0x213c41284e701a1 0x208a0a5c23310b2) (w 0x23c08541dd83ea 0x7d6033828a83e3 0x3020fbc3d11111 0x72c44340c18566)) (q (w 0x90c50241cb9112 0x21f20b7c16f0562 0xaa069c0d701a6 0x35e16c831d0636) (w 0x148c29383cf071d 0x856585809c841f 0x25615682690129 0x6d40cf8b2d1685)))) (q (q (q (w 0x8ce26480948447 0x5e4061897517b1 0x8520bcc2b9008a 0x21ba0bcc179011e) (w 0x1a5410ac02117fa 0x23c10d81070cfa 0x200c2d081790fda 0x4640ad813682f3)) (q (w 0x110c15c898d00c2 0x18410a87ec80c3 0x12c2718a47077e 0x2a2c32f88c10d2a) (w 0x41c0da867f0cfa 0x9a413588290436 0x1d9c3cf886502f2 0x39a025c8030fa6))) (q (q (w 0x52030c04b08b6 0x18602580610466 0x18422d80210501 0x46c66a404b8096) (w 0x1a5459140619602 0x6dc04e82e503fa 0x21bc40b87ed00c2 0x196c317818280c3)) (q (w 0x241428c804f061a 0x96c3e987670f3e 0x24e45ff40e79006 0xbb419a80850362) (w 0x281c1ee83db01ce 0x1a5436b89bf0982 0x96c0cf87670f3e 0x2fe2042c9b11006)))))))) (q (q (q (q (q (q (q (w 0xfdc5ff86b9035a 0x2ab432e86711146 0x2c0408d89b1010a 0x20a466b81b710ba) (w 0x214c03080fb11a6 0x67c3e987670f3e 0x21bc02588171006 0xec1284061908e)) (q (w 0x132427e806106c2 0x27201dc259002a 0xec2da8b1503be 0xee02580150992) (w 0xea030c1df0b69 0x3e4531403b8042 0x196c330893d14f2 0x235c1a681d100d2))) (q (q (w 0x1e7c4148abb036a 0x205c0cf87d30ece 0x382034c80304b6 0x29e44518b6f0d5a) (w 0x1964330890312ee 0x187c01a81d70cb6 0x14e4059860b0c7a 0x74a042c25b033e)) (q (w 0xbb432d890d1146 0x298c37982c90dd2 0x161c4d8834d010a 0xacc07488531602) (w 0xa9401780690526 0x1e7c010886f19ae 0x205c0cf87d30ece 0x211c43288030096)))) (q (q (q (w 0xec022811b10ba 0x96405d840880d3 0x28c20740859ad2 0xb8c5f7827f06a2) (w 0x1fb2042c43d010a 0x5cc6738bfd021e 0x35c16f8303063a 0x176c2eb81ff15a6)) (q (w 0x7ac137808503c2 0x6d4019809d1052 0x18645ff81d7111a 0x96c0cf86630cee) (w 0x2194034801510de 0x200c02588170076 0x5cc048840a810b 0x9bc0ff80d705be))) (q (q (w 0x35e0258b148123 0x4e40f082f90121 0x20a412c82228123 0xd1c06b809d0122) (w 0x1bac53184d30a56 0x21bc00a825b010a 0x200c0258817033e 0x1a421e803b10ca)) (q (w 0x35bc0ce403b8042 0x12e105812908ba 0x232034c0b70815 0x45a042c20b02a2) (w 0x177a06bc6270c42 0x122c11f40e79afe 0xf6c24384bc81f3 0x45e0ef82de821f))))) (q (q (q (q (w 0x21f208cc43d14e5 0x10ba08dc79b0ec6 0x41401d413999ce 0x1f3a082c5cd0077) (w 0x27943d7417389fa 0x67601087ce82f3 0x11e5d6804703a9 0x13bc29087510225)) (q (w 0x14ac2a482630bca 0x16645d687b305c6 0x1a5c384888d07f6 0x196c32f865d127e) (w 0x1ec03e87ab037e 0x6743e584c9039a 0x2e8c6a7411382e6 0xec244830b0986))) (q (q (w 0x17942f084610bf6 0x23c3d9807900fa 0x654182817883a7 0x197430c8235067a) (w 0x14ac2cc87090e22 0x1ec03c807d03a6 0x11a0bcc08f0f66 0x1a5434b865d1516)) (q (w 0x5cc264807b00ee 0xb8c0bc8246808f 0x11c19e83fb0616 0x1e4089808f0f66) (w 0x1f3c0ce87cb00f6 0x1eca023c7cf002a 0x7340df808f0b9a 0x154c5d687090cba)))) (q (q (q (w 0x11c3b580210f96 0xfc02e803d0082 0x131a089c05900b6 0x5ce03c807d08c6) (w 0x1edc21e8943037d 0x29e452387af02e6 0x1c24387865d1486 0x843e581cd175a)) (q (w 0xf402080470ed6 0x16402d803f00ba 0x44c3e985fb048e 0x1eac1718914807b) (w 0x17ec03d80ed02c2 0x15244438303002a 0xfe08987d3007a 0x234429282cd151d))) (q (q (w 0x14ac2f0826d00aa 0xfc3db84630e02 0x5444388890906 0x1e403e803d0a92) (w 0x91c01087cb00f6 0x44c3e985fb0006 0x1edc23180fe807b 0x2c0a01fc07700f2)) (q (w 0xf43e74041811e 0x13242808958807b 0x15342a987c70f86 0x2eb42a4803d0f4e) (w 0x91a023c6d91516 0x15a02cc485091e 0x174c3d9405b823a 0x1eec02c822880bb)))))) (q (q (q (q (q (w 0xac401f87af1662 0x27d42e087a30f56 0x1f4c12385fb0132 0x1f3c27f807900fa) (w 0x1eda04cc03d0f4e 0x27b43dd804901de 0xcf434a8aa50cfa 0x1eac3d187af0622)) (q (w 0x1e415b82bb0562 0x1e9c3e7807b00ee 0x1f3a03bc099007a 0x1ee01e87a708a2) (w 0xd5418881010f5d 0x28a420a8d4f019e 0x1b5c36f89790c32 0x1ec3dd8059098a))) (q (q (w 0x13fc04c807900fa 0xf43d387cf00ee 0x11401f87be80ef 0xaec3d587a30092) (w 0xf43d3807b056e 0x281a01fc0770f9e 0x1eec03e846312d6 0x1143df803f0f6e)) (q (w 0x44203cc7cf00ee 0x281c36b89790cf2 0x2bc3d182bb00b2 0xf43d3807d00f2) (w 0x1edc010803f0f76 0x1f3c03b80450f7e 0x1eac047805c80f3 0x1dc02287bf00f2)))) (q (q (q (w 0x9143e9405d8f9e 0x1f3c01e87a70b96 0x11c3d7403d80ba 0x843e5849b1622) (w 0x1f3c01e8059048e 0x2e6a01fc03f0f76 0x1e8c023c441016e 0x17401e87bf007e)) (q (w 0x2e9401b403d8f9e 0x1a2a01bc03d0026 0x7dc0e5403f80aa 0x13fc2b984c909de) (w 0x2164010885a80b3 0x1de09182da80bb 0xa2441e40798646 0x1f65bb877280f7))) (q (q (w 0x123c0128029083d 0x23c2e6877e8133 0x2de3bb85fb0f3e 0x2f7c3b9825d0ef5) (w 0x1bdc331868316ee 0x2dc010879712b6 0x9c01185fb0f3e 0x2de3cd83710f0e)) (q (w 0xa62003c0070299 0x3be3418027004a 0x3bc3bd84371285 0x1bdc05b83710f0e) (w 0x3be3cd87771a8e 0x1e1c54b82b10255 0x1a0c3cd80b706e2 0x3bc03e8d470dee))))) (q (q (q (q (w 0x8c6a386f70cc6 0x4b403e40b7804e 0x17ec2e5879e80fb 0x5426480ac81df) (w 0x2dc3c780ef0f16 0x2b605b878f16a6 0x304077c9b70edd 0x1e3c27e8023004a)) (q (w 0x1f2060c643016e 0x944a6876f0886 0x2dc3c780270046 0x3043c186430cb2) (w 0x1ddc22d80ee80fb 0x1e3c011802500fa 0x2ea2011c643016e 0x1dec14c86810c72))) (q (q (w 0x1e1c01380250046 0x2643c34023815a 0x9e0118977015a 0xc3c58485083d) (w 0x9401480270f3e 0x8c4bb80ad0f0e 0x6ec3fd40238f36 0x132407540258362)) (q (w 0x76400a40278a02 0x352c0a18b9a8053 0xf44d5407d88ea 0x2b601e860a8133) (w 0x17a05bc03d0c4d 0x18ba02fc023007a 0x18ca060c03d0046 0x21ea075c023007a)))) (q (q (q (w 0x2252077c023007a 0x8c30440ff8046 0x4460118b968203 0x2efa089c03d0f51) (w 0x95a095c03d0046 0xa6a096c03d0046 0x2ee20a1c023007a 0xf41784173807a)) (q (w 0x67601e859c82f3 0x6c601e80231af9 0x6ee011803d0c49 0x26011803d0011) (w 0x6fe01e8023076d 0x60a055c03d0155 0x8c1164183807a 0xf401180d48397))) (q (q (w 0xf4011804e81ab 0x8c01e8bf8809f 0xf4011856483a7 0x76601e82ce83ab) (w 0x7de011803d0591 0xa7a059c03d0165 0xf40f141fd8046 0xf4011813683c7)) (q (w 0x8c01e8144826f 0x8c01e807e828b 0x27e01e809e80ff 0x8e011803d01a5) (w 0x46a069c03d01ad 0x30404c403d807a 0x46e07f809881af 0x157a10ac5cb0075))))))) (q (q (q (q (q (q (w 0x44c26e421b85de 0xc42d42239482 0x8a64288c81090a 0x8c41c5808500ad) (w 0x9c2042c12705b6 0xfa4037816d02ee 0x34b40428b7a80df 0x77c1f4817702ea)) (q (w 0x11d44cd406f80de 0x2e72037c12700de 0x10fc207408586a2 0x5b60bf81ba824f) (w 0x213a066c3250199 0x89c0f040e381c6 0x32dc3a041778bca 0xad414842278bae))) (q (q (w 0x8c625488d8845b 0x30c0f085db0459 0x7a410181c4845b 0x221c01d41c5887a) (w 0x2aa2119c5490aa6 0x83a11ac243189e 0x5544ec83010432 0x2e2107c5df0bc2)) (q (w 0x2e617287f901ee 0x66c263821b0221 0xac40c3881f0126 0x1d4c17a845102fa) (w 0xcd44d040f780ba 0x7e057801f1166 0x97c2fd8b010511 0x3dc424801f103e)))) (q (q (q (w 0x19dc30c86d5031a 0x1b04481888f0c9a 0x9dc07d89a50d6e 0x16400a401f815e) (w 0x284c2fd810480b3 0x7c406808f013a 0x7c16387e2803f 0x3de0768014803f)) (q (w 0xac40bec6db14e5 0x20f40c6c49b103e 0xaec0be419b803e 0xec0cd817d8fc6) (w 0x20f402485fb1092 0x7c41e83a3003e 0x6342fd803a803f 0x6361d180491092))) (q (q (w 0x5f2075c62101d5 0xc54060417d831a 0xf6c25b81470ac6 0x2f7439280d50132) (w 0x154c236846f0156 0x106020880c81ab 0x840e6875301aa 0x20f416387e3003e)) (q (w 0x7e02e803b02fa 0x67404e808f1019 0x243432586770b9a 0xec00f86e90dd6) (w 0x5f441e81cd0ea6 0x207a00fc2c70fc6 0x356424880d0322 0x17ec17a89f504be))))) (q (q (q (q (w 0xb1c3f1801f0bce 0x141c42a817d107a 0x17a45618414803f 0x3520c6c8fb12ee) (w 0x17ec0b782f513ea 0x13fc0be883d0bce 0x35616387e3003e 0x76c25983d51879)) (q (w 0x5a4065842702ea 0x10dc228836101fa 0x8440f849b1092 0xb1c3f1801f09fe) (w 0x932065c0d50076 0x35401d80cb014a 0x254406401f803e 0x172442b82c30992))) (q (q (w 0x2c043f18849003e 0x24b45fe40958076 0x67c0d5830317fe 0x9bc40682a30542) (w 0x33c02e810b011e 0xec00f87f9012a 0x632052c8d30fc6 0x172434888570992)) (q (w 0x32e00f87f917fa 0x6ac5ff87490cb5 0x9bc0658303054e 0x67c04e80cf00ba) (w 0x203458a8095027e 0x234c3f180a5055a 0xfcc00f87f909fa 0x25601d88491602)))) (q (q (q (w 0x154c4d880090395 0x7c3fc87530082 0xec04a885500ba 0x812004cb011092) (w 0x7c01882b301d2 0xbbc08840318076 0x2ff40d9859702be 0x1c1c29c894d1646)) (q (w 0x73c32286930dde 0x10612d85530e92 0x4fc020810910a9 0x1d4c40680310fc6) (w 0x7c00483f30ff2 0xec0f8803b00ba 0x228c5f581d28013 0x196c32c8903111e))) (q (q (w 0xbb42c3834d01a6 0x96c0cf82ff05de 0x23c406819f0dfe 0x207c3fc87531606) (w 0xec02e801f0012 0x258c5fb81368063 0x23ec44786190e0e 0x134437086eb127a)) (q (w 0xb8c17685e50a56 0x24c0cf825b05fe 0x1d4c581808f101a 0x17400f881f0ff2) (w 0x2401884610083 0x99c58040098076 0x69c0bb40318906 0x176c0ff801104ca)))))) (q (q (q (q (q (w 0x40c02081e10bae 0x8400a81eb003e 0x2b4a008cb03011e 0x23ec0f081470606) (w 0x134c5f786e10bca 0xc4048834706a2 0x73c137852b0db6 0x21546928553103e)) (q (w 0x23c406819f0022 0x54581805d0042 0x7c3fc8009107a 0xc0c11940098076) (w 0x4612d81251856 0x10c58b848300f5 0x67c4ec8011103e 0x216400f87f904ee))) (q (q (w 0x177c23082e30042 0x9b446880bd10aa 0x207a008c0090bf6 0x23c04e87170b42) (w 0x2f442a8011101a 0x242fd826d11a2 0x216400f87f904b6 0x271a008c2e30042)) (q (w 0xc64de86950e12 0x14fc44e880d033e 0x17ec17180110a56 0x7c3fc825b0012) (w 0x2152008c02110b2 0x15242ab8163026a 0x26fc5058ab50222 0x4c43a986950e12)))) (q (q (q (w 0x2744ab881f05da 0x14ac0cf803105ca 0x7c3fc825b0bc2 0x4ec0a4802110b2) (w 0x242fd80110bc6 0x2cf452580d28083 0x104529865d0ce2 0x1d4c0cf803105da)) (q (w 0x216400f87f904b6 0x1784295883d0042 0x17ec008813b0262 0x30a414640318012) (w 0x156c34a88490cfa 0xae418287e31726 0x6243c8809d103e 0x54c018880d011e))) (q (q (w 0x17842f1813b0a82 0x96c00485fb0022 0x8442c801f0ff2 0xc1458c881e8023) (w 0x67c05c8c2b0fc6 0x584406809d05c6 0x17ec00880ed03d6 0x7c3fc825b0012)) (q (w 0x2600a802110b2 0x460f6821d03dd 0x1a200fc06f004d 0x22018c4d3068e) (w 0x123c242803b0006 0x2c408d40419096 0xc8c11c405d8152 0x13a4544406980da))))) (q (q (q (q (w 0x1ee2bf8b31029a 0x186438989bf01d5 0x1bd437b86390cc6 0x24e1a684688123) (w 0x229204ac5fb0429 0x2ef40a640a582d2 0x32e0b4816a8173 0x2cf435c8afb01a5)) (q (w 0x1d5c529865d0ce2 0x34e40787fb033e 0xce40b182550cad 0x178413682e313b2) (w 0x318442f8a0b0a56 0x96c40785fb0006 0x29a40b18c5a81ab 0x1a5438480d50a92))) (q (q (w 0x300440787fb01a6 0x17ec07d886114c2 0x24dc11740d5907e 0x5428581d5046e) (w 0xc3418340e98bce 0x14e403f85e1004a 0x43c0748a0b0a56 0x1a5436b8709137e)) (q (w 0x96c407819f01a6 0x2c5c3fd81e91042 0x118c02085fb0b8e 0x21543ab883f01aa) (w 0x9607d88610006 0x4e009801703ad 0xf3429282cd0bc1 0xac2b7853d1196)))) (q (q (q (w 0x232a020c3230642 0xb9448a407f822a 0x34e0db8819020e 0x11c220872902b1) (w 0x201400180d2808f 0xaec3f8825b0572 0x564069c021104a 0x24fc47f84d081ab)) (q (w 0x6bc5ff865b127a 0x2f7402e40e9833e 0xd341a5893d0e92 0x614177814080bb) (w 0x22d45ee80b70266 0x9cc05486730cea 0xd430e862101fe 0x17432d869303ae))) (q (q (w 0x67c12d834b069a 0x2d4441080e90b0e 0x34c03580fb0e86 0x20140cf80d50bf6) (w 0x209415d87f10572 0x59a02ec81b0042 0x17438e40a9808a 0x2bd42fd88290152)) (q (w 0x16bc018405d80ba 0x14ac339820f116a 0x20640ee899f111a 0x67c2df8503104a) (w 0x2634402850f0fe2 0x7ac02e84410016 0x22005c05d002a 0x73c295823d044a))))))))) (q (q (q (q (q (q (q (q (w 0x110438e88210aa6 0x20942fd882900ba 0x2c2dc87f10042 0x11e023805c8063) (w 0x16e402e81190062 0x172005c00b008e 0x2c4024031838a 0x71c127400b8062)) (q (w 0x23c21b85fb1606 0x141c005890113ea 0xbd40e34031808a 0xc44028a310912) (w 0x206c022881f00d6 0x132018c00b0fb6 0x240118b9b0146 0x17ec414823d0ac6))) (q (q (w 0xe8c21e835906ae 0x25e447d8419082a 0x130436b86d30ce2 0x71c4108743030e) (w 0x1f6c0188049103a 0xc425d88050016 0x11e02480308047 0x1bc32188fb07f9)) (q (w 0x1164019814f0c0a 0xe340518b7506ca 0xfa400a820d1736 0x8421e81c70016) (w 0x11842fd882902ce 0x11c1d185070976 0x1aa011c0230062 0x120c1158a2d036e)))) (q (q (q (w 0x5a421386950dae 0x1d0c21b83610156 0x8c0e6800b0fb6 0xc602482771036) (w 0x2c01882811009 0xc62f380230b12 0xc4019c0211049 0xc402c88288063)) (q (w 0x132403040318046 0x6dc0df8818808f 0x1f6c3a18a3100d6 0xc440e81c70016) (w 0x17ec07940319036 0xc44028005011e 0x7c00a40058046 0x17ec41480f302ce))) (q (q (w 0xcc01180050746 0x7e04780c6800b 0x1400582bd0e3d 0x28c200fc829003e) (w 0x23c0db880500d6 0x206c00587db01e6 0x5200fc01f038e 0x1400f85fb026a)) (q (w 0x293c14082bc803f 0x2c00284fd003e 0x67c168401f8042 0x11403588051b72) (w 0x7c3f8881b0fb6 0x17ec01480050016 0x11440f85cb1052 0x14ac00d4023803e))))) (q (q (q (q (w 0x201415e81cf0b8a 0x10f41ca835100fa 0x143f8800b002a 0x8441285530046) (w 0x179c0ac801f1042 0x170c07b82bc8037 0x8c00585fb087a 0x1600d8829000a)) (q (w 0x12a005c05f0631 0x15a00dc47503be 0x101c20483510176 0x5a4217401f84b2) (w 0x26004885a8047 0x332014cb4f040d 0xa9a018cc1b1196 0x92408f803399ce))) (q (q (w 0x339c170404584de 0x12e18780ee8093 0x16a02cc0dd0225 0x7fc091802b0712) (w 0xbdc050405b8402 0x17e0b8806880bb 0xf341e581390381 0x10fc00f40698a3e)) (q (w 0x17f402085f480d7 0x7fc0f040418ad2 0xd3a037c5e512e2 0x30c657407d872e) (w 0x255c67382a08153 0x2ae13582ab063e 0x21c200fc1e1003d 0x27441b403b8076)))) (q (q (q (w 0x842fd80968177 0x31e10a8008812f 0xac40db81c300c6 0x34e0db80c680c7) (w 0x25e2fd80e7012d 0x18e044806301a6 0x35628b811d05bd 0x3a60db80950011)) (q (w 0x6dc004831f0429 0x3ce56c813a81d7 0x2407588730429 0x16d207bc0e9036e) (w 0x9bc024851d0136 0xc6c0224049854e 0x7240758048808b 0x3dc031826f008a))) (q (q (w 0x6dc44380c6808b 0x10a022c04501d6 0x11400a40438bf6 0x7ac03d8028808b) (w 0x17ec4438043012e 0xa6063831f008a 0x17c17c81fb0019 0x10c0f081eb07aa)) (q (w 0x9bc01485fb110e 0xa6063831f008a 0xa400a84750351 0x6c0634029808a) (w 0x6c2fd81ea8037 0xc8c190800c8037 0xec41d28524801b 0x1162d880d48087)))))) (q (q (q (q (q (w 0x34a024c01b01d1 0x684006405f8036 0x31c2fa888905aa 0x6c39a8045036e) (w 0x32031c7410092 0xb7410a807b8af2 0x39c0a487350a26 0x2403187410092)) (q (w 0x1f92031c01b036e 0x212c4078025115e 0x24f40ec4025907e 0x1cec3fa87f70362) (w 0xd2c096409794be 0x37c048865f160e 0x19fc49e8903083a 0x22c40ec87990aae))) (q (q (w 0x1fbc0da825b0dda 0x25c404873f1016 0x1fdc0fb81d88123 0x150a04bca5f0fea) (w 0x25c40587ef01ba 0x1401280910002 0xc0c0a581310a56 0x341da88890906)) (q (w 0xb7c28980d3026a 0x18c07985b502d2 0x11840148149036e 0x23c39a8741008a) (w 0x12407380890042 0x5c37140018036 0xb4551400d8032 0x2cc4e3401781c6)))) (q (q (q (w 0x270424b80c10376 0x1a4c36287070422 0x224c482804f0cf6 0x14006827b0fee) (w 0x8400480c7002e 0x3413d87f4801b 0x5c00280c70bf6 0x1ec2fb400d8042)) (q (w 0x120c58088890bf6 0x3200bc01b036e 0x178413682e30726 0x1072006c0c70bf6) (w 0x1bb409286ef099a 0xb63f7825b1a3e 0x152453482cd0085 0x39c2f0826d005a))) (q (q (w 0x204c508803b0bf6 0xa4002800d1012 0x6dc000808f0042 0x2344136400d8036) (w 0x17c2fd8025017a 0x6dc0148005001a 0x404780210036 0x2540734001802e)) (q (w 0x240008089000b 0x12000c01b036e 0x6dc004800108c2 0x9542fb40018036) (w 0x8542fd816300f6 0x6c0db80090002 0x174c04e4001802a 0x41400180090002))))) (q (q (q (q (w 0x5b2000c001013a 0xc0044005830a 0x148c02d8520801b 0x5e0ad8222802b) (w 0x2a3a00dc1df00ed 0x29bc44e85f5074a 0x1042b48c6d0bc2 0x2f42010c53d0bfa)) (q (w 0x87c10c807f132a 0x15a400181550602 0x2964010853d0082 0x8629e89e70bfa) (w 0x960a685ef1595 0x1faa014c00110c5 0x440a402d8002 0x10e00088448083))) (q (q (w 0x21b2022c00110a1 0x441340498002 0x17e000886880b7 0x1d8a031c0010c05) (w 0x440040778002 0x1fe00082c080f7 0xf2044c0011975 0x4114403d8002)) (q (w 0x23e2e680ba8003 0x2812048c5c900bd 0x90c0c780111832 0x115c00440118386) (w 0xe42808010812b 0xc2e780088023 0x21623e80848007 0x74a02ac05505e5)))) (q (q (q (w 0x37c02c40198032 0x13e027890480b3 0x22009c0130305 0xe2c00440978416) (w 0x2761c680088137 0x22063c4790011 0x48400440d388ea 0x38e23d800881ab)) (q (w 0x22074c1290011 0x117400440eb88b2 0x3ce223812e8013 0x6ea07bc447071d) (w 0x1c01840fb88ce 0x150403740078bfa 0x10c41418bef003e 0x3ea00fc231010a))) (q (q (w 0x144125403188ca 0xe245438d4b0442 0x148c05e83cd187e 0x26b207dc4c90ae6) (w 0x33403a80f7007e 0x342da80a501f6 0x15cc29180bd04d2 0x54492403f8992)) (q (w 0x15cc264803f063e 0xaa00ac0410a56 0x2edc2fc8a3d01b6 0x14b4024403f8172) (w 0x54086807580be 0xd8c6278022814b 0x282011c0cd0172 0x5600a80a5063e))))))) (q (q (q (q (q (q (w 0x17e40668c4f1531 0x722050c14d02d2 0x301407882a10552 0x9a405082fd0bda) (w 0x5a434d40a1853a 0x28403a40a584d2 0x1d600380150082 0x3cc2f282850119)) (q (w 0x149407b8053074a 0x8d415382411522 0x342bd8169189e 0x23ac036807104d2) (w 0x14ac0528053864a 0x1c6053801880db 0x54020806d00e9 0xd5c1a58a3e802b))) (q (q (w 0xe001805e80db 0x1d60c2817f01ad 0x24ca046c5c90075 0x24401d40a5887e) (w 0x2e62378164814f 0xa2c14782a91a89 0xbdc54889250192 0x17c001808c817b)) (q (w 0x3360b48d568193 0x17a011c023007d 0x354004403f8b9e 0x35e2e780d281ab) (w 0x2ea04ac09b0129 0x37401e40db8ba6 0x172c069403d81be 0xb7a079c5e501e3)))) (q (q (q (w 0x7d207dc5b101d2 0x5442f240fd8b62 0x151c02b81e10812 0x12e186804a8207) (w 0x49a082c1810375 0x31946d2410786a2 0x8c40fd8283029a 0x3c431a808e8213)) (q (w 0x308401d80c90a7a 0x31408e815681e3 0x9ac03c8d690316 0x36c006410b85ee) (w 0x32407680630216 0x19c147410b81e2 0x3f40d1807e80cf 0x114101806500ce))) (q (q (w 0x11840f085db0596 0x3402d802d0216 0x3c406480ed00c6 0x2a40d2860680cb) (w 0x1466b480510406 0x30c02881071139 0x30fc181813680a3 0x3dc34b8709079a)) (q (w 0x744292865f0cba 0x6d42a485570aaa 0x65410b8029024a 0x96c1018607114a) (w 0x175c116820900f6 0x78423e82590bb6 0x18c006806500a2 0x324076805b00ee))))) (q (q (q (q (w 0x232028c0f10092 0x178a032c05f1842 0x174001806500c6 0x1962e5803a80bb) (w 0x17602f80d700b9 0xec031853d01e5 0x69202fc05d01da 0x314147828b0552)) (q (w 0x9a42f28d690a82 0x14e02980a0811b 0x19c6a2872301b5 0x3404681e11b62) (w 0x14402e826900be 0x176c1a8813c80a3 0x1740768051113a 0x1e417e826280a3))) (q (q (w 0x15e4292405d84d6 0x41202fc3e50742 0x19e19c833b02f6 0x31e2046c8cd0819) (w 0x2860f580a5044e 0x22008c2af0021 0x2fbc004c09b01d2 0x7ac031853d0bca)) (q (w 0xec04885cb01a6 0x24601d808f04b2 0x2e018800b0679 0x12f408783dd00e9) (w 0x14ac0f340318982 0x11e023800280eb 0x1f407a8b79013d 0x514462409b8d4a)))) (q (q (q (w 0x290c20c8073019e 0x40404d86d712f2 0x2b40de409b81fe 0x1d407a8b7914c6) (w 0x230430c86d709c6 0x1b2436689790aae 0x26c1ab801d14fa 0x1d60c383f317ba)) (q (w 0x1b3404c86830255 0x288c06c846508ce 0x10144f8409b946e 0x5dc1be837703ca) (w 0x65401c81ff00be 0x78423f847d0bb6 0x2cb40508a6500f6 0x26c016843f044e))) (q (q (w 0x1dc006835506b2 0x12449e8bdd03d6 0xe602880410426 0x3bc23284670159) (w 0x1a0c36b89c10062 0x1b344bc85570aaa 0x1dc01c801d14fa 0x12449e8bdd001a)) (q (w 0x7602880410426 0x1340cc80a30119 0x784035802d00ea 0x9bc18f8ad3010e) (w 0x24f449f801d00b6 0x40248077001a 0x11402380030052 0x14404880410426)))))) (q (q (q (q (q (w 0x1f418b806e803b 0x1a9c2a4843f044e 0x12c00b802d0332 0x34406e80590606) (w 0xfcc0ec89c10422 0x1b5433d81eb00ee 0xd5c24b84190dde 0x130200bc6c5082a)) (q (w 0x155c0c380730016 0x72415784df005a 0x22c15382a10356 0x5c02d826f063e) (w 0x1bbc20c8497019e 0x7434986c50daa 0x179c02380290006 0xb140288041001a))) (q (q (w 0x84c024804500ee 0x8a005c0010122 0x77c084401784de 0x2fbc21882130206) (w 0x6c17e401d810a 0x2fbc141801d003e 0x84200dc0850462 0x2a00ec15b1186)) (q (w 0x2e12c80910036 0x36a00dc2430045 0x2e048800d0016 0x7e0dd80b30b29) (w 0x38201cc23703a9 0x11e31e80c1061a 0x30405680b31345 0xd8456e404b81de)))) (q (q (q (w 0x1462358b84809b 0x38c0638bef1135 0x31c04a405981ce 0x29c031805880bf) (w 0x16601d85cb0112 0x3ac031c0e300ad 0x38c06a405f80be 0x7fc0158057013a)) (q (w 0xb6c16f8097063a 0x1ae08f826f17de 0x2606380970011 0x45a035c0e900d6) (w 0x3a45f7805f03fe 0x7fc03185e480bf 0x3272031cbef05ba 0x18c494820101f6))) (q (q (w 0x3a45f7809700be 0x2405380590a7a 0x2601d808f014e 0xec004806b011d) (w 0x1c2004c065014e 0x2ac05e403b8172 0x2400582f7063e 0x1740d2405984d2)) (q (w 0x9ac03c84c9004e 0x27ba013c2f70012 0x32ba02ec0a3032a 0x17e17b826b016a) (w 0x451b802d01b6 0x2c021846300b6 0x18e0228009001a 0xb401380b513d1))))) (q (q (q (q (w 0x16c0228001146e 0x34005804308c6 0x32400680db0012 0x18740ae40278012) (w 0x37c01e80c1032e 0x28dc37685550f32 0x118c03681b504b6 0xf6014801d008a)) (q (w 0x19741fb84cd17fd 0x14e401886d7155a 0x118c03b801d007a 0x1240138029036a) (w 0x18c03d80c90042 0x2c021805b0002 0x36a013c009001a 0x24006802700b2))) (q (q (w 0x19c29c8178804f 0x294c1a6861909a2 0x161c36b86df0262 0xf840ca84c700ae) (w 0xf5c02a89e907b2 0x10bc034860f0d86 0x61c1ae816900c2 0x1dc13b805f005a)) (q (w 0x34005804308c6 0xc0c16280210092 0x2a1401583b50bf2 0x9c17e8163004a) (w 0x32413582f700f2 0x394145402b8012 0x1ec016807f17fa 0xc421c80cc8063)))) (q (q (q (w 0x942fc83030056 0x9ac03c82fd02c6 0x10c231802705ee 0x84024800d0016) (w 0x3406d80090192 0x17465a40258012 0xae15482690516 0x78c3868c7b1645)) (q (w 0xf742ab81450222 0x1c440fe8c968063 0x131c0188a0b0106 0x96c0c3846301f2) (w 0xfe40cb803a8063 0x2ab420e870d09a2 0xc436b86d514a6 0x2fc015802d00f6))) (q (q (w 0x14c3a085d90262 0xa405d8003053a 0x8c00a80590092 0x118c0128269000e) (w 0x2c021807704ee 0xe0138009001a 0x6b4278850100f5 0x148c0f981930356)) (q (w 0x14ac06485730992 0x16c323801909a2 0x1e0a1893f127a 0x43c070835b082d) (w 0x19844bb8a7901f2 0x11400081d70cb2 0x18fc3558017006a 0x96c0b980bb0c3e)))))))) (q (q (q (q (q (w 0xa4c008807b111a 0xb40a1834b000e 0x24c5e388a307ee 0x1dc481893f00a2) (w 0x12426c800d08c6 0x7c0238294800f 0x142c39980390356 0xf7406e83550192)) (q (w 0x288c5038b6f082a 0x1dc2f380450002 0x118c08780f909b2 0x16c024800d0086) (w 0x1341868926802b 0xe459f801f0182 0x179c01f850b0ae6 0x5426c8077001a))) (q (q (w 0x10c231810f01f2 0x5602d8049001a 0x5e05882ef1209 0x340218463002a) (w 0x187c17680ac802b 0x74401a80c10d32 0x1ec0cf81d70026 0xb41ee80050022)) (q (w 0x45188a070982 0x43c07c8077008a 0x44d8804908c6 0x1b5438380150036) (w 0x196c33d86930d8a 0x160068043000e 0x1e0068021007d 0xc02080050012)))) (q (q (q (w 0x64a002c0090016 0x50c32981b903f2 0xfdc17280b30032 0x13c0fb8bdd1146) (w 0x1dc49e89030b9e 0x460218017003a 0x4e5ee88fd0c8d 0x26402589090125)) (q (w 0x3e408780c10026 0x7400b80110daa 0x10c231807700b6 0x6ac01940118052) (w 0x255c39181f30326 0xb9405d826f063e 0x50c00c827905c6 0x2f7402888a307ee))) (q (q (w 0x118c49e8903127e 0x1402480110086 0x2c00680030082 0x3c03d40158012) (w 0xa9c0dd82af0356 0xf74137831f0542 0x281c05d802d019e 0x174c51889b116de)) (q (w 0x3e403b80450002 0x60068463021e 0x2044e2819f006d 0x118c0c380af005e) (w 0xd345558092801f 0x67c0eb40198a6e 0x188401a80cb00f6 0x4c00780b7005a))))) (q (q (w 0x3e400c80770376 0x1240068463021e 0x1b1436a8001002e 0x118c00a865b0d26) (w 0x1402480110086 0x2400680030082 0x480070016 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h81 h97 h100 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4045 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1045,Z2148,(R u126 Z3301 126)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1296,(R Z2377 u112 112),Z3578⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1528 u96 96),(R u100 Z2683 100),Z3823⟩,⟨(R u32 Z751 32),Z1852,Z2855,Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4071,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),Z2200,Z3353⟩,⟨Z417,(R Z1371 u123 123),Z2420,Z3627⟩,⟨Z616,Z1575,(R Z2747 u125 125),Z3880⟩,⟨(R u50 Z863 50),(R u70 Z1935 70),Z2902,Z3978⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4118,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z2265,Z3425⟩,⟨Z460,(R Z1426 u96 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3715⟩,⟨Z656,(R u1 Z1644 1),(R u126 Z2788 126),Z3908⟩,⟨Z931,(R u7 Z1978 7),(R (R Z3100 u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4154,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1210 u96 96),Z2329,Z3514⟩,⟨Z495,(R Z1480 u125 125),(R (R Z2617 u49 49) u52 52),Z3775⟩,⟨(R u7 Z704 7),(R u100 Z1780 100),Z2823,Z3932⟩,⟨Z992,(R u100 Z2038 100),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1057,(R Z2166 u122 122),Z3319⟩,⟨(R u1 Z370 1),(R Z1317 u122 122),(R u48 Z2385 48),Z3599⟩,⟨Z561,(R u32 Z1537 32),(R Z2695 u114 114),Z3828⟩,⟨(R (R Z789 u96 96) u112 112),Z1881,Z2859,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R Z2219 u123 123),Z3376⟩,⟨Z431,Z1403,Z2425,Z3641⟩,⟨Z625,(R Z1581 u96 96),(R Z2752 u125 125),Z3885⟩,⟨(R (R Z896 u81 81) u114 114),(R u70 Z1944 70),Z2909,Z3982⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4123,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2303,Z3436⟩,⟨Z469,(R Z1449 u25 25),(R u121 Z2525 121),Z3721⟩,⟨(R u70 Z668 70),Z1698,Z2806,Z3912⟩,⟨(R Z947 u81 81),(R u71 Z1994 71),(R u61 (R u57 Z3116 57) 61),Z4006⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4159 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1246 121),Z2334,Z3524⟩,⟨Z510,(R u32 Z1484 32),Z2626,Z3782⟩,⟨(R u71 Z720 71),(R u100 Z1830 100),Z2834,Z3938⟩,⟨Z998,(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,(R u6 Z1074 6),Z2170,Z3331⟩,⟨(R u65 Z399 65),(R Z1321 u122 122),(R u48 Z2389 48),Z3614⟩,⟨Z577,(R u32 Z1541 32),Z2729,Z3832⟩,⟨(R u1 Z804 1),(R (R Z1901 u69 69) u97 97),Z2875,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),(R u100 Z2251 100),Z3384⟩,⟨Z440,Z1410,(R Z2431 u112 112),Z3670⟩,⟨Z633,(R Z1585 u96 96),Z2757,Z3900⟩,⟨Z903,(R u70 Z1951 70),(R u121 Z2943 121),Z3986⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4129 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1168 32),Z2309,Z3446⟩,⟨Z477,Z1460,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3756⟩,⟨(R u70 Z676 70),(R u100 Z1730 100),Z2810,Z3920⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z2002 71),(R u61 (R u57 Z3123 57) 61),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4166 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1258 121),(R Z2354 u62 62),Z3566⟩,⟨Z519,(R Z1506 u62 62),(R Z2642 u123 123),Z3787⟩,⟨(R u71 Z727 71),(R u100 Z1839 100),Z2841,Z3944⟩,⟨Z1003,(R u121 Z2109 121),Z3257,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4063,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3339⟩,⟨(R u65 Z408 65),(R (R (R Z1346 u25 25) u28 28) u59 59),Z2394,Z3618⟩,⟨(R Z602 u5 5),Z1560,Z2736,Z3867⟩,⟨(R u50 Z854 50),(R u6 Z1920 6),(R (R Z2885 u52 52) u64 64),Z3972⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4089,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1132,(R u100 Z2258 100),Z3403⟩,⟨Z453,Z1417,(R u48 Z2444 48),Z3708⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u50 Z2766 50),Z3904⟩,⟨Z913,(R u7 Z1971 7),Z3096,Z3994⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4136,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1178 32),(R Z2325 u125 125),Z3508⟩,⟨Z484,(R Z1476 u125 125),Z2594,Z3761⟩,⟨Z686,Z1763,Z2814,Z3928⟩,⟨Z979,Z2011,(R u126 Z3199 126),Z4016⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u126 Z2363 126),Z3572⟩,⟨Z526,(R u126 Z1516 126),Z2678,Z3803⟩,⟨Z739,(R u100 Z1848 100),Z2846,Z3948⟩,⟨(R Z1028 u5 5),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3263 u123 123) u125 125),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1051 u69 69) u81 81),Z2156,(R (R Z3315 u96 96) u112 112)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1301,Z2382,Z3579⟩,⟨(R (R Z551 u28 28) u44 44),Z1534,(R u100 Z2690 100),Z3825⟩,⟨(R u48 Z752 48),(R Z1874 u5 5),Z2856,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),Z2203,Z3372⟩,⟨Z421,(R Z1372 u123 123),Z2421,Z3629⟩,⟨Z618,Z1576,(R Z2748 u125 125),Z3881⟩,⟨Z882,(R u70 Z1938 70),Z2906,Z3979⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4119,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R u100 Z2269 100),Z3432⟩,⟨Z463,(R Z1427 u96 96),(R (R u48 Z2459 48) u64 64),Z3716⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),(R u126 Z2793 126),Z3909⟩,⟨Z933,(R u71 Z1988 71),(R (R Z3101 u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4155 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1213 u96 96),(R u48 Z2330 48),Z3515⟩,⟨Z503,Z1481,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3776⟩,⟨(R u7 Z706 7),Z1789,Z2824,(R Z3933 u60 60)⟩,⟨Z994,(R u100 Z2049 100),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1063 6),(R Z2167 u122 122),Z3320⟩,⟨(R u1 Z379 1),(R Z1318 u122 122),(R u48 Z2386 48),Z3602⟩,⟨Z563,(R u32 Z1538 32),Z2700,Z3829⟩,⟨(R (R Z790 u96 96) u112 112),Z1886,Z2862,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1116 7),(R Z2220 u123 123),Z3378⟩,⟨Z433,Z1404,Z2427,Z3644⟩,⟨(R Z627 u69 69),(R Z1582 u96 96),Z2753,Z3886⟩,⟨Z898,(R u70 Z1946 70),Z2910,Z3983⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4126,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z2304,Z3437⟩,⟨Z472,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨(R u70 Z670 70),(R u50 Z1701 50),Z2807,Z3917⟩,⟨(R Z950 u81 81),(R u71 Z1997 71),(R u61 (R u57 Z3117 57) 61),Z4007⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4161,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1249 121),Z2336,Z3540⟩,⟨Z512,Z1487,Z2636,Z3783⟩,⟨(R u71 Z721 71),(R u100 Z1833 100),Z2837,Z3940⟩,⟨Z1000,(R u121 Z2100 121),Z3245,(R Z4029 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4059,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),Z2188,Z3333⟩,⟨(R u65 Z402 65),Z1322,(R u48 Z2390 48),Z3615⟩,⟨Z578,(R u32 Z1543 32),Z2730,Z3854⟩,⟨(R (R Z814 u25 25) u49 49),Z1905,(R (R Z2880 u52 52) u64 64),Z3969⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u7 Z1127 7),Z2252,Z3385⟩,⟨Z443,Z1411,(R Z2432 u112 112),Z3690⟩,⟨(R u6 Z641 6),(R u32 Z1589 32),(R u50 Z2759 50),Z3901⟩,⟨Z905,Z1952,(R u121 Z2944 121),Z3987⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4131,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,Z2311,Z3456⟩,⟨Z478,Z1462,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3758⟩,⟨(R u70 Z677 70),(R (R Z1744 u97 97) u114 114),Z2811,Z3921⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z2003 71),(R u61 (R u57 Z3124 57) 61),Z4013⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z1261 121),Z2360,Z3568⟩,⟨Z521,Z1512,(R Z2644 u123 123),Z3789⟩,⟨(R u71 Z729 71),(R u100 Z1841 100),Z2843,Z3945⟩,⟨Z1004,Z2117,(R (R Z3258 u123 123) u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4066,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3341⟩,⟨(R u65 Z409 65),Z1354,Z2395,Z3619⟩,⟨(R Z604 u5 5),Z1571,Z2738,Z3868⟩,⟨Z856,(R u6 Z1921 6),Z2886,(R Z3973 u60 60)⟩⟩,⟨⟨⟨Z188,Z4113,Z188,Z188⟩,(R u71 Z1139 71),Z2259,Z3413⟩,⟨Z454,Z1421,(R u48 Z2450 48),Z3710⟩,⟨(R u6 Z650 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2777 u62 62),Z3905⟩,⟨Z916,(R u7 Z1973 7),Z3097,Z3995⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4137 u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1181 32),(R Z2326 u125 125),Z3509⟩,⟨Z487,(R Z1477 u125 125),Z2613,Z3762⟩,⟨(R u7 Z695 7),(R Z1769 u36 36),Z2815,Z3929⟩,⟨Z985,(R u48 Z2019 48),(R u126 Z3200 126),Z4017⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z1292 u25 25) u28 28) u58 58),(R u126 Z2365 126),Z3574⟩,⟨Z527,(R u126 Z1517 126),(R u100 Z2679 100),Z3805⟩,⟨(R u32 Z745 32),(R u100 Z1849 100),Z2847,Z3949⟩,⟨Z1032,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 Z3291 126),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4048,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1053 u69 69) u81 81),Z2161,Z3317⟩,⟨(R u71 (R u70 Z345 70) 71),Z1307,(R u48 Z2383 48),Z3589⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1535 32),Z2691,Z3826⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1876 u5 5),Z2857,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4073,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),Z2214,Z3373⟩,⟨Z424,(R Z1373 u123 123),Z2422,Z3632⟩,⟨Z619,Z1578,(R Z2750 u125 125),Z3883⟩,⟨(R (R Z894 u81 81) u114 114),(R u70 Z1940 70),Z2907,Z3980⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4120 u60 60),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),(R Z2272 u112 112),Z3433⟩,⟨Z466,Z1428,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3718⟩,⟨(R u70 Z664 70),(R (R Z1661 u41 41) u49 49),(R u126 Z2794 126),Z3910⟩,⟨Z942,(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4157,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1214 u96 96),(R u48 Z2331 48),Z3517⟩,⟨Z504,(R u32 Z1482 32),Z2623,Z3778⟩,⟨(R u71 Z714 71),(R Z1798 u97 97),Z2832,(R Z3934 u60 60)⟩,⟨Z995,(R Z2061 u112 112),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1069 6),(R Z2168 u122 122),Z3321⟩,⟨(R (R Z391 u25 25) u41 41),(R Z1319 u122 122),(R u48 Z2387 48),Z3611⟩,⟨Z574,(R u32 Z1539 32),(R Z2723 u49 49),Z3830⟩,⟨(R u1 Z795 1),Z1892,Z2863,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1118 7),(R Z2221 u123 123),Z3380⟩,⟨Z434,Z1405,(R Z2429 u112 112),Z3661⟩,⟨(R Z628 u69 69),(R Z1583 u96 96),(R u50 Z2754 50),Z3897⟩,⟨Z900,(R u70 Z1949 70),Z2911,Z3984⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4127,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,Z2306,Z3439⟩,⟨Z473,Z1456,(R u50 Z2560 50),Z3724⟩,⟨(R u70 Z673 70),(R u50 Z1710 50),Z2808,Z3918⟩,⟨Z951,(R u71 Z1999 71),(R u61 (R u57 Z3118 57) 61),Z4008⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4162 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),(R u48 Z2340 48),Z3563⟩,⟨Z513,(R u32 Z1492 32),Z2639,Z3784⟩,⟨(R u71 Z723 71),(R u100 Z1834 100),Z2839,Z3942⟩,⟨Z1001,(R u121 Z2102 121),Z3246,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4060 u60 60),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3335⟩,⟨(R u65 Z403 65),(R (R (R Z1344 u25 25) u28 28) u59 59),(R u48 Z2392 48),Z3616⟩,⟨Z579,(R u32 Z1544 32),Z2732,Z3861⟩,⟨Z845,(R u6 Z1912 6),(R (R Z2881 u52 52) u64 64),Z3970⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4086,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1129 7),Z2253,Z3388⟩,⟨Z450,Z1415,(R Z2433 u112 112),Z3696⟩,⟨(R u6 Z644 6),(R u32 Z1590 32),(R u50 Z2760 50),Z3902⟩,⟨Z907,Z1958,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4134,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1172 32),Z2317,Z3479⟩,⟨Z480,Z1465,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3759⟩,⟨(R u70 Z679 70),Z1746,Z2812,Z3922⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z2004 71),(R (R u61 Z3129 61) u62 62),Z4014⟩⟩,⟨⟨Z315,(R Z1263 u81 81),(R u126 Z2361 126),Z3569⟩,⟨Z522,Z1513,(R Z2645 u123 123),Z3791⟩,⟨(R u71 Z730 71),(R u100 Z1846 100),Z2844,Z3946⟩,⟨(R Z1025 u5 5),Z2135,(R (R Z3259 u123 123) u125 125),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4067,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),(R (R Z2195 u44 44) u59 59),Z3351⟩,⟨(R u65 Z411 65),Z1365,Z2401,Z3620⟩,⟨Z612,Z1572,Z2739,Z3871⟩,⟨(R u50 Z858 50),(R u6 Z1923 6),Z2896,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4114,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),(R u100 Z2263 100),Z3422⟩,⟨Z457,(R Z1422 u96 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3712⟩,⟨(R u6 Z651 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u126 Z2781 126),Z3906⟩,⟨Z919,(R u7 Z1976 7),Z3098,Z3996⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4139,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1190,(R Z2327 u125 125),Z3510⟩,⟨Z490,(R Z1478 u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3763⟩,⟨(R u7 Z697 7),(R u100 Z1777 100),Z2817,Z3930⟩,⟨Z986,(R u48 Z2025 48),(R u126 Z3204 126),Z4018⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z1293 u25 25) u28 28) u58 58),(R u126 Z2372 126),Z3575⟩,⟨Z528,(R u126 Z1525 126),(R u100 Z2681 100),Z3808⟩,⟨(R u48 Z746 48),(R u100 Z1850 100),Z2849,Z3950⟩,⟨Z1034,(R (R Z2143 u44 44) u58 58),(R u126 Z3292 126),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4049,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1055 u69 69) u81 81),(R Z2164 u122 122),Z3318⟩,⟨Z368,Z1312,(R u48 Z2384 48),Z3594⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1536 32),(R u100 Z2693 100),Z3827⟩,⟨(R u48 (R u32 Z758 32) 48),Z1880,Z2858,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4074 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R Z2217 u123 123),Z3375⟩,⟨Z425,(R Z1374 u123 123),Z2424,Z3633⟩,⟨Z622,Z1579,(R Z2751 u125 125),Z3884⟩,⟨(R (R Z895 u81 81) u114 114),(R u70 Z1941 70),Z2908,Z3981⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4122,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z2276,Z3434⟩,⟨Z468,(R u61 Z1437 61),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3719⟩,⟨(R u70 Z667 70),Z1693,(R Z2802 u114 114),Z3911⟩,⟨(R Z945 u81 81),(R u71 Z1993 71),(R Z3103 u123 123),Z4005⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4158,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1215 u96 96),(R u48 Z2333 48),Z3519⟩,⟨Z507,(R u32 Z1483 32),Z2624,Z3780⟩,⟨(R u71 Z717 71),(R u100 Z1828 100),Z2833,Z3937⟩,⟨Z997,(R u121 Z2093 121),Z3211,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4057,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u6 Z1073 6),(R Z2169 u122 122),Z3328⟩,⟨(R u65 Z396 65),(R Z1320 u122 122),(R u48 Z2388 48),Z3613⟩,⟨Z575,(R u32 Z1540 32),Z2727,Z3831⟩,⟨(R u1 Z798 1),(R (R Z1900 u69 69) u97 97),Z2869,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),(R Z2222 u123 123),Z3382⟩,⟨Z437,Z1409,(R Z2430 u112 112),Z3663⟩,⟨(R Z630 u69 69),(R Z1584 u96 96),Z2756,Z3898⟩,⟨Z902,(R u70 Z1950 70),(R u121 Z2942 121),Z3985⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4128,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z2307,Z3441⟩,⟨Z474,Z1457,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3742⟩,⟨(R u70 Z674 70),(R Z1715 u36 36),Z2809,Z3919⟩,⟨Z954,(R u71 Z2000 71),(R u61 (R u57 Z3122 57) 61),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4164,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1255 121),(R u48 Z2342 48),Z3564⟩,⟨Z516,(R u32 Z1493 32),(R Z2641 u123 123),Z3786⟩,⟨(R u71 Z726 71),(R u100 Z1835 100),Z2840,Z3943⟩,⟨Z1002,(R u121 Z2106 121),Z3247,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4062,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R (R Z2192 u41 41) u44 44),Z3337⟩,⟨(R u65 Z405 65),(R (R (R Z1345 u25 25) u28 28) u59 59),Z2393,Z3617⟩,⟨Z580,Z1547,Z2733,Z3866⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),(R (R Z2884 u52 52) u64 64),Z3971⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4087 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1130 7),(R u100 Z2257 100),Z3390⟩,⟨Z451,Z1416,(R u48 Z2437 48),Z3707⟩,⟨(R u6 Z647 6),(R u32 Z1595 32),(R u50 Z2765 50),Z3903⟩,⟨Z911,(R u7 Z1965 7),Z3095,Z3993⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4135,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1174 32),(R Z2323 u125 125),Z3500⟩,⟨Z481,Z1466,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3760⟩,⟨Z682,Z1760,Z2813,Z3927⟩,⟨(R (R Z977 u28 28) u52 52),Z2005,(R u126 Z3198 126),Z4015⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1269,Z2362,Z3570⟩,⟨Z525,(R u126 Z1514 126),(R Z2646 u123 123),Z3792⟩,⟨(R u71 Z732 71),(R u100 Z1847 100),Z2845,Z3947⟩,⟨(R Z1027 u5 5),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3260 u123 123) u125 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4068,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),(R (R Z2196 u41 41) u59 59),Z3352⟩,⟨(R u65 Z412 65),(R Z1370 u123 123),Z2419,Z3625⟩,⟨Z613,Z1573,Z2745,Z3875⟩,⟨(R u50 Z860 50),(R u6 Z1925 6),Z2899,Z3977⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4117,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),(R u100 Z2264 100),Z3424⟩,⟨Z459,(R Z1424 u96 96),(R u48 (R Z2457 u44 44) 48),Z3713⟩,⟨(R u6 Z653 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u126 Z2787 126),Z3907⟩,⟨Z929,(R u7 Z1977 7),(R (R Z3099 u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4153,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,(R Z2328 u125 125),Z3512⟩,⟨Z493,(R Z1479 u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3764⟩,⟨(R u7 Z703 7),(R u100 Z1778 100),Z2819,Z3931⟩,⟨Z991,(R Z2034 u36 36),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4021⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1295 u28 28) u58 58),(R u126 Z2374 126),Z3577⟩,⟨Z529,(R u126 Z1526 126),Z2682,Z3817⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1851 100),Z2850,Z3951⟩,⟨Z1039,Z2147,Z3295,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
