import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (lf 286739) (lf 417813) (lf 8523604059) (lf 3318163)) (node (lf 3422740499) (lf 140200551833759) (lf 61030211084363) (lf 15704563818)) (node (lf 1946378261) (lf 7315497035) (lf 1657386792662171728) (lf 14228324436)) (node (lf 58827831894059) (lf 118761551593620) (lf 3260675) (lf 131957099724906))) (node (node (lf 1351813) (lf 11584834534455804051498) (lf 1144036915530088654) (lf 3539307)) (node (lf 117108525703317) (lf 13624713411) (lf 7584194667) (lf 12483354682)) (node (lf 2214846487) (lf 5436465223) (lf 203416228479026) (lf 2031784)) (node (lf 1417261) (lf 136903762043033) (lf 3162383) (lf 1417261))) (node (node (lf 1679505) (lf 855787295844155546) (lf 1859779) (lf 3187075)) (node (lf 7896026205551489900678) (lf 116561924366468) (lf 139104396091565) (lf 17046683655)) (node (lf 270365) (lf 16040845519) (lf 141304224522429) (lf 119859250413626)) (node (lf 4228243499) (lf 121510733373595) (lf 3359035) (lf 4228243499))) (node (node (lf 1433759) (lf 138551150198956) (lf 16040927399) (lf 1187973)) (node (lf 10404368998033204142098) (lf 58829979607107) (lf 140203907735787) (lf 14630469649)) (node (lf 100616656707747) (lf 5839151123) (lf 140754603065534) (lf 128657088397396)) (node (lf 97318524526761) (lf 6241820701) (lf 3342667) (lf 97318524526761)))) (node (node (node (lf 1335431) (lf 1387141673934684180) (lf 8523604047) (lf 3473761)) (node (lf 10403094675) (lf 1144019321196232862) (lf 13355938164705535475786) (lf 2031749)) (node (lf 6241361941) (lf 14027432139) (lf 141303419363561) (lf 16107372656)) (node (lf 102816082665643) (lf 12617996332616565440534) (lf 3449251) (lf 16644964464))) (node (node (lf 581639) (lf 11584834533905444192282) (lf 1144036915261587614) (lf 3408241)) (node (lf 1237015) (lf 15235375299) (lf 7315742765) (lf 14228185172)) (node (lf 10805829787) (lf 7449731147) (lf 140754200363224) (lf 1491016)) (node (lf 7315234853) (lf 136354006220952) (lf 3326223) (lf 7315234853))) (node (node (lf 918828892453732484) (lf 499771) (lf 7315677253) (lf 3416479)) (node (lf 119307280490633) (lf 12027628456416746422278) (lf 1135037413930401964) (lf 1376273)) (node (lf 6644129827) (lf 5436448841) (lf 139104060407996) (lf 138550948364346)) (node (lf 12819243183) (lf 999920078253801626) (lf 3522875) (lf 12819243183))) (node (node (lf 139273) (lf 4228341791) (lf 16040648871) (lf 1376389)) (node (lf 102814874558611) (lf 129206509478091) (lf 16175194287) (lf 16107044881)) (node (lf 12282306727) (lf 51132995624981) (lf 141304359002353) (lf 139652204838996)) (node (lf 1080961229026295952) (lf 121510733455565) (lf 3424597) (lf 1080961229026295952)))) (node (node (node (lf 1597603) (lf 104465887019174) (lf 69825364418639) (lf 3391845)) (node (lf 12013756563) (lf 4228259873) (lf 131407411765419) (lf 17046741118)) (node (lf 12684861595) (lf 14027432133) (lf 9445818464107210014928) (lf 1491112)) (node (lf 129205167038635) (lf 122610110881991) (lf 3211529) (lf 17047683198))) (node (node (lf 1630343) (lf 103916399648939) (lf 193520355377184) (lf 3506545)) (node (lf 118208171548823) (lf 5704818755) (lf 8389501005) (lf 14630838362)) (node (lf 12819095707) (lf 14027448519) (lf 2072701) (lf 15704965226)) (node (lf 11879686309) (lf 51133398212635) (lf 3162395) (lf 11879686309))) (node (node (lf 647199) (lf 8389107771) (lf 195720318304292) (lf 3539325)) (node (lf 972865490711134344) (lf 963883583311200390) (lf 62129856929871) (lf 12482723857)) (node (lf 15235113123) (lf 1080978823360118928) (lf 210015244501054) (lf 14630469704)) (node (lf 16040452267) (lf 6241869909) (lf 3375433) (lf 16040452267))) (node (node (lf 1187977) (lf 69823216705583) (lf 130857454583974) (lf 12483338298)) (node (lf 120407194820755) (lf 120410416439491) (lf 16040943823) (lf 16912449553)) (node (lf 6715398561535624495238) (lf 12544200348022960848916) (lf 141304291885296) (lf 16644751446)) (node (lf 417811) (lf 139103053766813) (lf 3408215) (lf 417811)))) (node (node (node (lf 303109) (lf 855784546461073558) (lf 140202699612367) (lf 3359083)) (node (lf 5704491029) (lf 5033746499) (lf 1071986469458493610) (lf 1376263)) (node (lf 12684861589) (lf 15906480325) (lf 9445818464106941382832) (lf 14362673238)) (node (lf 129205167022243) (lf 118761685827734) (lf 3244301) (lf 129205167022243))) (node (node (lf 756683911430455428) (lf 105015911211163) (lf 811075) (lf 3473779)) (node (lf 118209782210711) (lf 117111747289283) (lf 132507057873069) (lf 2031623)) (node (lf 14966841503) (lf 14966972619) (lf 1711436585126035516) (lf 17047142526)) (node (lf 15906218149) (lf 12765570287955624935450) (lf 3440925) (lf 15906218149))) (node (node (lf 1695889) (lf 8389107757) (lf 16040927459) (lf 3441023)) (node (lf 50031738724379) (lf 1663051) (lf 69826438324303) (lf 14227767313)) (node (lf 368677) (lf 6107603027) (lf 141304358887615) (lf 16912449608)) (node (lf 8781505959783715651750) (lf 68725718605909) (lf 3490121) (lf 8781505959783715651750))) (node (node (lf 1204243) (lf 140200551866551) (lf 16712016041) (lf 14228168788)) (node (lf 981871590655615122) (lf 981897982156300482) (lf 17114718415) (lf 1376408)) (node (lf 1044931881915941000) (lf 121510330671253) (lf 3187075) (lf 131956025983066)) (node (lf 12282388627) (lf 1135028616763637916) (lf 3359067) (lf 12282388627))))) (node (node (node (node (lf 548883) (lf 3422855189) (lf 6376054863) (lf 3375457)) (node (lf 3422773267) (lf 860289795624386718) (lf 61030211084331) (lf 16107044869)) (node (lf 6241361947) (lf 7315529805) (lf 1657386792662171696) (lf 14362542166)) (node (lf 58827831861283) (lf 120960574849172) (lf 3326211) (lf 16644915306))) (node (node (lf 1613957) (lf 11584834534455804051482) (lf 1004422578034032798) (lf 3211631)) (node (lf 702645114753925252) (lf 15235326147) (lf 68727060930667) (lf 589831)) (node (lf 2080595991) (lf 6376005711) (lf 1859763) (lf 16912810108)) (node (lf 3288703019) (lf 136903762026649) (lf 3211535) (lf 3288703019))) (node (node (lf 1417373) (lf 846779546229620890) (lf 1859747) (lf 3219847)) (node (lf 7896026205551422750854) (lf 1630279) (lf 1135039063399416012) (lf 17046757502)) (node (lf 88521290514576) (lf 8781650092566125297862) (lf 140754468831452) (lf 128655343566906)) (node (lf 7449468971) (lf 122610245001371) (lf 3391803) (lf 7449468971))) (node (node (lf 1695903) (lf 138551150198940) (lf 15637995687) (lf 1245189)) (node (lf 10404369013426501148690) (lf 12175256455500821782594) (lf 132507192090831) (lf 14630920282)) (node (lf 11342766243) (lf 6107586627) (lf 140754602934462) (lf 131955623329876)) (node (lf 132503030833321) (lf 8389369933) (lf 3440973) (lf 132503030833321)))) (node (node (node (lf 1597575) (lf 105015642841239) (lf 8523603999) (lf 3490145)) (node (lf 12013707411) (lf 1144019320927797406) (lf 13355938164705535475754) (lf 16912449541)) (node (lf 85837127663781805736280084) (lf 13758980293) (lf 141303419363505) (lf 2031768)) (node (lf 129204361732267) (lf 1540282755446358038) (lf 3482023) (lf 138554572243056))) (node (node (lf 1122439) (lf 105016045559987) (lf 193520355475536) (lf 3441009)) (node (lf 1252017190627065862) (lf 1017924579749298371) (lf 8389533805) (lf 14362001415)) (node (lf 12819112095) (lf 7449731143) (lf 17181909224) (lf 14228570196)) (node (lf 11879686315) (lf 1794139) (lf 3277077) (lf 11879686315))) (node (node (lf 385031) (lf 8389107771) (lf 7315677221) (lf 3441021)) (node (lf 720660063086346376) (lf 13893165251) (lf 1135039063399170220) (lf 1376401)) (node (lf 11476983971) (lf 7583965261) (lf 2089087) (lf 139650460008506)) (node (lf 16040468655) (lf 120960977551514) (lf 3350935) (lf 16040468655))) (node (node (lf 270353) (lf 8523341883) (lf 130857454813382) (lf 1490949)) (node (lf 120407060603027) (lf 120410282221763) (lf 140203907735759) (lf 16107315312)) (node (lf 11745419427) (lf 1531274456545771588) (lf 141304358969585) (lf 119861129461846)) (node (lf 1466419) (lf 139103053766869) (lf 3473749) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 104465887019158) (lf 122610245099727) (lf 3424613)) (node (lf 801725406134829203) (lf 401441) (lf 129207851638955) (lf 1187975)) (node (lf 14832345243) (lf 14832771277) (lf 9445818464107210014896) (lf 12483625018)) (node (lf 102816082649251) (lf 122609976533143) (lf 3227913) (lf 139654889193596))) (node (node (lf 1122313) (lf 103916399648923) (lf 193520221159456) (lf 3359091)) (node (lf 118209782161559) (lf 5167980613) (lf 8389500973) (lf 15704580202)) (node (lf 14966579355) (lf 14966989007) (lf 208915598770268) (lf 16107618416)) (node (lf 12685025453) (lf 50033349713947) (lf 3195163) (lf 12685025453))) (node (node (lf 9961593105864873607174) (lf 499741) (lf 195719646969892) (lf 3359103)) (node (lf 972865490711117960) (lf 1477224663142154308) (lf 62129856929839) (lf 12483436602)) (node (lf 8338730055520019054755) (lf 131955422773392) (lf 1720444884026638398) (lf 15704342600)) (node (lf 12819226791) (lf 6241869901) (lf 3408201) (lf 12819226791))) (node (node (lf 1319057) (lf 69823216705567) (lf 130857051930790) (lf 589829)) (node (lf 120409073901723) (lf 129206509461699) (lf 16040943791) (lf 16912621692)) (node (lf 792726454291169416) (lf 1531274456545656852) (lf 141304291852528) (lf 138552827412566)) (node (lf 3959840803) (lf 139103053717709) (lf 3424599) (lf 3959840803)))) (node (node (node (lf 565253) (lf 1531963) (lf 140202699612319) (lf 3391851)) (node (lf 10182981046450943836164) (lf 6644359235) (lf 1062978719843958954) (lf 1376391)) (node (lf 14832345237) (lf 15906611405) (lf 9445818463007429755056) (lf 14631108698)) (node (lf 837765199746654370) (lf 122060220711062) (lf 3260685) (lf 837765199746654370))) (node (node (lf 9887797121271134814212) (lf 102816351084699) (lf 811043) (lf 3506547)) (node (lf 6715326495144419672198) (lf 112163408068740) (lf 139104127639757) (lf 2031751)) (node (lf 8191210140627843104918) (lf 16040714443) (lf 1711436585126035516) (lf 12482838586)) (node (lf 15906349229) (lf 12765570287405265141786) (lf 3309867) (lf 15906349229))) (node (node (lf 1302663) (lf 139100906021037) (lf 15638225095) (lf 3473791)) (node (lf 50031738740763) (lf 58829979623499) (lf 69826438324271) (lf 14228267092)) (node (lf 92370051022980) (lf 5704933443) (lf 141304358756543) (lf 17046683720)) (node (lf 1450033) (lf 51133398294557) (lf 3195211) (lf 1450033))) (node (node (lf 1812111379) (lf 140200551866543) (lf 136905372803241) (lf 14362001413)) (node (lf 981886983818403986) (lf 1053955576194228418) (lf 17114718383) (lf 1491096)) (node (lf 1400875) (lf 120960776315076) (lf 3195139) (lf 16644784218)) (node (lf 12550824099) (lf 1135028616360984732) (lf 3391835) (lf 12550824099))))) (node (node (node (node (lf 9518817198302440767492) (lf 499749) (lf 8523604055) (lf 3408225)) (node (lf 5570256915) (lf 1144019321196298414) (lf 59930565173291) (lf 16107217008)) (node (lf 4093911069) (lf 7315628109) (lf 1657386792661942320) (lf 14630977626)) (node (lf 10994520702001000833058) (lf 1761367) (lf 3350935) (lf 138554169589866))) (node (node (lf 73735) (lf 11584834534455803985946) (lf 1144036915530088606) (lf 3285391)) (node (lf 954848892909928580) (lf 13624729795) (lf 8389501035) (lf 1105992)) (node (lf 4228112411) (lf 7449747535) (lf 1851570) (lf 17047027838)) (node (lf 3020251173) (lf 136354006221012) (lf 3244303) (lf 3020251173))) (node (node (lf 1679517) (lf 855786745484361882) (lf 15772442819) (lf 3375485)) (node (lf 119307280507029) (lf 47833655337027) (lf 1135039063399415980) (lf 1245201)) (node (lf 88521156264080) (lf 1712209) (lf 140754468831420) (lf 131953878499386)) (node (lf 7449600047) (lf 122060556427466) (lf 3440955) (lf 7449600047))) (node (node (lf 1695919) (lf 138551150084252) (lf 16040878279) (lf 1245317)) (node (lf 102815008792731) (lf 12175328513094859710530) (lf 17114734831) (lf 15704342545)) (node (lf 100617059377319) (lf 6107586579) (lf 140203706269886) (lf 16644735060)) (node (lf 797232803100295312) (lf 8389369885) (lf 3375445) (lf 797232803100295312)))) (node (node (node (lf 1335443) (lf 100617327796375) (lf 69825364451415) (lf 3514795)) (node (lf 10403111059) (lf 4228358177) (lf 13355938164155175485482) (lf 16912523388)) (node (lf 10805813403) (lf 14832738507) (lf 141303419347177) (lf 16912679036)) (node (lf 102815948431523) (lf 1540278906820018198) (lf 3514795) (lf 139654083887216))) (node (node (lf 1237127) (lf 105016045559979) (lf 193520355475488) (lf 3457393)) (node (lf 100615582834835) (lf 1613893) (lf 7584194637) (lf 14362402902)) (node (lf 14966595743) (lf 7449862223) (lf 17181909208) (lf 14362787926)) (node (lf 12684992683) (lf 51133398278219) (lf 3211543) (lf 12684992683))) (node (node (lf 647175) (lf 4094124077) (lf 7315431461) (lf 3473789)) (node (lf 972865490711134356) (lf 14430036163) (lf 1957999) (lf 1490961)) (node (lf 12013854883) (lf 7583965257) (lf 210015244632158) (lf 14227767368)) (node (lf 11745452199) (lf 122060489179290) (lf 3547567) (lf 11745452199))) (node (node (lf 401425) (lf 8523341871) (lf 130857454813350) (lf 1491077)) (node (lf 120409073885339) (lf 129206375243971) (lf 140203907735727) (lf 2031633)) (node (lf 12282290339) (lf 1531274456545771540) (lf 141304224751857) (lf 128657222615126)) (node (lf 483379) (lf 121510733455517) (lf 3490133) (lf 483379)))) (node (node (node (lf 73733) (lf 100617260679318) (lf 140202699612375) (lf 3457381)) (node (lf 1220629) (lf 1597507) (lf 1071986469458690250) (lf 1245191)) (node (lf 10805813397) (lf 15906513101) (lf 8892402629997261095088) (lf 1376328)) (node (lf 129204361715875) (lf 122060287959238) (lf 3178765) (lf 129204361715875))) (node (node (lf 1188959098322862084) (lf 105015911276715) (lf 1859683) (lf 3391859)) (node (lf 100615985488019) (lf 5704851525) (lf 139104396091627) (lf 16107044871)) (node (lf 12819095703) (lf 16040730831) (lf 208915598770236) (lf 2031798)) (node (lf 15906250925) (lf 12765570287955625001034) (lf 3244315) (lf 15906250925))) (node (node (lf 1302673) (lf 1024061) (lf 1603340847549022244) (lf 3383707)) (node (lf 1269787) (lf 1477224663142154248) (lf 69826572574799) (lf 589841)) (node (lf 1351717) (lf 131955422757008) (lf 1720444884026638398) (lf 16107044936)) (node (lf 16040452263) (lf 8389369947) (lf 3424585) (lf 16040452263))) (node (node (lf 1450129) (lf 105015911309487) (lf 16712081641) (lf 1089608)) (node (lf 120409073868947) (lf 129207314800843) (lf 140203773485263) (lf 17046683665)) (node (lf 1044928033423917192) (lf 121510599237829) (lf 141304157634800) (lf 139652339056726)) (node (lf 12550856883) (lf 139103053717661) (lf 3473751) (lf 12550856883)))) (node (node (node (lf 1122437) (lf 33539064422427) (lf 140202699579599) (lf 3441003)) (node (lf 117108257235091) (lf 6644392003) (lf 1071985919098699946) (lf 1491079)) (node (lf 14832607389) (lf 8707854109071898132676) (lf 811091) (lf 15704850538)) (node (lf 1053937981860438178) (lf 136903762043093) (lf 3293453) (lf 1053937981860438178))) (node (node (lf 1286289) (lf 855787295844221098) (lf 7181459523) (lf 3252619)) (node (lf 7895918115861830975622) (lf 116561454579844) (lf 139104127639725) (lf 16912449543)) (node (lf 1318945) (lf 14966972615) (lf 141304224653533) (lf 116560715481146)) (node (lf 8707709976289488486564) (lf 122610379350219) (lf 3391797) (lf 8707709976289488486564))) (node (node (lf 1433735) (lf 139100906021021) (lf 15638225063) (lf 3506559)) (node (lf 50031738707987) (lf 58829174300739) (lf 13503521126143666798638) (lf 14362001425)) (node (lf 94569074278532) (lf 5704933395) (lf 140203773386943) (lf 117661971955796)) (node (lf 7583703087) (lf 6241820749) (lf 3244363) (lf 7583703087))) (node (node (lf 5570207763) (lf 140200551866527) (lf 136355549880488) (lf 14362386518)) (node (lf 1286173) (lf 1679437) (lf 9372026984762365821102) (lf 12483493946)) (node (lf 58827831877675) (lf 990910679573102740) (lf 3219847) (lf 138553095848026)) (node (lf 12550824083) (lf 1826911) (lf 3440987) (lf 12550824083))))) (node (node (node (node (lf 1204359) (lf 303125) (lf 6376054815) (lf 3440993)) (node (lf 10134659219) (lf 1144019321196298398) (lf 59930564976683) (lf 2031621)) (node (lf 6241394717) (lf 100344827939109294114947140) (lf 1657386792527724592) (lf 15704719466)) (node (lf 10994736874783114616866) (lf 1540282755446358086) (lf 3416479) (lf 139653681234026))) (node (node (lf 188423) (lf 11584825526706189451290) (lf 1144036915530023070) (lf 3375473)) (node (lf 954848893111279748) (lf 15235342531) (lf 7315742797) (lf 14227767303)) (node (lf 6375596059) (lf 5302214727) (lf 141303956185305) (lf 12483739706)) (node (lf 7315234859) (lf 119311374647448) (lf 3260687) (lf 7315234859))) (node (node (lf 1679533) (lf 1548349) (lf 15772442787) (lf 3391869)) (node (lf 119307280507017) (lf 47834058006599) (lf 1080994218401956012) (lf 1245329)) (node (lf 2885984291) (lf 5436465225) (lf 140754468700348) (lf 16644522042)) (node (lf 11879702695) (lf 122060556427418) (lf 3473723) (lf 11879702695))) (node (node (lf 927837191354318982) (lf 1564735) (lf 15235342503) (lf 1376261)) (node (lf 120407194837147) (lf 120410416455883) (lf 16175194319) (lf 15704662122)) (node (lf 11745435815) (lf 1744981) (lf 141304359002361) (lf 138552693194836)) (node (lf 1080961229026328720) (lf 68725718556701) (lf 3391829) (lf 1080961229026328720)))) (node (node (node (lf 1597587) (lf 105015642742935) (lf 69825364451359) (lf 3375461)) (node (lf 12013723795) (lf 516129) (lf 131407546245323) (lf 17046683653)) (node (lf 10537361557) (lf 15906480331) (lf 141303419314353) (lf 17046896766)) (node (lf 129204227498147) (lf 1540282755446259734) (lf 3383707) (lf 16913465468))) (node (node (lf 1368199) (lf 105016045559963) (lf 1585318752055590944) (lf 3482023)) (node (lf 100615985504407) (lf 5167947843) (lf 7584194605) (lf 14630469639)) (node (lf 10671579287) (lf 14027448523) (lf 16712007896) (lf 14631223386)) (node (lf 15906218155) (lf 51133398278171) (lf 3277079) (lf 15906218155))) (node (node (lf 385055) (lf 4094124061) (lf 195720318304324) (lf 3506557)) (node (lf 972861642219094152) (lf 14430101703) (lf 69826572574827) (lf 1491089)) (node (lf 12013887651) (lf 114912791199888) (lf 210015244632126) (lf 14362001480)) (node (lf 12819226795) (lf 1810525) (lf 3342663) (lf 12819226795))) (node (node (lf 663569) (lf 8523341855) (lf 127558517047462) (lf 12482723845)) (node (lf 102815008776339) (lf 129207314784459) (lf 17114718443) (lf 2031761)) (node (lf 12282355879) (lf 1531270608053633044) (lf 141304291885304) (lf 131955757547606)) (node (lf 417827) (lf 139103053766861) (lf 3359063) (lf 417827)))) (node (node (node (lf 172037) (lf 104465886920854) (lf 122610245099679) (lf 3506533)) (node (lf 5704425491) (lf 5033730115) (lf 1071986469458690218) (lf 1245319)) (node (lf 14832378013) (lf 14832738501) (lf 9445818464107209818288) (lf 14228455508)) (node (lf 129205167055019) (lf 122060287959190) (lf 3195149) (lf 129205167055019))) (node (node (lf 684626317392527492) (lf 105015911276699) (lf 876643) (lf 3424627)) (node (lf 118209782145171) (lf 5704884293) (lf 132507057873101) (lf 16107233392)) (node (lf 14966579351) (lf 13893198023) (lf 208915598639164) (lf 16912924796)) (node (lf 12684992677) (lf 12765570287955625000986) (lf 3277083) (lf 12684992677))) (node (node (lf 1433745) (lf 8389107741) (lf 195720318058532) (lf 3408255)) (node (lf 32437539397651) (lf 1477224663142137864) (lf 69826572574767) (lf 1187912)) (node (lf 303139) (lf 5839167571) (lf 141304358887647) (lf 2031688)) (node (lf 16040583343) (lf 6241869853) (lf 3457353) (lf 16040583343))) (node (node (lf 1712273) (lf 105015911309471) (lf 16175145129) (lf 14227767301)) (node (lf 837756402579759250) (lf 129207314768067) (lf 140203773485231) (lf 17046839422)) (node (lf 1044931881915957384) (lf 121510599237781) (lf 3162371) (lf 128657491050586)) (node (lf 12282388643) (lf 995415378645057692) (lf 3490135) (lf 12282388643)))) (node (node (node (lf 1220741) (lf 94902964506261946789871642) (lf 140202699579551) (lf 3457387)) (node (lf 117108525670547) (lf 13356277955) (lf 1941613) (lf 12482723847)) (node (lf 1302559) (lf 5436465227) (lf 679987) (lf 16107503728)) (node (lf 1053944579064422562) (lf 119311441764505) (lf 3326221) (lf 1053944579064422562))) (node (node (lf 1417361) (lf 855787295844221082) (lf 1925347) (lf 3449251)) (node (lf 7896026202252887867526) (lf 954875284410613892) (lf 139104396091597) (lf 16912539772)) (node (lf 270367) (lf 16040714439) (lf 141304224653501) (lf 117660227125306)) (node (lf 1433647) (lf 122610379350171) (lf 3424565) (lf 1433647))) (node (node (lf 1695879) (lf 103916332482716) (lf 16040927431) (lf 57349)) (node (lf 10404224882845128286226) (lf 58829979639883) (lf 16175194347) (lf 14362484822)) (node (lf 94569275629700) (lf 6107619411) (lf 140754603065566) (lf 119860995244116)) (node (lf 7583703085) (lf 8389369941) (lf 3260747) (lf 7583703085))) (node (node (lf 1812127763) (lf 140200551833775) (lf 1925227) (lf 14630821978)) (node (lf 2214830107) (lf 5167996997) (lf 1974385) (lf 1245256)) (node (lf 58827026554915) (lf 120960776315028) (lf 3227907) (lf 139652607492186)) (node (lf 837769598262853778) (lf 6376087639) (lf 3490139) (lf 837769598262853778))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe623cac16908dd 0x58c23747978166 0xa8c15084948f33 0x14cc2c4864a8f37) (w 0x1e7e2d180528f3b 0x14c2bd86430b45 0xbc415547a1800a 0x1e9612a85348f47)) (q (w 0x148c3ca47a78956 0x1eae20c83c48f53 0x12ec02447ad85ea 0x19042ca44bb897a) (w 0x143d7c03b0aee 0x111417b849a8f63 0x15de2bb80048f67 0x165e01d857d0b2d))) (q (q (w 0xc3c02445a38b46 0x1ed624b849d0376 0x1ede0fd81fd0025 0x1223dcc25d0975) (w 0x5643d747bb87de 0x163c2f247af800a 0x1efe21f85248f7b 0xf1a3e0c58b0c29)) (q (w 0x107c2b247c381ea 0x15a42af47c584fa 0x62412047c789d6 0x1f2e18785428f93) (w 0x12323e6c30f0795 0x15ac2af47cf886e 0x1f4e0eb80668fa3 0x191430cc6550c31)))) (q (q (q (w 0x12943d284890fab 0x129424447d7886e 0x137c24e47d9886e 0x58c23c846e8fb7) (w 0x10dc250848a8fbb 0x1f860cc849c8fbf 0x1f8e27d833f00cd 0xe5a3e9c33f0fa5)) (q (w 0x10e400247e5873a 0x1f2a2bec57d0af6 0xad422947cb861a 0x1f9e272851888a7) (w 0x19623f4c35906dd 0x17623f5c5f30c7e 0x163c2e045d98b1a 0x7e40fb80128b83))) (q (q (w 0x1fbe1ea85368fdb 0x194a3f8c4150735 0x19242f347f38caa 0x17aa3fbc5d30feb) (w 0x17b23fcc6150c5e 0xbdc1e647fb8b1a 0x1ffe266846c8ffb 0x1542400c4170735)) (q (w 0x5c3f448038802 0xe7429647e98036 0x201e1ce852e900b 0x1582404c6490c8d) (w 0xf7c1b9480b89ca 0x104c17a83cc901b 0x20461258536901f 0x6c00b835706dd))))) (q (q (q (q (w 0x205626a854c9027 0x16ca40bc2f70795 0xcb42a745b38c86 0x19042d8432d8aa2) (w 0x130626080488b63 0x1a0a40cc6490c21 0x19242de481b869a 0xc96192854c8b7b)) (q (w 0x193a3dec7bd0ca5 0x16362f685370b1a 0x19a2c4c5890c0d 0x1fcc30145ed83a6) (w 0x157a40fc54d103b 0x208e20e882189f2 0x8fa412c4050aa1 0x11b2413c1f504f2))) (q (q (w 0x204c33b482982d2 0xf7c2c688129057 0x12fe25f84c08b1b 0x183a260c1d30511) (w 0x3d4122482d8fe6 0x20c62558532905f 0x20ce2f386490c09 0x16a241ac2510445)) (q (w 0x20322c2c0530b0a 0xc922d4c01b002e 0x12ac29a43238646 0x15c2406c24b064b) (w 0x4f4068483788f6 0x204c3de88249073 0x10aa3dec3a30cee 0x16261a685e90b12)))) (q (q (q (w 0x17ca2f7c6550bdd 0x1fac1c345f38c7e 0x206e23a881a9077 0x20aa41ec4e10fa1) (w 0x206c16b482b8746 0x206e2f385870ba6 0x198c41fc3a10a5d 0x210e3f986449083)) (q (w 0x10c22c6c2550b19 0xd343de8405051e 0x15b42b386830d1e 0x161c302858d0d16) (w 0x20ac33b86730bce 0x210433d852f0746 0x210c299428f8cc6 0xa3c23c86668b1b))) (q (q (w 0x206c409428f8d0e 0xe8433b86730cf6 0x14b400d80150746 0x1a1c147852b0cc6) (w 0x198e273846a851f 0x1eea2ebc62f0bad 0xc5c15f467387e2 0x198e16786628cf7)) (q (w 0x11b2345c7cb05f1 0x5da3ddc4e902d6 0x137c3c147bd82d2 0xfd425f4813886e) (w 0x98240dc5470a8a 0xafa130c2630086 0x1ec2131c2a10616 0x36406e82e105b6)))))) (q (q (q (q (q (w 0x5f40c183b7076a 0x1fe63fc836a9057 0x1e743094841889e 0x95429b4845889e) (w 0x212628d86ea908f 0x15da425c4a50a65 0xf1437145778af2 0xea2bcc3fd0802)) (q (w 0x15a43f345958b2a 0x1b1a3f3c07700ea 0x213e377884d8746 0xb8a428c3570dbd) (w 0xb8e246848b0602 0x1452180c3eb0845 0x13943f388538992 0x1dc03a8041007e))) (q (q (w 0x168e2d180528fcf 0x190c2bd48558282 0x10dc250844e8af7 0x1b5c15a86da90af) (w 0x11e40bc4859873a 0x55403a80710dde 0x21762b3854290b7 0x212242fc4a50a69)) (q (w 0x1dc03a849f0942 0x216e42d86ca9093 0x21861ad835d0f61 0x141a431c2b3089d) (w 0xd342804865869a 0x21a6202854c90cf 0x183c228486b899e 0x150a436c6530b1e)))) (q (q (q (w 0x15a42a2486f8ad2 0x200e135880290e3 0xf12439c2fb0799 0x10dc228487585f6) (w 0x133c436854c90ef 0x21e60b6847290db 0x1bca43dc35706d9 0x212625288490ada)) (q (w 0x1b6a43ec4cd0abd 0x1284436487f909a 0xfac1e2486d886e 0x220e267854c9103) (w 0xd5c1b582b50dad 0xf3c30a858b0bd6 0x221e1ff842a910b 0x1b5c3718889869a))) (q (q (w 0x181444286db07d6 0xf3c37586110b0e 0xfc02084c70a86 0xd5c1b548858a4e) (w 0x2212446c2b51117 0x114c43f488588ea 0x1b9c21b88850dae 0xf7c1b5487f90b6)) (q (w 0x213436d8357056a 0x114430a858b0bd6 0x216c43f86f3094a 0x162e36b86e7086e) (w 0x153426484cd0a29 0x1d4020803f0ada 0x1334434461580ee 0x163c32986150a32))))) (q (q (q (q (w 0x1bac42484510c1e 0x1dc03a840510da 0x1b9c2c5885b086e 0xad41b546158dee) (w 0x128442486ea90db 0x10a42b383fa90ff 0x154020803d0a5a 0x14aa442c6ef00b2)) (q (w 0x1bbc2b387bf0b16 0x192431a488f8dbe 0x18cc29048918be2 0x223c44246338b1e) (w 0x127411a819a911f 0x148c02b803f0ac2 0x14ac36f858b09de 0x7dc36748938ace))) (q (q (w 0x92411148939126 0x223c44986ee912b 0x16421183bd110a 0x10401e83fb00aa) (w 0x221602c80550852 0x223e020803d07f5 0x1252449c0b301a1 0x1fe422b4897887e)) (q (w 0xd3421547f9856a 0x133424f88969133 0xdac28e854d089e 0x220c373489b856a) (w 0x194c2f386111136 0x180c302858f0b0e 0xff436d86d71132 0xf41fb83bd079e)))) (q (q (q (w 0x1152308c6f70082 0x2124294885b10b2 0x1bbc2b68475086e 0x2126329858f0c1e) (w 0x1d42b684750a31 0x1334377885980ee 0x1b9c37b88490a9a 0x146c2b686ee9093)) (q (w 0x146e25a807700ea 0x1bbc44dc47b0d95 0x184437588490a36 0x146e447888507fa) (w 0x221428d841507ed 0xeda28dc041007a 0x159c402461181aa 0x1f8622387e0900b))) (q (q (w 0xfe428d88050ddd 0x201601e8041082a 0x16402a83eb084d 0x1c444948498a36) (w 0x2024302488580e6 0x109c1df823e911f 0x99c13586d303ea 0x19142c786530aa2)) (q (w 0xf413282550a6e 0xf3c02c8055007e 0x1bdc42486f307fa 0x210c2a64805900a) (w 0x224e26685331093 0x211a44ec8430a6d 0x227e329858f0c8a 0x194c2c786451061))))))) (q (q (q (q (q (q (w 0x194c32a86268b1f 0x201436746278a02 0x16402a84288ca7 0x15418048058ca6) (w 0xc06329851b00b2 0x194e2c386470a65 0x14a2301c5ef0c05 0x146c377889b109a)) (q (w 0x146c2b586ee8a37 0xd3436b451b900a 0x191c2c386050856 0x1bac1fe83cf1022) (w 0x146e18086f30a36 0x1b4c41383bf07f1 0xfc01e82650a36 0x1b3c40283010082))) (q (q (w 0x1ecc11d83cc8603 0x1f54245451b85ee 0x1b4e25084508b0f 0x1f5600780f510e5) (w 0x182a402c4a30a65 0x213c1fb489b8c1a 0x14a1fbc03d0082 0x20ec2a645a58b4a)) (q (w 0x5ec2e18220909f 0x9ac2a748a18c92 0x1ede3db819a9147 0x220a452c62f0c59) (w 0x1b2a453c4cf0c4e 0xfdc29788a988f2 0x22ae0ff852487ef 0x22b62b484e50abd)))) (q (q (q (w 0x8fa1fbc3f70ddd 0xad416948af811a 0x13bc2af48b1869a 0xb3405d839a9167) (w 0x1a4c3f648b5801e 0x24407b47ed8cc2 0x22e602a803d116f 0x133c45dc43f0dcd)) (q (w 0xbdc0a787b6917b 0x1ede2928495092e 0x1752082c1050859 0x124c1e645d58c7e) (w 0x1b3c44286c68927 0xe8436348858dbe 0x221636f86ef110a 0x216c25087f90dad))) (q (q (w 0xf3c37583570dce 0x22141fb83eb0db6 0x1fe43f386148ff3 0x184a2c5c8850b16) (w 0x21341fd46138c7e 0x14bc2c5803d0082 0x1fe60fa85248b17 0x22622c5c8a90b15)) (q (w 0x22a637586f7080a 0x181445485671165 0xad41b585e70c92 0xf3c1f586db06ae) (w 0x162c44283f70602 0x18a22f3c6d708ea 0x22a628086538ca6 0xf3c1a687b7099a))))) (q (q (q (q (w 0xfdc02b86610d26 0x132c36b858b087e 0x1bcc255803f0082 0x179e23a86eb0bce) (w 0x1e761b5879d0bd1 0x18fc2f448bf856a 0x22fe25588be8bd3 0x153424f84cd0f6d)) (q (w 0x1834323865d0a66 0x2264302860b0c92 0x1f6c265460b880a 0xf3445c823b0a36) (w 0x10fc01f804105ee 0x1bac30586f68f6f 0xb4423584df09de 0x198434980590dae))) (q (q (w 0x10fc1c28057007e 0xf3c37985250f6e 0x10fc1fb88850602 0x1b3a305c5e70b16) (w 0x14f429547b78fda 0xbdc1e688b90a36 0x10fc18085250f6e 0xfdc30585e70b16)) (q (w 0x162e0b6821087ef 0x8622f3c5670abd 0x18942d7460b84f2 0x1ede02980ab0b4e) (w 0xe0a3f6c5750abd 0xe1a442c01f0046 0x12fa448c5211122 0xbea45cc01f0232)))) (q (q (q (w 0x19042d048c18542 0x190608883ca8b43 0x3c461c0111155 0x231e09a839a918b) (w 0xdfa464c6bb00cd 0x7b439348cb873a 0x233e0d9825e919b 0x15ac468c47b0a55)) (q (w 0x23561ac886c91a7 0x235e39e873b0e82 0x158246cc4750a55 0x237627688db84f6) (w 0x14822f6c02f0bd9 0xd6442046358c6a 0xc541a74841856a 0x237e1258742862b))) (q (q (w 0xa22294c56b0a51 0x11c12f48e18272 0xfcc02448e3808a 0x7440ce48e587ea) (w 0xf94082853691cf 0xa12082c64b0c0e 0x1f92142c28700c2 0x122143c1350272)) (q (w 0xf140dd81110f96 0x23a61f58547078e 0x23ae0228043098d 0x842476c16d0431) (w 0x11c26248ef82d2 0x4443da44c38986 0x18a2262c245047a 0x1d7a478c5351012)))))) (q (q (q (q (q (w 0x10542b248f386be 0x22be0fe88ae91eb 0x14d247bc4ef0ac9 0xf5429948f99086) (w 0x5340a5823c91f7 0x22408780a491fb 0x15ee2bd800491ff 0x17c2478c8f10a01)) (q (w 0x18bc30449019012 0x189c434462d8c5a 0xf543af4627869a 0x241625185349207) (w 0xc9632486470649 0x1672323c51d089d 0x11ca2cec03b0c02 0x102c2a84601887e))) (q (q (w 0x16862d08052920f 0x12de25b84b90091 0x186a484c133047d 0x7f411f461b8c92) (w 0x16fe31f85be9217 0x10c230fc62f0c3d 0x13c424a462f903a 0x992486c2f5087e)) (q (w 0x4741fd890f808e 0x244e0fa88ee9223 0x2302131c02304c5 0x7c47f48c18616) (w 0x56e010815a91ff 0xb020aec02102b9 0x8c15d42c18046 0xafe01182be8577)))) (q (q (q (w 0x57a0a1c0730285 0x1d40f3415f8042 0x29e00f80a683cf 0x5c2061c02d0185) (w 0xb405f4171805e 0x30601680c0817f 0x2ea05ec02d0179 0xc43e940bb805a)) (q (w 0xde01580368fa7 0x7a20a2c0730289 0x1d40f241e980ea 0x29600f80a483cb) (w 0xd4200fc01f0145 0x1dc1a740a380ee 0xd4603b8354869f 0xaf201cc02b0071))) (q (q (w 0xc416842bd8046 0xd4e03b835285a3 0xc52011c0230cf5 0x5401a431580ee) (w 0xd5622187dc806b 0x2aa164c0290591 0x5c04d40ab804e 0x19ee21f87da8137)) (q (w 0x1eea3edc0310fc5 0x7dc47647bb8886 0x1f8e00588b48fbb 0x122bfc57f0009) (w 0x160c00245818b02 0x160e2cd803a800b 0xea2ccc5990075 0x169c029403b8b3e))))) (q (q (q (q (w 0x42e2dc810a80a7 0x1482183c5e3060d 0x18dc290459b8c72 0x148631d85208b3f) (w 0x17fa2d3c60d0bed 0x17342e445b98c1a 0x173632a85f88b93 0x17ea2e1c6490b85)) (q (w 0x192431a45e38c92 0x167e31f859e8bef 0x164a2edc6430bb5 0x18f42bf45938c7a) (w 0x177e31285de8aff 0x160a2c0c6250b01 0x189402945838c4a 0x162e5800480a7))) (q (q (w 0x4a01dc5cb0075 0x17c009402d805a 0xae015801280bf 0x4a017c02f0025) (w 0x16c00940318062 0x17602e801280b7 0x4a2e5c6930025 0x1a8400945f98d62)) (q (w 0x17fe34d80128bf7 0x4a306c6970025 0x1acc00946258d4a 0x18de36180128c6b) (w 0x4a31cc6bb0025 0x1a74009463b8d7e 0x18fe35480128c7b 0x4a321c6ad0025)))) (q (q (q (w 0x1c03340138d6e 0x260048066800f 0xd2005c00b00cd 0xda01ac069004a) (w 0x7401c4037803a 0xae00e802a8073 0x17e2033c6610b95 0x19c42fd45cb8cfe)) (q (w 0x17ee33485fe8bf3 0x18922ffc6650c19 0x1a0431a460d8cea 0x18d634886368c4b) (w 0x18ea31bc6890c71 0x19b431e46398d1a 0x18f633c863e8c77 0x4a31fc67d0c85))) (q (q (w 0x6bc24e40138d0a 0xbdc1554643892a 0xfb432180488c93 0x190c2654655877a) (w 0xbc2394661892a 0x11407b46658062 0xb401782168ce3 0xae4330467583fe)) (q (w 0x2dc10946798542 0xc041f486548cfb 0xe0408d837a8603 0x19541fc837a8cab) (w 0x53c17c849c8cff 0x1c401c46818022 0x1a16220846a8073 0x1252346c4450a49)))))))) (q (q (q (q (q (q (q (w 0x10a2348c5090a1a 0x1082349c05f00b6 0x10a2210c42500c6 0x12943c0442580c2) (w 0x10dc22746978956 0x113a34ec6250d37 0x1a6c3c346a1894a 0x1aa609980f68d4b)) (q (w 0x1ab639988830e61 0x1a94358c4a50f0d 0x1ace13585508d4b 0xf543bb46b78e4e) (w 0xd4e19983528d77 0xe6235fc1370181 0x66a361c031005a 0xce445ac49d0c86))) (q (q (w 0x12dc24a48ed80ca 0x245e0b58472922b 0x1cc248cc3d50efd 0x664262491b894a) (w 0x24761ea877a898b 0x1dfa0c5c18b0931 0x1daa48fc77507fe 0x247e48f8401080a)) (q (w 0x1772490c35f0715 0x173a2eec2e50afe 0xc9c491c2c9000a 0x25c49149258052) (w 0xa41b5887b056a 0x195a491c43b0872 0x195c35949278bee 0xdac15a87149253)))) (q (q (q (w 0xf4449487f51257 0x247c38d83590e4a 0x10ec492492d8e2e 0x1fc07f80de925f) (w 0x17a446b40ff8242 0x16dc07f83b70bfa 0xc8409081c500a6 0x10ac21685510a9a)) (q (w 0x181432b83870716 0xf44368869f0be2 0x3fe39e874106b2 0x37c0f7857f0b69) (w 0xe2c49781230bee 0x1fd446b4121870e 0x1d0439f83d101fe 0x24b407fc73d0e96))) (q (q (w 0x20ac2454321923e 0xc822dac5cd0c32 0xc9c49143218ac6 0x1fa41c383d1076a) (w 0x17a42f9859f0bc6 0x7b41ab86590cae 0x18642a887248c33 0x1c5c48f87190e36)) (q (w 0x3fe48f80fe8c33 0x3fa3f4c1ed0bed 0xd5c49540ff8c32 0x10dc277871c8c33) (w 0x14843fd861891af 0x7b439185e711ae 0x1c6438d83d106ae 0x172a30cc7210e2e))))) (q (q (q (q (w 0x1b8c00580070012 0x3fc30c87128b97 0x10c207fc32104ce 0xb52190c06f00d6) (w 0x16b40554619869a 0x1b8e1d1852c8b5b 0x3743d848d78df2 0x24ae29182129247)) (q (w 0x9c613982710b45 0x3fc46bc8d70e41 0xb4207fc4210436 0x195c2a6492d867e) (w 0x24ce1a385a29263 0x180e1c386031131 0xdaa49ac89b0855 0xd343a949379066))) (q (q (w 0x2cc10949398f02 0xd261a4842a9277 0xe5a1a2c3450855 0x24fe1cf893d8166) (w 0x25061a684cf0a01 0xd3445349438942 0xd942bf48a78942 0x1be41d0852c928b)) (q (w 0x252644c8714928f 0x21b24a5c9470e41 0xd22436c35907a2 0xd742bb494d87ba) (w 0xb341cc494f86b6 0x1e7c03f857a92a3 0xf841ee859692a7 0x3fe4a580fe92ab)))) (q (q (q (w 0x17724a5c4df08d5 0x10ac15b80dd063e 0x10ec21b83b7076a 0x178c44d836b0872) (w 0x195c32e85e90b3e 0x17761e883590cb2 0xaec02482a10c81 0xfac44283830632)) (q (w 0x22435449578376 0x46402487cb0796 0x6ec44288e912ae 0x22161f585470a86) (w 0x6ec10d803d04bd 0x23a61f585470a86 0x22124abc3391181 0x1512474c21b11d2))) (q (q (w 0x23a438b49598976 0x1402474c0ff0e46 0xba1a5c4ad0696 0x16b24adc00b000e) (w 0x21ec1c5895500fe 0x14b41d0871906ae 0x81413582230df2 0x199c36481ed040e)) (q (w 0x170c32c85f30bd2 0x1c52102c54d0cae 0x3842db8583129a 0x924111820900f6) (w 0x199c36481ed04d6 0x195c2e186590b7e 0xeac102865d1136 0x50421642058a9a)))))) (q (q (q (q (q (w 0x226c102820787c2 0x1c7a102c54d0cba 0x5f4281871d096a 0x8820d1c49f0346) (w 0x19cc2a181a304d6 0x7b410281a1049a 0x195c2e186690d96 0x68e2a6865b114a)) (q (w 0x1c64102c3570715 0x1be4091852d0742 0x9360f682490446 0x195c2e181a304e6) (w 0x68e2a686590be6 0x524195829b12a5 0xd5c2cf83870716 0x93429683a10e32))) (q (q (w 0x88c11081c30df2 0x196432b85f30b86 0x68c13582490aa2 0x1a6433386c903da) (w 0x10144a387188347 0x10f42cf41a38346 0x10dc3b6424d86b6 0x10f615a84568657)) (q (w 0x10aa446c5e91119 0x10dc3c143238646 0x5b4167895a928f 0xe6c209895a929b) (w 0x1c824a9c94d02da 0x7e431a41a38346 0xd5c3ba495d83ee 0x3fc0d1872492bf)))) (q (q (q (w 0x52c0cd40ff91d2 0xd6c1ae857a8347 0x3fe07f872291d3 0x15f24b0c4050409) (w 0x1024191457d8876 0xd7404b836c8647 0x25961d0893c92c7 0x23a24b3c0990411)) (q (w 0x264104836d028e 0x14c3cf85b701c2 0x16a44b186c90d32 0x192c2df85e90756) (w 0x170411081c30446 0x102c2a7825103da 0x19143f985510812 0x3fc13583df1022))) (q (q (w 0x1fc1c549698e4a 0x25943ae436186c2 0x11b24b5c72b0e02 0x12140c3496d8a46) (w 0x25be1a38430890b 0xff4202893f0e31 0xd261f1834892e3 0x17ea4b9c0090c6d)) (q (w 0x235c38b49758012 0xb1c16a48d792d2 0x1fc0704969868e 0x210c2a849778246) (w 0xf54200881112f3 0x25f638d826b12f7 0x19d2481c3df1205 0x84c0fb81f912a2))))) (q (q (q (q (w 0x25f407f46758166 0x204207fc72511ae 0x12cc29a48d787be 0x1b5616a86d48967) (w 0xa401286190d45 0x43c044801e804b 0x25460b784728c33 0xf2a4bec1330795)) (q (w 0x3641db497f8c32 0x260e22385249303 0x41c218498583ee 0x109a083c34d1132) (w 0xf5c4c04427867a 0x261e0fc85249303 0xf124c4c2cd0c6d 0xa7c15d497d92fa))) (q (q (w 0x1aa635483ca9317 0xe2c21880a91071 0xd5c1c3483986be 0x1c444c285fa931b) (w 0xa8419c809d1182 0xf2c1e3837f06f6 0x170c11180d507d6 0x7b4124826b0cae)) (q (w 0x109a4c7c6f90746 0x19d40598399050e 0xd3441c8719127e 0x1c6c38880390e2a) (w 0x226c37c83a3131e 0x154432c865d0be6 0x15b438f86690436 0x3fc390872304d6)))) (q (q (q (w 0x186405080f68ceb 0xf1c1bf812f011a 0x1c641f5839d0fca 0xff420084050e36) (w 0x1c84391821b0cea 0x5242bd85ac8ceb 0x8142cf829b0246 0x7b41ab838706c2)) (q (w 0x4540a1429b8be6 0x105c01c80cf01a2 0xe8438889650166 0x1a64333829b0e32) (w 0x170c11082230cb2 0x1be40f682490cae 0x1c6a14dc26b0aa2 0x7b42a8829b0bba))) (q (q (w 0xa6e13586990cce 0x1c6437c89650e21 0x1c5c14d83fd080a 0x9214dc7210cea) (w 0xe3c012c5f50bae 0x17762f785d08b5b 0x10aa2fac3d51021 0x199e1ea8811111e)) (q (w 0x1c52192c3250cad 0x9441924675869a 0x17ec0fb8710864b 0xb3421f8525011e) (w 0xe741ca87e50e3a 0x153c1fe8719099e 0x23e1928551104a 0x6f4024830b0795))))))) (q (q (q (q (q (q (w 0x284287820902aa 0xdfc1bd852f012a 0x127c06a817b0746 0x88c11086f9079e) (w 0x20242e188110a6a 0x7b432c86570b7e 0x1c6c33486cb04a2 0x1be44b88710864b)) (q (w 0x1c7c13083250aa2 0x86c135897b011e 0xa6c298872101fe 0x3f44b180e0811f) (w 0xf1c1e6830d07f6 0x16cc38d80d50e2e 0x49c0e183fd0f3e 0x8842a8832d0a9e))) (q (q (w 0x1fcc135897b0446 0x192c32285e90b82 0x23c38b83df1022 0x14c412886c90d32) (w 0x1212047c1ed0536 0xfac1bf40ff8292 0x5261cf837e824f 0x166214dc5dd05a5)) (q (w 0x23c39242d38b26 0xcb630c8382864b 0xc2c15d4485878e 0x14ca2c9c2a10a1f) (w 0x11d429745dd911e 0x7b412789669073 0x258e267854e927f 0xe3601480270719)))) (q (q (q (w 0x215a4b2c4370c65 0x1b42824967856a 0x2294280406d80de 0x166e3e0859a92e3) (w 0x215c441c82d1105 0xa9419b82d090af 0x263e0dd825e92f7 0x19424c8c7fb0a41)) (q (w 0x25c432646518b92 0x1354163884e92e3 0x51c0d2818689ab 0x213e1ac83b6834b) (w 0xb24c9c4df08d9 0x22d24cac0090016 0x5a40ba48b58a46 0x11042218624932f))) (q (q (w 0x266e09780ba9333 0x17da4cec39d0729 0x12ca4cfc43b03de 0x10fc4a5425984b2) (w 0x1ebe0ab87ae8967 0x252e21d81ef0b3d 0x8f22cdc59b089d 0x206431449a184f2)) (q (w 0x8fc0d682449347 0x269e07683ca934b 0x96c12e83190091 0x22141f585470a86) (w 0x21de0ac88769353 0x32a4d5c4050d6d 0x4b40a149ad8286 0x26be0988282825b))))) (q (q (q (q (w 0x19124d8c3390795 0xac43d849b38c66 0x177444c49b5856e 0x26e62778560936f) (w 0x1ec621c843b0f61 0x15da4ddc3df108d 0xb5a21dc4390876 0x4cc12049bd8baa)) (q (w 0x11241b549bf8272 0x202429987f50bee 0x27060cb84968893 0x13524e1c2510a69) (w 0x8c40cd44d58822 0x9ce13989068463 0xedc13380d5047d 0xe0a483c4010aa2))) (q (q (w 0xcdc23949c587d6 0x272626c85a0938f 0x1f7a4e5c17108e5 0x100c4b747df899e) (w 0x25be23c852e8807 0xe1a4e6c3fd0abd 0x90a4e7c411058e 0x9ec12249d1833a)) (q (w 0x75c14549d3832e 0xb4e169803493ab 0x9924ebc1970489 0x11dc23649d98ace) (w 0x2776270857493b7 0x15924efc3d90a6d 0x14242b149e184f2 0x7240f349e38aca)))) (q (q (q (w 0x279e107839a93cb 0x27a627a84190ac9 0xf144f5c3410929 0x265e23c899693db) (w 0x76336801d0042 0x1252010c3e10b29 0x222a271c2f509c6 0x74334466d87be)) (q (w 0x15a42b1401d8d12 0x1a2620685508cd3 0x27be1af840d0715 0xe5a4f8c0b90431) (w 0x11dc41449f3882e 0x27de09780bc93eb 0x270621f84f31381 0xade15b82b10f5d))) (q (q (w 0x11ca3d7c4050855 0x3da4fcc43f09de 0xe7436149fb8222 0x8c60d6823093fb) (w 0xc423784790bf5 0x27fe00e8523005e 0x18da4fec01d13f9 0x10342a649ff93fe)) (q (w 0x280e18c82ba9403 0xe0c502c119003d 0x4740898240940f 0x1ee600e87b89413) (w 0x1ed225dc01d0975 0x7402447b5803a 0x19ce00e86728093 0x206a25fc01d097d)))))) (q (q (q (q (q (w 0x7425b481b803a 0x239600e88e4896f 0xc2332c01d0cc9 0x743614031803a) (w 0xbe00e802e8d87 0xb202fc01d00bd 0x7402d402d803a 0xc0600e830080b7)) (q (w 0x1a4a48ac01d1229 0x7402e4693803a 0x131600e84c480bb 0x256a4a9c01d12a5) (w 0x744a6495b803a 0x256600e8958929b 0x26a24cac01d1329 0x77c2d1401d803a))) (q (q (w 0x2c00385fe9353 0x16da505c6c70012 0x21ea2efc2e50bbe 0x21ee04c82071066) (w 0x115a4d8c9b1078d 0x18ea22bc01b0032 0x1b3c00480070016 0x12c62588862941b)) (q (w 0x11dc431c16708d9 0x150c12e84be941f 0x7cc2fb4a118a8e 0x16dc2bf857d01be) (w 0x71402985a50f3e 0xca4092807b0202 0x178c1da884f0aa2 0x16961b189448aff)))) (q (q (q (w 0x251618d811d0091 0x18ea509c39d06f5 0x143a50ac1fb03fa 0x21c061450f8f36) (w 0x205250bc0d301a2 0x249c34448158fe6 0xa8c5014a1986be 0x1f0432687a49437)) (q (w 0x287e15182ba943b 0xad428089a3089d 0x3d41e549a3869a 0x22ee25088ba9443) (w 0xf1c223808d00cd 0x15e415385cb05f6 0x1b7c1ca83970802 0x16402083fd080a))) (q (q (w 0x201202ac05700aa 0x159c379805787be 0x1b9c4d188bd0dee 0x113c3e0864d087e) (w 0x10d445d86d7056a 0x224c28a40678a5a 0x11d437384c910fe 0x1d401f8041087e)) (q (w 0xf7c02a86f300ee 0x15b42b586f30dee 0x14b41fb80670dd6 0x1f0432687a680ab) (w 0x1b6c50f837a80cf 0x1561fb804100aa 0xad41d0885106dd 0x1b5c04a86db014e))))) (q (q (q (q (w 0x1fec02a884d007a 0x287c1c140a78c2e 0x1854263885c854f 0x222c1ef86f3087e) (w 0xad436383a10dbe 0x185c3fd84ff007e 0x15405382a70db6 0x15636b804107ee)) (q (w 0x10fc373885b0da5 0x214a02ac43500aa 0x1d401f804110b2 0x15e42a6407780ee) (w 0x1334228860f0fe6 0x1dc17d887f0dee 0x11d4373885b0fce 0x164020843f0882))) (q (q (w 0x15437583f7086a 0x156251879c8083 0xea202cc4ab1089 0x1043774077813a) (w 0x29e07a82428083 0xf12149c29310c9 0x7744d442a785ee 0x95c1f3853687ef)) (q (w 0xf9e25a854284af 0x1652264c23b0a49 0x10429244ff895e 0x15e613785508083) (w 0x9bc41245cb8816 0x191e323836a8c2b 0x162369c00f003d 0x191a36bc2b507be)))) (q (q (q (w 0x125a323c7f51032 0xe8c05246db8332 0x1c401e80d10196 0xf637786c700e6) (w 0xf410681730d95 0xfc0fb81f902ba 0xf6367807500e2 0x10201fc2a51169)) (q (w 0xd5c45f403d807a 0x5c2038c3df0083 0xb443cc4073829a 0x7d413c821080eb) (w 0x1b1e3fa888a841b 0x2152365c81d0f5d 0x244ad46cf827e 0x17b601e85ec8dbf))) (q (q (w 0x1992373c1690e41 0xf4003800b0012 0x1bbe04689f68dd7 0x266a379c43f1331) (w 0x53c11846f7811a 0x68e0e681a28463 0x268207fc1a701fd 0x110c48b41a783ea)) (q (w 0x1e762748a0e8f33 0x24ba3d7c34111d9 0xa64492429d853a 0x1a0629186808533) (w 0x23a33cc2a30cf1 0x6415b408f8a96 0x4861b08120856f 0x21da33ec1f90cf9))))))))) (q (q (q (q (q (q (q (q (w 0xe3409047e78952 0xe3648185328243 0x75436fc03d0dbd 0x207609a87d2900b) (w 0x211624f84950d2d 0x2400580070c71 0x13dc2b0484d807a 0x107427a855e90a3)) (q (w 0x214613f885090a7 0x84242ac11904c9 0xc5c1fd416582ca 0x98c1e683c50226) (w 0xcbc18480a290b3 0x44c18983fa8147 0x28e05183cd078a 0x2652184c1930479))) (q (q (w 0x3da42dc03d000e 0x12ac3a2485d811a 0x21fe02183fa90ef 0xf341e2811301ed) (w 0x22ee09a82829127 0xbea45ec9b30a65 0xbdc16848ed861a 0x1a8621b86a0922f)) (q (w 0x270c492c8430d65 0x256e19e85ec925f 0x1552424c8491095 0x21224cac5f70cae) (w 0x210c4e14849899a 0x191c30248439146 0x22fa4ccc2b51132 0x266e15a80590a3a)))) (q (q (q (w 0x157a4d0c1350125 0x4c41e349a989d6 0x4bc42e49f78272 0x283e27d856490bb) (w 0x11b2511c0b70431 0xbcc0ce4a2588f2 0xa9417c42f38022 0x73c0cd42f9866e)) (q (w 0x289e24a8499088e 0x24003800b0bf1 0x7440cd45f9807a 0xf2a0cdc49b092a) (w 0x7540b84a2987d2 0x242609c89089457 0xf14516c11310b9 0xcec517c3cd0fe2))) (q (q (w 0x11bc40e846c9463 0x25d240ec03d042a 0x125a4bac03d0016 0x2322519c03d0976) (w 0x232601e84190836 0x25ce01e800b12e5 0x12251ac39f0701 0x28de01e83ed07d2)) (q (w 0x11c251cc4b50931 0x1c00580090062 0x1ee251dc03d0dbe 0xf425d47b9807a) (w 0x1ed601e87b48977 0x1f4a024c03d0091 0xf401b47d3807a 0x1f6e01e87da806f))))) (q (q (q (q (w 0x12fa339c03d0ce5 0xf440d44bf807a 0x22e601e88b89037 0x239225bc03d096d) (w 0xf400548e5807a 0x1e01e80068017 0x2452004c03d0011 0xf42624915807a)) (q (w 0x254e01e8952898b 0x22124a6c03d1299 0xf44ac4885807a 0x7601e801c92b3) (w 0x2512508c03d1421 0xd04003403d807a 0x25162b0856303a2 0x96c51ec18d0479))) (q (q (w 0x28fe07c80490262 0x10dc42f84a50b0d 0x290625588fa8b0f 0x168a521c16d0515) (w 0x96c02445a385b6 0x1582523c25d148b 0x6540044a4989f6 0x11b4496846e832b)) (q (w 0x292e13f8a0e925b 0xf4415a8937110d 0x3b41778048926f 0x852526c3c7078a) (w 0x136c4e44a4f82d2 0x10be40f842e9393 0x294627c84fb10b5 0x294e0b7827f0421)))) (q (q (q (w 0xb2198c33105a1 0x79a52ac4430882 0x79e0bb81750362 0x25360b7894d0735) (w 0x28ec375845b0735 0x1c004863e94af 0x1c0184a598016 0xe6a52dc2cd059e)) (q (w 0x297620f80b908d2 0x297e27384e910b5 0x145a530c0b70735 0xb342394a638392) (w 0x299e402846e94cb 0xb24f8c28113e1 0x288c5288a5514ca 0x2942534c9f10432))) (q (q (w 0xb340184a518172 0x276e27289da94d7 0xa04536c0af042d 0xa0405a821894df) (w 0xe0c062837a816b 0xe0432a801e818b 0x9fc140800a94e3 0x270c328822294e7)) (q (w 0x5bc511465184a2 0x1e6253ac1f9000e 0x5bc10c8a690726 0x7dc535847294d3) (w 0x29d40b78a690a46 0x672534c41f083a 0x7d41228909035a 0x110431d4a778266)))))) (q (q (q (q (q (w 0x364491463b8886 0xb4e0a082d29247 0x222c1b583590ed5 0x26c446083ca94f3) (w 0x128421b859a94f7 0x4bc04680c294fb 0x124177891494ff 0x2a0618d8494922b)) (q (w 0x1522541c2790e69 0x291c2a44a85845e 0x1e4c42b8784950f 0x133c3134a898f16) (w 0x1544416844e8c4f 0x2a3622185249517 0x1492547c4050ee1 0x15c42964a9183f6))) (q (q (w 0x1e34202876e9527 0x1e4c2028772952b 0x2a6617382ba952f 0x1eaa54dc1fb1519) (w 0x1e3a54cc0111532 0xf22350c7830d42 0xd5c3b74a9d8832 0x4540524a9f8ec6)) (q (w 0x1492550c0cf01a2 0x20d2551c473029a 0xc943a4483583da 0x2a9e08780f6954b) (w 0x18c554c0650511 0x2254cca9b1532 0xf22555c28104fe 0x125a556c1390262)))) (q (q (q (w 0x1e2a557c1d7039e 0x2ac634b87850942 0x2ace13d827d0011 0xaea55ac19302a5) (w 0x29ec55bc0f7008a 0x2ae60308011001a 0x2ae655c8447155d 0x2255dc39105a1)) (q (w 0x2a6c54c89f71572 0x1e3403386a49533 0x19c2033c6971516 0x1a9615e82c1001e) (w 0x23405e8aa701a5 0x2a2e32689c2817b 0x19a55cc2a30a49 0x1a941e54067886a))) (q (q (w 0x2a9a352c06104c6 0x27ec2a44aa78112 0x1e3421b86d6957b 0x1da43c3875b0f26) (w 0x1c33882be957f 0x98c3d583cb0016 0x1a941318aad0512 0x1a9655c805c8ce3)) (q (w 0xf2c556c2370a49 0x19c413182bd0546 0x2ae623c89ca8ce3 0x6f2560c6c30d25) (w 0x164c1e24ac382b6 0x2b1e188834e958b 0x1c8c38986970ca1 0x35439a8479119a))))) (q (q (q (q (w 0x99c0e4827f0a2e 0x2c0038ab68ca3 0x15742ad8ac70ca2 0x29ec0988ac50832) (w 0x2ade14f82d08ca3 0x2b2603288c10789 0x15bc4658aa714f5 0x19456384290a2e)) (q (w 0xa2456481c903ae 0x15be33889f70ca2 0x2b2e53d8aa706fd 0x2b2c1c8806708e5) (w 0x10a41fe82ad1512 0x74c564856f00ca 0x27dc133828903ae 0x1a82033c6510ce2))) (q (q (w 0x1e442a886590c26 0x3c47182ba8adf 0x152453d811101ee 0x17a033c9f700ce) (w 0x15ba328c8c10542 0xff4133856f855a 0xa8c4fe86928d43 0x1a8613c86a10a4a)) (q (w 0x10dc2528a1d089d 0x1eac005884d0c4a 0x1a9414549fd84f6 0x27dc15686a113fa) (w 0xf141178549046e 0x2a6453d80f50ca2 0x15ba033c67100ce 0x194141456f87fa)))) (q (q (q (w 0x1a860f688948ce3 0x1a963a184a30e89 0x88a44ac08f0e7d 0x1baa4fec74703da) (w 0xe8437b4a8989fa 0x288254cc39b072a 0xf12564c0070672 0x289a565c7c30ca2)) (q (w 0x289a566c1d70316 0x143c5664acf808e 0xaea568c06703ae 0x2b142ae850f159e) (w 0x27dc56887ad0016 0x2b444fb828900ce 0x25ce00389728a1f 0xf2c11c843f0935))) (q (q (w 0x19e28780670b26 0x143e089813101ed 0x2b460078acf879a 0x2b4e3b2888b0ee1) (w 0x10a2142c20b0509 0xc5c1604aa99552 0x1e2256bc06715ab 0xf3256cc78f00b2)) (q (w 0x2b6e03181311182 0x2b760fb81f900bd 0x19c56fc3170575 0x3c1508ace95c3) (w 0x11ca571c06715c2 0x145c56c4ae5886a 0x15742ad88c90392 0x17b45638ae50a5a))))))) (q (q (q (q (q (q (w 0x157420a8419156e 0xab457181390ab6 0x2b5c1f58375079e 0x2b445704ac780ce) (w 0x2b9603380651182 0x2b462c98ad10575 0x2b945638adb0511 0x298e0eb8a6295cb)) (q (w 0x2b1c50f82850a49 0x262c56b83750732 0x4e45548067062e 0x2b42142cac715ca) (w 0xd040054aa9862e 0x2b34570879b158f 0xa145718139077a 0xd5c3b9428580ce))) (q (q (w 0x1a942994acd8ece 0x75c23946a59022 0x4e420985ed0016 0x2b8e192874a95a3) (w 0x2b3e00782f7159d 0x8a572c8690e7d 0x4e40054ae786ea 0x2ba60088acf0f5e)) (q (w 0x8ae11a822b0379 0x2bae13d81e90a4a 0x1b0a576c1fb02b5 0x2bbe29281fd03f6) (w 0x216a56dc13915b5 0x13ac1a14af18826 0x9ec13e800b0832 0x2bd60c8849a95e7)))) (q (q (q (w 0x15bc556caad0799 0xa8414282671506 0x2b5c03383eb0546 0x2b5c51b8af515c2) (w 0xa8c150828500ce 0x1064005456f95c2 0x212c3c04a8384f6 0x193431485030f16)) (q (w 0x140e22787c11032 0x2b663c1843715b1 0x8e41e68139158d 0xa8424d8aaf0f36) (w 0x7d44e84ac78546 0x2bc41cc49d184ea 0x1c4ba4af1933a 0x2ab65418aac92eb))) (q (q (w 0x2a0c3e883350015 0x8aa19ac27b15e6 0x11ec0e4852515da 0xa7c15083350516) (w 0x1fe451b8ac715b6 0x2b84151806715ae 0x2a4a115c2850ade 0xdd41f5822b155a)) (q (w 0xa842b7806715ae 0x2b845638adb0546 0x212c46f4067850a 0x1c07b422b8a6e) (w 0xcd61358742850b 0x164c15d83170789 0x1cc448d869a8adf 0x20b6416869a9097))))) (q (q (q (q (w 0x237e292845d0431 0x2a9a541c8e30a91 0x29ec0938aad8266 0x1db419a8824958f) (w 0xf1455683ca866b 0x111c0ca849695af 0x2b862e1821e95b7 0x13ec579c5750ac1)) (q (w 0x22dc46f873495ef 0x2ab41bf48df90ba 0x237a57ccac514f6 0x29ec09982bb008a) (w 0x237e0338adf158a 0x2b7e27d816708e5 0x126c4be81950335 0x8c15f8263008e))) (q (q (w 0x1baa011c43f121a 0x155c4fc8497039a 0x10fc48689b90836 0x4cc142419591ee) (w 0x1254514804509e6 0x8c2c982bb0ade 0x1d12011c90d087e 0x2b6c02e419b9022)) (q (w 0x62e27b818a84c7 0x126a011c02311bd 0x199246fc49503a2 0x61a56dc6eb0f32) (w 0x61e11382230382 0x70610f85c10ba1 0x23020b9c03702e5 0x87e1e383cb0832)))) (q (q (q (w 0x27b24f5c2f513d5 0x43445b49ed85ea 0x2b964518ae495f7 0xe6a4afc95f0ed1) (w 0x2a3c3c84afd825e 0x1d241ef873c95ff 0x2c0e046802c9603 0x1d12582c08f0e85)) (q (w 0x216c10b4b07811e 0x2bc42d4b098dbe 0x249649288109617 0x2c361e5897d116d) (w 0xdfc22c85270ac1 0xc5c5868ad70a4a 0x164c15d82bd008a 0x2a9a587c02300ce))) (q (q (w 0x29ec4608b1180c6 0x5bc1084b1395ae 0x10960328424962b 0x1c4a58bc3250e4d) (w 0x8c23c8b19864a 0x2ad40044023961e 0x2c3e1ef8760956b 0x241258dc1990489)) (q (w 0x16c544490584aa 0x7ec58ec05d00be 0x54e0c68152963f 0x110c55a816b0011) (w 0xd042394ab583f6 0x2a6c31b4b21867a 0x2c8e01185931442 0x912592c1fd0a49)))))) (q (q (q (q (q (w 0x3b40244b2781e6 0xc2e1e283c70616 0x18da58dc1fb1635 0x11ec2fd4b2983fa) (w 0x132424d4b2b9442 0x164c1e5843f0993 0x5442924b2d8046 0x2cac0fd823d165f)) (q (w 0x18a44a04b2b92ae 0x128c34e88190c1a 0x189431c80130c6a 0x25064ab8a21055a) (w 0x64c0a88b210011 0x25040fd88fd047a 0x5464ab897d1656 0x4c2518a1d0d39))) (q (q (w 0x64e312863908ea 0x64c0fd83090011 0x28844be81510832 0x28f20a8c2ad12ae) (w 0x544565830b03f6 0x2c8c01180670a92 0x243c15d4151965a 0x5444ab83cb01da)) (q (w 0x23720c9cb2d0046 0x2a3456043098ad6 0x64c2a185670a4e 0x255c51083cb0466) (w 0x5445968b230046 0x237c00541518ade 0x145a0c9c97d13da 0x11ca185c3330682)))) (q (q (q (w 0x1fe439a4517838e 0x1a6a34ec1510546 0x220e3c187891106 0x11f24a0c16f0e21) (w 0xae452249ed95be 0x12844414a1d8a92 0x1c42441c7830f12 0x7442394a3d8ff2)) (q (w 0x2c8e0ce8a45839a 0x2cae21b84cf1345 0x5bc39a4b2d8942 0x2a2c3e0869a9663) (w 0x1d1c3c78783094a 0xa8c0c9869d055a 0x2af2545c1510542 0x1a7454583cb12fa))) (q (q (w 0x1a760a882a1001e 0x1e0c54784a5125d 0x1e12497c7470f1e 0x11d434e4a8b886e) (w 0x1aa602286a8951f 0x145a55ec69b0e39 0x8cc57681bd0396 0x2af228bc1890a4a)) (q (w 0x1d9a599c64b0c26 0x2cae3c287591656 0x2ae259ac3df0e55 0xa8c14f80110ff2) (w 0x1c8c59987a4966f 0x1a7423c82ad1562 0xa8454782a30326 0xd0427e469d82a2))))) (q (q (q (q (w 0x2bc61ce8af0951f 0x2c1458386270e75 0x2ac45718325112a 0x104c20b800a8c4f) (w 0x2b8e23c8626912b 0x2c165588b2b0f15 0x25f4292823313f5 0x1a74595c5490796)) (q (w 0x54400782a10546 0x1a760fa8a1482a3 0x285602e88c91581 0x2b060fd818d0489) (w 0x2b044d281fd1429 0xafc1df8ae7146e 0x5440338023062e 0x1fcc2a68790857f))) (q (q (w 0x28563c788470c8a 0x1e6c26683fd079e 0x27ac005841b07d6 0x5441de82a311be) (w 0x17a45694ae7857e 0xf3c3c8854d0cb2 0x2c573841b07fa 0x27ac46f84cd112a)) (q (w 0x5441de82ad0f36 0x1c8244ac2bf0546 0x220c3c849eb88ee 0x220c56f88c89107) (w 0xab44f5847d07fa 0xafc44a82a3053e 0x1f2612d87c8857f 0x106420d8a490015)))) (q (q (q (w 0x225623a82be9107 0x2b044d281fd0d25 0x5441df80670046 0x14cc492887695a7) (w 0x1d6444c878a95cf 0x202444d8ae71673 0x1c9457286570cba 0x1ecc266819115cf)) (q (w 0x22541fe83cf0f36 0x28dc56982bf08f2 0x2cdc3134b3b82a2 0x2b4c23c8b3b151e) (w 0x54444a82bf146e 0x54418b82c1084a 0x2b4e1f582c08c4f 0x189e0a883170c4e))) (q (q (w 0x226c32685331671 0x1c8c42586170f82 0x2ac400584fb12a2 0x11e40ca82bb143e) (w 0xff418b83cf055a 0x19c15f889502a2 0x189c20c8ab70836 0x6560a8831715a6)) (q (w 0x65420a88951525 0x5441f58375057e 0x65456a8150832b 0x2b0459489a4832b) (w 0xafe51b849b0782 0x2b044d281fd0ca1 0x2bfc50a4627879a 0x2856125874a912b)))))))) (q (q (q (q (q (q (q (w 0x22563cd84cd1129 0x170457282270e95 0x89e29b86450fe6 0x1d3250acae51429) (w 0xe40654a93869a 0x2b9613587389583 0xafa594c19510b1 0x184c30342bf8322)) (q (w 0x2b6657a8ad8966f 0x2b6415184430c6d 0xab41e680f513d6 0x6540a88a37079e) (w 0x148c15f4ad99652 0xa841e089a50c4e 0x19c5948a3715b2 0x1e4215fc151032a))) (q (q (w 0x3c07b8801125e 0xa841e6811310ba 0x200444a83171316 0xf34089885d01ee) (w 0xafc011800f0542 0x54418b83cf1316 0xfac56a4023832a 0xf32011c1510046)) (q (w 0x15d2150c00b01e6 0x654011856313c6 0x54418b8ad300ce 0x1e1421b85028047) (w 0x13340ed8b330a66 0x8ec5588ab9037a 0x1fe428b8aed0466 0x11d41e782ad0992)))) (q (q (q (w 0xfac51b898b08f2 0x6541e682bb0022 0xb0450f85250b26 0x8ce0118151062e) (w 0x285215fc47515c5 0x2a5454b82270b1e 0x1ecc266817b15ce 0x11d41e782bf0f36)) (q (w 0x3544c5899d07d6 0xaec50f852503d6 0x164c0ca83cd0466 0x11e40a883170582) (w 0x184c42542278046 0x85c39186a50c96 0x89c47b856508c2 0xab41e6823310ba))) (q (q (w 0x164c23a83cf00ce 0xb041f583ed08f2 0x54418b8023032a 0x19e0db82648047) (w 0x2a0a8c04710fd 0xbc402f419585e2 0x8ce4d28a36844f 0x28dc08e830d07f5)) (q (w 0x1f0c4d2823f079a 0x16342a742bb81ea 0x29e0fe80a6857f 0xc5e13b82750011) (w 0xbc611b82f10799 0x1eaa264c4191351 0x9f45064227844e 0x2b243e1450384f6))))) (q (q (q (q (w 0x163648088468a2f 0x140a2c7c2fb1441 0x28dc1e3450384f2 0x9440f682208f37) (w 0x1e6c51b832c9097 0x21fe08983cc865b 0x140244ac0ad0059 0x10ca497c7811272)) (q (w 0x29324c5c9550282 0x111432449e38ce6 0x285651b8a4c8c93 0x1312526c1fd0575) (w 0x1e6a262c44703f6 0xf32564c0f3134a 0x26840034ad381da 0x18f215dc1fd0576))) (q (q (w 0xbdc32149a187be 0x17c17d4ad9888a 0xdac04c886095c7 0x80c1b7486186e6) (w 0x1bc03584328407 0x2bb6202874e95cf 0x64457a85230485 0x19cc1de83bf04b6)) (q (w 0x2cce1ab872a9653 0x22e40888a7b0705 0x206c1f38543097e 0x62411e48b987d6) (w 0x18ce0f686328313 0x54a59cc1cf047d 0x190c50a415383f6 0x228e4518726942b)))) (q (q (q (w 0x17a59dc2f700b9 0x1fa44984b3d81ea 0xfbc52385449263 0xdec30c8a7a967f) (w 0xd5c4984b4186fe 0x2d0e3dc85469263 0xe0a5a2c4bb07e2 0x10542af4b4795ae)) (q (w 0x3d424980a69693 0x111417b81928927 0x2d2e270855e8327 0x1725a6caa70705) (w 0x1d825a7c27b098a 0x2c044e184a511ae 0x9fc2b04b518456 0x21ca5aac4ed16a7))) (q (q (w 0x22aa142c2850016 0x21ce00780110552 0xbea455cb0f0f09 0xefc1194b0f801e) (w 0x2d5e13f87348467 0x138a5acc4ed0ac1 0x15a45a544e3896e 0x285617a8a149697)) (q (w 0xbd4271887f0f59 0x2d365a683c690ff 0xf1c1c18131154d 0x2d6e18683cc954f) (w 0x2d7613e8a4d00b5 0xf120cdc8310335 0x2b145a64b5f8636 0x2a061778a80958b)))))) (q (q (q (q (q (w 0x4ae095813501a1 0x190a5b0c2f50cc1 0xcfc5184b6385ea 0xcec155805e9463) (w 0x9fc2b24b65867e 0x19c6031867096cf 0x2d325b4c8eb0a91 0xcec17d4b6b87d6)) (q (w 0x2dbe059870a96db 0x28b61e28a2d0799 0x2dc63b482b50eb5 0x166a5b9c31b0995) (w 0x27dc562459b856a 0x1ec604b87b096eb 0x24c24c8c99106d5 0x2dde39d874f15da))) (q (q (w 0x24c25bcc7e90cad 0x24c63c98773152e 0xb4a5bdc6710ac9 0x16bc0554b7d83be) (w 0x16be2b3852a8157 0x268a5bfc56d0a55 0xc3c2634b818942 0x1524088825e9707)) (q (w 0xe9c2974b859706 0x2e261d0870e970f 0x61a4d9c9b3108d 0x4fc2164b8b80f6) (w 0x6ec01e4b8d880e 0x4a60948afa807b 0x2aea179c06505e5 0xfac1bd4abb867a)))) (q (q (q (w 0x21e6221887895f7 0x2d3a567cacf054d 0x5bc4a94b4f89ee 0x26ae10d89aa92a7) (w 0x221a517c415145d 0x1114574488787a2 0x2b462208ad095d3 0x21fa1bcc3791625)) (q (w 0xf8443d487f8832 0x29de0308a7690f7 0x2a8a52bc85b14ad 0x13ec5344aa38886) (w 0xb4e00a82d294d3 0x2f2563cac715f5 0x148c58f40bd825e 0x104620888149627))) (q (q (w 0x24da07dca3f01f5 0x3d415d481586ae 0x24de57c837a8577 0x15fa00ac01516f9) (w 0xc3c17c457f802e 0x1bac0e7849d155e 0x157c20f85ed08e6 0x2d2421f89b91046)) (q (w 0x7e45114a3f89de 0x2d60fc80b49447 0x29da568c2cd15a1 0x9fc5344a778272) (w 0xb4e03582d294d3 0x2c4a563c3eb158d 0x3407d4af983fa 0x15fe1ac857e81f7))))) (q (q (q (q (w 0x2c4e04c83e106d9 0x18f258fc56d11a1 0x243064b498012 0x2d625bec0070016) (w 0x2c5a44b598ad6 0xc542894b49800e 0x9fc5ac43158a32 0x146644788988a27)) (q (w 0xef4339853d0315 0xbdc0cc805a8317 0xbec008819c971f 0x90c08d82bb171e) (w 0xc34488815107f6 0x18407983c7079a 0xbd456984e2971f 0x269442a809295a7))) (q (q (w 0x15125c8c1fd1212 0xfbc1f88a47097e 0x2dca2b6c56d1422 0xbdc24e4a1182a2) (w 0x13dc0cb8b4f088a 0x2e4e15a8754969f 0x2d745cac2f70541 0x3cc58d80610836)) (q (w 0x7f407a89d2972f 0x9f45cb49d3969e 0x2cfe59f8542969f 0x14125cbc1f50429) (w 0x10c2148c5530522 0xa442184b99827e 0xa4632c862b0c0e 0x10243cf898b07ed)))) (q (q (q (w 0x14140ee82910816 0xfda0eec6070c56 0x10c21f1c3e507c6 0x21941fb813f080e) (w 0x1b6433b874d1526 0x9f42b143e58d4e 0xfdc282498b8836 0x2e6e0fa82108a0b)) (q (w 0x672282c34d0a09 0x1a743054b9d934a 0x1b7c005885b141a 0x2e7e1e082408c17) (w 0x1f362658b730f99 0x146a5cfcb9f15e9 0x269a0c9c1931652 0xbdc0c984bb0a7a))) (q (q (w 0x64e0fd81fd0d86 0x269e016802f0429 0x2882594c5ed0429 0xbbe2a08a4705de) (w 0x1f322a0cb45167d 0x72c0bb47cd8376 0x2cfe0dc815e82ef 0x2cac2a482eb148d)) (q (w 0x1cc425087329657 0x152418e8a46968b 0x7d413a81649743 0xd0c1f7835082cb) (w 0x23b41e34351878a 0x67412048ed879a 0x2e9636f81e69747 0x1cda5d3c2d30861))))))) (q (q (q (q (q (q (w 0x7ec4c14ba9908e 0x11ec41f86fa9307 0x14d425288aa9757 0x2ce41214bad8a6e) (w 0x2ebe23d883e9673 0x24ea5d8c2891611 0xe6a594c0b31652 0x2e3a5d9c031005a)) (q (w 0x18c5ca4bb580c6 0x2c6c02d4bb780c2 0x2ee65db80f3149a 0x84a599cb330e59) (w 0x2e5e0fa8b970bda 0x1f5e3b687d70ee5 0x20ba47cc8f90aa1 0x7ec02e482f83fa))) (q (q (w 0x29a5ddcb39014e 0x216c5cb41af835e 0xbc237416582ca 0xcfc2374b9785a2) (w 0xcdc2354bbd88da 0xa9c5654bbf8676 0xd545cb4bc18022 0x11aa5e1c47905a2)) (q (w 0x3cc5e2c46f100a 0x2f0c1e283c7054a 0x146a5e1c4790f86 0x22c43a9451b8976) (w 0x268e21b89a2978f 0x2f2639587290e62 0x11b42668733168a 0x2d1623c82a102ce)))) (q (q (q (w 0xf0423587c909f9 0x146c5a28673054a 0x14940fd81fd172e 0x11e45e183f10ff2) (w 0x2e5e2678b80968b 0x18d4009863d0c1a 0x110c22084350de6 0x1f541f787c29787)) (q (w 0x2d145e5c43f1786 0x12ec0c88b9e968b 0xfbc523867307e2 0x28f65a28a3c973f) (w 0x5ac0a58b271475 0x2f24399416b88da 0x2d162678760964f 0x1f245e4c4fd1571))) (q (q (w 0x19cc5cf82ab0782 0x2f3e3e18bc2979b 0x4a51ecbcb1479 0x2df452c884d00e2) (w 0x2b6c27980091692 0x299c56d407185a2 0x2ee4153807094cf 0x2be42924adb949a)) (q (w 0x11e40b3846e97a3 0xf1c079800b0e22 0x28f456d8bd10ff2 0xb4415283c495b7) (w 0x75427e4adb95b6 0x1c20eac46f08d6 0x29345dc89c10016 0x2bb44cd872a97a7))))) (q (q (q (q (w 0x1fcc3fc86ad152a 0x2afc58285330c8a 0x28441e78bd31562 0x299a56dca3d15b6) (w 0x270400580090062 0x2b6a576ca4d1772 0x28f651e8a4d1786 0x13c415384c500bd)) (q (w 0xd5438844c58f86 0x2be402f83558b16 0x162e51e87c3098a 0x2ef447e853f0a55) (w 0x118c5cd871091fb 0xcdc5d088fd08f2 0x17c15e858b0662 0xf122c5ca3d0f86))) (q (q (w 0x23f60328063032a 0x54c0b1816d0e21 0x1240c6823d00ce 0xcdc18e83c901da) (w 0x17c57c83550662 0x130c47e82bd0f86 0x23f42c58a3d098a 0x2e7c5084067947a)) (q (w 0x6541a84153921a 0x7f457c8b650596 0xfbc160852503f6 0x8f60a9806500c6) (w 0x2f440ca88590555 0x8f40a9806500c6 0xc457c8a8c857b 0x8f452682bd0596)))) (q (q (q (w 0x19e51e806702a6 0x29343e189a50ce5 0x1104221805f01ea 0x19e51e80670a46) (w 0x1fe40fd8a6b1531 0x110c5d941538a4a 0xf1c0a982bd8882 0x2f340ea431d8f86)) (q (w 0x2be40a98a6b0c4e 0x1fe429287d503f6 0x54e33983ef173e 0x54c21f87d50579) (w 0xaf411e415387de 0x54c167839b115e 0x19c18e83ef148e 0x2c0048bb282a7))) (q (q (w 0x8f65268bb91382 0xc341fd8b231411 0x54458e8a6b0556 0x284411e83519522) (w 0x293415e8859063a 0xd4211ec06702a6 0x216415e823d121a 0xc740a98a4d1422)) (q (w 0x21ac3a9406780ce 0x1e8a0a9c74f0eaa 0x2f1c3c0423d8596 0xd464888240863b) (w 0x13a4402819d01e6 0x54423a846f08d6 0x3b43fe43558ada 0x2bb426f84b70cca)))))) (q (q (q (q (q (w 0xa9401844c5949a 0xf141e380f3178a 0xbc018846e8b17 0xc6c18985148c4f) (w 0x3b423683fb038e 0xa9415083cd09d2 0x1314313858b06aa 0xc4e2b68a4d08ea)) (q (w 0xd5605f81450275 0x8fc132811d078d 0x1eec00480f3134a 0x15b423a831303f6) (w 0x101442484708627 0x18fc018863907be 0x1bcc31a863d005e 0x17a262c4410886))) (q (q (w 0x139c23582cb1522 0x293423a84c50626 0xc4a31ac0670ada 0x293431a82bd0cc6) (w 0x19e03384750ada 0xf3428d82a503a9 0x14942c5823707e2 0x16c4ea43138c4e)) (q (w 0x8d611a851b1466 0x75c28dc1d308e5 0x8d458e82a51792 0x8dc1e383cd07e2) (w 0x2c9418985250ff2 0x8de0eb84fc846b 0x8d60338a9b0469 0x8d2189c4790e21)))) (q (q (q (w 0x2ce415d42359796 0xfec313811b03fa 0xf34488830d05ee 0x1f4c2364635878e) (w 0x18d231ccbc50bda 0xa9457c463581e6 0x7540798bb5079a 0x8d403386390c6a)) (q (w 0x1c65d980708f03 0x2abc08d82bb00b6 0xc3417b8a1107f6 0x8d403383cd078e) (w 0xa9c50887b28577 0x3cc07a823900e2 0x1c611a80670576 0x2744152851b1791))) (q (q (w 0xc340a8891105f6 0x8dc11a83cd078e 0x8e6033878100e2 0x3cc54482750e21) (w 0x1c403384790472 0x2cd45d440718f02 0x15c429542398e6e 0x27023c0c2350577)) (q (w 0x2e3c0048ab5167e 0x11e4038823503f6 0x54443a47a38f02 0x2e3c55a815f008e) (w 0x1c43d181fb0022 0x1c611a878108f2 0x3d40afcb5b0fa9 0x1c421f8bc3179e))))) (q (q (q (q (w 0x1494178805e80e3 0x8d60338071164a 0x21e20c6c18d0485 0x8d2178c33b066e) (w 0x128438f42359522 0x54c15a8abd0e3a 0x17942f587f30f82 0x1c620a9c71706da)) (q (w 0x1c9438b815306ae 0x83c0b48093012a 0x2b437c415388e2 0x1e0623c845d042a) (w 0x19c1458a6102a6 0x10fc291806500c6 0xcdc19d87c3079e 0x110402f80f5079a))) (q (q (w 0x1c603882350886 0xfec0ce811d014d 0x18e211ac151014f 0x15b423a8ad30c6a) (w 0x167c2248a8a8c6b 0x1f5c32c865706ae 0x133439587390a9e 0x16c152846b1002)) (q (w 0x7ac0fe82d9079e 0x99c5c783cd078e 0x4d413b80f30c6a 0x15b403384750c72) (w 0xb2c59e41eb80e2 0x139c5df846b079a 0x7ae038847503d6 0xf1a224c045121d)))) (q (q (q (w 0x202411c46359222 0x153c3d1c6570473 0x52c23684cd0e72 0x3cc13386350486) (w 0x15b40fd84750c72 0x7ac033831700e2 0x18c5218bbc862f 0x19c0f587bb062e)) (q (w 0x1f0a033c07108ea 0x13120afc0f502be 0xb9c05341eb857a 0x57c1e6815100ca) (w 0x10fc0f580f50f86 0x11d42b680670886 0xbdc330406780e2 0x133c3a940718cca))) (q (q (w 0x12e424b40a78eaa 0x2d143b141eb8322 0x14943fc8072862f 0xcf41a0846b08f2) (w 0x1ce03380651642 0x13160e681d108d9 0x1e343c389670eb5 0x184c3f986ad0ed2)) (q (w 0x11b23d9c64b0c8a 0xc20e3c1cb038e 0x65c24e882f05ee 0x2e7412241cb89e6) (w 0x4dc09c8b908fab 0x10a45358bc48faf 0x21263d985348ffb 0x1e9228dc2370a35)))))))))) (q (q (q (q (q (w 0x1ece39b87b31562 0xf0c17b87cd1775 0x27042798197093a 0x91c0fa88488f9b) (w 0xaac1e18241048a 0x291428d882f00ba 0x146e039806707fa 0x146c1c882cd15dd)) (q (w 0x1cc03384291512 0x146c53b87b28a37 0x130c55f8023160a 0xaec03383fd1562) (w 0x8c22f86488a37 0xbdc4be8a11092a 0x25d407987d700b6 0xaec23c851b0f9a))) (q (q (w 0x146e54d807300ce 0xb02324c2eb0795 0x2cac15587b38632 0x1f3659283bf0786) (w 0x9043398649148d 0x2b4452287cd0f92 0x2c74544842914d6 0x64a120c067164a)) (q (w 0x9042a084290a4e 0x149459280670ffa 0x1dbc54f83868327 0x1f7c18e87608483) (w 0x17542f9861b0482 0x90635686590cae 0x257c3c686030eb5 0x26fc0bd82410eea)))) (q (q (q (w 0x25f41e783ef148e 0xff40ea82c3054a 0x64c20b8b2500b6 0x146c3fc806700e6) (w 0x180e5cf8816863b 0x26fc0bd82410e49 0xa944be83ef148e 0xc7455c84790586)) (q (w 0x4e402d860309fa 0x64c030841701e6 0x1cc03383fd0ff2 0x1ce54d851b164a) (w 0x64e19e834108d5 0x11d40c9800f0ff9 0x1c262882e8483 0x64c31c82410c4e))) (q (q (w 0x1e8c2a6424188ea 0xff423584cd0e72 0x90453b856d08ea 0x26fa18ec06700e6) (w 0x25f40a88911033a 0x1f5c313831d054a 0x19c120806101e6 0x90603984750ada)) (q (w 0x72e31c81cb1475 0x17c43968b33070d 0x244448481f50472 0x1f5c31382f712fa) (w 0x245407681cb082e 0x137c25981eb0586 0x64c2b683fd0482 0x72e033807308ea))))) (q (q (q (q (w 0x195c4048bad0e6d 0x161c3c941eb8a9a 0x5ec26681eb0f0e 0x2c6c0b587dd048e) (w 0x4e409b8909048a 0x7ec3dd800901e6 0x11d42b681930396 0x1ce03383fd00e6)) (q (w 0x15320e5c34d1151 0x1eec00441eb913a 0x16c0fe87d48473 0x20bc02e424180c2) (w 0x20ba0e8ca8f03a2 0x28ec238805d039a 0x8dc23841d183a2 0xa2a0e8c1d10bda))) (q (q (w 0x145c3ea83cf02a6 0x104c1a0805f01ea 0x148c03381d100ca 0x1cc21f84430882) (w 0x10a41c8852e82a7 0x54e0338153067a 0x1f520e8c7cb1441 0xc4c0a9428b8516)) (q (w 0x1bfc5cb8706863b 0x148c3c08bc28723 0x54e0a9831d00e6 0xc7622489110b1d) (w 0x3d414580651672 0x110c22085230c76 0x54c2b68073087e 0x274401e85148517)))) (q (q (w 0x1f540a8816903ca 0xd0407a851708e2 0x1094349833d0666 0x11042ff403d8852) (w 0x9d453a41e58886 0x104c59481e5000e 0x11042918067007a 0x11d4039843f0886)) (q (w 0xf614581530ada 0xf407981390481 0x1cc2208443087e 0xb2c235403d80ce) (w 0x283c005406789f2 0x1ce31380670c72 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,4169306461170288427017),(14,1153060607526346949),(15,85772108734610),(16,117269235979864492644368388),(17,129758010237125),(18,23019266055),(21,106663500726409),(22,106663500767378),(23,106663836401810),(24,109414427410578),(26,2162697),(27,1245321),(28,1376393),(29,15089778950057228369924),(30,1144051209248342203),(31,589330490434425815846331203746),(32,4612194975768654815305),(36,13691617436),(41,14794640053176776130566),(42,37783101309053563436679236),(43,1711436585461702741),(44,563012082405703748),(45,106663500832914),(46,106664373272722),(47,113812473921682),(51,1148545463496597699),(54,202317723713553),(56,5111761503278835184085664288489618),(57,77077581307618383568814226),(58,70126036429853391825739939),(59,9150562459341116579987),(71,11275329595),(77,1243039678521843730),(81,9298239999120672194769),(82,116558702747794),(83,1080992561953103944),(85,219904339009554),(90,1148518521434792083),(93,819742003801809042),(94,65289890303411025146470536),(95,963870386017198226),(96,963870386419859607),(97,963870386419851410),(98,990909029164458135),(125,76472601789873624123146395),(127,1342132618984276011),(130,230905831211037),(131,1585329197550215197),(133,126940605530679197676290068),(144,4650170895791776491981330816805321859846594564),(147,1139531116745236628),(148,102266595188891),(149,972882533544042632),(150,14966595740),(161,10805821596),(162,10805805208),(164,990910129816936596),(168,138553297895597),(173,11275640994),(174,11544076450),(175,8634076146023695605907),(178,927844339857825950),(181,4827787958159715387323821547995299),(184,819750800968704162),(185,792726454291169432),(187,8818588598565325815944),(195,6369414459848786694579663816376346),(196,7010609527555859275949),(197,636378258548796863727881904303),(198,6936818042713255731354),(201,127558517252303),(202,986399931912011934),(205,1711499812279394396),(209,102266125508775),(210,1342130966160039973),(211,1148521271623344298),(215,8744743082623365390483),(224,99436436329816806195019802),(227,127558516875439),(229,4612194985665668808777),(232,77380587498749892517912723),(234,76775645036654204500426950),(238,571695480213794361871858718149395248889860),(243,8855482086162989105288),(244,131953275027624),(245,4686036005155095937084),(257,12544168821175362150437),(258,1540282755446382614),(259,193520355418141),(262,140200283398310),(271,9408893440865653530778),(275,9408830389920308936850),(277,1711496513744511068),(280,103915862737067),(281,67405768890801585246396594),(282,41875428498307798362449432901208785043),(283,9372026984762365821119),(284,1085495067370872990),(286,1017933926202114243),(288,70729318639943150436868250),(294,1896074272699867186),(299,208915598581789),(300,25502392365),(304,16912982202),(305,589330793994095836804391616658),(312,21103076649220553042591711637287256068),(313,210015244214303),(322,4746633558828223189341617905713308),(323,1121514519010992287),(327,5),(328,15495837041198489124944),(329,1657386792527667233),(332,2767335909264548052996),(333,1544778657552711748),(334,3652793136153727483908),(336,67103463590368790980288686),(339,1058467972988494019),(347,25692219484141622464217094),(349,1144052860529279208),(350,124809469681810),(351,4686036005156035461182),(352,14228750533),(356,1468216364308684866),(360,117661570228418),(361,41784394915849),(369,7343049350197241128486661276581930),(375,77682819021207543148404883),(376,113813078073507),(377,932356736383549611),(380,119860459299015),(384,71939757254721205549359317),(387,126941195970631135958483012),(388,1148554810351902895),(389,9445818463006825767088),(393,16712016054),(394,9445818464106941366448),(395,8855491114250145751124),(398,5111746642255117476039748830584979),(400,23623090193),(401,1720568580225597519),(402,17047027771),(405,128657222557782),(406,8191340774156578160792),(408,117661771555010),(410,14094366432287129591914),(418,193528073011292),(420,1585335794620014665),(421,202317723713613),(423,14027440332),(424,76170481051469804786237594),(425,16107954385),(426,4503224827778176739569775680880786),(432,1540282755445907475),(444,8634062631925674623125),(454,1711487719396319340),(456,8633760843466002939989),(497,2535581003015740517744036104159236),(498,61151627739207348337858283310330511388),(499,1153060609002922204),(507,2292105426830165765949484571869188),(513,1585314902892421152),(520,1860056472676393039),(528,139652943790294),(530,139652943757487),(531,1144036915529965726),(535,4685968442364458041376),(541,1751954682080706564),(542,1603340846676647972),(548,16913113277),(553,1603335349118509092),(555,23891640325),(578,8191345281055881461912),(585,71032767724088454567911571),(600,1603350193397932105),(601,132506923630790),(603,132507057873052),(605,139104127639708),(607,139104396091548),(608,1144019321196175518),(609,138554573168874),(610,127558516859051),(612,1153061708514418895),(618,4685981949314378358857),(625,8892389113699948421276),(639,117269973957713831009583108),(641,140201558532283),(642,500914421684320078174888386807470143619076),(647,995400533492850834),(649,1148554810351870127),(652,1715933586744115273),(656,235302065684530),(660,1148554810352271576),(672,1153060608600137915),(695,122060489138370),(699,14351864145614343290884),(700,210015244501023),(701,14499438098204019703812),(702,1769969080590188548),(703,4650225346454036132294450151205226163478855686),(704,14794586003383372529668),(705,14794631044877875544068),(706,15089787958356128956422),(708,1535789601649295433),(709,4706078644048445072645948743893138),(710,23019364444),(713,1663173),(714,14315015698961427202052),(715,14499483139698522718212),(716,14610163604140780027908),(717,3984938119419493163058),(718,14942204997467551956996),(719,231453774987314),(720,14351918195407746891782),(721,145655974592827369775372087065332959723524),(722,14647124667723489001476),(723,3514711),(724,186925366026245),(726,4169387546856785100807),(727,140204713124072),(728,3186971),(729,3219739),(730,37726237701609613682603340368872850858710633857028),(732,3514715),(734,3416373),(735,3449141),(736,3383611),(737,3416379),(740,3547451),(741,25636626463),(742,3383643),(746,3449161),(747,3481929),(748,3514697),(749,3219787),(750,194072191795292),(751,10441334570166161858626),(753,3416411),(755,1148557009912447198),(756,3449173),(758,113262516822174),(759,3383639),(761,3449175),(762,208915598630971),(763,229254751731762),(764,927843789497942074),(765,106663903510674),(768,130857655910566),(773,1148531167227920542),(774,106663500726344),(776,12765845008632473411666),(777,3449189),(778,210015244443679),(780,10403119253),(781,3416427),(783,3481963),(786,1053948976305422442),(787,1044959371384340626),(790,3023201),(791,210562785607712),(793,227055728476219),(794,9298158932677642133658),(795,136352462291090),(796,1044959372189884574),(798,954869784503271508),(799,963876983758012502),(800,990912328102289565),(801,1071985919098699949),(803,1878060424416108612),(808,1053953926456688786),(809,202868284817500),(810,118761551593629),(816,76171182144862937689981130),(817,1085495068713476303),(818,1071980969148563602),(819,563001636575379515),(820,1148557009375445182),(822,1531292598621872196),(824,113812272791734),(825,139103053766828),(826,11275214929),(828,76171182144862936817508547),(829,132506923385002),(830,118210252169363),(831,9298140916629932441796),(832,71939757218683061540380835),(834,130857454584003),(836,1720444882751512638),(837,9445872496305608679618),(838,15772180658),(840,9482711950605160300746),(843,131957099831405),(845,195720318378052),(846,13020651699),(848,172627486793754),(850,14020606488585171869788),(852,67405731997309040586080402),(854,14094393464879741657182),(856,1144042956669296749),(857,210015244501051),(859,1720477324451766366),(861,1053962167961600093),(863,1004420376862851223),(865,972895730032459922),(867,1878051627987542084),(869,1724948482445992016),(871,193141617416390632146481496068),(873,107212853936277),(874,1477224662940393480),(875,563012082405646409),(877,8781713157805590405283),(879,113261375971486),(881,140754200207513),(883,16644497575),(885,1071980969953968286),(887,117658147291287),(889,15234908266),(891,100065961246871),(970,1044959371652948137),(971,972895730301067417),(972,130855172694179),(973,999919528095088794),(974,132506319184041),(975,14462598659850004201478),(976,1582191371073917402547305542893572),(977,210573389889718),(978,25502392428),(979,25502392433),(980,1044943977483493545),(981,1148538865957069002),(982,1148547112361484495),(983,8670987650768714547362),(984,2008169023539407898886287000649732),(985,15906537669),(986,8781708649255677542556),(987,23575750718060684598444038),(988,1139541013624758459),(990,1044935730676441224),(991,1925298),(992,3481957),(993,999920078253678739),(994,1148548761293119647),(995,1148557009375445199),(996,9334908288042316177562),(999,1630363545428901930),(1000,1148554810352320734),(1001,131404995747998),(1002,70729171052474814881349786),(1004,1630371791967707210),(1005,140203773190302),(1006,104465886896278),(1008,1071985917487964323),(1009,8191322749861524390040),(1010,1121518367436087446),(1011,23891632173),(1012,229254751731771),(1013,3137879),(1014,9408974521053518610654),(1015,208915598630972),(1016,1148538315932745878),(1017,3383679),(1018,3416405),(1019,2793801),(1020,15168135351),(1021,3514709),(1022,628943665993443565435079606418),(1023,127558516785263),(1024,986406529182982294),(1025,210015244476475),(1026,131405465313438),(1027,136904768676053),(1028,3416445),(1029,140754603090110),(1030,208915598811195),(1031,1058466323385409690),(1032,208915598639163),(1033,136355617038435),(1034,409875400551432265),(1036,3416421),(1037,1153060609002741948),(1038,8560307168732660514982),(1039,194072326029406),(1040,140754602934479),(1041,140754602877135),(1042,210015244443710),(1043,1148521271623344282),(1044,1071984269831102633),(1045,470968576149796767899684002923542193684484),(1046,210563725353028),(1047,986392784549527699),(1048,208915598811228),(1049,2892117),(1050,1414199006632304666),(1051,9482770506747238752425),(1052,16712081624),(1053,1724930340168548422),(1054,1148554810352296158),(1055,136904768675993),(1056,3984938123268387938377),(1057,572025879535648827),(1058,8855509136350269907053),(1059,25502392412),(1061,1414199006632304682),(1062,1135020367473262716),(1063,12765570287955625025562),(1064,1153061708111470767),(1065,1153061708111732943),(1066,138551150084245),(1067,572019282264440900),(1068,1135029166586626245),(1069,113261375897751),(1070,102265051635863),(1071,208915598762044),(1072,56494056013015239330133498997078278148),(1073,1071984269831037097),(1074,1657386792527667248),(1075,1657386792662171721),(1076,210015244632151),(1078,186923084324937),(1079,1148557009375559900),(1080,1148557009375559868),(1081,111613517971638),(1083,1080966173539803194),(1084,130855172759715),(1085,51682885672989),(1086,140754602934383),(1087,9408924974309852274895),(1088,1139532766214004938),(1089,9445881506254514839742),(1090,1153060607526346938),(1091,1585317102452645968),(1092,12987016785233059700809),(1093,1531274456680013892),(1094,1896066026497024073),(1095,3121505),(1096,3615985224646304251954),(1097,8191340768108593004690),(1098,873798943896707223),(1099,130857723322570),(1100,1585329197550370889),(1101,3514721),(1103,25703719004),(1104,15385354707098933878834),(1105,1720477324451766382),(1106,3481969),(1107,572019282264440905),(1108,4612194985665668808784),(1109,1135035763185762397),(1110,140204713058526),(1112,1477242805889343558),(1113,140754603040990),(1114,71939757146614470708412578),(1115,837767947586076827),(1116,1153060609002791125),(1117,860289795624386711),(1118,4612172461069388365874),(1119,4612194975768520573001),(1120,128656686538949),(1121,1017920730653180050),(1122,124257901691062),(1123,999917328065355935),(1124,1148554259388391598),(1125,1121517267924459668),(1126,12483739699),(1127,103916332523676),(1128,140754200436905),(1129,140204444623017),(1130,1531274456948449353),(1131,208915598581819),(1132,17181909233),(1133,1153061708312830127),(1134,1153061708514156719),(1135,1062978719843958959),(1136,1144036913717919918),(1137,13758865594),(1138,139103053717676),(1139,1076488965346123938),(1140,14499523693536048365572),(1141,131957302050973),(1142,8634076146023695663258),(1143,104465887019177),(1144,4612194985665668710460),(1145,981901272838471763),(1146,1148548761561784510),(1147,140203504943294),(1148,4686036004055584063548),(1149,208915598770267),(1151,14228349077),(1152,3121495),(1153,119860995530845),(1154,208915598811243),(1155,7748737179928536990979777603788882),(1157,855787295844024467),(1158,129758144454863),(1160,138553297895613),(1161,104466155495593),(1163,8670956120623453659335),(1164,1144034160576274525),(1165,128655075287149),(1166,136354072600669),(1167,139652608213087),(1168,1540282755714834454),(1169,15121510078609214046209153087049875460),(1170,572025878461775931),(1171,210563054059570),(1172,228706942173243),(1173,124807321936022),(1174,1044959372726780070),(1175,13577884630811042218090),(1176,628949710179373871667960520763),(1177,13459975101205300746142956716715720708),(1178,235851553144912),(1179,8634067138825112166586),(1180,131957099675729),(1181,968378385771675801),(1182,999917878961954969),(1183,1387155418434011165),(1184,11745427623),(1185,1657394489444884553),(1186,9445881488109351452819),(1187,16644915299),(1188,1585359435395219548),(1189,28253503523),(1190,8191322743263447990422),(1191,14351949740946371952644),(1192,1071980969417171119),(1193,8080642278821190680726),(1194,14499559723433250127876),(1195,128657827389637),(1196,1153060608599883932),(1197,1004412131129745566),(1198,1144020970262388862),(1199,1144031967324389459),(1200,1540300897388240918),(1201,1720444884228071486),(1202,227056332455986),(1203,1603343596932210761),(1204,1477228511835529224),(1205,1121518367233720404),(1206,130857454428326),(1207,16711876777),(1208,1715933587817988176),(1209,136353267695774),(1210,113261375979678),(1211,1270064574820999191),(1212,209465488687166),(1213,14362960071),(1214,120960977551519),(1215,990912328101986453),(1216,12765570287405265018909),(1217,15772115107),(1218,15772082339),(1219,15168102547),(1220,1117010918443860114),(1221,1153061707037761695),(1222,1540282755446382662),(1223,130304812990620),(1224,3615976216347537866802),(1225,1085496718383661222),(1226,38387453497865138430525490),(1227,1121496923871936648),(1228,4169450601101335896137),(1229,563012082002993225),(1230,1121518367436087494),(1231,27985068067),(1232,7822293274650800529501),(1233,4169459615998178664521),(1234,855786745484386458),(1235,873798944970522770),(1236,1153061708514443471),(1237,1720475121737195579),(1238,5829873772956795175048),(1239,860289795624386715),(1240,120960977592474),(1241,563003835665760306),(1242,1724175665335251888982071854546948),(1243,4612194984565217656905),(1244,140754603040958),(1245,25502392405),(1246,1896059428487593992),(1247,1004406083547381919),(1248,129758144192687),(1249,208915598770235),(1250,1139531116543770772),(1251,1071980970021314726),(1252,117572721930475793989894150),(1253,71939425087204546068152482),(1254,140754603065439),(1255,12618144951404268740681),(1257,1148547112294113455),(1259,8670825501388973662362),(1260,9482775008693571649692),(1261,1148550411298611366),(1262,9482775010346799063275),(1263,1711436583985127484),(1264,1148548761762881719),(1265,9335110969269954240684),(1266,131954214576300),(1267,8191322751511396016295),(1268,1148547112294277310),(1269,16644972777),(1270,77078171666485188666900655),(1271,1540300897656692758),(1272,9408807852129016660127),(1273,986407080079646870),(1274,1085498367248097449),(1275,120960977461407),(1276,140203504746662),(1277,851282594758877330),(1278,11585672273255928922138),(1279,106664641708178),(1280,1720444884026613847),(1281,15906414786),(1282,103914050592914),(1283,8117526766917656969362),(1285,113261375897752),(1286,113261912899742),(1287,140202632265903),(1288,1135039063399309524),(1289,1121517267924459716),(1290,589330491430671611160809824443),(1291,65289890285396626838331528),(1292,4685914397519326462002),(1293,15906660549),(1294,626468994619286449688080244892),(1295,15235383493),(1296,990912328102273171),(1297,968378385771577491),(1298,1121527164266946726),(1299,71939794188730202729169068),(1300,986405430141468826),(1301,1076460377775333538),(1302,999919527357005975),(1303,9408825884121323061434),(1304,77077839544019371282784442),(1305,9335124487216131555484),(1306,968391031027605652),(1307,121510733455532),(1308,9335137999664885350570),(1309,1071984268488851614),(1311,140754603040983),(1312,208915598811227),(1314,124258102927531),(1315,139101912670395),(1316,140754602672303),(1317,140202632208559),(1319,100617260703894),(1320,1148549311048900759),(1321,140200014921903),(1322,15234949266),(1323,8781650096414348656798),(1324,963883581633183830),(1325,968383332969889950),(1326,9408915956112595148959),(1327,132507191459991),(1328,999917328065290387),(1329,9445818463005819003055),(1330,1071980970558120102),(1331,70126036393820196760174738),(1332,1148540514955878575),(1333,118210855977106),(1334,855784545655709849),(1335,1148518521434792089),(1336,972894630654967954),(1337,1148531167764930743),(1339,8634080632029593223327),(1340,12544767872495180750916),(1341,1053963273782206618),(1342,508965587268436018),(1343,117659959255191),(1344,8781708649257825427661),(1345,1139540462862442682),(1346,9335115471768190935195),(1347,1139540462862434491),(1349,138554169589859),(1350,1458339),(1351,9372026984762365960366),(1353,116555816534097),(1354,1144046261109653599),(1355,1144052858179518559),(1357,1532067),(1358,9408830389920309264538),(1359,1080981572541087827),(1360,7969948287086235893896),(1361,15973531811),(1362,1144052856300830844),(1363,67103500542409780936302778),(1364,8191349784654435049658),(1365,1148531167496429731),(1366,122608030015637),(1367,1062978719843868847),(1368,138554573144173),(1369,1148531167496462499),(1371,117661570228421),(1372,616566079247587108063962054818),(1373,122610110750914),(1375,9372081028507650130046),(1376,756692708597350548),(1377,71333560125763489681965218),(1378,8191345281055881379998),(1379,76473192171274919294443706),(1380,67103463621887390765170847),(1381,70730351792736861527957666),(1382,1135024768069632083),(1383,8670969634170376544442),(1386,14832795845),(1387,990912328102264981),(1388,1071985918628880557),(1390,113812474093747),(1391,1148542163082404009),(1392,126032804361338648038555674),(1393,8633995072433504403602),(1394,139650191056955),(1395,23623073809),(1396,71032546349635577232965806),(1397,5172608731484995086513283458728100),(1399,1017932277471527099),(1400,75263712913305982071062686),(1401,9408974521053518610622),(1402,8707921672961711890605),(1403,9408974521053518217391),(1405,1139531116745236676),(1406,999917328065093787),(1407,139654621479007),(1408,1135023666812919866),(1409,106663500800151),(1411,1080966176425631856),(1412,927845989125308574),(1413,927842140230459543),(1414,8117553791813754970268),(1415,1053955576194228371),(1416,113811936993429),(1417,186922681647133),(1418,104465887019183),(1419,139650460467368),(1420,17047175336),(1421,1058450378587398298),(1423,139104932995241),(1427,8855491114253836730476),(1428,7933027793835606130841),(1430,572019282264367177),(1431,11946778787),(1432,16644432039),(1433,117661972742227),(1434,116560447381597),(1435,2924897),(1436,846779546229661850),(1437,8670956114574058995858),(1438,8080606256072827879579),(1440,8634067138825112166552),(1441,9445872506752915439803),(1443,8117553797862142804154),(1444,954876382378442836),(1445,1148557009375551710),(1446,67103500542409780936261790),(1447,77078319217912082282799263),(1448,14020660531782445645949),(1449,1153061708312797359),(1450,1153061708514123951),(1451,140204377104559),(1452,1148554810351927471),(1454,631425590553520425547173478559),(1455,1067475172176011466),(1456,623994324130717185557332091084),(1457,8781708649257691111597),(1458,8818561594561559543954),(1459,1148548761762848943),(1460,9335133493865227976861),(1461,76472749431399451878441118),(1462,1076488967493869762),(1463,136353871749271),(1464,139652204838981),(1465,1135039063399309484),(1466,8191345281055881420986),(1467,64684394110195713192927304),(1468,210563054059579),(1469,9408911456362869244086),(1470,113261375897672),(1471,139104932995304),(1472,4169459615447818870857),(1473,1080994218401947820),(1474,626470204061646426876444770459),(1475,1121523864927109272),(1476,1144051209114148990),(1477,52178243255081260601996605983754985491),(1478,193520221216799),(1481,131948912222277),(1482,71032583243129772234465454),(1484,193520355377183),(1487,76473229078274965308424379),(1488,76473265944734366996922555),(1489,579413369298807704052754038938),(1490,72544109393965143806951560),(1491,12986931210242062909449),(1492,208924122202204),(1493,1121528812796297385),(1495,1121528812796190873),(1496,9371873833234554273950),(1497,999917327796682898),(1499,8670969634170376511647),(1502,127558517121190),(1503,127558517121227),(1504,8191345281054807711931),(1506,1044959372189941918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c42668b810c19 0x4c018802f0c7a 0x1cc21a84410de6 0x24441214153807a) (w 0x23fc4d641e58792 0x7ec5c381e501da 0xe40a585e7177e 0xb3c0618bbd02c6)) (q (w 0x110c01e84f908d6 0x1c520f2c1530012 0x9ec5074243917e 0xb9c2f382348517) (w 0x1c1e684f905ea 0xa2c00680f50f86 0x179c42c4235807a 0xf427c805f047a))) (q (q (w 0x145e21b8b808597 0x4c26684ef0c4a 0x2c3758b4916fa 0x8d401e828b0596) (w 0xd5c4d080548597 0x179c31f82b5109a 0x4c31e805f0c1a 0x110422c86f3057a)) (q (w 0x8d401e828b0596 0x8d40f28a9b00ab 0x1bca0f2c03d0516 0x189c26684351702) (w 0x2d2451d8b7d0026 0x4b406542cb8016 0x15b607688ff0a37 0x2e1a1a8c3510795)))) (q (q (q (w 0x59c01c83510ada 0x1104152846d098a 0x13ec13d805d0d0a 0x105406184190596) (w 0x2922061c03d03ca 0x30c2b382cb04f6 0x30e01e81e50832 0x2455984fb02d5)) (q (w 0xc720b5c44303f6 0x9ec4e98a490ace 0x7f407a80071672 0x10640b580c3001e) (w 0x30e189803d03ca 0x2416884fb0f31 0x110423641e58022 0x182c27d805d02de))) (q (q (w 0x30c01e81530832 0x1064529860a82a7 0x30c0fa815300aa 0x5b41064055807a) (w 0x159c4e9831c82a7 0x8fc20c89450c16 0x3c07a8235105e 0x7d413c815300aa)) (q (w 0x28ea02ac03d0186 0xc2426480c389ca 0xf402a84750ad6 0x18d40a88ba280ab) (w 0x9f420d8061078e 0x18d411f423581e6 0x23dc2b3823503f6 0x106c13e80f31316))))) (q (q (q (q (w 0x127202ac03d00aa 0x1ecc011423589e6 0x2efc1528bc48597 0x5a440e88ee863b) (w 0x13261688bc486a3 0x218a2b6c4f116c1 0x2efc1e6458789e6 0x11d4061458f8326)) (q (w 0x17fe26180228187 0xe0a301c4191041 0x74503421f843e 0x2bea306c3eb0a8e) (w 0x286c011401d803a 0xf3443988ec8c4f 0x18d6141855d0262 0x18ee2c98a1b0939))) (q (q (w 0x5da31ec5930932 0x14ba0bbcba5100a 0x101c1f1463f8746 0x100c218843310ca) (w 0xf8e1a686050c52 0x50c08a811706fd 0xf342228b3c822b 0x106427a82f5142a)) (q (w 0x106420d800a8807 0x19260fa8232880f 0x7d411984590ac9 0xa12349c2790ff2) (w 0x292c27c846114de 0x6541788ae28f03 0xa0444982850f33 0x1ece52587810aca)))) (q (q (q (w 0x193c44d89490e3d 0x1ecc1fe87230d4a 0xf3c1f4809d0d26 0x8c1bd86550702) (w 0x25bc29785670986 0x1a4e1d186e31072 0x84c52986ef0fa9 0x9e43fc81f50886)) (q (w 0x21c22e82148f67 0xe0453881f9130e 0x1c2fd40878a5e 0x158c5398aab0502) (w 0x117623c85270c06 0x14023ddc16903cd 0x1e6444945018cea 0x67e0cf8ac28ceb))) (q (q (w 0xcb23ccc1f71519 0x1eec0f48261033e 0x14ac2b3856b0986 0x11763cc8a4b08ba) (w 0x282c3e5c27f1491 0x1f3620d84190a4e 0x2c240b7896d1629 0x1f34295855b0aae)) (q (w 0x21c22e84190836 0x21e34987b3006e 0x20e429781270bfd 0x2f142ad892a88bb) (w 0x1bbc3e68ab70a56 0x29ec1e2897d0f56 0x164c1bc845d06ea 0x21e34987b3010e)))))) (q (q (q (q (q (w 0x28dc2b38679168d 0x22d432188510a26 0x261c3fc866505ee 0x21c21f84ef0f7e) (w 0x45450b40878f32 0x11763298500822b 0x159426687230e66 0xe41e781150256)) (q (w 0x25bc57d837b1562 0x45604383a31072 0x25bc289c0870e21 0xd5607983548ca7) (w 0xbc220807304fa 0x1f0c1bb809280e7 0x7f407a8b5d0182 0xfb42c540c1801e))) (q (q (w 0xbc039844100ce 0x15ac0f381630182 0xa2c23c852b0ace 0x180c4c58974805f) (w 0x117400940738516 0x13e439183550016 0x2ac41458565099a 0x28ec220805e83cf)) (q (w 0x79c13e855915d6 0x130c021828b02b6 0x4b450b41e78ace 0x25bc32a841b0072) (w 0x45604383a3022a 0x7c0f383cf0705 0x10c2b385270182 0x2a6c043832d00e6)))) (q (q (q (w 0x45401b8653005e 0x13943e8402f810e 0x2aea017c02f00e7 0x59c51284710882) (w 0x14ac2b58557174a 0x29c2060c47912de 0xdec2ad823303fa 0x106450541e78a5a)) (q (w 0x252438442338836 0x1c8c29d864f1136 0xf3c51b81bd048e 0xe0a0dec4c31562) (w 0x13140e381bd12fe 0x159c2938441063a 0x8cc13d8a4900ba 0x2a6c0ad841b07fa))) (q (q (w 0x15844d289d882b7 0x2ce427d827b013e 0x7f407a80070126 0x1afc20d841902b6) (w 0x106420d80c1010e 0x45401781e7006e 0x27c18480c2813f 0xbe01784190836)) (q (w 0x106420d80c10a25 0x236204fc115006e 0x1104168415b8ad6 0x149c2388639037b) (w 0x13ec507855f03a6 0x13e45bd41c7850a 0xfb41f481c683cf 0x71e04381e7169a))))) (q (q (q (q (w 0x229430f87d9125d 0x8ce391822b0c9a 0x4422082a51571 0x159409888ed079a) (w 0xa94342428580c2 0x4c447683cd0613 0x219c39443558aca 0xdde115864d114a)) (q (w 0x1cdc1bb83cf0909 0x2ac43848355099a 0x25bc29581c70ace 0x27c0f3851308f2) (w 0xbc0ad8087022a 0x14bc2b385fe805f 0x304388409f8a5a 0x25f41e28419006e))) (q (q (w 0x164c04f83a306ea 0xbe017815b010e 0x17ea04fc8db1475 0x8c5e240c19106) (w 0xfa41f58a1f0986 0x110403382a0822b 0x106420d84c8838f 0x19942038b948543)) (q (w 0x260c4e981fd0806 0xdd63df84ef087e 0xe0c56b808b1675 0x106c18081e50dd6) (w 0x1efc277843f0832 0x2ae2045c02f06ea 0x27e42358aa303a6 0x23dc0f38acf05a2)))) (q (q (q (w 0x100e2778377887e 0x2adc522863b092d 0x106420d808b0dd6 0x10fc27783750806) (w 0x1b0a017c087005e 0xe7454d837502be 0x10544ce82cd059e 0x23b4022885c810f)) (q (w 0x1c42045ca2d05f6 0xa1c10585ed144a 0x10fc27787bf11ee 0xb3c16680870116) (w 0xbc20a87e5133a 0x27c27d88c8805f 0x21e20c841b0aea 0x1742208b3108d9))) (q (q (w 0x302105c5571476 0x82c04f855d02ee 0xbc1c1809d0192 0xfac20c841b02d6) (w 0x30601783a9010e 0x2bea043c02f010d 0x1e3a043c0870182 0x2c52060c783094a)) (q (w 0x28ec2ad873503ea 0x106c04384e5013e 0x2832043c02f0832 0x13e414585751316) (w 0x1e3a04fc02f0fda 0x5de3ab87890396 0x21c04f41cb9562 0x5ac5d285fa813f))))))) (q (q (q (q (q (q (w 0x2efc22182268417 0x3240ca820b050f 0xf143e183a901e6 0xfac57d83c7138a) (w 0x21c145802f013e 0x13e4564860a813f 0xa2c4f0827903ea 0x27e043809f0417)) (q (w 0x6ba033c44100cd 0x5c40f185150376 0xf34197833708e2 0x2a6c0d7c05f01ea) (w 0xa1a201ca3b146e 0x100c143c3c50f86 0x159413e8a3b00ce 0xa2c105809f09ca))) (q (q (w 0x1744644087810e 0x2f1422081151442 0x106c4ab816b156e 0x27e043802f0832) (w 0xa2c2b78593038d 0x17407a8a28822b 0x2f1451d8685143e 0x27c11c8ab709ca)) (q (w 0x164c08a84190836 0xfac2ba4087810e 0x1f9c5d382d4813f 0x18c430985d51136) (w 0x1e241a688650c56 0xbf40e3c7570f06 0x7640ed81e1098e 0x14945d0823b093e)))) (q (q (q (w 0xb0c15283cb0aea 0xd4c1fe844115be 0x21c23e816709f6 0xbc13d8a49013e) (w 0x87c03b837a83c3 0x27c0f0805d01ea 0x10640f2827b1492 0xbc464802f0836)) (q (w 0x280c56f840683c3 0x78455b80230c4e 0x1064043802f08fa 0x3cc04f83c683c3) (w 0x110411e800b1316 0x8e60f0828b005e 0x2a1216ac1fb13fd 0x11645718565061e))) (q (q (w 0xb5616a85250886 0xb543f684f912e5 0xf141e387c301e6 0xbc0f0828b010e) (w 0x100e26681ca86a7 0xd4c1e783eb0fda 0x8e601781e10472 0x271a113c22712e5)) (q (w 0x89c0f2816309f2 0x164c44084c2844f 0x78404382390046 0x118c11d81d883c3) (w 0x76622082ab0796 0x8e6220823d0015 0xbc04389eb03c1 0x106420d86ea810f))))) (q (q (q (q (w 0x21e1ba808683c3 0xa7c1528ad71389 0x2b1c4f6823b9576 0x1d221a9c087005e) (w 0xa945a343758d42 0x130c56f802305a2 0xd4c017841908fa 0x1dc1c14023810e)) (q (w 0x1104313893700ba 0x794043802f0046 0x2322011c4190836 0x8c4644077805e) (w 0x26dc3c74023805e 0xfac55887570f12 0xff40118353879e 0x27142ba4023805e))) (q (q (w 0xa7c3ed856115ae 0xa845e28639063a 0xbc20d8419010e 0x5428344638046) (w 0x29fc075851a802b 0x59c0b7821f0072 0x13ec02e8471013a 0xb44011841b03ca)) (q (w 0xea420c84630882 0x87e0178087158e 0x87c23885ed15e5 0x1104168807709f6) (w 0xbc20c841b08c6 0x6f423840238046 0x1de27d816708da 0xbc1fe83530045)))) (q (q (q (w 0x6f62b488b88047 0x87e01789eb0045 0x10ac5c681411265 0x184c44d84b1085a) (w 0x10dc115864b0c9e 0x1d5c3b887830f1e 0x6fc34386b90dda 0xea408680ca8457)) (q (w 0x5bc1be80f714fe 0x11b456b83cb053e 0x3c220831d0d0a 0x2cc4238410d8072) (w 0x1dc043810d05a2 0x139410f8a3b005e 0xd4e011841b0832 0xf3c51b81a10455))) (q (q (w 0x21c10f8a3b06a6 0xbc20d841907fa 0x8e01181bd09ca 0xbea0d0c0611589) (w 0x11c22c87811186 0x43c5c280630aca 0x2b1455383a90112 0xf1c0438afb138a)) (q (w 0xbc01183c50b26 0x4c40038226821f 0x180c2af856308b2 0x94447841bd88fa) (w 0x1e243c78747069a 0x6f210fcab10eae 0x21c0d0810f0aea 0x8c1e283c7005e)))))) (q (q (q (q (q (w 0x6865538564821f 0x1fb20dec4fb0fd9 0xbc011810f07d6 0x43c1e783eb0806) (w 0xa944e5410f805e 0x23b41e680110882 0x89e03181310502 0x43e01789eb021d)) (q (w 0x19403088c11699 0x1ea4390422b878a 0x1104152852503fe 0x18c02382fb0022) (w 0x27145b58b850112 0x164c1e3802f115a 0x110c02d4353878a 0x1d402d437d8882))) (q (q (w 0x139410f407586fa 0xd4c5538565099a 0x8c04383c50b26 0x15d210fc02f021e) (w 0x1da1a9c55f005e 0x293c201c28303ce 0xf3428781310122 0x15940878087145a)) (q (w 0xcdc23844598046 0x100c13f81691476 0x18c1aa44038aca 0x21c201845888c7) (w 0x1c84011810f08c6 0x72a011c21f005e 0x8c26684e5005e 0x8e10f83eb079e)))) (q (q (q (w 0xb4414f823b15f5 0x72e4f68bc4821f 0x3c17b86a900e1 0xbc0e582d1021e) (w 0x13bc18081e1010e 0x106c0f28023087e 0x73c4dc40718832 0x43e21f82350d22)) (q (w 0x7344dc850d092d 0xbdc16889f90bda 0x43e277843f021e 0x1e74087810d0541) (w 0x106c0f0830100e2 0x10fc043802f0832 0x27a038c02309de 0x2a9c277855f005e))) (q (q (w 0x63c0b8409f91ee 0x4c414084970f36 0x17b40e984770a1a 0x21fc16889f908d6) (w 0x157c567856f013e 0x10fc043807111ee 0x1fb2011c02309de 0x2ecc16a800909f2)) (q (w 0xa2c3e180f3032a 0x10541e383c5005e 0x21e20a81a080e3 0x21c22f8afd1589) (w 0xf141e3859300e2 0x5da038c023082a 0x2ac41e787ed099a 0xfac043c023082a))))) (q (q (q (q (w 0xa1a038c02f00e2 0x1f143f68a3b07d6 0x43620a828b005e 0xf1c2c580f302d5) (w 0x8e43ed8a6682d7 0x15d44c5417789f2 0xaf40b583eb02ee 0x45408684f902be)) (q (w 0x1c420a802f0516 0xfac115410d8046 0x118c0178a57037a 0x2dac1a94115882a) (w 0x118c08a80670ade 0x4340118071082a 0x2db4023832c80cf 0x20041cb82cd073e))) (q (q (w 0xf1c2c98b4d025e 0x4340118415078a 0xbc043406780ce 0x23b2033c06707d6) (w 0x27ac0d7407181e2 0x1bdc05d879b001a 0xe6c1ca839f0fc6 0x82c3e28a57059e)) (q (w 0x139401784150516 0x2dd2043c0670046 0x8c27288f5082a 0x149205dc067010e) (w 0x11cc16688ed116e 0x23d42f683ed082a 0x116c17d8a2e821b 0x4561f4810d0882)))) (q (q (q (w 0xb3c0f38a610ce9 0x1c820afc41500ca 0x2240dc8a3502e6 0x110415e851511da) (w 0xd3c08681150392 0xbc0af8a570bda 0x2ec55483e9146e 0x21c03384e511ea)) (q (w 0x89a017c023082a 0xbc030846308ee 0x105403384e511ea 0x1f1452b402f8046) (w 0x10fc20a828b142a 0x15bc04f406789de 0x105447b8067159e 0x23da043c02f0046))) (q (q (w 0x11dc3884089954e 0x6ac52b85150502 0x12dc1a78497155e 0x2241f68a3707d2) (w 0x19c56784ef0ade 0x10fc43f841511ee 0x8e011802f010e 0x150c2a388eb131d)) (q (w 0x5e40dc8514805f 0x4fc1fb406783c6 0x2265a78972810f 0x27e220844300b9) (w 0x2d5c57b40bb8a4a 0x45613d8188821b 0x114175805b01ed 0xcdc15288ec81ef)))))))) (q (q (q (q (q (q (q (w 0x132c17b826282d7 0x11602280430cc2 0x5ce03182f51125 0x4c40b5c16b0799) (w 0x23dc21f863882ef 0x71a0c4c06100ca 0xaac0ec82c303b6 0xbf418c809f0176)) (q (w 0x9ec1fe80491706 0xf0c0ec40bb893e 0x1f240da81150582 0x17447580bb008e) (w 0x9ec2b0853f0046 0x2ec07a890a8177 0x2ee13d85610a7e 0x10c20c7c9670e9d))) (q (q (w 0x226c31482d7002a 0xad430b88190bb2 0x1d941a689670942 0x1bb43ab87830f12) (w 0xff405d8a8705fa 0x106420a81e50046 0x5613d8af30836 0x1dc04f894108d9)) (q (w 0x2ee20c8415002a 0x20bc16881cd08e1 0x106420a80bb001e 0x1f2200ac01504f6) (w 0x15d400a8673077e 0x5627d827b0ac2 0xf2c58689fb16d1 0x11cc16882a5001e)))) (q (q (q (w 0x294c39a40bb8a46 0x5423e81670176 0x106420a841b09f6 0x5bc00781fe832b) (w 0x13ec29180bb0542 0x106420a841b03ca 0xb444a084708177 0x5405d85250882)) (q (w 0x105420c807709f6 0x259a00ac10d032a 0x1e243b28899166e 0x1d8a05dc7570f06) (w 0xf3c05d410d9526 0x5601183fd002a 0x10c205dc4370c65 0xd341638865010e))) (q (q (w 0x65623c8076810f 0x5420c84150e2e 0x12842cd41a18046 0x1c5421b88cd06ae) (w 0x19344e187228357 0x2ac438989670f82 0x6ac38c41af8e2a 0x6540d785670f96)) (q (w 0x6be2b387368357 0x6820dac3570711 0x105420c80550356 0x1c720d0c0150046) (w 0x68420a8419032a 0x65438f41a1802a 0x5420c84150342 0x1c8423b8076802b))))) (q (q (q (q (w 0x1de20a80150832 0x15ac23a81c90629 0x54276807716b2 0x22c43ab40158832) (w 0x2a409e80cc80ef 0x6d42188ad70e16 0x17bc304834d05ee 0x175c1d2875705a2)) (q (w 0x10641fe80770ba2 0x8c3b284150ee2 0x13dc30082c313a6 0x21440c5801502de) (w 0x1de3c480150e6a 0xe1c12589010a69 0x1d943a3878f06ae 0x27e424f82c30ee2))) (q (q (w 0x15d44dc81d3155e 0x10544e983fd00ee 0x1de00a843f0046 0x1cd40b7810f08d9) (w 0x106c20c843f00ee 0x1de20a801509ee 0x73c4fc89170939 0x13dc20c841503a6)) (q (w 0x11e42c3410f887e 0x8c38b818b887e 0x26e20d0c01500ee 0x5403b810f035e) (w 0x21dc4cc873a8357 0x1eda0d7cb010e8a 0x226439441b5804e 0xf7c408864f1136)))) (q (q (q (w 0x159c0d081af0e66 0x1dc0878b591372 0x8c1fe801513a6 0x2dcc58641a18356) (w 0xbdc56c804511be 0x2544168898714a6 0x274c20d8419082a 0x159c5ac843f09ee)) (q (w 0x1dc0d0810f1372 0x1164648015802a 0x4b405280cb1415 0xbc42d800707e2) (w 0x27e406180550056 0x1c01880230dbe 0x106c00a8009080e 0xc602285670832))) (q (q (w 0x21344d0804116f9 0x11406180130062 0x101c52c80070012 0x106420d80151692) (w 0x224a00ac023082a 0x10dc4484031854a 0x545ab8a0e8083 0x11040188472808b)) (q (w 0x259c39d4031801e 0x1cf4458873a80ef 0x170c5a88374814b 0xb0c45840cb9012) (w 0x6865b787f0821f 0x283c13f81950e21 0x656022801500ca 0x17542e088350149)))))) (q (q (q (q (q (w 0x1c245a8864b0c8a 0x35416183a10e1a 0x22c47687f1072e 0x179c3e8826700ca) (w 0x15450781d30062 0x654011806109f6 0x2172045c045002a 0x132c1cb83c70086)) (q (w 0x12742938a11061e 0x22c21f8189155e 0x1f442f3855f032a 0x15450784fb039e) (w 0x11600a8023008a 0x2df431285170025 0x4e5a4800b0012 0x832045c2b50ead))) (q (q (w 0x3cc12287d50296 0x9e40fa84f90c16 0x54022873513c2 0x65603b87428313) (w 0xb42ec810f10f1 0x259c5278617015a 0x13e4018875715ba 0x1b9c3858a6f12e6)) (q (w 0x1d9402280150e42 0x1cd40c487830046 0xb600a88ad0f12 0x159414084030f55) (w 0x62405d87468063 0x1e0c1ab88470c8a 0x1dc43b2878f07be 0x2e7a05dc02d0046)))) (q (q (q (w 0x16c3e182ef0926 0x6260798b1b0a82 0x278c29e81910931 0x13d42af82f50f56) (w 0x6be2228a808357 0x25cc5db827d0311 0x6bc31b41898356 0x54407680f50092)) (q (w 0xbd43f087ab079a 0x8c0c4808909ea 0x22605d8045002a 0x13bc21f82810dd5) (w 0x27742b1418991ee 0x68c23641ab8aca 0x10fc33d8b630d22 0x62439a41af85ea))) (q (q (w 0x6f600a80450373 0x35457041c78176 0x2a742e981ed0492 0x8c3b2853d1162) (w 0x12740bd82670e8e 0xb0c3ab84cb05ea 0x2d7c3c481a308e6 0x24345b181af093a)) (q (w 0x10fc2af81c705ea 0x2ec04488f709de 0x288c5354089802a 0x294452e87f10fba) (w 0x4c40b587f08177 0x19c447a4131826a 0xb9c51741af9462 0x57e03182cf02be))))) (q (q (q (q (w 0x27c20e3c0f311d9 0x7d44f0897314ba 0x72419f81a08393 0x11439a808913c2) (w 0x2d44c441a1802a 0x2e452e87f10fba 0x25cc09888f50e6a 0x2d60448045002a)) (q (w 0x22c205cc1bd0059 0x7b43ab817b0382 0x14f416184990492 0x1eb41338a2f01aa) (w 0x13d417a8853101e 0x2d2c3c480b913d2 0x1d940448015005a 0xb60d087470046))) (q (q (w 0x2e604482cf0169 0x2e43f88b6f035d 0x6840448015016a 0x5416781b8816b) (w 0x2e605a8089008a 0x5441fd8b5f144d 0x203c3d6817301d6 0x8c4f484f505ea)) (q (w 0x1fc409a81aa82e7 0x6840b989730172 0x5401680b5008a 0x1c009402d8112) (w 0x208445680450027 0x179c27784cd0ace 0x226011802d002a 0x15405ac0450c69)))) (q (q (q (w 0x8c2f384ef1042 0x159c2b180890502 0x4a044c015005a 0x15942b584cd09f2) (w 0x8c02280150ac6 0x5041f24013805a 0x229444d83e30566 0x1934327880900b2)) (q (w 0x1d34352843709a2 0x1d743b387610ec6 0x2ac433b86d90d4e 0x854233898680b3) (w 0xcdc56e8893145a 0x8e4009828305a2 0x224022801510b2 0x2e6011802d00aa))) (q (q (w 0x5ce00380f705f5 0xc20cfc1e9033d 0xc6011805508f2 0x1240188261033d) (w 0x5cc02f82e701d6 0x8c02a83c7078a 0x5cc44940318986 0x90a075c00711da)) (q (w 0x11e4381870d06ae 0x83c05684710e12 0xf041fd811b0126 0x2b741a1805f05ce) (w 0x2e443c803101d6 0x15400982830ab2 0x216411c856b0146 0xb40228089002a))))))) (q (q (q (q (q (q (w 0x16445440a38046 0x28c3b38763021a 0x15ac558802300aa 0x2aaa02cc089005a) (w 0xf3c1e2803105e2 0x5442c823900b2 0xa0c2ac856b0112 0xb402a80450026)) (q (w 0x2407540318046 0x11400a88210016 0x166016802300aa 0x1564018815f14ad) (w 0x11400a801300b2 0x4e011802d00aa 0xa04031828506a9 0x4c00a80318aca))) (q (q (w 0x13345934059805a 0x22455880590147 0x2e6011802d0ad6 0x11a40b5812f042d) (w 0x1e52075c013002a 0x3dc024819f08f2 0xdf4130805b0556 0x4bc07880e70fba)) (q (w 0x11e411940e78986 0x117439140f19562 0x2ac4078846f02d2 0x45c09d80af0e12) (w 0x110416c82eb07f6 0x39c47683cd078e 0x18c02a804501d6 0x2164266802d0026)))) (q (q (q (w 0x3ae0118089002a 0x39c078c2a505a1 0x3ac1e783c712fa 0x11400a88590172) (w 0x18c044802300aa 0x1564016856b0026 0xa0405a405980b2 0x1642b180630abe)) (q (w 0xb402a8013002a 0x2ac405140598046 0x4c01884e50112 0x2ec011802d002a) (w 0x4c02c81310062 0xdda009c02d002a 0x5400984ef00aa 0x15b2018c023005a))) (q (q (w 0x62417a890d16be 0x68c24b4059887e 0xc2051c1511422 0x4c044807300b2) (w 0xc60168045002a 0xe5c051852708d9 0x26bc45d8031078e 0x22402a804500b2)) (q (w 0x157c21f88f700e6 0x54011801309de 0x9e42b14013805a 0x8e27b8b66802b) (w 0x1c7438a861312cd 0x22016c9c30c96 0x11b4279848f12fa 0xc60a68523177a))))) (q (q (q (q (w 0x1a0424b830f0939 0x1daa022c14f0a46 0x10a202cc35906ae 0xb22044c4230026) (w 0x8141c387b70006 0xe2c285cf06ae 0xbea051c1370111 0x11e41a840b5977e)) (q (w 0x11e429540b9887e 0x1df41e887668177 0x265c39c40e79206 0x3ae01981550e4a) (w 0x147458987b106dd 0x10f422984ad095e 0x1a3c1a682d701d6 0x17542f486f50d82))) (q (q (w 0x2dc43c686130ed2 0xf7c58f879281d7 0x2e244b740f786d6 0x3ac39280f712be) (w 0x3ae5b887690bd2 0x1e4207bc4ad09fd 0x146447d40eb81d6 0x7ec0c6411787aa)) (q (w 0x4c61ce896e8237 0x14e20a6c4010e5d 0x16447941518496 0x57e15a875882ab) (w 0x5ce3be84a50eed 0x1cda0c4c6b10f25 0x2b94393418d9236 0x55402c875c833f)))) (q (q (q (w 0x263202cc95f0026 0x55620288250fd6 0x6863b983d50ed5 0x28ea0d5c9190f25) (w 0x110c1be809f00be 0x14dc1468550835f 0x6f636385f08373 0x7063c984010ef9)) (q (w 0x19720e4c04307f1 0x4c39741cb926a 0x73e20283ff0e72 0x74e37080130de9) (w 0x15320ecca2b08dd 0xf7c3c941db8afe 0x20dc29741e18ed2 0x7d45d841e38a5a))) (q (q (w 0x2c0048007134e 0x11d425941e58186 0x7960f28a0c83cf 0xac2fd84791749) (w 0x24003800b03ca 0x2352004c973000f 0xae44c800b9066 0xf20f2c34d1029)) (q (w 0xad437f41e987d6 0x15841a0856283ff 0xa04004420b8ce2 0x89e23c808e843f) (w 0x7162a681c50aa1 0x8ae1e2897d0ff9 0x1272119c5cd0c89 0x20ec344423b8346)))))) (q (q (q (q (q (w 0x1fac4f74243881a 0x31c01b42618d12 0xa1623b817084c7 0x2dca143c43f1325) (w 0x243432184e30976 0xf1408984f1087e 0xa2e40782f50826 0x22146c40d0ef9)) (q (w 0xa1a150c4e909ce 0x11aa155c16908ee 0x17400442b3891e 0x90a02dc05b00be) (w 0x133c3c4405d86be 0x90e09c88c680bf 0x17b215ec3d10e5d 0x90e53584730486))) (q (q (w 0x7562358b6503a9 0xb0627884f30011 0x10fc18782f90565 0x13bc11d89f88567) (w 0x64c5e242c7887e 0xb5626787068593 0x107c00442e78e1e 0x208c2b18a4905df)) (q (w 0xbf6411850305e3 0x10ac06f831f0bbd 0xe844b74301971a 0xc6646a8754862b) (w 0x1de43be86d70ea1 0x293a18fc51d06b2 0x9d44eb432d8f52 0xd4e19b849c869f)))) (q (q (q (w 0x165a1aac0eb0eb5 0x2222157c57b055e 0x110c4964375911e 0x29b438743778022) (w 0x5a4220846d0542 0xe8c075437d88ee 0x270c3de864b006e 0x14bc3c981890a16)) (q (w 0x1d6c1558b1f11a2 0xa841be82770e96 0x11dc0b4844108da 0x5740ba40eb8f22) (w 0x2b4198803700ce 0x29542218471016e 0x293c09a881d14be 0x5d60b4847711de))) (q (q (w 0x22075c0eb12ba 0x22209bc33d026e 0x72c35943318682 0x7660ec846a8397) (w 0x1c720ffc1ff0e01 0x11e43d4437d894a 0xe9656083a6872b 0x1f421dfc1ed0e95)) (q (w 0xf06004808909da 0xf0e2b081390abd 0x1d02049c09300b5 0x11d45bf43e384d6) (w 0x1cb41af872e87cb 0xfe60f6852087d3 0x82c3d7833d10f1 0x13bc45981390112))))) (q (q (q (q (w 0x168a105c43f1372 0x159c17e43fb85be 0x7fe0ff836a85fb 0x22201c41d1351) (w 0x744306440784fa 0x742a383a3148e 0x7600981e900aa 0x109421489f70fa9)) (q (w 0x3d40fe87c31362 0xa944bf41d18026 0x110400989c503aa 0x25f416441d580b6) (w 0x75414f86511782 0x2a6c0e8805b0882 0xf941ce83a30a4e 0x1c920eac01d07d6))) (q (q (w 0x75600981d512de 0x164c1e283fd10ad 0xfac1bd81e9855a 0x1a1402d41fd83aa) (w 0xfac0f444159536 0x28145b441d583aa 0x340e8401f803e 0x271400f81d187d6)) (q (w 0x7f41ce83a303aa 0x2d020eac3eb07ca 0x20b435641e987d6 0xa8c50e87f9093e) (w 0x28404e82ad00b6 0xfac1d1837b024e 0xf940ea878d152a 0x1c7a0feca9b0026)))) (q (q (q (w 0x7541f281fd0262 0x2a3c19e841483ab 0x3cc1e284250112 0x7c4e28a7b0b26) (w 0x7a41ce852703a2 0xfac1f2801303aa 0x1fe4398401d803a 0x7a41ce81d10de6)) (q (w 0x2a3c55c41d1803a 0x1fe414f84250592 0x2a6c379805b1596 0x27400e83e50026) (w 0xdec53d80f3024e 0x7461f581d10746 0x740e881310e39 0x286c5418a1e803b))) (q (q (w 0x25f404485270326 0x164c1e288851196 0xfac00e8379024e 0x4c64d88b0e824f) (w 0x2b5c30c801f11c6 0x744e283e507d6 0x7460938afb0746 0xf9430c8131003d)) (q (w 0x15241878afb0746 0x49c4e28ad703a2 0xc7200ec3eb003a 0x13f45b68061013e) (w 0x6bc05a401f8676 0x2c6200fc01f0612 0x74009809f807a 0xc3c00f80b588f2))))))))) (q (q (q (q (q (q (q (q (w 0x7a093c3e50026 0x49c2a480b511c6 0xf9400e8013007a 0xf45868524816b) (w 0x16a093c01d0026 0x49a098c4410886 0x1522093c131016a 0x2d409388eb0c82)) (q (w 0xc3c54140b587ca 0x6be0b486fa824f 0xcdc58c847908e2 0x3c0938b6d05f6) (w 0x4c00e803d016a 0x1bfc4a1870683a3 0x1c24356865b114a 0xff41f280130e1e))) (q (q (w 0xe9c4b78b1883ab 0x7a44a9821483d3 0xf14048808d03aa 0xf40e883cb12fa) (w 0x23605a801d0026 0xcd2048c9f70981 0x2dc453e40b592c6 0x2cb439441d18f1a)) (q (w 0x756398872b0e66 0x1ccc21b89270169 0x75439c40b5833e 0x7a61f2801d0026) (w 0x261a0c7c357031d 0x20fc01c8aa108b6 0xe8418a80b30f2e 0xf1c09480bc83fb)))) (q (q (q (w 0xba051caa10146 0xb2c11e80a30a4e 0x2340fe8013007a 0x1e644c3805b0a4a) (w 0x28e0f483e5003a 0x7e1f28127003d 0x7c1e281930455 0x4c01e89870146)) (q (w 0x7e0f4801d0f32 0x2b410980910429 0x24600985230262 0x74009803d003e) (w 0x8aa00fc1e9011a 0x16c1ca8bbd054a 0x261c292847902d2 0x1e6400f80910072))) (q (q (w 0x74009803d03d2 0x63c05a401f811a 0x258c32c86130e56 0x1cc439988cd033e) (w 0x2c6418a87390026 0xf9400e8013007a 0x1641df81d0811b 0x2cb43b740918f0e)) (q (w 0x10dc28b8b768147 0xd340e540b5899e 0x1acc21b8b78817b 0x2d43a28a95153e) (w 0x10140e540b58122 0x49e3ae810d0e7a 0x24e419a86cb0ed9 0x7f40488127016a))))) (q (q (q (q (w 0x74009803d011a 0x7e00f83cf07ca 0x2363a780a30ed9 0x1c0426785170dfd) (w 0xf9400e87090e0e 0x4c387401d803e 0x1d2200ec01f003a 0x7e54587671262)) (q (w 0x1c6007806300e1 0x265c3de81b102b9 0x11e43cc80370123 0x2afa05ac6fb0147) (w 0x49e009801d03aa 0x7400985710175 0xcb447081768253 0x4c0b480af14da))) (q (q (w 0x2d4400f415d88f2 0x1ce445186571012 0xe8405889f2803f 0xa840ae801f02ef) (w 0x74266812909d2 0x7e05a8013007a 0x1c409888c500e9 0x2094396407180c6)) (q (w 0x1ce40cf80cb0cae 0x2a5c59989b280eb 0x233419a86b7086e 0x1e8c35b40cb8e72) (w 0x7439c807107fa 0x2d40bb8479007a 0x35403a40718026 0x4a600986630b1e)))) (q (q (q (w 0x32c32c8b330b3d 0x1d406a83c7079e 0x740948435062a 0x1c40048127119a) (w 0x4c01e8479016a 0x20245a88acc80eb 0x1adc32c86570b3e 0x64c20984350e72)) (q (w 0x24466807507fa 0x11e4009803d003a 0xc54168407180e2 0x59c51284710882) (w 0x23ba03ac47900ca 0x57441482890a46 0xf400f807500e2 0x7e05a84790026))) (q (q (w 0x1cb2038c3a312dd 0x1c40d74075839e 0x11e404840b5803e 0x32e15084708123) (w 0x2d41bb80910df5 0x25bc01b839d08f2 0x2205ac01f00e2 0x5dc05a828b0316)) (q (w 0x4a61e88840824f 0x1f72098c1390c71 0x90a0aeca6b0726 0x2ca43e981f703f2) (w 0x1e5c167893d0272 0x19f40ae41678742 0x59c2918b2882bb 0x1e5c167815d0272)))))) (q (q (q (q (q (w 0x1ccc0aec3a1127a 0x1c418c876282cf 0x211c32585e90e3e 0x1de42b3878b07aa) (w 0x2ec38f41778026 0x48c055417782ee 0x170c4b085810446 0x1d5416285f31296)) (q (w 0x1acc0aa86590cae 0x1d140f6824904d6 0x2a541e88779007a 0x1a0c1b5836f012e) (w 0xd9c0bb878d0d6a 0x2e4c0b3876f06ae 0x4ac05081428157 0x33e10980d1019e))) (q (q (w 0x33c0568a550ff1 0x2b639981f50072 0x1d8c1d18071160e 0x2ae0bb878d0156) (w 0x7145c683610f6d 0xf43bc83d1109e 0x1d5435989cf0e8a 0x1ad43b18a9f12c2)) (q (w 0x1fcc3c6876f0dd2 0x18142f285cd0bde 0x5dc54a80ab0fea 0x2b43a2403d82ce) (w 0x17943f9878d0d66 0x59c0bb8a950156 0xf601e80710746 0x2ae2a383f512b1)))) (q (q (q (w 0x96c3dc88e50a85 0x4c3bc40ad8156 0x10fc32182c6819f 0xffc0678a9481a3) (w 0x8ec5de40cf870a 0x16a0b3c2f509e2 0x1c220bbc987130a 0xf54386418f807a)) (q (w 0xffc3b941af9112 0x22401141cf8efa 0x3e2011c06500c2 0x3c05f400d801a) (w 0x3e00780f8817f 0x16a03cc07900b5 0x3d402d40f983f2 0x27604e805a81eb))) (q (q (w 0x16a05bc0b700b5 0x3a402d40ef81de 0x3a60fb80f880b7 0xd3a07cc4ef112d) (w 0x3bc12041d183ea 0x34627780d083ab 0xaba0f4c5670ac1 0x15f4228844f02ae)) (q (w 0xd44de81dc83ef 0x14941188497099a 0x1b4434f87130316 0x4c3a582b50cde) (w 0x152421f873b069a 0xbdc03c4035832a 0x17e4292897d0062 0x10ec23c818b02ce))))) (q (q (q (q (w 0x127c25e844f0e26 0xad4337869f006a 0x16440ca843f0e76 0xf844aa80f70063) (w 0x19bc36884ad095e 0x25540184035879e 0xf3c33786d107ba 0x1cec01a843d02b2)) (q (w 0x10f40ac83dd0042 0x19bc3688747006a 0x863a087490e76 0x77c323862910c9) (w 0x222a018c2b5095e 0x1dc15a86170ff6 0x1c437e40358e76 0x1c4c23d852e80ef))) (q (q (w 0x3de2d080f682b3 0x10c404384d7027e 0x1014208898d0522 0x3da0b3c5ef069a) (w 0xfdc282850709ae 0x102c5cc40f7869a 0x1c4c09386fc832b 0x226c31481670e7e)) (q (w 0x183c30b88190c26 0x1d143a5873b0042 0x2c043a083e50026 0xf441ee83e107be) (w 0x19bc368869f06ce 0x1de03b87128043 0x8439e80710e25 0x25f404440218dfa)))) (q (q (q (w 0x5dc15382f70326 0x84423874882cf 0x5de21f817683bb 0x17a432583e503b9) (w 0x1dc39e82b50cda 0xe8439f83e50e92 0x5660ac873b0dfa 0x29439f87f71115)) (q (w 0x1cec16182cd056a 0x11e41a880e9072a 0x1dc39e80210e26 0x10d439381590e8a) (w 0x77651f820a814b 0x208c01ac0350e7d 0x1d1403b873d0042 0xbc401a41df82b2))) (q (q (w 0x1d0c0ef85f90502 0x842b387cb03ba 0x5643a280770e7a 0x1b5c3a440358e4e) (w 0x1d1403b873d006a 0xd639d80a502b2 0x101444c888d0c0d 0x1dc39e80210e7e)) (q (w 0x1d2c39d81590e8a 0x57437e4021806a 0x15e2010c7270042 0xc0c3674035881e) (w 0x3a03bc42b085a 0x32007cb03025e 0x1c1a006c00f025e 0xdf4391400f894a))))))) (q (q (q (q (q (q (w 0x4be2528760814b 0x3a20acc4a50ed9 0xc9401041df859a 0xa0419980c283f3) (w 0x1394039880b0a22 0x1ce23a856b0f96 0x3a061cbaf0d2d 0x4bc34b847b0c7e)) (q (w 0x4be202892507be 0x10d427289f50319 0x192c34b835f0b3e 0x14c400981730fde) (w 0x30e061800e83fb 0x7b406181fd02b1 0x30c0ac41fd84a2 0x14c40fe8189025e))) (q (q (w 0x22061c531014a 0xe1a097c4170826 0x7f61af83d50b1a 0x1f52105c5310181) (w 0xf540b980f31536 0x7d413b8809108e 0x30c43480210cae 0x62427482a1099a)) (q (w 0x1a5c105853109ca 0x5640ae800e8187 0x3e29880c10186 0x30e23b816908e1) (w 0x2dc107844108e5 0x11040ba415990f2 0x1a5c0b9c9f50a46 0x63429880a5001e)))) (q (q (q (w 0x1074177400f8a62 0x5d62038562814b 0x20a20c4c43f0ff1 0x23c010418d88f2) (w 0x158413d80a48417 0x45c5420f8abe 0x137c24b422b8136 0x27e04f89028463)) (q (w 0xe8404f80a31669 0x2024520409f873a 0xad434d423b8c0a 0x90623c8724847b) (w 0x1be438c815d0e21 0x23ec327889b1112 0x1c8c38d871507aa 0x90e5588479031e))) (q (q (w 0x1c7a140c4790e39 0xa061408479099e 0x90e12180130482 0x1c5a144c4790df1) (w 0x1c5423c834d102a 0x1284094428b88f2 0x1d3c3b6832b0eba 0x1b8c23c871b0516)) (q (w 0x2d4c0528289007a 0x90c2b385e7003a 0x4a618984cd0482 0x1dda120c9391029) (w 0x4a2121c779099e 0x57439841298502 0x29a140c2d5099e 0xc5c140876d0482))))) (q (q (q (q (w 0x18fc00e8243099e 0x9062a582e70252 0x1e1405388ab1335 0x29e1b384cf0482) (w 0x29c18b80710e39 0x29e0c784cf05aa 0x90642389050d75 0x17a432585330e19)) (q (w 0x1c0418f81fe8487 0x29c38741ff8486 0x4d431c42438742 0x11ac16783970aca) (w 0x4a4121852e826b 0x2ac407381fe8487 0x14ac12180130ace 0x7fe0948807107e))) (q (q (w 0x2afa121c33d0bcd 0x20543bf4281814e 0xd343b48281003a 0x1d6c0ff8775031e) (w 0x6c44f24281814e 0x5a43de85230422 0x1c3a0d8c997031a 0xa04053821180e2)) (q (w 0x1be2140c0a70e4a 0x4a431f80370362 0xdd402b4289899a 0x1c5c38c871b0e46) (w 0x22fc3c2405781ce 0x39c38a80570ec2 0x148c063821480af 0x6340b481b1074e)))) (q (q (q (w 0x15c0c741b192de 0x29c02c82810026 0x4a40ff82890362 0xa0409485af099a) (w 0x1c64038870280af 0xa26038871a814f 0xa0402b801307d1 0x6bc382428b83fe)) (q (w 0x904009864f1136 0xa042d780130dfe 0x16bc39b8129031e 0x6be14080570252) (w 0xf5411dc23b1111 0x39c45f875e8483 0xa2c0d782410512 0xa0400981290b5e))) (q (q (w 0x1cdc02b8729031e 0x4a414080570b5e 0x6be45f875c80af 0x1d3c0d08773014e) (w 0x16bc009828b00ae 0x4a40c781ff0502 0x1d3c0d7877280af 0x179c09881e8814f)) (q (w 0x6860de898c8253 0x1e3402b85170eb5 0x84439241af8f0e 0xed20d7c1af0ed2) (w 0x9d400441bd8532 0x2741bf41ff84ee 0x90607485248423 0xa0658a8b0b0425)))))) (q (q (q (q (q (w 0x6ae0d585370f25 0xf2a144cb430a85 0xaea145cacb12ae 0xe9a148c01307d6) (w 0xb3411c8ae914da 0x5a4120846f15aa 0x1544b7843f0b0e 0x2d414880130e4a)) (q (w 0x1c9423c80130e4a 0x4c39280eb0026 0x263211cc0130e72 0x235a120c3b5053a) (w 0x202440642919012 0x1b141d181e28533 0x1bb4298854b0d92 0x74a0f1c2910db2))) (q (q (w 0x78e40481e30bea 0xa4640487a7031d 0xa44007843f0461 0x9ac24f884b02f6) (w 0x8c62e188090f4a 0x382148c0e71021 0x17d43bc429d809e 0x4c60c98130853f)) (q (w 0x1e320c9c3a30e1d 0x3ac39c42a5901a 0x4c15280130e4a 0xa42075c2311012) (w 0xa4607588090a62 0x202412885310355 0xf020d5c0eb0462 0x126431e83391426)))) (q (q (q (w 0x99c09c884b02f6 0x15ac41e84e10ac2 0x5ec255829e82f7 0x127c1288537079e) (w 0x3c07585c30522 0x3ae0d588091386 0x3ac3bd88090be9 0x1a1c3d0417b8026)) (q (w 0x69442541ab8d72 0x20d414e80fe834b 0x17dc07081251096 0x170c0f68369012e) (w 0x95c12885371386 0x8ac0c383d91012 0x16742db85ab0b76 0x7b412c899f0b06))) (q (q (w 0xc1400b81e30b86 0x94429b81091386 0x16f412882091012 0x20244e1800f08fe) (w 0x9642c1409783da 0x270c18281e30b56 0x26c40482510a6e 0x5c04b836900fa)) (q (w 0x82440485370212 0x5e2de81ed04a2 0x38402781250349 0x7b442f8187010a) (w 0x16ec2c185b70b86 0xc140f180190b3a 0x270c0d482510a6e 0x17dc1d780171012))))) (q (q (q (q (w 0x20d40a381030896 0x170c0f6826b1096 0x270c1288537002e 0x3ac3c840179012) (w 0x1ce200bc17b002e 0x221c3bf823902ce 0x6bc23c834d087e 0x1da439283e50f1a)) (q (w 0x211a00cc7750eb6 0x192c00c879303c2 0x1c3c1d083550c0e 0x66392896f0326) (w 0x2b9c202809f0db9 0x2b9a03ec6f50642 0x3a2042c3df0bba 0xb0c36a403f807e))) (q (q (w 0x1b940b4843f08e6 0x1b24034806f099e 0x1754452806d099a 0x101421886070c12) (w 0xffc20281d280d3 0x16e02d804880db 0x1bb436480710d89 0x1b642558084812f)) (q (w 0x1bb40ad86e9012e 0x16bc37840858dea 0x1bb423c86f5010a 0x1a436e40858d92) (w 0x1bc36286cd0742 0x25bc374808500d6 0x1a637683e50d92 0x1bc036862f1049)))) (q (q (q (w 0xe84362406b80d6 0x1b24376896f0dda 0x8c448986d080db 0x1f4035860504ce) (w 0x21403486f10a96 0x1b344b7806d0dba 0x2e2034c6ed0d92 0xe8437d406b83ea)) (q (w 0x10fc27780a5026a 0x11ac121812880db 0x1c341ff81fc80df 0x1bc00987030e0a) (w 0x11ac161818b00da 0x11e4277843f031a 0x1d9c0af81a080fb 0x2160738773039e))) (q (q (w 0x181c44c8a410ea1 0xe1c2f885f31012 0xad41ff8750812f 0x17a43258830813f) (w 0x4c04b809f1116 0x10fc277846b0586 0x1d3204bc54b00b2 0x4c04b875f0476)) (q (w 0x11ac1618085014e 0x4c073843f09de 0x1c4037854b00b2 0x62c21f818d00da) (w 0x11e4277815b031e 0xa343b9405980fa 0x1de41f2877a80db 0x394176804880df)))))))) (q (q (q (q (q (q (w 0x1f60cc819101de 0x292042c3d10eb9 0x25bc34c409796aa 0x27c1d08694813f) (w 0x188c42f84dc813f 0x41412c859704aa 0x181c32c834910d2 0xe3c2f885f31012)) (q (w 0x9c32f8029080a 0xf9435e804d0096 0x1a404f86ab0d6a 0x12c0ad86c08097) (w 0x941c4404b8d6a 0x4c357835f07fe 0x27c35580270052 0x10142d640258096))) (q (q (w 0x1b0402580270052 0x1a8c04f86ab004a 0x1a441540258d72 0x1a42ca4027804a) (w 0x12e03485968053 0xea026c0690b31 0x1a42ce403b80d2 0x29e0348582813f)) (q (w 0x14e012806900a5 0x39603480250b41 0x3ae01280690f3d 0x160207fc0250aed) (w 0x940024103804a 0x1a40128270800b 0x4260348954820b 0x23a2092c025129d)))) (q (q (q (w 0x1a415b4129804a 0x942d24135804a 0x9403485b482cf 0x9403489c882f7) (w 0x940348922830f 0x1a401288608317 0x64e03481b4831b 0x21e0348025010d)) (q (w 0x66601280691369 0xe01280690005 0x696012806903b5 0x6a6034802503ed) (w 0x3de012806901ed 0x6be034802507f5 0x96012806900ed 0xa2034c0690355))) (q (q (w 0x3fc014407781ca 0x40e08185b68357 0xee40b383d70099 0x4c3bd41b58776) (w 0x73e3b88aff07fe 0x26fc1758a4710a9 0x28dc0ce897d0706 0x1e0a0e9c01100c2)) (q (w 0x2cbc0ea405f80be 0x71c09c80f3048a 0x1a743df869d00c6 0x76e13b87d4838f) (w 0x3cc030873503ea 0x26fa0f0c1c70022 0x28dc0c88af50376 0x2edc17b844512fa))))) (q (q (q (q (w 0x7860f081bb838e 0x4be097816b1339 0xe8c29688390ae1 0x11d40ec40bf817e) (w 0x4c00c86ad12de 0x211c32287f300ea 0x15c23a868483b3 0x4ec13382bf099a)) (q (w 0x3c0ec83a3028a 0xaa43fc80bf0e6e 0xf340b583cf07da 0x640e38011078e) (w 0x6ec0f0812f0026 0x1b4a05fc06101e6 0x23041c181d30086 0x6ec0e38063077a))) (q (q (w 0x5c423a87fe8087 0x4be05a86ad0a9a 0xf3c42386450fe6 0xe8c386804312fa) (w 0x78453b83fd0032 0x4e43ea85230026 0x6ec0798061017e 0x62021c1c70022)) (q (w 0x2ea2097c013025e 0xa2c1bd413b879e 0x4bc32b88090276 0x29dc3ea85230086) (w 0x78405f83fd0272 0x71c00880f300c2 0x29dc39a40438376 0x10c1f5801d078e)))) (q (q (q (w 0x6ec0e3801101e6 0x7d40ed80088023 0x17e02b805e8087 0x1dea05fc27f043d) (w 0x4be1fe84011102 0x22d2067c0cf0edd 0x11c0e4413b89de 0x5ae13481ae828b)) (q (w 0x6ee1fe83c9123d 0x6be0c0817d035d 0x19603280610111 0x22645981311371) (w 0xc5453c891f0b11 0x1d4415a80bb0ace 0x1cba0e3c70500de 0x1c1415a8a7902ba))) (q (q (w 0x1df4423864b0bd2 0x1c120e3c751038e 0x71c3af81c980e2 0x12ac2a1877c838f) (w 0x39c0e341d3893e 0x20fc38241d98392 0xf8c161815483b7 0x1d7c1a8806b0f52)) (q (w 0x1cbc21f84790392 0x1dac48f88570eee 0x1d7c0ec806f056a 0x11e40ed80190392) (w 0x76e3cc809082ab 0x74c3bb80571345 0xf3c0aa856700b2 0xf940e4875f038e)))))) (q (q (q (q (q (w 0x1c6c3a881d900de 0x55608881d080df 0x46a0e3c26b1431 0x23941f58a4701f6) (w 0xfd425f40fb87e6 0xff400a872c8237 0x726009806f07fe 0x21f4255897102a1)) (q (w 0xff4067874f069a 0x4c03783d507fe 0x1c62067c1c90042 0x1bc1ff80cf08f6) (w 0x11e438c40cf8026 0x33e0678019080a 0xffc00c801300dd 0x33c2954151880a))) (q (q (w 0x7260a88718819f 0xf343cd832f00cd 0x19c3778a4e80cf 0x11ec31f8165006e) (w 0x1540fa801107fa 0x4c2b880750392 0x4415080cf0a62 0x33c298857100aa)) (q (w 0xaac05a40678026 0x4c06785310ae2 0x64033820a816b 0x19e03a80b50026) (w 0x31c0d88559042d 0x25bc3dd80370746 0x11e42b58a4b02d2 0x19c48f8075006f)))) (q (q (q (w 0x19e0e483fd019e 0x2d6030827d0fa9 0x1402067c0650ac9 0x145a0b2c2990c52) (w 0x1c8c02c878500ae 0x1663c587590ece 0x1640e4c0710e45 0x234c39140598e1a)) (q (w 0x70444c405980b2 0x16455241c181ce 0x7260e4870c83a3 0x7020c3c1870051) (w 0x2e3b380e70016 0x1e2a0e0c0e71321 0xaac2b8400b8016 0x1c8c00fc01f0176))) (q (q (w 0x74e39b80590392 0xd640af81ed0381 0x1d9c0e98a8b00de 0x98c04841c18392) (w 0x7d44b78a4f151a 0x1c8c39b81c10e92 0x74c005806e8123 0x2e02c81c90eb2)) (q (w 0x2e639b80b90121 0x39c0d082c303cd 0x1643c9877300da 0x74c0e4876702be) (w 0x4ac4ad40598122 0x24ec3cb893d042a 0x2c02c83a10166 0x1cdc38680b90072))))) (w 0xb3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,846779399838077369496180736030),(2,1842008533760098308),(3,136903023509662),(4,13825851550),(5,138555177173116),(6,119857237680279),(7,15704498285),(8,120410818961567),(9,2089179),(10,1153061707239088311),(11,27985420347),(12,17047691390),(14,139104932937947),(15,76776087826058820174930089),(16,16711630906),(17,1148547111958536367),(18,871542734353894472081148837892),(19,7017978670445036409790575547867140),(20,1747438439814627332),(21,4169387549606973972553),(22,70728359116476656206389307),(23,9445872508402115772602),(24,508957341132595245),(26,210015244476447),(27,77682892871235883714928809),(28,1376393),(29,1842014031989407748),(30,136905305038960),(31,589330490434385281800417427618),(32,3948026617973076181042),(33,70729761348287922366070938),(34,8781708644858771955875),(36,13691617436),(37,1769956437951479812),(38,1783467236833591300),(41,220457316237342),(42,136903896236219),(43,136905305702511),(44,138555176665212),(45,7527145383217088184475),(46,572007186294161470),(47,131957099847791),(50,14967029935),(51,136903559979103),(52,74956278805445373977673746),(53,1121525512382374057),(55,16711893082),(56,136903493230745),(57,1148554810352304311),(58,14362787935),(59,23576857594774246886965252),(60,13020446739),(62,8670884048183659585691),(66,963886874731700310),(67,500954132431615663190586426421952435683332),(68,1153061708111872226),(69,16643694661),(70,8855491115349657174101),(71,11275329595),(72,138555177123964),(73,7158138430403755819156),(75,9445881516150388089015),(77,1243039678521843730),(78,959373384130699413),(79,1823999633479925764),(81,136901479964824),(82,140202699579566),(83,1805985234970443780),(85,1153060608600088764),(86,1153060608600088763),(90,77077654918930103683768474),(91,968380584794800279),(93,17181909161),(94,4685981953163340095547),(95,140201558532279),(96,138555110015085),(97,1085498365369049257),(98,990909029164458135),(101,1085495066834026654),(103,1148548761226035375),(104,1148547111153352890),(114,213860246470686),(116,13020618931),(117,215509513912350),(119,873801142920011931),(120,117661570261191),(122,986394983572717723),(123,7464241205068825641104891594375172),(124,140203572158666),(125,76472712510875411835805852),(127,1751936541212688388),(129,1274554980711415812),(130,314460346836157933512206548996),(131,1585329197550215197),(132,1769965786551910404),(133,126940605530679197676290068),(134,131955623100497),(135,1477290086768484425),(138,9408686257138100986029),(139,4612194984565217648713),(141,1139543212782493909),(144,4650170895791776491981330816805321859846594564),(146,1751946989861617668),(147,1121516718168285337),(148,1769961388371099652),(150,14966595740),(151,9335169511116166389855),(152,127558517252287),(154,382843903960907794),(155,122608902586519),(157,77077691879976644700913826),(161,10805821596),(162,138553297944749),(164,990910129816936596),(166,119858982281311),(168,16710885463),(169,140200283398307),(170,8670820997789681836189),(172,8781618561870101667991),(173,17114800369),(174,136903627563161),(178,6198669020849620484155),(179,1787979085415464964),(181,2170443155347562347837641692774404),(184,819750800968704162),(185,132507124555945),(186,9445881505703886545070),(187,15772172471),(189,562164749229097570219685738814962668101636),(195,314470321617926425320769159172),(196,15772115127),(197,225328059175747842285173432324),(198,841827035144198526891075059716),(199,16712073328),(201,351306061715791890),(202,193522569969695),(204,25692219515670119061798916),(205,1711499812279394396),(207,139650460467263),(209,102266125508775),(210,8458710629299623772347559611744277),(211,1148521271623344298),(212,118790096345330748506652676),(213,22972025741072761161400324),(215,264946674236744958718098243588),(216,616566683894991386511515508905),(218,7017946483096730252800011519868932),(220,115466435870718983905443873),(221,9371936899023775154271),(222,57491017592008828076606036090390986756),(226,210015244501039),(227,4685914397519326437426),(229,572008835897229371),(231,16644751455),(232,1135044007778648188),(234,8633950029289935356063),(237,136901479964808),(238,140754603040954),(239,118210856149171),(242,508956791511097417),(244,1148557009912447166),(245,4686036005155095937084),(252,139654688358568),(255,113262516986039),(257,12544168821175362150437),(258,1540282755446382614),(259,193520355418141),(262,140200283398310),(263,1153061708313059515),(264,8117540287062723543193),(275,136904835063867),(281,3121499),(282,1058470170803429546),(283,9372026984762365821119),(286,1603340848153141321),(288,3858494442074848869453247842858119885798653956),(294,1896074272699867186),(304,572007186294095894),(313,210015244214303),(320,927845989125341337),(322,8892380082308417642658),(323,132506923630758),(324,1153060608600146107),(327,5),(329,1657386792527667233),(333,1544778657552711748),(336,16175194270),(341,132506923229353),(345,1067482319874113739),(350,119858982002773),(352,16040943774),(360,117661570228418),(361,41784394915849),(369,7343049350197241128486661276581930),(377,932356736383549611),(380,119860459299015),(382,1148557009912258747),(384,3925075450285259298399631540656125106509275154),(387,126941195970631135958483012),(389,9445818463006825767088),(401,1720568580225597519),(402,17047027771),(406,1044943977483411606),(408,131406606549150),(418,193528073011292),(420,1585335794620014665),(421,202317723713613),(425,8781708649256885739690),(432,1540282755445907475),(454,1711487719396319340),(456,8633760843466002939989),(466,65592121875412671133827220),(481,140754603065503),(498,16980582641),(499,1153060609002922204),(508,235302065684539),(513,1153061708514386127),(528,139652943790294),(531,1144036915529965726),(535,4685968442364458041376),(548,16913113277),(555,23891640325),(601,132506923630790),(603,132507057873052),(605,139104127639708),(607,139104396091548),(618,4685981949314378358857),(640,1657417029433278572),(651,508967238213738569),(652,1715933586744115273),(656,235302065684530),(660,1148554810352271576),(713,1663173),(719,231453774987314),(723,3514711),(724,186925366026245),(727,140204713124072),(728,3186971),(729,3219739),(732,3514715),(735,3449141),(736,3383611),(737,3416379),(740,3547451),(741,25636626463),(742,3383643),(746,3449161),(747,3481929),(749,3219787),(753,3416411),(756,3449173),(759,3383639),(761,3449175),(763,229254751731762),(768,130857655910566),(776,12765845008632473411666),(777,3449189),(778,210015244443679),(781,3416427),(783,3481963),(787,128108340142277),(790,3023201),(799,136904768659609),(804,67405768890801585246396599),(817,1085495068713476303),(819,563001636575379515),(820,1148557009375445182),(829,132506923385002),(831,9298140916629932441796),(834,130857454584003),(837,9445872496305608679618),(838,15772180658),(848,172627486793754),(850,14020606488585171869788),(857,210015244501051),(877,8781713157805590405283),(881,140754200207513),(883,16644497575),(887,117658147291287),(986,8781708649255677542556),(990,1044935730676441224),(991,1925298),(994,1148548761293119647),(995,1148557009375445199),(999,1630363545428901930),(1002,70729171052474814881349786),(1010,1121518367436087446),(1011,23891632173),(1012,229254751731771),(1017,3383679),(1018,3416405),(1020,15168135351),(1021,3514709),(1025,210015244476475),(1027,136904768676053),(1029,140754603090110),(1032,208915598639163),(1033,136355617038435),(1034,409875400551432265),(1036,3416421),(1037,1153060609002741948),(1039,194072326029406),(1040,140754602934479),(1042,210015244443710),(1043,1148521271623344282),(1049,2892117),(1057,572025879535648827),(1058,8855509136350269907053),(1059,25502392412),(1063,12765570287955625025562),(1078,186923084324937),(1079,1148557009375559900),(1080,1148557009375559868),(1084,130855172759715),(1085,51682885672989),(1092,12987016785233059700809),(1093,1531274456680013892),(1098,873798943896707223),(1100,1585329197550370889),(1101,3514721),(1103,25703719004),(1104,15385354707098933878834),(1105,1720477324451766382),(1106,3481969),(1107,572019282264440905),(1110,140204713058526),(1112,1477242805889343558),(1118,4612172461069388365874),(1120,128656686538949),(1127,103916332523676),(1130,1531274456948449353),(1134,1153061708514156719),(1137,13758865594),(1138,139103053717676),(1139,1076488965346123938),(1148,4686036004055584063548),(1149,208915598770267),(1155,7748737179928536990979777603788882),(1161,104466155495593),(1166,136354072600669),(1167,139652608213087),(1168,1540282755714834454),(1170,572025878461775931),(1172,228706942173243),(1181,968378385771675801),(1183,1387155418434011165),(1187,16644915299),(1188,1585359435395219548),(1189,28253503523),(1190,8191322743263447990422),(1195,128657827389637),(1196,1153060608599883932),(1200,1540300897388240918),(1202,227056332455986),(1204,1477228511835529224),(1205,1121518367233720404),(1207,16711876777),(1211,1270064574820999191),(1212,209465488687166),(1213,14362960071),(1216,12765570287405265018909),(1218,15772082339),(1222,1540282755446382662),(1226,38387453497865138430525490),(1230,1121518367436087494),(1234,855786745484386458),(1237,1720475121737195579),(1240,120960977592474),(1245,25502392405),(1248,129758144192687),(1254,140754603065439),(1255,12618144951404268740681),(1261,1148550411298611366),(1263,1711436583985127484),(1264,1148548761762881719),(1267,8191322751511396016295),(1271,1540300897656692758),(1272,9408807852129016660127),(1276,140203504746662),(1278,11585672273255928922138),(1280,1720444884026613847),(1289,1121517267924459716),(1292,4685914397519326462002),(1293,15906660549),(1295,15235383493),(1305,9335124487216131555484),(1308,9335137999664885350570),(1312,208915598811227),(1315,139101912670395),(1317,140202632208559),(1319,100617260703894),(1320,1148549311048900759),(1325,968383332969889950),(1326,9408915956112595148959),(1329,9445818463005819003055),(1330,1071980970558120102),(1332,1148540514955878575),(1334,855784545655709849),(1335,1148518521434792089),(1339,8634080632029593223327),(1343,117659959255191),(1357,1532067),(1361,15973531811),(1366,122608030015637),(1368,138554573144173),(1373,122610110750914),(1376,756692708597350548),(1383,8670969634170376544442),(1399,1017932277471527099),(1400,75263712913305982071062686),(1409,106663500800151),(1416,113811936993429),(1417,186922681647133),(1418,104465887019183),(1419,139650460467368),(1420,17047175336),(1433,117661972742227),(1462,1076488967493869762),(1478,193520221216799),(1493,1121528812796297385),(1503,127558517121227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cdc02c81f503a1 0x164155800a80b3 0x64a005c0910e6e 0x7144f783b700fe) (w 0x1fcc2f785cd006a 0x1661ac888b0bca 0xf6c1b68101076d 0x195c2f186590bd2)) (q (w 0xdb415881a480db 0x17cc3fa86591116 0x5f40d5407f8be2 0xba048c2e105b6) (w 0x49c19240b983ba 0x49e44f854c81cf 0x10b2095c3df113d 0x17a4302864b0372))) (q (q (w 0x100439488d50fea 0x57e095801907be 0x70c07085b301d5 0x92c11182210202) (w 0xdac1b9851f06ba 0xad419188a304e6 0x1540cf80210256 0x170432585e906ce)) (q (w 0x211c327889b0c8a 0xf7c00c815f00de 0x15c093412b8e52 0x57e46a8728824f) (w 0x40603d810101bd 0xbfc0f8896505c9 0x3f41b880df052e 0x16cc2ed80490202)))) (q (q (q (w 0x35422480eb134a 0xedc48382670652 0x15440e28035076a 0x7ac2f487f30b9a) (w 0x211c12a864b0c8a 0x10041ac83df0a62 0x8400f8324806b 0x4ac1b3853100aa)) (q (w 0x840fa8034803f 0x7c0378401124a 0x7e09583df0032 0xf201ac15d0145) (w 0xf7c2b589df0a32 0x12600f801300de 0x406215834d0dfd 0xf7c327889b00ce))) (q (q (w 0x11d41d385288257 0xd9c00f812b031e 0x14cc24f80728257 0x1bc520818e80e7) (w 0x7c09580730026 0x5641cd407387be 0xe6a095c0bf059e 0x2452e89f103be)) (q (w 0x56627c84fb14a2 0x4ae0ac812b0ac9 0x2920acc01f00e6 0x1cc0ac817d94d2) (w 0x159400f4073803e 0x19c1ef894882b3 0x7c2b5803d02ba 0x66c327889b00e6))))) (q (q (q (q (w 0x5741ef856b006e 0x208400f89e100e6 0xde00f8159017e 0x9540b480490e29) (w 0x2fc0048a6f0ac6 0x7c525803709f2 0xde039815d00ce 0xcc4295846114dd)) (q (w 0x1584024c15d0aae 0x56600f8073006e 0x1d4c251824102f5 0xedc44c807b0e9e) (w 0x173444d85a906da 0x191432785e90be6 0xf7c02b86a50c96 0x19c009806f06b2))) (q (q (w 0x57400f856b007a 0xe9203dc02100e6 0x4f406980d1026e 0xed4216809505b2) (w 0x17a42e6889b06da 0xd6432586450c9e 0x66c01c836700ca 0x4c03783df00f6)) (q (w 0x5642b5815d00ce 0x1ee0398037003e 0x10b404a813d01a5 0x193c2f4889b06da) (w 0x2114293838d0c96 0xce444a86850882 0xa04109816d067a 0xe403d81f5041a)))) (q (q (q (w 0x4c037835907be 0x15ac01b804900ce 0x5741b3801f02b2 0x11e40d8403980e6) (w 0x1240ae83670072 0x5642b58073006e 0xb401e4039803e 0x774007815b0176)) (q (w 0xe413c855b0042 0x3e00f8073006e 0x26ec32585e902bd 0x3c009806f07be) (w 0x2940ba400f803e 0x3c200fc8dd0806 0x7c406f402d977e 0x30c19e80be806f))) (q (q (w 0xe645684e51016 0xce424c822d0a89 0x2427584b50f8e 0x1f1a024c27d04f6) (w 0x1cd405f80738616 0x202c47281b30236 0x4c02a8b1680f7 0x25440a872e812b)) (q (w 0x65407b40958e5a 0xf741f088a51136 0x13540e5865b0cba 0x1d43968b331356) (w 0x1ce4395834d0cd6 0x1ccc02a872701ce 0x1ca439b856707ca 0x57a03ac72b001e)))))) (q (q (q (q (q (w 0xaf40a6842b1066 0x1ca41a680750e5e 0x159c39c83e50e66 0x1d6395800f0e6e) (w 0xf94399834d0129 0x2ec395800f0e6e 0x1d429683a10e52 0xe8c4b7871080eb)) (q (w 0x22203ac6fb00ea 0x1d439a4089887e 0x19a43e380be812b 0xba4179805a817f) (w 0x65c0c8807d0012 0x4e41a0800880b7 0x15a4405407d83ae 0x2d609980b48187))) (q (q (w 0x2a8c0a783530089 0x11627784470f7e 0x3ea037c06f0ef5 0x65c05240d387ea) (w 0x1582073c1a713c2 0x12627085690092 0x75405b894d0431 0x1fe43df84430882)) (q (w 0x111c36d40f183ea 0xb8416d81aa81f7 0x4ce00c87908237 0x82209bc0210e8d) (w 0xac4090409b8136 0x222c46a83b7076a 0x17a42f985e307a2 0xa3c32c865700da)))) (q (q (q (w 0xd6448f808d1402 0xf9402b821b00de 0xe42036c00f0016 0x5743fc8709086a) (w 0x3c00583e500da 0x64130875d00db 0x293c10682670152 0x1ac01a81691226)) (q (w 0x1ae02a806f03ea 0xbf400c806d0e2d 0x2360c4806b00aa 0x1d74042802b0e9d) (w 0x159c00a402b8ede 0x1b60368018802b 0x158400a80b50661 0x2a6c036856704f2))) (q (q (w 0x624046805503ea 0x18c030804280ab 0x1ac02a871680c3 0x3c035871680ab) (w 0x49a02ac0550016 0x1bc0c483d50802 0x28c37c406b8032 0x15403584750c7e)) (q (w 0x1b61a1800880d7 0x109a042c5b10051 0x2dc3f2839914ee 0x14942208189073a) (w 0x23602a81f51536 0x225404e83a30199 0x35403081430df2 0x280432b85e3076e))))) (q (q (q (q (w 0x1bc00c871906be 0x7d454d85250882 0x247c1f2818900ae 0x1541fa83cf011a) (w 0x28a030c06b0016 0xe8c108406b80e2 0x110403580610df2 0x2a6c02a81f50a4a)) (q (w 0x84a038c15300c3 0x23603081f504f2 0x26943ea88e7019d 0xa8c06240a3848a) (w 0x28e0518b030dde 0x28c05b82a31425 0x7d40388525011a 0x1efc030827900aa))) (q (q (w 0x474132408d83ea 0x7343df819c8147 0x209c089800d0432 0x28c13c81f5034e) (w 0x1c40468061028a 0x96c08a8006801b 0x23940568341016a 0x342b381e9002a)) (q (w 0x1540fa808d00e2 0x1f52006c06104f2 0x211a00ac1f5162a 0x1c4d883cf12f2) (w 0x3d400a826704ea 0x6400884430882 0x7d402a85250026 0x3400e800b00ce)))) (q (q (q (w 0x267413a8648800f 0x154006801115e2 0x201c3138a1308b6 0x3402a8525000e) (w 0x1a340bb400783ea 0x1e03a81f5000e 0x19fc18d830d0929 0xbfc180400d86f6)) (q (w 0xacc11a4011852e 0x5621f81971382 0x1c5200ec00703f1 0x6bc244405583ca) (w 0x128438340618916 0x18b408040718a02 0xf4c1dc407180e2 0x4c037408d836a))) (q (q (w 0x2a600b89288147 0x2eac03380070042 0x1ac00c83e50016 0x20941fe896a816b) (w 0x5c13586570d66 0x3c0038021016a 0xc9400c83e50016 0x5e0ad80070042)) (q (w 0x63c03383d500e1 0x15c009806f0016 0x1c40c74067802e 0x19a038c01700ae) (w 0x22631f80890b5e 0x114235802d0275 0x10fc01184ef0f7e 0x159c0338013000e))))))) (q (q (q (q (q (q (w 0x592033c63f0112 0x84005818f1562 0x15e00b8057000e 0xf3c38c815100e1) (w 0x1c02b85670172 0x164c0064057802e 0x77409d85670a4e 0x8c27787bf008a)) (q (w 0x4c0038057087e 0x222438a400d80ce 0x66c38c864f1136 0xf42b3800b07aa) (w 0x1bc00b800d0dc6 0x3600e80070026 0x1bc2b386670015 0x11600380210026))) (q (q (w 0xcb2006c06b0019 0x79437f405788f2 0x4c037871f0e32 0xe9c4b78017003a) (w 0x15438c4067801a 0x4c03785670176 0x5c01e800f0016 0x247c02e802a8017)) (q (w 0x4c411b8acf00de 0x119419f82d104ce 0x31c02b82170586 0x5a44b781b103b6) (w 0x2c00c801d08f2 0x3400b800700ce 0xd2c4b480f68017 0x76c08381950066)))) (q (q (q (w 0x13342ea88a51136 0x6c432c865b0cba 0x6404782270d66 0x1d8c08680070042) (w 0x5443a68677002e 0x1e006800b0eba 0x1c02280bb0e2d 0x1d740a88017021a)) (q (w 0x4aa003c00d0016 0xd437c400b82fa 0x1e03a800702ba 0x36408d400d8e16) (w 0x1a1c3a3878301ba 0x16c24a400f800e 0x7c408d4017892e 0x1e3c48e83b48033))) (q (q (w 0x1bc3b8835f039e 0x28e200ec0070026 0x1cc51984450d16 0x47412f81b3035a) (w 0x12d402484e10026 0x12d4438856907ce 0x73c008844e8043 0x3f423f80070ee2)) (q (w 0x192c309821b096e 0x20c00e864f1136 0x19142e681cf076e 0x247445e806f11f6) (w 0x843c7849f0026 0x5540524011800e 0x1cd4015c9e101ce 0x1c25b84e10022))))) (q (q (q (q (w 0x1dc401580948023 0x1c009806f06be 0x5433180088057 0x1f1400f850d002b) (w 0x4c0158011086a 0xc0200fc4e1096e 0xedc3ab83610692 0x7c3b881cf003a)) (q (w 0x226c01580110872 0x191432785f30b9a 0x1e3c47d891d0c96 0x1384009806f08fe) (w 0x12dc07e849f0042 0x52008c0070436 0x68c33d4015887e 0x77428682b3050e))) (q (q (w 0x4600984b90022 0x1c21f89db0e41 0x2944f38564803f 0x7411988108057) (w 0x4c3c78747123a 0x11dc0b8802b000e 0x52c02382f90966 0x4c00f81a3039a)) (q (w 0x138421f84970042 0x7e00880f905b2 0x37a015c02d08d5 0x8cc29b402d810a) (w 0x91c3c7891d003a 0x11dc4fc8171104e 0x84009802b12f6 0x5c4e080f905b2)))) (q (q (q (w 0x138400f80fb087e 0x27e200bc0070022 0x296c00a89e1050a 0x270400b87c5014a) (w 0x1384009801f01f6 0x1c39040118022 0x56003878e8027 0xd8429085b9076d)) (q (w 0x5e490835f0102 0x1d9200ec1c50325 0x1c3b8401f800e 0xae00383a88043) (w 0x1e22019c0070ead 0x1c3c14035800e 0x1160038572807b 0x1b9a023c0071025))) (q (q (w 0x1c4fe4049800e 0x15e00380c080ab 0x251a02dc0070115 0x1c0344067800e) (w 0x1ae003812e80d3 0x1ea038c007039d 0x2dc10c4007800e 0x148c221816f0882)) (q (w 0x1d61e6806e80e7 0xb34532807d0735 0x293c10b852301d2 0xf14037407b82d2) (w 0x1ee059807a80fb 0x662040c1fb01a5 0x115c0d4401b8036 0x1fe1af807e8107)))))) (q (q (q (q (q (w 0x1ba02cc40d00b1 0x104c037408585ee 0x22e1f7806e8113 0x1ba047c3eb00dd) (w 0x3b403740a581e6 0x2d61f8806e8167 0x1ba05cc0f500dd 0xf2c03740bb878e)) (q (w 0x3061d5842080df 0x1fa01cc5690071 0x25c05f407f881a 0x128401a40978ad2) (w 0x7cc0c540bf807a 0x3162f185f7109e 0x178c06282e10769 0x144423b8012818b))) (q (q (w 0x19409c80090666 0x15a445680c309ca 0x4dc0f9800e80cb 0x30e27280be801f) (w 0x19624f838500c9 0x31453186050689 0x15841e181370506 0x1940108097041e)) (q (w 0x129c21b828f093e 0xf441ac85690952 0x30c2b489cd0146 0x19601e8057017e) (w 0x7c40d800710dd 0x15c24f856900ca 0xd8c0c54007817e 0x88435080270306)))) (q (q (q (w 0x9e0f685c30bc6 0x9c032c6571005 0x19409b402784d6 0xebc4ca40978266) (w 0x170c11086a10906 0xa3c0f68027012e 0x9ac25484a7086e 0x3aa013c133026e)) (q (w 0x36403b409781b6 0x136c24083b901b6 0xecc11440c389b2 0x3c4ca40c58a3e) (w 0x147c114400f876e 0x12c07580db0776 0x120c24080c307ae 0x170c20084d909b6))) (q (q (w 0x87401340c38bc6 0x10dc2468183011a 0x30c30d85e30436 0xa3c01e84a70952) (w 0x1c099826b0802 0x15241238224804f 0x31400783cf0762 0x178c0618027090e)) (q (w 0x10dc147849f0b86 0x15c01e84a9094e 0x4cc135821b0802 0x1c0998065000e) (w 0x2540b98012801f 0x19626680bf004f 0x47c061c2a1004d 0xa3c1eb804b01d6))))) (q (q (q (q (w 0x31440f8024818b 0x2fc25484a7051e 0x1c0998401007a 0x50409f8076804b) (w 0x96032802480ef 0x100421783470065 0xd940a0802c818b 0xa3c1da83b9018a)) (q (w 0x195c2f182df00a2 0xb601e84010a9a 0x40f781470135 0x91c2d585bb030a) (w 0xf5c2a480a7013e 0x186c246802d079e 0x153432c86570b7e 0xa3c24f802505be))) (q (q (w 0xf425484a7086e 0x3c00381330802 0x167a000c06500ae 0x5fc0b3808d006e) (w 0x167a012c04f091a 0x941d6894b0032 0x1342db83d7086e 0xf414783d7014e)) (q (w 0x195c30d85e30cb2 0x4cc200826d0aa6 0x9603180c28033 0x5841af86110085) (w 0x24ec10b80130042 0x4dc0fa81ff015e 0x25400681bf0012 0x154c32b85e30032)))) (q (q (q (w 0x94099840104da 0x129c00780650002 0xf400380bf0952 0x22405c80428003) (w 0x3c422180730882 0x110c57740098ff2 0x5241bd82b9013a 0x272007c08f073e)) (q (w 0x25200cc4430882 0x32a012c0190ff2 0x29fc560847702c6 0x29405c82a110f2) (w 0x1f4037812d1576 0xe0c1bf85930572 0x974006800f004a 0x3e0478549148e))) (q (q (w 0x154432b85c300a9 0x354035813704d6 0xe0c2c9808f00de 0x4cc0478549048e) (w 0x230458880ba804b 0x2ab4037402d92ae 0x11dc3de403780fa 0x3244678325012a)) (q (w 0xdec08c8137001a 0x15240128037005a 0x40078025811e 0x7c00380bf093e) (w 0x1724114400180ae 0x24fc226818c8087 0xa42f485bf07c2 0x26542aa81250cb2)))))))) (q (q (q (q (q (q (w 0x113449f404d851e 0x2642f485bf06e2 0x18e03d801280a3 0x10dc0264065801a) (w 0x120c09984a9094e 0x136099826b0306 0x1f3c58983270209 0xfe44ca861d0ff6)) (q (w 0x841ab80410b3e 0x1940998437051e 0x13404a84a9094e 0x3ac09182288083) (w 0x2c4c102804b020a 0xfe42e287fb0b4e 0x19401083570b3e 0x13402084d909b6))) (q (q (w 0x12a42538437051e 0x40f680950266 0x24fa020c03d000e 0x3ac034804b02ae) (w 0xb6403a404d851e 0x196114848d01aa 0x22c14a8b6d004d 0x35c05d807500d2)) (q (w 0x12c127805501aa 0xa3c0c0818301d6 0x61a034c21b007a 0x1a41108065049e) (w 0xf414785c50c3a 0x9341ae804c80cb 0x16fc21b84db0b3e 0x24fc0ab8128809b)))) (q (q (q (w 0x16fc084804b00a2 0x187c2f082e28097 0x8840ab85c7000a 0xd7421b824f127e) (w 0x10c310400586b6 0x17842db82e301c2 0xd6c002803b014e 0x6042cf843706ba)) (q (w 0x16fc026804b01d6 0x102c204826b00ca 0x7b402083fd0802 0x12a42538437051e) (w 0x1c09980bf00ae 0x252002c001007a 0x9a01dc00d00c6 0x10e2a78041899a))) (q (q (w 0x185410381870a99 0xd5c2cf86070cb2 0xa3c01d802100e2 0x4cc25484a7086e) (w 0x12e000803d000e 0x3fc0c282dd0f9d 0x2c4c04f80290b76 0x196432b85e90c36)) (q (w 0x13626c84090a9a 0x18140718401040d 0x94c3fa85e90216 0x16dc0848b130132) (w 0x39402980eb0052 0x9bc136804d00ee 0x147c14781ef03e2 0xdba014c133007a))))) (q (q (q (q (w 0x8041b683e10036 0x7c402186590bd2 0x12a4253802903de 0xf40038133017e) (w 0x12c28f80050002 0x1c400e838a8003 0x45a002c51f0042 0x54019803500e2)) (q (w 0x10d40238496800f 0x1224048848a8037 0x7623f8001051e 0xa601b802d06f5) (w 0xb603789570175 0xe0a014c02906fd 0x287c24d4043805a 0x164c03740478b26))) (q (q (w 0x12e08c81110706 0x71a00cc0190ff1 0x8409b806703da 0x1c4453404d8266) (w 0x1460198035007a 0xd409b80710179 0x2b402840538066 0x21a028c0450266)) (q (w 0x72c452889b07a6 0xd3402e865b0cba 0x8409b826b0d66 0x6ec1478033006a) (w 0x46408883830b26 0x127c25d80fd0096 0x4cc01780ab0a86 0x14a017c051008a)))) (q (q (q (w 0x4cc028802f079e 0xdec050802a805f 0xb6059802d0706 0x8640b7846700d9) (w 0x1fe422181d5112a 0x12fc007405183ea 0x32007c02f005a 0xa8402840198032)) (q (w 0x1524049822f01de 0x287c50d88950622 0xdfc1c1802b0b26 0x1fe422084430032) (w 0x3c060809503ea 0x62404a400f805e 0x12007c00f005b 0x181432b89cf171a))) (q (q (w 0x17f42f185f30b3e 0x225404980d5076e 0x1e400c83810056 0x7d43fc8441143e) (w 0x19c038835f012a 0x23c1e780330042 0x4cc007808107e6 0x3540214005805a)) (q (w 0x170c25f80550142 0x9ac3598657004a 0xac09b80710492 0x23c002802f0052) (w 0x14240bc8b18801f 0x32404e84470f6a 0xdec01b802b010a 0x6b40db80470706)))))) (q (q (q (q (q (w 0x238c025825f119e 0xbc1f384b50a92 0x4ca00cc08f000a 0x132007c019001e) (w 0x6a00cc00f000a 0x1acc50c86571142 0x1c40f6824904d6 0x6425a8021026e)) (q (w 0x4cc0078005005e 0x2dc52d839a800b 0x3c4220827504ee 0x3e3fc84430ff2) (w 0x664c2803f0a49 0x1200dc07b0019 0x12410640058076 0xa60028025812a))) (q (q (w 0x20c26880970775 0x4147801d0236 0x5ac046401d807a 0xa3c00e80dd0d42) (w 0x18200ec03d1302 0x27e2015c04f09a6 0x13bc21f80230032 0x7200cc1690016)) (q (w 0x1f9c4c0802b02ae 0x170c2f1861b08a2 0xf4000828f1032 0x18a41498430803b) (w 0x4033801d0c0a 0xcc00c801d869a 0x1c401c835f006a 0x25400580130042)))) (q (q (q (w 0x1401481370146 0x17dc1018454800b 0xca00cc8190fea 0xf4099805f0a2e) (w 0x8e01a8005003e 0x2d40458a4712b1 0xad402c40298512 0xf44010807f0006)) (q (w 0xa6c4c64003803e 0x1ec161802100e2 0x124006834d0c02 0x254019805b0026) (w 0x8c266802b806a 0x4da016c005003e 0x8c022826b0052 0x4cc2a781330802))) (q (q (w 0x22c0374029805a 0x8fc1228a470922 0x4cc014854c805f 0xac0114029805a) (w 0xca015c005003e 0xb6058839b021e 0x3401682c10055 0x7c01a83fd00e2)) (q (w 0x19642ea8023000a 0x7d4017402d8052 0xb0427880a503fe 0x25dc21c8102805f) (w 0x4dc35087e906c2 0x170c1478095005e 0xbc09b403786ae 0xac01b809504d6))))) (q (q (q (q (w 0x81c1ab89611296 0x7c01181330042 0x19642f98657000a 0xb4014865d1136) (w 0x21b401940238076 0x17a4002801f0046 0x22011c0290cb2 0x8f4019402984ce)) (q (w 0xb601d80708057 0x640f8813508a1 0x8443d88190bee 0x195c020854c8033) (w 0x1400f80230032 0x206401540198266 0xa409b402b803e 0xac32b86b30aa2))) (q (q (w 0x40998019012a 0xb4033803d000a 0x6e00d83248033 0x3c04481ff0011) (w 0x8404a801b026e 0x1400f801906ae 0x71426c80028013 0xe20085cb0a9a)) (q (w 0x252c2f1886d0379 0xc32c86570bd2 0x8403f898d002e 0x1004147800d00c6) (w 0x2541e883590266 0xf40338005003e 0xaac00940038012 0xe0118003012a)))) (q (q (q (w 0x34425682d9060d 0xb5c21982c305a6 0x17a42eb86051162 0xd3401885eb0fea) (w 0xf44019805b10da 0x7400880350146 0xe403880350066 0x25400981370016)) (q (w 0x1400f8359004a 0x54001c0030146 0xe0018006800b 0x29b413b8843026d) (w 0x12400680010266 0x133426f84e50542 0x604a8005004e 0x1ec09980710151))) (q (q (w 0x140098095001a 0xd42558002800f 0x254006807b000a 0x400380a30026) (w 0x1c447c4003826e 0x244c09982670956 0x3403d8003004a 0x95401a80950026)) (w 0x1000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h100 h105 h114 h115 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u27 := (R u32 (R u28 (R u26 Z1376 26) 28) 32)
  have u20 := (R u32 (R u28 (R u26 Z1386 26) 28) 32)
  have u12 := (R u32 (R u28 (R u26 Z1387 26) 28) 32)
  have u60 := (R u32 (R u28 (R u26 Z1388 26) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u28 (R u26 Z1272 26) 28),(R u48 Z2385 48),Z3756⟩,⟨(R u1 Z382 1),Z1579,Z2703,Z3930⟩,⟨(R u6 Z638 6),(R u6 Z1915 6),(R (R Z2880 u52 52) u64 64),(R Z4021 u12 12)⟩,⟨Z1019,(R (R Z2167 u105 105) u122 122),Z3323,Z4158⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1450 u61 61),(R Z2429 u112 112),Z3809⟩,⟨Z460,(R u65 Z1673 65),(R u50 Z2754 50),Z3952⟩,⟨(R u7 Z691 7),(R u7 Z1965 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4045 u20 20) u60 60)⟩,⟨Z1057,Z2259,Z3382,Z1057⟩⟩,⟨⟨(R u70 Z273 70),(R Z1478 u125 125),(R u121 (R u115 Z2528 115) 121),Z3866⟩,⟨Z525,(R (R Z1745 u100 100) u114 114),Z2794,Z3977⟩,⟨(R u48 (R u32 Z755 32) 48),(R u71 Z2004 71),Z3200,Z4081⟩,⟨(R u7 Z1124 7),Z2311,Z3589,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1529 u90 90) u96 96),(R u115 Z2627 115),Z3902⟩,⟨(R Z602 u5 5),Z1869,Z2834,Z3997⟩,⟨Z926,(R u57 Z2080 57),(R (R Z3259 u123 123) u125 125),Z4118⟩,⟨Z1190,(R u48 Z2342 48),Z3670,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u26 Z1294 26) u58 58),(R u48 Z2390 48),Z3761⟩,⟨(R u65 Z399 65),(R Z1584 u96 96),(R Z2721 u61 61),(R Z3934 u60 60)⟩,⟨(R u6 Z651 6),(R u70 Z1935 70),Z2890,(R Z4028 u12 12)⟩,⟨Z1032,(R Z2192 u44 44),Z3333,(R Z4162 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1454 u61 61),(R Z2433 u112 112),Z3827⟩,⟨Z474,(R u65 Z1685 65),(R u50 Z2760 50),Z3958⟩,⟨(R u71 Z714 71),(R u7 Z1974 7),(R (R Z3099 u122 122) u123 123),(R (R Z4065 u27 27) u100 100)⟩,⟨(R u6 Z1076 6),(R (R Z2274 u100 100) u112 112),Z3390,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 (R u26 Z1482 26) 32),(R u50 Z2547 50),Z3875⟩,⟨Z568,(R Z1769 u51 51),(R Z2804 u114 114),(R Z3981 u20 20)⟩,⟨(R u1 Z811 1),(R u48 Z2022 48),(R (R Z3209 u122 122) u125 125),Z4088⟩,⟨(R u71 Z1144 71),(R Z2326 u125 125),Z3596,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1537 32),(R u115 Z2639 115),(R Z3906 u20 20)⟩,⟨Z612,Z1881,(R u115 Z2839 115),Z4007⟩,⟨(R u115 Z933 115),Z2124,Z3292,Z4122⟩,⟨(R Z1214 u96 96),Z2360,Z3710,(R Z1214 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1370 u92 92) u123 123),Z2399,Z3776⟩,⟨(R u65 Z411 65),(R u32 Z1595 32),Z2742,Z3938⟩,⟨(R u70 Z667 70),(R u70 Z1944 70),Z2906,(R (R Z4033 u20 20) u27 27)⟩,⟨Z1039,Z2201,Z3352,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1459,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3831⟩,⟨Z507,(R u50 Z1701 50),(R u50 Z2770 50),Z3962⟩,⟨(R u71 Z726 71),(R u71 Z1991 71),Z3158,(R Z4072 u27 27)⟩,⟨(R u70 Z1095 70),Z2285,Z3441,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 Z296 7),(R u26 Z1488 26),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3879⟩,⟨(R Z578 u92 92),(R Z1794 u100 100),Z2809,Z3987⟩,⟨(R u65 Z837 65),(R Z2061 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4104 u100 100)⟩,⟨(R u71 Z1152 71),(R u48 Z2330 48),Z3652,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1549,(R (R u115 Z2645 115) u123 123),Z3912⟩,⟨Z619,Z1889,(R u115 Z2844 115),Z4011⟩,⟨Z945,(R Z2142 u58 58),(R (R Z3314 u96 96) u112 112),(R Z4129 u60 60)⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2365,Z3718,(R u57 (R u26 Z1226 26) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1374 u123 123),Z2422,Z3801⟩,⟨(R u26 Z440 26),(R u1 Z1653 1),(R Z2750 u125 125),(R Z3945 u20 20)⟩,⟨(R u70 Z676 70),(R u70 Z1950 70),Z2910,(R Z4038 u20 20)⟩,⟨Z1048,(R (R Z2220 u105 105) u123 123),Z3375,Z1048⟩⟩,⟨⟨(R Z190 u100 100),Z1468,(R u57 (R u50 Z2496 50) 57),Z3839⟩,⟨Z519,Z1724,Z2783,(R Z3973 u60 60)⟩,⟨(R u71 Z732 71),(R u71 Z1999 71),(R (R Z3182 u61 61) u64 64),(R Z4076 u27 27)⟩,⟨(R u70 Z1102 70),(R Z2300 u61 61),Z3454,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z303 71),(R u26 Z1499 26),(R u115 Z2621 115),Z3883⟩,⟨Z590,Z1852,Z2820,Z3993⟩,⟨(R u50 (R u26 Z863 26) 50),(R u57 Z2070 57),Z3246,(R Z4111 u100 100)⟩,⟨Z1158,Z2335,Z3658,Z1158⟩⟩,⟨⟨Z368,Z1573,(R u115 Z2682 115),Z3918⟩,⟨(R Z628 u69 69),(R Z1900 u69 69),(R u115 Z2849 115),(R (R Z4015 u12 12) u20 20)⟩,⟨(R Z1003 u92 92),Z2161,Z3318,Z4136⟩,⟨(R u121 Z1258 121),(R Z2379 u112 112),Z3733,(R u121 Z1258 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u26 Z1277 26),(R u48 Z2387 48),Z3758⟩,⟨(R u1 Z385 1),(R Z1581 u96 96),Z2704,Z3931⟩,⟨(R u6 Z642 6),(R u6 Z1921 6),(R (R Z2881 u52 52) u64 64),(R Z4022 u12 12)⟩,⟨Z1022,(R (R Z2168 u105 105) u122 122),Z3327,(R Z4159 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1451 u61 61),(R Z2430 u112 112),Z3820⟩,⟨(R Z468 u90 90),(R u65 Z1676 65),Z2755,(R Z3955 u100 100)⟩,⟨(R u7 Z697 7),(R u7 Z1967 7),(R u121 Z2943 121),(R Z4046 u20 20)⟩,⟨(R u6 Z1060 6),Z2265,Z3384,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1479 u125 125),(R u121 (R u115 Z2529 115) 121),Z3868⟩,⟨Z526,Z1746,(R Z2800 u114 114),Z3978⟩,⟨(R (R Z789 u96 96) u112 112),Z2005,(R (R Z3205 u122 122) u125 125),Z4085⟩,⟨(R u7 Z1126 7),Z2317,Z3591,(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1530 u90 90) u96 96),(R u115 Z2630 115),(R Z3903 u12 12)⟩,⟨(R Z606 u5 5),(R Z1874 u5 5),Z2835,Z3998⟩,⟨(R u115 Z928 115),(R u57 Z2081 57),(R (R Z3260 u123 123) u125 125),Z4119⟩,⟨Z1202,(R u48 Z2343 48),Z3674,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1360,(R u48 Z2392 48),Z3762⟩,⟨(R u65 Z402 65),(R Z1585 u96 96),(R Z2722 u61 61),Z3935⟩,⟨Z656,(R u70 Z1938 70),Z2894,(R (R Z4029 u12 12) u60 60)⟩,⟨Z1034,(R (R Z2193 u44 44) u59 59),Z3335,Z4163⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1455,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3828⟩,⟨(R (R Z495 u12 12) u27 27),(R Z1687 u105 105),(R u50 Z2764 50),Z3959⟩,⟨(R u71 Z720 71),(R u7 Z1977 7),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4066 u27 27)⟩,⟨(R u70 Z1086 70),Z2276,Z3417,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 Z293 7),(R u32 Z1485 32),(R u50 Z2548 50),Z3876⟩,⟨(R Z574 u92 92),(R u115 Z1784 115),(R Z2805 u114 114),(R Z3982 u20 20)⟩,⟨(R u65 Z830 65),(R u48 Z2025 48),Z3211,Z4089⟩,⟨(R u71 Z1146 71),(R (R Z2327 u105 105) u125 125),Z3613,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1538 32),(R (R u115 Z2641 115) u123 123),(R Z3909 u27 27)⟩,⟨Z613,Z1883,Z2840,Z4008⟩,⟨(R u115 Z937 115),(R (R Z2138 u44 44) u58 58),Z3295,Z4123⟩,⟨Z1216,Z2361,Z3712,Z1216⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1371 u92 92) u123 123),Z2419,Z3778⟩,⟨(R Z417 u105 105),(R u32 (R u28 Z1604 28) 32),Z2745,Z3942⟩,⟨(R u70 Z668 70),(R u70 Z1946 70),Z2907,(R Z4034 u20 20)⟩,⟨Z1041,Z2214,Z3353,Z4167⟩⟩,⟨⟨Z141,Z1460,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3833⟩,⟨Z510,(R u50 Z1705 50),(R u50 Z2771 50),Z3970⟩,⟨(R u71 Z727 71),(R u71 Z1993 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4073 u27 27)⟩,⟨(R u70 Z1097 70),Z2294,Z3443,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 (R u26 Z1493 26) 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3880⟩,⟨(R Z579 u92 92),(R (R Z1820 u44 44) u52 52),Z2810,Z3988⟩,⟨Z840,(R (R Z2062 u100 100) u112 112),(R (R Z3236 u59 59) u64 64),(R Z4108 u100 100)⟩,⟨(R u71 Z1153 71),(R u48 Z2331 48),Z3653,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1550,(R (R u115 Z2646 115) u123 123),(R Z3915 u100 100)⟩,⟨Z622,Z1890,(R u115 Z2845 115),Z4012⟩,⟨(R Z998 u92 92),(R (R Z2143 u44 44) u58 58),(R (R Z3315 u96 96) u112 112),Z4130⟩,⟨(R u57 Z1234 57),Z2372,Z3719,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1428,Z2424,Z3803⟩,⟨(R Z443 u12 12),(R u1 Z1656 1),(R Z2751 u125 125),(R Z3946 u20 20)⟩,⟨(R u70 Z677 70),(R u70 Z1951 70),Z2911,(R Z4039 u20 20)⟩,⟨(R Z1051 u69 69),(R (R Z2222 u105 105) u123 123),Z3376,(R Z1051 u69 69)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1471,(R u57 (R u50 Z2497 50) 57),Z3840⟩,⟨Z521,(R (R Z1742 u100 100) u114 114),Z2787,(R Z3974 u60 60)⟩,⟨Z735,(R u71 Z2000 71),(R (R Z3184 u58 58) u64 64),(R Z4078 u100 100)⟩,⟨(R u70 Z1103 70),(R Z2302 u61 61),Z3524,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1516,(R u115 Z2623 115),Z3884⟩,⟨Z596,Z1860,Z2821,Z3994⟩,⟨(R (R Z895 u90 90) u114 114),(R u57 Z2072 57),Z3247,(R Z4112 u100 100)⟩,⟨Z1163,Z2336,Z3663,Z1163⟩⟩,⟨⟨(R u1 Z373 1),Z1575,Z2691,Z3919⟩,⟨(R Z631 u69 69),(R Z1901 u69 69),(R u115 Z2850 115),(R (R Z4017 u12 12) u27 27)⟩,⟨Z1004,(R (R Z2164 u105 105) u122 122),Z3319,(R Z4137 u60 60)⟩,⟨(R u121 Z1260 121),(R Z2381 u112 112),Z3735,(R u121 Z1260 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 (R u26 Z1280 26) 28),(R u48 Z2388 48),Z3759⟩,⟨(R u1 Z386 1),(R Z1582 u96 96),Z2707,Z3932⟩,⟨(R u6 Z647 6),(R u6 Z1925 6),(R (R Z2884 u52 52) u64 64),(R Z4023 u12 12)⟩,⟨(R Z1025 u5 5),Z2170,Z3328,Z4160⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1452 u61 61),(R Z2431 u112 112),Z3823⟩,⟨(R Z472 u90 90),(R u65 Z1679 65),(R u50 Z2758 50),(R Z3956 u100 100)⟩,⟨(R u7 Z700 7),(R u7 Z1968 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4047 u20 20)⟩,⟨(R u6 Z1063 6),(R (R Z2270 u100 100) u112 112),Z3385,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1480 u125 125),(R u121 Z2531 121),Z3873⟩,⟨Z557,Z1748,(R Z2801 u114 114),(R Z3979 u12 12)⟩,⟨(R (R Z791 u96 96) u112 112),Z2011,(R (R Z3206 u122 122) u125 125),Z4086⟩,⟨(R u7 Z1130 7),(R (R Z2323 u105 105) u125 125),Z3593,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1533 u90 90) u96 96),(R u115 Z2632 115),(R Z3904 u12 12)⟩,⟨Z609,(R Z1875 u5 5),(R u115 Z2837 115),Z4005⟩,⟨Z929,(R u57 Z2083 57),(R (R Z3263 u123 123) u125 125),(R Z4120 u60 60)⟩,⟨(R Z1210 u96 96),(R u48 Z2345 48),Z3707,(R Z1210 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1362,Z2394,Z3763⟩,⟨(R u65 Z405 65),(R u32 Z1590 32),(R Z2726 u61 61),Z3936⟩,⟨(R u70 Z661 70),(R u70 Z1940 70),Z2896,(R Z4030 u12 12)⟩,⟨Z1035,(R (R Z2194 u44 44) u59 59),Z3337,Z4164⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1456,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3829⟩,⟨Z503,Z1693,(R u50 Z2765 50),Z3960⟩,⟨(R u71 Z721 71),(R u7 Z1978 7),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4067 u27 27)⟩,⟨(R u70 Z1091 70),Z2281,Z3424,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 Z294 7),(R u26 Z1486 26),(R u50 Z2560 50),Z3877⟩,⟨(R Z576 u92 92),(R u115 Z1786 115),Z2806,(R Z3985 u27 27)⟩,⟨(R u65 Z832 65),(R u48 Z2028 48),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4102 u100 100)⟩,⟨(R u71 Z1148 71),(R (R Z2328 u105 105) u125 125),Z3620,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1543 32),(R (R u115 Z2642 115) u123 123),(R Z3910 u27 27)⟩,⟨Z616,Z1884,Z2841,(R Z4009 u60 60)⟩,⟨(R u115 Z939 115),(R (R Z2140 u44 44) u58 58),Z3301,Z4127⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2362,Z3713,(R u57 (R u26 Z1223 26) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1372 u92 92) u123 123),Z2420,Z3780⟩,⟨Z421,Z1640,(R Z2747 u125 125),(R Z3943 u12 12)⟩,⟨(R u70 Z670 70),(R u70 Z1947 70),Z2908,(R (R Z4036 u20 20) u100 100)⟩,⟨Z1043,(R (R Z2217 u105 105) u123 123),Z3372,Z1043⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1465,Z2488,Z3835⟩,⟨Z512,(R u50 Z1707 50),Z2781,Z3971⟩,⟨(R u71 Z729 71),(R u71 Z1994 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4074 u27 27) u60 60)⟩,⟨(R u70 Z1099 70),(R Z2297 u61 61),Z3445,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z301 71),(R u32 (R u26 Z1494 26) 32),(R (R u50 Z2566 50) u58 58),Z3881⟩,⟨Z580,(R (R Z1824 u44 44) u52 52),Z2814,(R Z3991 u100 100)⟩,⟨Z845,(R (R Z2063 u100 100) u112 112),(R (R Z3237 u59 59) u61 61),(R Z4109 u100 100)⟩,⟨(R u71 Z1155 71),(R u48 Z2332 48),Z3654,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1571,(R u115 Z2678 115),(R Z3916 u100 100)⟩,⟨Z625,Z1892,Z2846,Z4013⟩,⟨(R Z1001 u92 92),Z2154,(R (R Z3316 u96 96) u112 112),Z4131⟩,⟨(R u121 Z1255 121),Z2374,Z3721,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1436,Z2425,Z3805⟩,⟨Z451,(R u1 Z1659 1),(R Z2752 u125 125),(R Z3950 u27 27)⟩,⟨(R u70 Z679 70),Z1952,(R u57 Z2926 57),(R Z4043 u20 20)⟩,⟨(R Z1053 u69 69),Z2252,Z3378,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1476 u125 125),(R u57 Z2505 57),Z3854⟩,⟨Z522,(R (R Z1743 u100 100) u114 114),Z2788,Z3975⟩,⟨Z739,(R u71 Z2002 71),Z3198,Z4079⟩,⟨Z1105,Z2304,Z3564,Z1105⟩⟩,⟨⟨(R u71 Z309 71),Z1517,(R u115 Z2624 115),Z3885⟩,⟨Z599,Z1864,(R Z2829 u51 51),Z3995⟩,⟨(R (R Z896 u90 90) u114 114),(R u57 Z2074 57),Z3257,Z4113⟩,⟨(R u32 Z1172 32),(R u48 Z2340 48),Z3665,(R u32 Z1172 32)⟩⟩,⟨⟨(R u1 Z377 1),Z1576,(R (R Z2699 u100 100) u114 114),Z3920⟩,⟨Z633,Z1905,Z2856,(R Z4018 u12 12)⟩,⟨Z1013,(R Z2165 u105 105),Z3320,Z4138⟩,⟨(R u121 Z1261 121),Z2382,Z3737,(R u121 Z1261 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u28 (R u26 Z1283 26) 28),(R u48 Z2389 48),Z3760⟩,⟨(R u65 Z396 65),(R Z1583 u96 96),Z2710,(R Z3933 u60 60)⟩,⟨(R u6 Z648 6),Z1926,(R (R Z2885 u52 52) u64 64),(R Z4027 u12 12)⟩,⟨(R Z1027 u5 5),(R (R Z2191 u44 44) u59 59),Z3331,Z4161⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1453 u61 61),(R Z2432 u112 112),Z3826⟩,⟨(R Z473 u90 90),(R u65 Z1682 65),(R u50 Z2759 50),Z3957⟩,⟨(R u7 Z701 7),(R u7 Z1971 7),Z3095,(R Z4063 u27 27)⟩,⟨(R u6 Z1067 6),(R (R Z2271 u100 100) u112 112),Z3386,(R u6 Z1067 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1481,(R u121 Z2532 121),Z3874⟩,⟨Z562,Z1751,(R Z2802 u114 114),(R Z3980 u12 12)⟩,⟨(R u1 Z798 1),(R u48 Z2016 48),(R (R Z3207 u122 122) u125 125),(R Z4087 u60 60)⟩,⟨(R u71 Z1142 71),(R (R Z2325 u105 105) u125 125),Z3594,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1534,(R u115 Z2636 115),(R Z3905 u20 20)⟩,⟨Z610,Z1880,(R u115 Z2838 115),Z4006⟩,⟨(R u115 Z931 115),Z2117,Z3291,Z4121⟩,⟨(R Z1213 u96 96),Z2348,Z3708,(R Z1213 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1365,Z2398,Z3775⟩,⟨(R u65 Z408 65),(R u32 (R u28 Z1593 28) 32),Z2729,Z3937⟩,⟨(R u70 Z664 70),(R u70 Z1941 70),Z2903,(R Z4031 u12 12)⟩,⟨Z1037,(R (R Z2195 u44 44) u59 59),Z3341,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1457,(R (R u48 Z2459 48) u64 64),Z3830⟩,⟨Z506,(R u50 Z1699 50),(R u50 Z2766 50),Z3961⟩,⟨(R u71 Z723 71),(R u71 Z1988 71),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4068 u27 27)⟩,⟨(R u70 Z1093 70),Z2283,Z3427,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 Z295 7),(R u26 Z1487 26),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3878⟩,⟨(R Z577 u92 92),(R u115 Z1789 115),Z2808,(R Z3986 u27 27)⟩,⟨(R u65 Z835 65),(R (R Z2059 u100 100) u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4103 u100 100)⟩,⟨(R u71 Z1150 71),Z2329,Z3651,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1544 32),(R (R u115 Z2644 115) u123 123),Z3911⟩,⟨Z618,Z1886,(R u115 Z2843 115),(R Z4010 u60 60)⟩,⟨(R u115 Z942 115),(R (R Z2141 u44 44) u58 58),(R (R Z3313 u96 96) u112 112),Z4128⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2363,Z3716,(R u57 (R u26 Z1225 26) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1373 u92 92) u123 123),Z2421,Z3782⟩,⟨(R u26 Z431 26),(R u1 Z1647 1),(R Z2748 u125 125),(R Z3944 u12 12)⟩,⟨(R u70 Z674 70),(R u70 Z1949 70),Z2909,(R Z4037 u20 20)⟩,⟨Z1045,(R (R Z2219 u105 105) u123 123),Z3373,Z1045⟩⟩,⟨⟨(R Z189 u100 100),Z1466,(R u57 (R u50 Z2493 50) 57),Z3837⟩,⟨Z516,(R u50 Z1710 50),Z2782,Z3972⟩,⟨(R u71 Z730 71),(R u71 Z1997 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4075 u27 27)⟩,⟨(R u70 Z1100 70),(R Z2299 u61 61),Z3446,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1497 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3882⟩,⟨Z586,(R (R Z1825 u44 44) u52 52),Z2815,(R Z3992 u100 100)⟩,⟨(R u50 (R u26 Z854 26) 50),(R u57 Z2067 57),Z3245,(R (R Z4110 u60 60) u100 100)⟩,⟨(R u71 Z1156 71),(R u48 Z2333 48),Z3656,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1572,(R u115 Z2680 115),Z3917⟩,⟨(R Z627 u69 69),Z1895,Z2847,Z4014⟩,⟨(R Z1002 u92 92),Z2156,Z3317,Z4135⟩,⟨(R u121 Z1257 121),(R Z2377 u112 112),Z3722,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1449,Z2427,Z3806⟩,⟨Z454,(R u65 Z1670 65),Z2753,Z3951⟩,⟨Z686,(R u7 Z1962 7),(R u57 Z2928 57),(R Z4044 u20 20)⟩,⟨(R Z1056 u69 69),Z2253,Z3380,(R Z1056 u69 69)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1477 u125 125),(R u121 (R u115 Z2525 115) 121),Z3861⟩,⟨Z524,(R Z1744 u114 114),Z2793,Z3976⟩,⟨(R u48 (R u32 Z749 32) 48),(R u71 Z2003 71),Z3199,Z4080⟩,⟨Z1110,Z2306,Z3566,Z1110⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1528 u90 90) u96 96),(R u115 Z2626 115),Z3895⟩,⟨(R Z601 u5 5),Z1866,(R u115 Z2833 115),Z3996⟩,⟨(R (R Z897 u90 90) u114 114),(R u57 Z2076 57),(R (R Z3258 u123 123) u125 125),Z4114⟩,⟨(R u32 Z1178 32),(R u48 Z2341 48),Z3666,(R u32 Z1178 32)⟩⟩,⟨⟨(R u1 Z379 1),Z1578,Z2700,Z3922⟩,⟨(R u6 Z635 6),(R u6 Z1912 6),Z2859,(R (R Z4020 u12 12) u100 100)⟩,⟨Z1017,(R (R Z2166 u105 105) u122 122),Z3321,Z4139⟩,⟨(R Z1263 u90 90),(R u48 Z2383 48),Z3739,(R Z1263 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
