import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 0x7503680d405a) (lf 286739) (lf 286739)) (lf 3288703013) (lf 1744981) (lf 3162371)) (node (lf 0xce0570278120086) (lf 0x13601c00c804c016) (lf 0xfc06e835019809c) (lf 3440961)) (node (lf 50031738740763) (lf 0x7f02fc17409e) (lf 0xee073838818c0a6) (lf 3187075)) (node (lf 11476967587) (lf 0x29405a0270130096042) (lf 0x7f83bc1d60cf) (lf 17046683655))) (node (node (lf 172037) (lf 0x1d80bc05802b41540a4) (lf 0x15602f015c0a4016) (lf 3195149)) (node (lf 10134659219) (lf 0x27403e01e00ec06402a) (lf 69825364418639) (lf 3342673)) (node (lf 1946378261) (lf 13356277955) (lf 0x2d406e03601ac0c402a) (lf 1105925)) (node (lf 2751782947) (lf 7315497035) (lf 0x10007703b01a00b0) (lf 15704662122))) (node (node (lf 0x210018008002400c004) (lf 16040583343) (lf 0x7c83641ae099) (lf 3408153)) (node (lf 10537345173) (lf 4094124077) (lf 0xb001780a0020) (lf 3318163)) (node (lf 2214846487) (lf 1630279) (lf 7315742797) (lf 15435874309)) (node (lf 0x25003801800a4048008) (lf 5436465223) (lf 0x7c83a01b00b8) (lf 0x7f02600fc018))) (node (node (lf 0xcc0560270120084) (lf 1466531) (lf 0x6f03701b60ca) (lf 3178801)) (node (lf 0xd604f025c124086) (lf 4228341807) (lf 6644342821) (lf 3539303)) (node (lf 14966841503) (lf 15638143175) (lf 69826438324303) (lf 11275395112)) (node (lf 0x25406a01d00b805802b) (lf 16040845519) (lf 0xbf01fc0dc05e) (lf 0x7e02e80f803a)))) (node (node (node (node (lf 1204357) (lf 0x7503980d4066) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 0x15402a8148088014) (lf 3227907)) (node (lf 401425) (lf 466985) (lf 8523604059) (lf 3162439)) (node (lf 0x5d827c13a09b) (lf 4094107681) (lf 16712016103) (lf 3416479)) (node (lf 15235080355) (lf 0x7583341960c3) (lf 0x1fc0ef075039819c0ae) (lf 11274616849))) (node (node (lf 1220741) (lf 7449468971) (lf 0x6f83641ae0c7) (lf 3162383)) (node (lf 12013723795) (lf 0x5f82f41760ab) (lf 0x7f837c1b60cf) (lf 3473749)) (node (lf 4093878293) (lf 15235342531) (lf 0x7683ac1c60ab) (lf 1187973)) (node (lf 6912548903) (lf 14027432139) (lf 811059) (lf 16912621692))) (node (node (lf 368657) (lf 3288703017) (lf 16711884953) (lf 3195163)) (node (lf 1237015) (lf 8389107757) (lf 876643) (lf 3490145)) (node (lf 4228112411) (lf 0x28c066027011c084006) (lf 16980484331) (lf 2031621)) (node (lf 0x1d00b00548298148088) (lf 6375989323) (lf 0xbe01f40d803c) (lf 0x6d02a00b4028))) (node (node (lf 385055) (lf 12685090995) (lf 0x6f036c19409a) (lf 3408183)) (node (lf 0x23003800c8058028008) (lf 1040447) (lf 0xb20188088024) (lf 3457387)) (node (lf 270367) (lf 15638143173) (lf 0x2dc06f035019809c02e) (lf 14362001415)) (node (lf 0x7582b41560a3) (lf 14027448525) (lf 0x17e03f81b80bc03e) (lf 0x7303500cc054)))) (node (node (node (node (lf 1335431) (lf 16644915306) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 0x6e835418a095) (lf 3416479)) (node (lf 1450129) (lf 12416524441) (lf 6376054815) (lf 3162443)) (node (lf 0x6d82ec13a09b) (lf 0x14001f00f0070020) (lf 16712016041) (lf 3539325)) (node (lf 2751766563) (lf 0x75836c19e0cb) (lf 17248919785) (lf 14228267092))) (node (node (lf 188423) (lf 11879702695) (lf 0x6c035c18c096) (lf 3293455)) (node (lf 46730922074131) (lf 0x5f82ec15609b) (lf 0xfe06f83681ac0ce) (lf 3424599)) (node (lf 14832345243) (lf 46734412128323) (lf 0x75838c1960ab) (lf 12482723845)) (node (lf 0x7382bc1520a7) (lf 14027432133) (lf 1851570) (lf 0x5d0260074018))) (node (node (lf 1417361) (lf 0xb105702b0150090) (lf 0x15a02f016c0a404a) (lf 3424547)) (node (lf 5838725143) (lf 16980091067) (lf 7181459523) (lf 3391845)) (node (lf 10805829783) (lf 15503909063) (lf 0x7e83b41d60ad) (lf 17046683653)) (node (lf 1400875) (lf 7449862223) (lf 0x8083f41da0bd) (lf 0x7e02a00f8028))) (node (node (lf 1433745) (lf 0x5e02e01640a4) (lf 0x7e83741b60cd) (lf 3522871)) (node (lf 0x1b00a004c8258128088) (lf 69823216705583) (lf 0x166037019c0c4046) (lf 3359091)) (node (lf 88521290481808) (lf 0xe80680318188088) (lf 16040943791) (lf 15435874311)) (node (lf 0x7582ec15e0ab) (lf 6107603027) (lf 0x8003fc1dc0be) (lf 0x7f03500fc054)))) (node (node (node (node (lf 1597603) (lf 17047683198) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 0x6e0354188094) (lf 3547567)) (node (lf 1812111379) (lf 0x7c02e4150098) (lf 69825364451415) (lf 3178833)) (node (lf 0x6d82ec136093) (lf 1597507) (lf 61030211084363) (lf 3441023)) (node (lf 11611185315) (lf 0xea06d03381980cb) (lf 17248690353) (lf 14630920282))) (node (node (lf 1237127) (lf 12819226795) (lf 0x7c83641ae0d5) (lf 3277077)) (node (lf 10268876947) (lf 0xbe05e02ec15409a) (lf 0xfe06f835819c09e) (lf 3359067)) (node (lf 14832345237) (lf 0x2880540260114084004) (lf 0xec07583881940aa) (lf 14362001413)) (node (lf 1384489) (lf 15906611405) (lf 0x7c83a41b20b9) (lf 0x7302600cc018))) (node (node (lf 1679493) (lf 417811) (lf 0x6f83741b60cb) (lf 3162411)) (node (lf 0x6b827c132097) (lf 16980091037) (lf 15772442819) (lf 3359079)) (node (lf 12819095707) (lf 14027382981) (lf 1957999) (lf 1187975)) (node (lf 58827831894059) (lf 14966972619) (lf 0x8003f41d80bc) (lf 0x6d02e80b403a))) (node (node (lf 1695879) (lf 0x5e02e0148094) (lf 0xfc06e83681a80cc) (lf 3522875)) (node (lf 0x1b00b80500264128088) (lf 0x7f82fc1760af) (lf 0xee074039c1c40c6) (lf 3506547)) (node (lf 2886000675) (lf 1663051) (lf 17114718415) (lf 2031623)) (node (lf 0xea05d02b81560a2) (lf 5839151171) (lf 17249067261) (lf 16644751446))))) (node (node (node (node (node (lf 548883) (lf 16644784218) (lf 548883) (lf 548883)) (lf 4094042157) (lf 0xaa01540a4044) (lf 3187075)) (node (lf 1187857) (lf 0x13601f00e004c016) (lf 1826911) (lf 3522881)) (node (lf 50031738707987) (lf 0xfe05f82e815c09e) (lf 16712016103) (lf 3219847)) (node (lf 15235063971) (lf 0x29406a0270130096042) (lf 0x7f83bc1d60af) (lf 17046757502))) (node (node (lf 303109) (lf 1433647) (lf 0x15602b814808c016) (lf 3244301)) (node (lf 10403094675) (lf 0x27403e01e00ec06401a) (lf 0x6f836c1ae0cf) (lf 3375445)) (node (lf 4093878299) (lf 13624713411) (lf 0x2d406c035818809402a) (lf 1106053)) (node (lf 56627600613411) (lf 5436448837) (lf 0x10007703a01a00b0) (lf 2031633))) (node (node (lf 11342651529) (lf 0x1dc0be05802bc1540a6) (lf 16711885013) (lf 3424537)) (node (lf 14295441557) (lf 4094124061) (lf 23622975520) (lf 3375457)) (node (lf 4228128799) (lf 56630687883331) (lf 7315742765) (lf 15436128358)) (node (lf 97318121808009) (lf 6376005711) (lf 0x10007c83a01b00b8) (lf 0x5d02a0074028))) (node (node (lf 253969) (lf 1466515) (lf 0x6f03701b609a) (lf 3211569)) (node (lf 1253401) (lf 8523341883) (lf 7315431461) (lf 3359083)) (node (lf 0x1bc0be050027c134096) (lf 14564335813) (lf 69826438324271) (lf 12482723847)) (node (lf 0x5d82bc15a0ab) (lf 0x1dc0de068033c1940c6) (lf 0xbf01fc0dc03e) (lf 0x7f02e80fc03a)))) (node (node (node (node (lf 1335429) (lf 16644882534) (lf 1335429) (lf 1335429)) (lf 0x4b00d803c01800b4054024) (lf 0xaa0154088014) (lf 3260675)) (node (lf 663569) (lf 466969) (lf 6376087583) (lf 3211591)) (node (lf 0x6d827c13a09b) (lf 4094042145) (lf 0x7c83a41ce0a9) (lf 3441021)) (node (lf 12013887651) (lf 0x75836c19a0cb) (lf 16040960233) (lf 11275477032))) (node (node (lf 1351813) (lf 7449468967) (lf 0x6f835c18e097) (lf 3211535)) (node (lf 12013756563) (lf 0x5f82f417609b) (lf 0x7f837c1b609f) (lf 3490133)) (node (lf 10805813403) (lf 15235375299) (lf 0x7783ac1c60cb) (lf 10200743941)) (node (lf 6912532515) (lf 13758980293) (lf 679987) (lf 17046683665))) (node (node (lf 630801) (lf 0x26003101700b0050010) (lf 1794139) (lf 3244315)) (node (lf 2080579607) (lf 8389107741) (lf 811075) (lf 3514795)) (node (lf 6375596055) (lf 14430036163) (lf 15906726093) (lf 2031749)) (node (lf 0x1d00b80548298148088) (lf 7449731147) (lf 25502392380) (lf 0x7302a00cc028))) (node (node (lf 647199) (lf 12685090965) (lf 0x6e836c1aa0cd) (lf 3424567)) (node (lf 0x6c826412e089) (lf 8523341871) (lf 0x1640360188088024) (lf 3285391)) (node (lf 270365) (lf 15637979273) (lf 16040943847) (lf 14362402902)) (node (lf 0x7582ec15a0ab) (lf 1712335) (lf 0x8083fc1be0bf) (lf 0x7503500d4054)))) (node (node (node (node (lf 1597575) (lf 0x7e03a80f806a) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 0x6e03601aa0c4) (lf 3449251)) (node (lf 1712273) (lf 16711622825) (lf 8523604047) (lf 3195211)) (node (lf 0x5d827c136093) (lf 0x14001f00f0060020) (lf 1908905) (lf 3359103)) (node (lf 3020234789) (lf 0x75836c1960c3) (lf 17248919761) (lf 14362001425))) (node (node (lf 319495) (lf 12819243183) (lf 0xde06c035c18c096) (lf 3326223)) (node (lf 46731190542357) (lf 0x5d82cc15609b) (lf 0xdf06d035819c09e) (lf 3473751)) (node (lf 10805813397) (lf 5167947843) (lf 0xee07603ac1c40ca) (lf 12483338298)) (node (lf 0x7382bc14e0a3) (lf 14832771277) (lf 0x8083e41d20d9) (lf 0x6a02600a8018))) (node (node (lf 1679505) (lf 1466419) (lf 0x15a02f016c0a401a) (lf 3457315)) (node (lf 0x4580ac01e00c005c024006) (lf 0x7e82f41760ad) (lf 15772475619) (lf 3424613)) (node (lf 12819112095) (lf 0x73833c18e0c3) (lf 16980484301) (lf 17046741118)) (node (lf 32438747504683) (lf 14027448523) (lf 0x8083f41ba0bd) (lf 0x7f02a00fc028))) (node (node (lf 1695889) (lf 0x5e02e0164094) (lf 0x7e83741b609d) (lf 3359035)) (node (lf 0x1b00b8050026412c094) (lf 69823216705567) (lf 0x166037019c0c4026) (lf 3391859)) (node (lf 88521156264080) (lf 0xe806c0318188088) (lf 17114718439) (lf 15436144742)) (node (lf 0x7582ec1560a3) (lf 5704933443) (lf 0x8003fc1bc0be) (lf 0x6d03580b4056)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7f03f00fc07c) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 12684992677) (lf 0xdc06c0354188094) (lf 3383707)) (node (lf 3422724115) (lf 1531963) (lf 52232909938719) (lf 3211601)) (node (lf 0xba04f0270136092) (lf 4765294659) (lf 61030211084331) (lf 3473791)) (node (lf 11611218085) (lf 1679437) (lf 0x10007703b01d00d0) (lf 15435874321))) (node (node (lf 1368199) (lf 16040452267) (lf 0x6c835c1aa099) (lf 3326229)) (node (lf 0x6a826412a093) (lf 0xbc05d82c815409a) (lf 23623090256) (lf 3391835)) (node (lf 14832607389) (lf 14295802051) (lf 0xee07583881940aa) (lf 14362386518)) (node (lf 26940786663461) (lf 0x1d80dc06803341940c4) (lf 0x8003e41d00d8) (lf 0x7502600d4018))) (node (node (lf 1417373) (lf 3959840803) (lf 0x6f83741b609b) (lf 3195179)) (node (lf 0x6b827c12e093) (lf 0xfc05e82e815809c) (lf 15772442787) (lf 3408231)) (node (lf 14966579355) (lf 15637995717) (lf 69826438324327) (lf 10200743943)) (node (lf 58827831861283) (lf 16040714443) (lf 0x8003f41b80bc) (lf 0x7302e80cc03a))) (node (node (lf 1433759) (lf 3825623063) (lf 0xdd06d035019809c) (lf 3350935)) (node (lf 1269787) (lf 0x7f82fc17609f) (lf 0xee074039c1c40a6) (lf 3539315)) (node (lf 3422904355) (lf 58829979623499) (lf 17114718383) (lf 2031751)) (node (lf 1417261) (lf 5839151123) (lf 17249067257) (lf 0x7e03580f8056))))) (node (node (node (node (node (lf 548899) (lf 0x7e03680f805a) (lf 548899) (lf 548899)) (lf 7315267629) (lf 0xaa01540a4014) (lf 3195139)) (node (lf 139273) (lf 0x13601f00c804c016) (lf 6376087639) (lf 3547567)) (node (lf 0x23403a00f0070036012) (lf 0x7f02fc15c09e) (lf 1908967) (lf 3375485)) (node (lf 11476983971) (lf 0x6d833c19a0cb) (lf 0x7f83bc1ce0cf) (lf 10200743953))) (node (node (lf 565253) (lf 7449485359) (lf 0x15602f015c08c016) (lf 3260685)) (node (lf 12013707411) (lf 0x27403e01e00ec05401a) (lf 0x7f837c1b60d7) (lf 3391829)) (node (lf 2214830101) (lf 15235326147) (lf 0x2d406e035818809402a) (lf 1187845)) (node (lf 3154452519) (lf 7315529805) (lf 0x10007603a01a00b0) (lf 2031761))) (node (node (lf 0x150098048022410c084) (lf 1450033) (lf 14564368537) (lf 3522841)) (node (lf 14295474325) (lf 8389107771) (lf 1859683) (lf 3408225)) (node (lf 6375612447) (lf 56630687948871) (lf 8389501005) (lf 15704342533)) (node (lf 0x5c82c4152089) (lf 7449747535) (lf 2072701) (lf 0x6a02a00a8028))) (node (node (lf 385041) (lf 12550824099) (lf 0xde06e036c19409a) (lf 3309873)) (node (lf 18143619768341) (lf 516143) (lf 0xb201b00c4044) (lf 3391851)) (node (lf 1318945) (lf 15638077637) (lf 69826438291535) (lf 12483354682)) (node (lf 0x7582bc15a0ab) (lf 1712209) (lf 0xbf01fc0bc03e) (lf 0x6b03500ac054)))) (node (node (node (node (lf 1597573) (lf 0x7e03980f8066) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 0x6e83641aa0c5) (lf 3326211)) (node (lf 1187977) (lf 3825541145) (lf 6376054863) (lf 3227975)) (node (lf 0x5d8274136093) (lf 0x28003e01e00e0060020) (lf 15638257833) (lf 3473789)) (node (lf 15235113123) (lf 0x6d833c1960c3) (lf 17248936169) (lf 12482723857))) (node (node (lf 1613957) (lf 7449600047) (lf 0x6f03601ae0c6) (lf 3244303)) (node (lf 0xb204d0258128093) (lf 0x5e82ec15609b) (lf 0x7f837c1ae0cf) (lf 3359063)) (node (lf 10537361557) (lf 0xe206503181880c3) (lf 0x7783ac1c60ab) (lf 10201636888)) (node (lf 6912598055) (lf 14832738507) (lf 0xb901880a4032) (lf 17046839422))) (node (node (lf 0x21804c0160070020004) (lf 11879702701) (lf 52232909905995) (lf 3277083)) (node (lf 5838675991) (lf 12685107373) (lf 811043) (lf 3539297)) (node (lf 0x4780bc03e010007c034016) (lf 15503777987) (lf 15906726061) (lf 16912449541)) (node (lf 0x1d00b805802a414c088) (lf 6375989319) (lf 0xbe01f40d803c) (lf 0x7502a00d4028))) (node (node (lf 0x21c04e0170078020006) (lf 12416491669) (lf 0x7e83741b60d5) (lf 3473719)) (node (lf 0x6c82e4132097) (lf 8523341855) (lf 0xb201b0088024) (lf 3309935)) (node (lf 270361) (lf 0xe806c034018c0c4) (lf 17114718443) (lf 14630469639)) (node (lf 0x5d82bc1560a3) (lf 1712333) (lf 0x7f83bc1be0bf) (lf 16644735060)))) (node (node (node (node (lf 1335443) (lf 0x7f03a80fc06a) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 0x6e03601aa094) (lf 3482023)) (node (lf 1204243) (lf 16711622809) (lf 8523603999) (lf 3244363)) (node (lf 0x6d827c136093) (lf 0x14001f00e0060020) (lf 16712016041) (lf 3383707)) (node (lf 0x24802c0140094044004) (lf 0xda06703301960c2) (lf 17248886993) (lf 14362484822))) (node (node (lf 581639) (lf 16040468655) (lf 0x6f035c18c096) (lf 3178773)) (node (lf 0x22801c00c0054024004) (lf 0xbe05e02ec1640aa) (lf 0xfe06f83681ac09e) (lf 3490135)) (node (lf 14832378013) (lf 5704818755) (lf 0xee07603ac1c40aa) (lf 14227767301)) (node (lf 0xae054029c144086) (lf 14832738501) (lf 0x8083e41d20b9) (lf 0x6b02600ac018))) (node (node (lf 1286277) (lf 483379) (lf 0x15a02f016c09401a) (lf 3178789)) (node (lf 87421443301523) (lf 0x7e82f417609d) (lf 15504007363) (lf 3457381)) (node (lf 14966595743) (lf 0x73835c18e0c3) (lf 16980484269) (lf 1187847)) (node (lf 58827026571307) (lf 14966989007) (lf 0x7e83b41ba0bd) (lf 0x6a02e80a803a))) (node (node (lf 1302663) (lf 0x5c02c8148094) (lf 0x7e83741aa0cd) (lf 3391803)) (node (lf 0x1b00b804c8258128088) (lf 8523341871) (lf 0x166033818808c026) (lf 3424627)) (node (lf 1335331) (lf 0xe806c034018c088) (lf 16040911055) (lf 15704342535)) (node (lf 0xba05702b01560a2) (lf 5704933395) (lf 0x7f83b81bc0be) (lf 0x7303580cc056)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 1761367) (lf 3211529)) (node (lf 1812127763) (lf 33539064487963) (lf 69825364451407) (lf 3244369)) (node (lf 0xda04f0270136092) (lf 5033730115) (lf 59930564976683) (lf 3506559)) (node (lf 0xac0540294144084) (lf 5436448843) (lf 0x10007703b01d00b0) (lf 15436226662))) (node (node (lf 1630343) (lf 12819226791) (lf 16711885015) (lf 3227927)) (node (lf 10537312403) (lf 0xbe05d82c815409a) (lf 23623090208) (lf 3440987)) (node (lf 0x1b80bc0500274134094) (lf 14295867589) (lf 1941613) (lf 14630469637)) (node (lf 0x25003801800a404c024) (lf 1695823) (lf 0x8003e41d00b8) (lf 16644243480))) (node (node (lf 1679517) (lf 3959840787) (lf 0x6e836c19609b) (lf 3244331)) (node (lf 0x9e04c025c124086) (lf 1564735) (lf 0xea073038c1840a2) (lf 3424615)) (node (lf 12819095703) (lf 13356277897) (lf 61030076833871) (lf 10201653272)) (node (lf 0x25403a01700b0056022) (lf 14966972615) (lf 0x7e83b01b80bc) (lf 0x7502e80d403a))) (node (node (lf 1695903) (lf 0x13601f00e0064026) (lf 0xfc06e83681a809c) (lf 3375425)) (node (lf 32437673631771) (lf 0x5f82e815c09e) (lf 0xe8073838818c0a6) (lf 3252619)) (node (lf 0x4880c40320150098048023) (lf 58829979639883) (lf 0x7f83bc1d60e7) (lf 16912449543)) (node (lf 3288703019) (lf 6107586627) (lf 17249050873) (lf 0x7f03580fc056))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7f03680fc05a) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 4094009381) (lf 0x15402a8148088014) (lf 3219847)) (node (lf 270353) (lf 1515577) (lf 6376087631) (lf 3227973)) (node (lf 0x23405a00f0070036012) (lf 4228358177) (lf 15638257833) (lf 3391869)) (node (lf 12013854883) (lf 0x75833c19a0cb) (lf 0x7f83bc1ce0af) (lf 10201735192))) (node (node (lf 1122437) (lf 3154468903) (lf 0x2ac05e02b814808c016) (lf 3326221)) (node (lf 10403111059) (lf 0x27403e01d80c805401a) (lf 0x6f836c1ae09f) (lf 3424597)) (node (lf 4093911069) (lf 13624729795) (lf 0x7783b41d60cb) (lf 1089553)) (node (lf 56628003282983) (lf 7315497029) (lf 811091) (lf 16912449553))) (node (node (lf 237585) (lf 3288719401) (lf 0x7c83641aa099) (lf 3162395)) (node (lf 0x1a809c04c0254124084) (lf 68723570860061) (lf 843875) (lf 3440993)) (node (lf 2080595991) (lf 0x28c056027011c084006) (lf 8389500973) (lf 15704563818)) (node (lf 0x1d00b805802a414c0a4) (lf 5302214727) (lf 25502392428) (lf 0x6b02a00ac028))) (node (node (lf 647185) (lf 12550824083) (lf 0x6e036c19409a) (lf 3359031)) (node (lf 0x230038010006402c014) (lf 516127) (lf 0xb201b00c4024) (lf 3441003)) (node (lf 2214846489) (lf 14027366537) (lf 69826438291503) (lf 14228185172)) (node (lf 0x5d82b41560a3) (lf 0x1500288138098010) (lf 0x17e03f81b80bc03e) (lf 0x6d03500b4054)))) (node (node (node (node (lf 1204359) (lf 0x7f03980fc066) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 0x6e83641aa095) (lf 3350935)) (node (lf 1319057) (lf 3825541145) (lf 8523604055) (lf 3342663)) (node (lf 0x6d8274136093) (lf 0x14001f00f0070030) (lf 2040041) (lf 3506557)) (node (lf 1351717) (lf 0x75833c1960c3) (lf 17248936145) (lf 12483436602))) (node (node (lf 73735) (lf 11879702699) (lf 0x6f03601ae096) (lf 3260687)) (node (lf 1220629) (lf 0x5f82ec16609b) (lf 0x7f837c1ae09f) (lf 3408215)) (node (lf 12684861595) (lf 1613893) (lf 0x7783ac1960ab) (lf 11275378728)) (node (lf 0x7382a414e0a3) (lf 15906480331) (lf 1859763) (lf 92369177608216))) (node (node (lf 1286289) (lf 11879686313) (lf 50033349713947) (lf 3359007)) (node (lf 5838659603) (lf 12685107357) (lf 7181492323) (lf 3375461)) (node (lf 10805829787) (lf 14430101703) (lf 0x7e83b41d60cd) (lf 16912523388)) (node (lf 0x1d00b805802a4148088) (lf 7449731143) (lf 0x8083f41da0dd) (lf 16644374568))) (node (node (lf 1302673) (lf 12684927125) (lf 0x6e836c1aa09d) (lf 3506487)) (node (lf 0x1700a004c8258128088) (lf 8523341883) (lf 1892455) (lf 3482023)) (node (lf 88521290514576) (lf 0xd80680318188088) (lf 16040943823) (lf 14630838362)) (node (lf 0x7582bc1560a3) (lf 5839167571) (lf 0x8003fc1dc0de) (lf 0x7e03500f8054)))) (node (node (node (node (lf 1597587) (lf 16913465468) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 0x6c0354188094) (lf 3514795)) (node (lf 1543675923) (lf 0x7c82e4152099) (lf 52232909938767) (lf 3342667)) (node (lf 0x6d82ec13e09b) (lf 0x14001e00e0060020) (lf 1925227) (lf 3408255)) (node (lf 11342749859) (lf 0xea06703301960c2) (lf 17248886961) (lf 14630469649))) (node (node (lf 1122439) (lf 11745452199) (lf 14564384981) (lf 3227925)) (node (lf 0x22805400e0054024004) (lf 0xbe05e02ec16409a) (lf 0xfe06f836819c09e) (lf 3539287)) (node (lf 12684861589) (lf 5704884293) (lf 0xee07603ac1940aa) (lf 14228168788)) (node (lf 0xe6057029c144086) (lf 15906480325) (lf 0x8083e41b20b9) (lf 0x6d02600b4018))) (node (node (lf 1417349) (lf 417827) (lf 0x15a02d814809401a) (lf 3424553)) (node (lf 0x6b826412e093) (lf 16980091053) (lf 15504007331) (lf 3506533)) (node (lf 10671579287) (lf 0x1cc0d6067031c184086) (lf 0xfc07683a81980ac) (lf 1105937)) (node (lf 58827831877675) (lf 13893198023) (lf 0x8003f41d80dc) (lf 0x6b02e80ac03a))) (node (node (lf 1433735) (lf 0x5e02c8148094) (lf 0x7e83741aa09d) (lf 3440955)) (node (lf 0x1b00b8050026412c088) (lf 8523341855) (lf 0x2cc06e033818808c026) (lf 3473779)) (node (lf 2885984291) (lf 0xe806c0340188088) (lf 16040911023) (lf 15704580202)) (node (lf 0xea05702b01560a2) (lf 6107619411) (lf 0x8083fc1fa0f9) (lf 0x7503580d4056)))) (node (node (node (lf 73733) (lf 15906349229) (lf 0x15602f015c0a4046) (lf 3178765)) (node (lf 3422740499) (lf 0x4e807c03c01d80c805401a) (lf 69825364451359) (lf 3260753)) (node (lf 1286173) (lf 5033746499) (lf 0x2d406e03601ac0c404a) (lf 3539327)) (node (lf 1368103) (lf 5167996997) (lf 0xee07603a01a00b0) (lf 15704342545))) (node (node (lf 1122313) (lf 16040452263) (lf 14564384921) (lf 3375385)) (node (lf 14295408787) (lf 1548349) (lf 0xb001780a0020) (lf 3490139)) (node (lf 1302559) (lf 0xd40660314184084) (lf 8389501035) (lf 14630821978)) (node (lf 0x25003801800a404c008) (lf 5436465227) (lf 0x8003e41b00b8) (lf 0x7e02600f8018))) (node (node (lf 1679533) (lf 1532083) (lf 0x6f836c19609b) (lf 3457325)) (node (lf 0xd604f026012e086) (lf 516155) (lf 7315677253) (lf 3457383)) (node (lf 14966579351) (lf 14564335815) (lf 61030076833839) (lf 11274616839)) (node (lf 0x25406a01700b0056022) (lf 16040714439) (lf 2089087) (lf 16644522042))) (node (node (lf 1695919) (lf 0x13601f00e0064016) (lf 0xfc06e836819809c) (lf 3408193)) (node (lf 50031738724379) (lf 0x7f02fc1740ae) (lf 0xee074039c18c0a6) (lf 3449251)) (node (lf 11208532131) (lf 58829979607107) (lf 0x7783ac1ce0cf) (lf 16912539772)) (node (lf 3020251173) (lf 6107586579) (lf 0x8083f81f80f8) (lf 0x7303680cc05a))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d240ec0c3082d 0xc8c299481f8682 0x184c3854821864a 0x1b2412c5c71047) (w 0x1c0c31548278c56 0x20a6003806d0c0a 0x10b2415c1ab035a 0xbbc2f1482d86a2)) (q (w 0x20c62548460905f 0x153c03048338722 0x1c0434c454f8aa2 0x63c27345518c52) (w 0x20de38a8666906b 0x13430087010c3d 0xe4c29c4839800e 0x1804003483b89b2))) (q (q (w 0x13430386208c03 0x182315c62b0c43 0x14d429d821f075e 0x994133801a907b) (w 0x210616a854e907f 0x1a8a421c47100c1 0x134c2d848458c36 0x211642286ac908f)) (q (w 0x9fa424c1a904f9 0x185436a484b819a 0x213e08c8462909b 0x214617d84af0be9) (w 0x1b7a429c0af0809 0x33c41546df8dde 0x17e42f7485581a2 0x175a42cc57910af)))) (q (q (q (w 0x1324292485b875e 0x217e26b801a90bb 0x202430c5fb0bdd 0x1c5437148638482) (w 0x14fc28f46e38e0a 0x15ac29d48658992 0x21a60f9853a90cf 0x10ba431c3df10c5)) (q (w 0x132c003486b8872 0x216a265c6070c0a 0x2fc20a4607875a 0x21b626384e690b7) (w 0x1b62437c3b500c1 0x10f421848718e2a 0x15cc2d1487386a2 0x21de21b843090eb))) (q (q (w 0x107a43cc3f1080d 0x21ee1fb8497068a 0x1c62346c6fd0d19 0x21fe358887d8dfe) (w 0xd1420f83d109e1 0x220e1a888769103 0x2216282857309fd 0x19ca443c2530b59)) (q (w 0x131c27446738c36 0x222e25284349113 0x1702446c7150e25 0x1c24352488f8526) (w 0x1b5437786a89123 0x185e30b86aa8d53 0x10ba355c39308d1 0x12242f248938906))))) (q (q (q (q (w 0x225e24185e4912b 0x21e6012802110f1 0x226630887070b95 0x17c244dc7090e0d) (w 0xe44234489d8ae6 0xb142e5489f8946 0x841f784069143 0xb4415b48a3804a)) (q (w 0x186c38985e4914b 0x107c1e785e0914f 0x192638186489153 0x178a455c25f056d) (w 0x223a1e8c5e507a2 0x1c0432348ad8a2a 0x199c38a867c8c8f 0x22be28785ba8ccf))) (q (q (w 0x182458c87d0bc5 0x1c2436848b38aaa 0xf161e285e0916b 0x20245bc5030b75) (w 0x223436148b9847a 0x13e245ec5e11177 0x16142f748bf86a2 0x123c2f248c1895a)) (q (w 0x231626384f49187 0x22ca463c4c709e1 0x223436748b38aa6 0x195e37f86569193) (w 0xaf2465c5650bc1 0x16bc29a48cd8232 0x1b43078632919f 0x94010840a8c1f)))) (q (q (q (w 0xf161e183c48c67 0x1b542f186150e35 0x1b5622485be8c2b 0x107a468c7150d59) (w 0x1bfc3584845908a 0x234e43f841e8d63 0x123c46ac2e90bc9 0x23662b6886091af)) (q (w 0x1c1246dc4410b81 0x237e2e388dd911a 0x16fa470c2950b79 0x67c27d48e3852a) (w 0xba42f148e5898a 0x23a61a0850091cf 0x210a475c50509f5 0xd7c21a484388e6))) (q (q (w 0x155c2d248ed885e 0x23be02880530126 0xcfa478c5770b45 0x15dc0da48f3876a) (w 0x641aa84f909fa 0x15dc0d984fa91eb 0x2a605480dc8367 0x1c1430d8713105d)) (q (w 0x204247cc5cb11ef 0x131c264880b0ad6 0x176423b88b291f7 0xeac19f48fd8bb6) (w 0x1c0434848ff8646 0xdfc1bd88388d23 0x114c22880ff0206 0x1bb2480c1d703b6)))))) (q (q (q (q (q (w 0x1b42b486310d82 0x1bb641286d28ad3 0x1c1c412c53f0b8d 0x180c30049038c22) (w 0x122423087988c03 0x187c02646038906 0x2442fc88748c3f 0x5b407348758126)) (q (w 0x6dc00c8356920b 0x7241b887a5087a 0x1cc03887590a26 0x13bc0498091011a) (w 0x241e14981ce8393 0x722484c16d0981 0x1e8426484e5065e 0x16920e4c6d1031e))) (q (q (w 0x2440e4853d0a26 0x16cc3d241c98126 0x16ce048808d039e 0x16ce2d985b70f49) (w 0x149429083a10701 0x63c2d981c89217 0x16ce06682808393 0x8061038201062d)) (q (w 0x21d4486c5570b3d 0x24402980510ae6 0xd0421148758126 0x18ae315806c921f) (w 0x1c0c302491182d6 0x9f4458866a8c0b 0x1e9428589069227 0x24404681c90f3a)))) (q (q (q (w 0x9542d641c9831e 0x24562fe85d6920f 0x16c248bc50310e9 0x2cc41c49198656) (w 0x1d5439280830162 0x16e448783708107 0x1e441f78093011a 0x20c20247258886)) (q (w 0x1e1c19b833507de 0x1e5422184490f22 0x6440c986a5087a 0x17223aac1c90f16) (w 0x14f42d2490f8a7e 0x139448dc0930122 0x1e8426485b70b72 0x101c0578274923b))) (q (q (w 0x101e26483ef110e 0x1e6413a83f7110d 0x1ea448a846d081e 0x1324272853d0a7e) (w 0x17f42de49158f42 0x24543c8491f8a06 0x20a203c7a1080e 0x1504205840307e6)) (q (w 0x10e43c3879109ca 0x247420387950882 0x63c3d084c90eaa 0x64c37986d10d4a) (w 0x20e0e4878b0322 0x13242a0833709c9 0x101e131801a8393 0xb7c13f46a584c2))))) (q (q (q (q (w 0x1d5612986d1819a 0x1e9248ac5f90be5 0x156c27940838106 0x208e41186d2923b) (w 0x2440468511039d 0x248e12a827e9243 0x243a492c43d0f49 0x1ea427289279046)) (q (w 0x246c26482bf05a2 0xcbc39249298f42 0x241405782771252 0x97c4928795019a) (w 0xa1c3578641031e 0xa543c385b90b6e 0x16e63d280830c22 0x1e52392c5af04ed))) (q (q (w 0x95413f80cd087a 0x1e1c2dc878f05be 0x18443348287052a 0x1e1a2dcc7a50106) (w 0x6ec077830d02da 0xb7c13f827d0192 0x9e412982bf0512 0x63c047808d04ea)) (q (w 0x24160668904861b 0x10f43ca8929851e 0x1e2c3c7830d015e 0xc342248786861b) (w 0x1e1a186c18f1242 0x10f43ca84491252 0xc3412f8275015e 0x1e942dc89210f16)))) (q (q (q (w 0x184432086690cfe 0x1782041c18f0106 0x1b4c273430d891e 0x14fc487870b0c26) (w 0x20c3d084c90f52 0x184e2ad84f08b73 0x13ca490c26b0b79 0x143c49049298352)) (q (w 0x16e615f85b90bfa 0xc4430cc6190d05 0x5c26e85b08d07 0x17e42eb4921802a) (w 0x24b60b683109257 0x16e43d2492f85c6 0x24c62fc85d88b73 0x1e8429f85d90f51))) (q (q (w 0x2252499c5b90a7a 0xe5c234489585c6 0x24de2fe87a4926b 0x1e8429f87a91266) (w 0x24e6207847a9267 0x12e230ac61509cd 0x28c1cb8469124a 0x176c20780c7002e)) (q (w 0x1bc029804f0e52 0x38c2dc893700e6 0x14c0278938924b 0x24dc2dc89250bb6) (w 0x16c448b84dc924b 0x31c00a801704c6 0x1ca42fb85db081e 0x38c49287a5009e))))))) (q (q (q (q (q (q (w 0x1bb4273440f8b72 0x1e8426480830f52 0x245e1f784048b73 0x16f2492c48f0f59) (w 0x103c2dc49378526 0x11243d2440f9266 0x1ea2207c40f0f0e 0x16e629f891b0bfa)) (q (w 0x16c248dc46d08c1 0x121425d49338306 0x24ee1f784029273 0x17842ab85590b3d) (w 0x24402980510bfa 0x1564186493d8126 0x186c389893d0b46 0x123c2dc84e70d9e))) (q (q (w 0x20c26480930122 0x24fe3d687a10a1e 0xfbc19288870b61 0x110c1b88791067e) (w 0x1e742ac84f10682 0x1ca42fd88750b46 0x24c048808d00a6 0x186c37886d9127e)) (q (w 0x143c2dc84e70d9e 0x13c63d084c90106 0x2442b685490b41 0xb4417e46d98126) (w 0x16c2443c07100de 0x3342104941831a 0x25160b684bc9287 0x1b0c25e49478d8a)))) (q (q (q (w 0x5b421086ad0c36 0xa543c386ad819a 0x1e443ca83ef0906 0x211642289169293) (w 0x16fa4a5c2bf0b95 0x17dc24049499292 0x14c02789490972 0x25263d2807300de)) (q (w 0x1d6439484d510bd 0xd5c19f837090bf 0x1cc3ac80530e52 0xdc24a6c093011a) (w 0x2344a68329064a 0x1e2a4a7c50f0126 0x3b406f49518352 0x103c056850f0b7a))) (q (q (w 0x17dc4a7884710be 0x16c403787590f4a 0x1abc38486f2929f 0x5400b84dc92a7) (w 0x186c37885ac92ab 0x116c4a789488de3 0x253e03780730966 0x255e35a86cb0cdd)) (q (w 0x97c3c789430eaa 0x1e443ca83ef0f0e 0x101a3aac449050e 0x1ca41b08369065a) (w 0x17dc2de85af0eb2 0x13ca203c75504c2 0x1e924acc4c70356 0x2524241894f080e))))) (q (q (q (q (w 0x1bc03984b308b2 0x12e4029804f0902 0x1202203c07300de 0x23524a4c053009e) (w 0x14ca4a7c61b0e26 0x15242c4495b89a6 0x257e37f86dc92bb 0x1bfc33549618e32)) (q (w 0x1e1a4b1c7190cd7 0x10f42e04965928a 0x142421e837492cf 0x10f42dd496986a2) (w 0x1e942fe896b8a1e 0x17f428185a292db 0x167a4b7c0930122 0x24c04885a30b9e))) (q (q (w 0x238e22088e292e3 0x179a296c52d0579 0x25b4203497385d2 0x30c14c44079292) (w 0xc1e18384bc92db 0x9da4bac0c301f1 0x136c4344977817e 0x1bc23684b690d3)) (q (w 0x1b124bcc40700e6 0x25f62e5897b9136 0x143c2e0497f897a 0x260e2ff85a09303) (w 0x172a4c2c8dd0bc1 0x22ac3c7498791ba 0x1c142e582bf058a 0xc1446a87130c36)))) (q (q (q (w 0x186e3d6807100de 0x1bc25b845b0f52 0x25e64bc848300e6 0x184630887070b8d) (w 0x16ea383c8d10d85 0x24447749898886 0x1e94287898891df 0x17ec3d24407880e)) (q (w 0x101e4bc84071317 0x25e6029804f08fd 0x25d6221829512e9 0x23425e816d0f0e) (w 0x2344ba498d811e 0xacc2344975811e 0x14824c7c3931076 0x62c2d846e38dc6))) (q (q (w 0x264e12f82b49323 0x24d24cac25f0b61 0x1e924cbc0170232 0x1b2c364499990c2) (w 0x17ca4cdc4c30d93 0x22ec25e498b9316 0x11ec22187a4933b 0x1b24cfc04f00a6)) (q (w 0x215413e462d8c5a 0x255c13f485584fe 0x334145894305d2 0x268e13185b09343) (w 0x17024a8c95109e5 0x17f44bc49a58a12 0x178443e86f4934f 0x156c3d0487d8b5a)))))) (q (q (q (q (q (w 0x16844b785490f3a 0x26a604980910ab2 0x16924a8c51112a1 0x1c4039897112ba) (w 0x25444aec0930122 0x178438c86ff0dba 0x26a445b879d098e 0x12242ef89a7133e)) (q (w 0x17624a8c9790f32 0x16ec2f7858b110e 0x269c4a887ad0be6 0x221e4bc899f080e) (w 0x156c2d085490f41 0x254604980910ab2 0xd5a443c8870f49 0x1cc1ba83770676))) (q (q (w 0x25c6049808d0eb2 0x17ba359c6df0d65 0x267e2fc89798ae6 0x178a4d3c2610b61) (w 0x15f42f749a985ba 0x26b6055811a9357 0x262a4d7c06f009e 0x14c415e498b880e)) (q (w 0x5c05389349363 0x19c634286709367 0x20b24dac1270979 0x14c423449b7886e) (w 0x265c15e85b11373 0xc44333827e9377 0x1e3c1628255137b 0xc140b6828b1376)))) (q (q (q (w 0x1c4037807300a6 0x29c06487a90bbe 0x26ec3c749bf885e 0x14c4df82dd05de) (w 0x26ee21780a700e6 0x26cc234852b1331 0x29c4dd87ad0b62 0x25d43c380dd0152)) (q (w 0x1bc3ac807300a6 0x1e942038795085e 0x12024d9c8871292 0x1e5402780530872) (w 0x1e924d9c9b30f4a 0x1e944d985fd115e 0x190e37f86429367 0x1e543d2843d1365))) (q (q (w 0x143c43a893e9367 0x1bfc369493f9366 0x26ee2fe85ba8da7 0x17ec3d6848f1279) (w 0x1c54361898c927b 0x1eb4247893d0e26 0x26ec2dd85fb0902 0x24fc4d9804f00a6)) (q (w 0x1bfc35347138a12 0x101c2be89988d4f 0xacc433493d8e26 0x134c1c98469135e) (w 0x1eb4247861a927f 0x24fc41f89af127a 0x1ca43ac87a90b62 0x134c44389b3080e))))) (q (q (q (q (w 0x1d64352461b8e26 0x24943aa46a58e52 0x173c4c585bb0b7a 0x11a44d7898f055e) (w 0x101c2d886a50726 0x1c4c26989b3083a 0x221c30d846d0a12 0x107428789708c37)) (q (w 0x110c4a4861b1366 0x143c4dd47139292 0x143c4ae47558e26 0x186e38985fd0c36) (w 0x186c36c84f10ea9 0x186e38989b30bfa 0x245a389c5f70bdd 0xb420c40e581ca))) (q (q (w 0x254c20f47558052 0x4dc459483f8b5a 0x110c40148878052 0x24f61918396924b) (w 0x250a314c7010c51 0x2022483c90712a6 0x10d249fc4c70992 0x1dec040494982ba)) (q (w 0x257621c841492a7 0x25c6014802d082d 0x262e2bd82f90be1 0x24da45cc03b1171) (w 0x1bcc2d649378a22 0x95416f827c8de7 0x25aa4c7c289131b 0xb143ee49998bf6)))) (q (q (q (w 0x26ce2fd85ba8fbb 0x26ee23b847500c1 0x172a458c8b10db9 0x26d638586c7136a) (w 0xbfe180807b05fd 0x87c097860700c1 0x11b42ed846308c2 0x95417782a28603)) (q (w 0x1bfc36e84f2937f 0x1a2638086888dbb 0xaf415a812f1079 0x270626384f2907b) (w 0x17d24e1c3f70fcd 0xd2c21649c5894a 0x27260f982b4938f 0x15461f3855100d9))) (q (q (w 0x170a4e5c55b0bc1 0x17d24e6c515087a 0x83c15a49cf8afa 0x274e46e85c893a3) (w 0x1eca4eac87f1285 0x112407b49d7819a 0x11242e140f78086 0x16ac4a145c38a2a)) (q (w 0x276e0f882b493b3 0xad2343c6fd0d0d 0x181400348cf919e 0xbdc24a85e48c0b) (w 0x8b4115827c85ef 0x277e10981f693bb 0xad2314c62900d9 0x153403049e183d6)))))))) (q (q (q (q (q (q (q (w 0x56c15b49e38a96 0x1b9638486e493cb 0x3e24f3c4990fcd 0x1bbc37449e98086) (w 0x65c0cd81f68dd3 0x23fe01688fe93d7 0x67249ec3ab1279 0xb419f419d8056)) (q (w 0x6de01d81b6867f 0x3820b7c08f02dd 0xec0da40e18072 0x37e01c80de836b) (w 0x218a06ec03901b9 0x23c0b94863807a 0x11601b804482e7 0x9420b8c08f02e1))) (q (q (w 0xa406342518122 0xd5e01e8356818f 0x23ca054c0390151 0x17e436c402d805a) (w 0x2d601080b48db3 0x1021f3c08b07cd 0x9419c401f803e 0xce601a83488083)) (q (w 0x6521a3c035068d 0x8405b41958046 0x92e044824a816f 0x34a1a4c4d310cd) (w 0x135c0d940d38062 0x219e12f88a48367 0x170a07bc29701ed 0x2ac49045c3852e)))) (q (q (q (w 0x20ae019882a8157 0x1a452c01311e9 0x182c00346098c12 0x1e30680068c17) (w 0x132306c6250099 0x189c02646238c46 0x1896317806c809b 0x532036c63100d9)) (q (w 0x19440be414d8c9e 0x5f6329817c8c4f 0x16b2105c65f0415 0x1bd42d6462f8dee) (w 0x193e37c85ac8c63 0x5f22d6c6fb0b59 0x1bbc105417d8dde 0x194636586b48417))) (q (q (w 0x1912329c6cb0d7d 0x1a1433c46458d0a 0x19e638a86b88cbf 0x19d20a6c7150299) (w 0x1c2435d46758e12 0x1ad638486f28d0b 0x18c2313c6ff0c4d 0x1c0432c46318dfe)) (q (w 0x196e381865a8cb3 0x18da349c7030d25 0x1bf431e46378dfa 0x182637e86088c7b) (w 0x182a34fc6eb0d3d 0x1bac306460b8dd6 0x189637586248c1b 0x18ea036c6c100d9))))) (q (q (q (q (w 0x19ec003463b8cf6 0x13633d804c800f 0x6a01cc0390035 0x1c8400d407980f2) (w 0xde01b801a8cf7 0x6a01dc03b0035 0x1d400d403d807a 0x1de03b801a80eb)) (q (w 0x6a35cc7570035 0x1dbc00d46bb8eb2 0x1b063b2801a8d7f 0x6a365c7610035) (w 0x1d7400d46eb8ee6 0x1bce3bb801a8ddf 0x6a37ac7830035 0x1dfc00d46f78ef6))) (q (q (w 0x1bee3b3801a8df3 0x20200dc76b0035 0x44040400f801e 0x4e00980808023) (w 0x7a040c7230101 0x11200fc085005e 0x7433d402f804e 0xde0138036803b)) (q (w 0x1aea022c7270d71 0x1ca4040467b8e52 0x1ae639f86be8103 0x1b2a35dc7330d81) (w 0x1d0c37546bf8e5e 0x1b2e39686ee8d83 0x1bd2375c7470de5 0x1d2c37b46ef8ea6)))) (q (q (q (w 0x1bd63a786f88de7 0x6a37bc7370df5 0x1354452401b8e76 0x1bee0c9886c8df3) (w 0x6a413e8667061d 0x1bf612a82df0512 0x1bfe29982130a75 0x2692380c3930659)) (q (w 0x86c0ce47038886 0x2fc384c27504e6 0x11bc37f80608e2b 0xec280472188b2) (w 0xa413c4723807a 0x17408d47278056 0x5413187148e5f 0x3ce06180f28e2b))) (q (q (w 0x1c8239fc20d0a69 0x1eda203c40708d6 0x46c2334721819a 0xa2414587ae8e8f) (w 0xa040be866c8e9f 0x13240d0819103b6 0x135427c417d84aa 0x1d660af80e08eaf)) (q (w 0x14ca3aec4d90b61 0x12e23b0c58d0b22 0x12c23b2c07900ea 0x269a258c4b500fa) (w 0xa413a44b589b6 0x1ec25c47678056 0x1dbe17785e48ed7 0x13923b9c4c909c9)))))) (q (q (q (q (q (w 0x1dee49f87778a7e 0x46a3bfc7731029 0x14fc40a478382b6 0x24723bfc77f114b) (w 0xf741ab48f3899e 0x24760af80de91eb 0x248601e80390861 0x7d24d3c50509f1)) (q (w 0xf644f6c53b0dfe 0x278c29949ef80fe 0x7cc4f1853493e3 0x27d6066842493e7) (w 0xd8e1b183690b3d 0xc3a41ec1f31079 0xdd24fbc2df058a 0x14da4fcc3d507ba))) (q (q (w 0x95413e49fb83ca 0x1ff4242880693fb 0x122424787f293ff 0xfdc21049ff93fe) (w 0x280e19b84029403 0xf1c19c80070d1d 0x1ad438b4007806a 0x1a3e31e862c8673)) (q (w 0x1ae2105c5430415 0x1e64009800f0022 0x22c04384c08f33 0x281e0818838940b) (w 0xb0412481d70415 0x95419c420b8326 0x282e28185bc9413 0x18aa506c60b0c71)))) (q (q (q (w 0x21f2179c2f305e2 0x9fa43ec4cf0ab6 0x18dc3254a0f85de 0x954144827c9423) (w 0x285630c871e9427 0x19dc35e89010541 0xff408088289203 0x6a44794a1787fe)) (q (w 0x286e1f284ba9433 0x28760d381a31051 0x1e6e3cd87710c55 0x21aa50fc4390b75) (w 0x1802510c4830192 0x1c7a511c3f307ea 0x15ac27c4a258cbe 0x28a62218414944f))) (q (q (w 0x28c3c14a2b88da 0x4dc030860708ce 0x87c3aa83011456 0xc0623685db0bae) (w 0x1762303c3d91279 0xcbc2764a2b8a9e 0x4c007803a945b 0x28c60b584bc945f)) (q (w 0x1eba519c3ef0c61 0xfbc2104a35819a 0x136c0f48534946f 0xfcc26886309473) (w 0x28ee21e837689a3 0x22da51ec4c90fed 0x1a3c0694a3f887a 0xa8a347c27f13ba))))) (q (q (q (q (w 0x100a4eec68f013a 0x102a198c3f30662 0x2906314861f066e 0x8ae112822b0379) (w 0x1ff2521c4c91021 0x3244494a4587de 0x1c5c13f85e51127 0x6140fa4a478cd2)) (q (w 0x1824198861e9493 0x1812198c6290c5a 0x28da525c3f307ea 0x13342654a4d891e) (w 0x133628288be8997 0x22fe25088d31195 0x1082250c4a11151 0x202a1fdc3fb013a))) (q (q (w 0x4437948a98ab6 0x293e00886be91a7 0x2760a3809d020d 0x24b20a3c13501f1) (w 0x226c4504a51858a 0x29561718a5094a7 0x1bea507c255141d 0xde42994a578a8e)) (q (w 0x296e0ad846694b3 0x23a252ec15b0159 0x3fc22948e9833e 0x298626d85b094bf) (w 0x1b0a52dca5b08c1 0x10f44164a638cf2 0x299622489a4905b 0x107a533c3ef083d)))) (q (q (q (w 0x18645284a6987f2 0x226c3344a6b8e22 0x29be236841494db 0x209a538c4370825) (w 0x29ce3108169048e 0xc5253ac1a913f9 0x28da53bc28f02da 0x39635886a701ca)) (q (w 0x295253cc2c70b95 0x1343504a7b851e 0xd4018842294fb 0x2a061f787c494ff) (w 0x1c42541c6170c9d 0x19e42284a858cbe 0x191435b4a878e0a 0x5dc0ff81de8c8b))) (q (q (w 0x7fe1f8845282ef 0x232a35bc56b09f5 0x4c01c449d893a 0xcf45384a898022) (w 0x27b62d789ec9517 0x2a3626a84d70dd5 0x10b2547c15701b9 0x134c5134a918872)) (q (w 0xaec11c89de944f 0x5e40ee49df9156 0x84415e4227844e 0x4c415d4a93856e) (w 0x2a5e35a8668952b 0x9fa1abc32106ad 0x21ba54cc2df152e 0x17642eb82d705b2))))))) (q (q (q (q (q (q (w 0xb5c16c806090df 0xd0c1a288289537 0x2a7e2878376953b 0x1ace21186b309e9) (w 0x9ca550c2bf04ed 0xb242e64aa38186 0x186c42145cd8a8e 0x3ba552c7270bb6)) (q (w 0x90417e815d02a6 0x1b52389c7130be6 0x5540b746d5852a 0x11043ac80ef154f) (w 0xa401380090e26 0x26f2389c5f70b7e 0x26f60b6828b019a 0x244de843d0035))) (q (q (w 0x16fc129800d0016 0x1ccc16f82bf0bee 0xc0435c45bf8e4e 0x250c51b83f70dee) (w 0x33413f866f0ca2 0x1ca4006800b0012 0x1ca612f86ba8603 0x24338827f05be)) (q (w 0xa2c129800d0016 0x1c4c2df86ca937b 0x34005800904d2 0x176c12f826980aa) (w 0xf6423345bf8bee 0x3bc0b284bc8e27 0x1ac43648a370192 0xa5446a87190e3a)))) (q (q (q (w 0x26843968029004e 0x1cdc1f7848f04a6 0x16fc3a9873b0eaa 0x16fe3788704804f) (w 0x24394c8a10e51 0x1ca23aac00d0016 0x2406689bd0e22 0x20e2394c00d0016)) (q (w 0x1c9a4dec337066a 0x15412f829505b6 0x1cec394872d00ae 0x2c00680270dea) (w 0x14542e040278012 0x2040ac84688e53 0x17cc2bd8579072e 0x3402c886111b2))) (q (q (w 0x1c3c36489448103 0x2062fd80809553 0x1204555c44312e1 0x9c02a80590b8a) (w 0x1d4c04086b8955b 0x24241848f090a 0x11ea557c00d0016 0x1640408aab9556)) (q (w 0x1fc17e408180aa 0xc02559c1611563 0x1b5455286cb050e 0x58455984b304d2) (w 0x2abc129805705ba 0x2ab437a80810bee 0x9c004800b001a 0xb7c1804ab38e76))))) (q (q (q (q (w 0x1b5455286cb050e 0x34005800904d2 0x1ccc2fb825300ae 0x17c41f08aaf0966) (w 0x1bd404085f71566 0x240058027155a 0x2aaa134c73b001a 0x15402c82690956)) (q (w 0x17c202cc0270102 0x97c02c40818afa 0x9a612989a080b3 0x2c00486d50d96) (w 0x1cdc1f78aaf001a 0xfdc13443018bfa 0x25c422386b90d96 0x2abc013830108da))) (q (q (w 0x2c0068aad0dea 0x1cec02c87530012 0x1662a48532804f 0x3e407a815102dd) (w 0xc0614a872c84d3 0x1d4c523889b0ea9 0x94c2fe85fb0dea 0x340058009050e)) (q (w 0x16ec12f873305be 0x16d44b5472d804e 0x6d22dac0270e5a 0x1cb627c84fd0aee) (w 0x16d6013843d0b69 0x652399c0c910e5 0x9a0caca230caa 0x17f416d402792d6)))) (q (q (q (w 0x1c9c013805700aa 0xae2013c25f0b6a 0x100a02ac16102b6 0x15e44886b509be) (w 0x171a2dac56b0999 0x239a02bc89b00ae 0xba413e4655911a 0x1cde0f885348e4f)) (q (w 0x2c00680270de5 0xb142e440278012 0x1d560b484bc8e77 0x245a473c43f085d) (w 0x49448b49718252 0x24ea4b8c9710622 0x49c1874aa58746 0x12ac2f94127862a))) (q (q (w 0x2ab606884209557 0xe02557c94b056d 0x15142e3431d863a 0x2ad62b086289567) (w 0x182255bc4851285 0x5440704ab9866a 0x54624185ee81c3 0x2aee0f882f90579)) (q (w 0x13fa55ec2410609 0x1c6446b4abf8362 0x2b0e1f884049583 0xa5415f892d0d95) (w 0x24b63a5827504ee 0x22da44cc8990cfd 0x21cc00d4ac58bfa 0x1b2c0d480cd0e86)))))) (q (q (q (q (q (w 0x9d414982950d7e 0x3400580090056 0x9fc06480270052 0x2c00486f304fa) (w 0x1a0449646bf801a 0x2401586bf0cd6 0x9c014800d0016 0x9c14387668d7f)) (q (w 0x17ca35fc6bf0e87 0x12f43b3c4830bf6 0x1d2c14a86cb02da 0x1d4c16e870f0d92) (w 0xa4015827505d2 0x3400586bf004e 0xb4437a894b0012 0x1afc16f86bb04ee))) (q (q (w 0x3400580090056 0x172a35fc0270052 0x9c014802b1542 0x12f416e876690e7) (w 0xafc365816d0622 0x1d2c13a8277052a 0x1c3c38886c90c32 0x9c014802b10e6)) (q (w 0x24006800b0e86 0x21ce16882768ecf 0x24b601380290056 0x1aec49687670de9) (w 0x2c00686bf04aa 0x5b418047678012 0x1c4430c83110e96 0x9d413b82bf0b96)))) (q (q (q (w 0xac3b3875305d2 0x1bd43a180270052 0x1afc12a86bb125a 0x26004800b001a) (w 0x28da005c8990621 0xf0c1f3400d819a 0xfd435a40278986 0x226c33f402984b2)) (q (w 0x17d42c685f28057 0x50c0a285e48603 0x160425485f48287 0xf0e1f08532828b) (w 0x15bc29946bb88c2 0x121421046bf8722 0x12642f2474387ee 0x1d4e176862a8e97))) (q (q (w 0xdc23b3c4990841 0x156c2f1492d87ca 0x1d9e1fb87669543 0x172a563c89b155d) (w 0x64c0de4ac98596 0x121420f4acb8492 0x17e42f84acd87ee 0x2b4606680e6959f)) (q (w 0x64c41cc1911071 0x69c11584f295a7 0x6f410286208457 0x20e20deca1d104e) (w 0x6f237dc86d0df6 0x131c56986fb0456 0x8ae24784ba837b 0x9cc13b82930339))))) (q (q (q (q (w 0x134c2be85009073 0x2b56098811c943b 0x248256bc12f0235 0xeac1ca4ad98872) (w 0x2b660048ad895b7 0xae256ec44501e1 0x147a56fc13b0262 0x244204ae18ab2)) (q (w 0x153e004854e9083 0x210a030c00900c1 0x2445948438012 0x23f600488fc9167) (w 0x26ea4f1c00913c5 0x2439149bb8012 0xf6004803c8e47 0xea490c0091241))) (q (q (w 0x2403c403b8012 0xe6004803880f3 0x101a03ac00900e9 0x244f844078012) (w 0x1d96004876493e3 0x20f203bc00900ed 0x244f9483d8012 0x28be0048a2e93e7)) (q (w 0x2a22515c0091455 0x2454d4a898012 0x26004886e9537 0x1f5a437c31b14d1) (w 0x1ee2534c7f514ea 0x9f413f81a9019a 0x3c3654ae394d2 0x1b2e3c380110026)))) (q (q (q (w 0x1822389c71308c5 0x13b2572c02904ae 0x6d2012c0250046 0x13e428084ed8a0e) (w 0x1c8c12f89ed064e 0x27b613184d304c2 0x26dc441815f01b9 0x175c16a88b295cf)) (q (w 0x96c35a4ae98bb6 0x193430484cb020a 0x8b4312862d104e 0xf2c0a480990242) (w 0x1a1422881ff0bca 0xee409d80608997 0x7fc329871c8c4b 0xa4c14a802e95d7))) (q (q (w 0x142e285888e95db 0xb3e16682cf00c1 0x14e2577c25f04e2 0xb444c94af183e6) (w 0x2bd6193853295e7 0xd5e1ba835706ed 0x130257bc0c30829 0x2be6413814307ce)) (q (w 0xce61fb83390e95 0x1e523a5c8b50d5d 0x119a278c99909e2 0xc9419f4afb8232) (w 0x14c2008a9f15fb 0x167a57fc093011a 0x19ec26d85570b12 0x1c40288073017e))))))))) (q (q (q (q (q (q (q (q (w 0x17f420a80930122 0xc9428788af0bf6 0x186c57f87910826 0x2fc42f467b80a6) (w 0x2bfc3c884150cf6 0xca41b8467b8c36 0x25bc486485f929a 0x24c048805100a6)) (q (w 0x223430185e0915f 0x1eb42ac84e70d9e 0x21d445783970b72 0x135428187a10106) (w 0x1314039805309a6 0x217a2dcc67b0c36 0x14c57e843d0a1e 0x16e433d8093011a))) (q (q (w 0x10622dcc67b0886 0x1a6c1f34603817e 0x217e53e83e68cf7 0x14fc2734125824a) (w 0x16e62dc87a490eb 0x12f2457c1190575 0xe4c230416782ce 0x2536174884a921b)) (q (w 0xc3a352c6a50b61 0x97c4d74a7d8592 0x26be2dc84630b62 0x1286468888d0941) (w 0x14ca17ac2f50bc5 0x11442e383790a7a 0x2c0622188ac95ff 0x5b445386c30981)))) (q (q (q (w 0x2b02582c2e91607 0x10f44474b078d62 0x11044564b098a2a 0x223c22089649617) (w 0x103c07744418a22 0x3244478293144e 0x107c21087870682 0x23c04683ef1286)) (q (w 0x212a047c6b10a22 0x25d43c3828b13b2 0x1e6430d89ae81df 0x1bc03984830912) (w 0x23c3c8440f80e2 0x6dc220879501de 0xa4c0e781cd032e 0x19ac35886c9081e))) (q (q (w 0x23403887190e3a 0x23e28882e90122 0x178a077c5490bad 0x23e3d282e9011e) (w 0x732207c48911a9 0x24404681cf02fe 0x110646f840e8843 0x10840db89ed0b61)) (q (w 0x17f42ab8293039a 0x1e9428885a30b3e 0x144029808f0ab2 0x24c048808d00e2) (w 0x16e4352408d8b72 0x1e0c15985b0811f 0xe4c230853b08ce 0x186c2dc804f002e))))) (q (q (q (q (w 0x6a436e404f811e 0x178c3ce8719098e 0x1e62047c5590ad6 0x1c40398441009e) (w 0x14f4174808f00de 0x18a2027c08d0f16 0x13c3d24421848e 0x1ea402880530aae)) (q (w 0x14cc1c986a4809f 0x13c17485b9011e 0x11043cc808d0f16 0x1bc03880730f52) (w 0x1e7428185fe80a3 0x15642ad859f0b42 0x14e2ef80930122 0xb140e889930f1d))) (q (q (w 0x1b942e48521057e 0x14c2f187171136 0xc1402887a10992 0xba403885df00de) (w 0x17fa028c04f0f52 0x23c2cf85a10a1e 0x13c028853f0f42 0x177c04980910f52)) (q (w 0x13e046878b05d2 0x13c3d2855912dd 0x14e2fe895080a3 0x1e9402980510f39) (w 0x132430a4051809e 0x169404187a10a7a 0x140c2fe8ac50ad6 0xba4049809112de)))) (q (q (q (w 0x28da027c051009e 0x13ca029c7190d62 0xba426381a91162 0x1e7402787a480df) (w 0x2343c5805100de 0x14617685e4809f 0x130a038c2030495 0x82418b4073874a)) (q (w 0xbb44614083840a 0x23e4c385e2811b 0x211a101c57311d5 0xa4c4e6420584be) (w 0x168c2b688ee85db 0x13c3d680930122 0x1eb43d285fb0a1e 0x143c4d94091809e))) (q (q (w 0x1eb436c84f10127 0x13e04887a5009e 0xa4422280c313d1 0x13c616f89228123) (w 0x14d22dcc0c304ed 0x111420a45c983e6 0x186e16885dc8c2b 0x6d2352c1810339)) (q (w 0xa4413a46d9830e 0x224449d46dd8186 0x1e2e0b489108f0f 0x107a3c7c2ef13f9) (w 0x445174791891a 0x1e7602788b88f2b 0x3c00980110e45 0x4c3604723809e)))))) (q (q (q (q (q (w 0x1b060278011001e 0x2a3a3d0c4d31519 0x8dc52447a5814e 0x1eb626d8af08f53) (w 0x27ba309c4cf0c25 0xc7c003484787c2 0x1e6e3a0879a800f 0x2b4a447c0351539)) (q (w 0x16a457248b98046 0x11e402e847c8b53 0x13c096806088f3 0x1dee28b877a88fb) (w 0x1e52475c28b1299 0x23be11f8795809e 0x218a488c0430399 0x8cc0e6492382ba))) (q (q (w 0xdd41d8833e839b 0x3c37a494d86e6 0x254602780110026 0x25963e885c30f7d) (w 0x25be25685810bdd 0xd141a1867110a9 0x25d61f7883f0b5a 0x118409883b50901)) (q (w 0x2a224c9c8ff08d2 0x29424d7c04f001e 0x17ba4e6c28b05be 0x248e02785f31246) (w 0x12024f6c0a70235 0x4c408d49ef80b6 0xbf2517c46908c2 0x16fc2e34a4982ba)))) (q (q (q (w 0xe5a546c3ef1513 0x9545444a8f875a 0x1dde2648776953b 0x114411683cb0ad1) (w 0x223433c85e50bc2 0x15a62ad806e8797 0x1dba569c89b0e75 0x2bc639d8ae591ba)) (q (w 0x17a24c2c9851049 0x2612586c6b50e2e 0x6bc0e54b0f8ab2 0x20bc46e873a9623) (w 0x2c4e0e8852091bb 0x171c58ac94f0e09 0x2c6606a8074962f 0x4a41a2854710bd))) (q (q (w 0x171c2e5822b066e 0x1b2449d8917083e 0x1c7435386b11136 0x123c1f787190e2e) (w 0x2c760ae80ac9637 0x168206dc0db00e9 0x15e42f74b1f849a 0x2c8e02183709643)) (q (w 0x118a506ca0d0169 0xd3c2164b2582b2 0x2ca608882ba964f 0x27b2592c1611649) (w 0x161c2fa415782ae 0x641c781f693db 0xf5c19383949657 0x16bc0af8a5c965b))))) (q (q (q (q (w 0x11cc54d8a2a94bb 0x7d2597c04f08e2 0x14cc29b84db0472 0x179c4b089c09663) (w 0x2cd62d486229667 0x13f43ab823f0369 0x5844f2423f8b5e 0x2cde05080dc93cb)) (q (w 0x4c40ab4b39885e 0x11a444584611677 0x293a59fc3db167b 0x372527c04f0026) (w 0x3762168435087e 0x2d06027854f0a69 0x2d0e25d8a3110bd 0x86c5a2c13b05b5))) (q (q (w 0x2a8e5518275168f 0x2472167c04f059d 0xee420c4b498856 0x12ac4a94b4b876e) (w 0x234a4a9c04f0952 0x9da469c04f0026 0x2a6c2ec8b4d843a 0x132443a4b4f809e)) (q (w 0x188c07e862c90eb 0x2a8e0618aa281fb 0x105a09ac1350829 0x11ac0304b518876) (w 0x14da5a9c04f08de 0xf427f4b558a92 0x1e5400780130022 0xfd44154b57809e)))) (q (q (q (w 0x56456a4b5987e6 0x210256ac2bb056a 0x13c2a74841809e 0x18602780608a9f) (w 0xba431c04f10c5 0x13c421402f809e 0x22ce02788b29087 0x221a47ec04f11f9)) (q (w 0x13c4f14887809e 0x26ee02789ba93c7 0x3a009c04f0025 0x13c008400f809e) (w 0x27c602789f08023 0x27ca41ec04f1079 0x13c51549f3809e 0x2a6e0278a9a9457))) (q (q (w 0x2ba2004c04f0011 0x13c5774ae9809e 0x2bb60278aec95df 0x1852027c04f0c49) (w 0x15c400746158176 0x19d44df46258ade 0x1c9a5aec71716b7 0x2d7e14482570342)) (q (w 0x1324487853f0dc5 0x9c44b682768dc7 0x18ae1bd862a96c3 0xb5616a82d300c1) (w 0x2a6a0f7c1ef0021 0x176c2eb8b638aa6 0x175c23a8a9a96cb 0x110c0494b678bb2))))))) (q (q (q (q (q (q (w 0x23f45b18b668127 0x278616989e096d3 0x1184088838b00c1 0x16441104b6b88c6) (w 0xc1c4614b6d8b2e 0x9cc06088b296df 0x2dce168861b16e3 0x2ad22eac5d516e1)) (q (w 0x6340fa4ab58ac6 0xe20fac5370a66 0x29425b8c4d709aa 0x6a44cc2c51132) (w 0x2dd6009800f0022 0x168c2cd821904a1 0x3c00986ee8433 0x2de611985a096ef))) (q (q (w 0x2c9a5bdc3550a01 0x15ec5674b27886e 0x2a1654282a296fb 0x26ba5bfc5f916d1) (w 0x26dc44184af095a 0x2e0e11e81b49703 0x2d42503c0ff140d 0x66c13c4b518186)) (q (w 0xed44dd8a9b04f3 0x10ec5a880c3082a 0x2e1e21d8af6970b 0x2c425c4c5af04e9) (w 0xfc43f94b11832e 0x119a5c5c93b0806 0x21ca5c6c713127a 0x15542ec487384be)))) (q (q (q (w 0x445bb4b8f85ae 0x69c2af84f296ef 0x2e4e11e83049723 0x278c594c2cf1651) (w 0x2e5612f85350a96 0x16c25cbc3b90a65 0x23fc2304b9989ae 0x2e7624787f89737)) (q (w 0x1fea5cfc48f0fe9 0x9c25d0c81b091e 0x9444c14ba38526 0xf8403f861b1307) (w 0xec428988311736 0x6419f88ff00be 0x66457743b18a1e 0x144c030841512da))) (q (q (w 0x444418838506d2 0x22a4408496d8e26 0x2a84464877a9153 0x2064408880b102e) (w 0xcbc2ee82dd1193 0x25b423083910a0a 0x2e6e1d887130556 0x1eb44088777102d)) (q (w 0x1c6436985dd065e 0x206424182dd0bca 0xaac5cd83d912da 0xec628783b10e26) (w 0x46c18184a908c9 0x5419f88ff00ba 0xec403f807d0032 0x1f5c1f787d48eef))))) (q (q (q (q (w 0x13ce26784f292db 0x4b45cdc3690829 0x543898ba58236 0xec63bb83b100fa) (w 0x1d1a3bbc12d0235 0x5642324747802a 0x1743a3846582c2 0x1d1e00c833f11fe)) (q (w 0x2e9e12082390a69 0x23225d4c9611431 0x119a5d5c2dd0f5a 0x2eaa5d6c5dd0556) (w 0x58400882f90c36 0x23fc23085050a1e 0x1d1e3a383b1065e 0x2eae17c82fb0021))) (q (q (w 0x1d1c00a8ba51719 0x136c5d34ba580f6 0x29ea5d2cba5175f 0x2e940084bb1942a) (w 0x2e625d2c3b1164a 0x6641104bb384ca 0x8e419e8061176b 0x2e3415581110466)) (q (w 0xec43a38b250022 0x2c940088baf174a 0x17c16d43b18762 0x1dfc40d42db80ba) (w 0x1dfe21884b88e8f 0x168428785eb0bfd 0x2e96119824106ca 0x16c25d7c70d0e75)))) (q (q (q (w 0x28c3bb4bb7864a 0x23fc5d284608eef 0x2ee62f585d6974b 0x10c40ab812f0bb9) (w 0xda403f835b0972 0x119c5d284611772 0x17725d2c07b11fe 0x209440b4bb995ae)) (q (w 0x1c5c5ddc89b1022 0x2ef624188190bca 0x4c007872f067d 0x23fc418872f88ce) (w 0x2e9447f84650606 0x2e965db80768607 0xec42338119055e 0x234a5dbc30311fe))) (q (q (w 0x20c40078bbf8a1e 0x11825e0c8ff08ca 0x2f0447f82dd177a 0x1d925dbcbb70a1e) (w 0x2eb45db47659242 0x2e6a181c30311fe 0x2e340ac8bad8eee 0xa4413943038606)) (q (w 0x204c2ad880c976f 0x2ec65d8876e9783 0x2f0e49e832300f1 0x16c426e850312a5) (w 0x118417c88310026 0x2f145d28304978b 0x4645e182af164a 0xc0e18183b1171a)))))) (q (q (q (q (q (w 0x1f42534ca690f8d 0x2866409880d1432 0x10c24bbc26312ed 0x2e964ae84390142) (w 0x2f1600783d915f5 0x213c5e1cbc308c1 0x2f264b08aa0978f 0x2f2e12089fb1661)) (q (w 0x2cc2397c8ff0e5d 0x211c1f08afd00be 0x11945e5872f08c2 0xda442d472f91fe) (w 0x1cbc120882100ee 0x118a397c3b10606 0x1cbc17e4847975a 0x208403b472f964a))) (q (q (w 0xac4233485b8482 0x143c3794bad8a6e 0x216c5d683e10026 0x23fc2328afb08c2) (w 0x119639783030762 0x13a6274818f16d9 0x1dc5d6c079177d 0xc0c1d8890d109e)) (q (w 0x12e25dfcb250e5e 0x185420a8b3710ee 0xbe442d836906b6 0x1cbc18183b100fe) (w 0xc0e5df8465164a 0x2f141d8833b1759 0x2c943978bbf0606 0xb3c13b430388ca)))) (q (q (q (w 0x4c40ac811a8763 0x12a45bc801288cb 0x11a40b085eb0bda 0x11a230ac01708ca) (w 0xb400b872f88ca 0x2ef242dc30311fe 0xb7430a885b0a1e 0xc0c016836511fe)) (q (w 0x1fb449d87f88c2b 0x1b5e36b861710b7 0xbfc2f58a9b0bb1 0x5c232861508d2) (w 0xc0c1da88ff005a 0x185628280aa88cb 0x1ec49e84690236 0xc0c232846f00fe))) (q (q (w 0x56449e846888cb 0x119417e487780fa 0x2de44a9446590ee 0xd9428785ed0bd6) (w 0x55c234446588ca 0x119417f4b258866 0x2cde1208b7888cb 0x1f7c3e78a751015)) (q (w 0x22843ef4a758cd6 0xa1c53a870b102e 0x2e9c26d80770e2a 0x29d6289850505ba) (w 0x3c414c871500e9 0x29d417e8a4902a6 0x28e42b688610a26 0xcfc208846d16a6))))) (q (q (q (q (w 0xda41da856d1042 0x3c6181846506d6 0x54e4d184b500e9 0x3c417f436b8a56) (w 0x2f2c0b082fc81e3 0x119418180f108b2 0x119612085ee81e3 0x14ae3eb80cd0f61)) (q (w 0x292609c813b04ed 0x248613082631241 0x29d63f783ef0ff5 0x1cbe00b83930e5d) (w 0x26ba186c30d0fad 0xb41814b7982ba 0xec612f83b0975b 0x1bca5dfc4a50859))) (q (q (w 0x66415d8bcd8232 0x97c16783b1041e 0x2eb420880f116a6 0x21da5d6c303076a) (w 0x15e41f1487782c2 0xbe417d80130952 0x2ef616e8bbc979f 0x2e9c410856f0025)) (q (w 0x2f3c1928161177a 0x2eb4191832106ca 0x202a5dec99301e2 0x2f4640887cf0ad2) (w 0xc8c5e78bd39032 0x14141b28bad0642 0x14e25eac0f10a26 0x210c5ea8bd783d6)))) (q (q (q (w 0xc8c0788303177a 0x882078cbad064a 0xcec07843038336 0x2652078c50f175a) (w 0x20943ee4bad864a 0x2ebc3ef47dd8b96 0x213629f877b109a 0x15ec2f885970485)) (q (w 0x13740c680110312 0x211c03e893c8313 0x984379459788c2 0x12a40c485b11346) (w 0x211e28283010956 0x211a5d7c00f0235 0x11b4016484781e2 0x1f7c17788c8977b))) (q (q (w 0x2f5617187e09193 0xcbc28288c91031 0x156c4174847908e 0x23263f0880d1026) (w 0x206c3a388231049 0x38407a4747902a 0x260a070c0f90e2a 0x3d625c807f07c2)) (q (w 0x3e6230859711fd 0x29bc2cbc15b0eed 0x28544974715971a 0x17430a8782942b) (w 0x1c5419f88ff08ce 0x211c5de80f906d2 0x1ec2c4898281f3 0x1ddc13b461580fa)))))))) (q (q (q (q (q (q (q (w 0xb6c233819d0e2b 0x211e19f88ff00be 0x211c20a80bf0de5 0x144c1b485b109b6) (w 0x3c407c83010956 0x105405286f294df 0x1d8429a88ff0316 0x15b42f88a6f0b5e)) (q (w 0x2961b480f101f2 0xc020c5ca3900e9 0x84413b4a6f81e2 0x11642d78537041e) (w 0x2d4c2088a6f080e 0x3e4052856d005a 0x11842cb8466814b 0x18451c86f2880f))) (q (q (w 0x211a5ecc0c5017e 0x119c29989ad09b6 0x211e19f88ff00ba 0x2f6619e8bd90829) (w 0x211e07c8369108e 0x15c4312856f11a5 0x260a423c0f9108e 0x2f6403d833f00be)) (q (w 0x3e41b28369014a 0xdac52d4bd9908e 0x211e07c884717b2 0x42c08a818b00c1) (w 0x211e28988468317 0x85410b87250a69 0x1bca392c5a1041a 0x15c4312856f0022)))) (q (q (q (w 0x1c925ecc5ff0e4a 0x7a429c47258bfe 0x98c0564bdb89b6 0x1d408a846902be) (w 0x2f64392836b17b6 0xb42088b5306ca 0x29605280f9108e 0x45626d81ef0a69)) (q (w 0x1dfa0f7c56d159d 0x7d43c180a700fe 0x17c230846714b6 0x2ef419f88ff00ba) (w 0x7d419e8a9a83eb 0x7bc07785dd0b1a 0xda407880a5177a 0xa92052c0f906b6))) (q (q (w 0x3e6171876f144a 0x2e620f7c3db1279 0x7bc23041f584c2 0x6c4280436b8bea) (w 0x79429a47258b0e 0x8ec29c477f8b06 0xa64384423b8a66 0x28605080388f07)) (q (w 0x211e1f782551341 0x20fa4d0ca9b0bb9 0xb7c5344a2584aa 0x1dfc0304a698fae) (w 0x29be2558a6e8eff 0x2b3e3fa89430f71 0x1aea1e1c3910785 0x20bc18646bb8722))))) (q (q (q (q (w 0x291652287f0861b 0x1f6a5cecb9d1031 0xb7c3f14bbd85c6 0x29e053803897b3) (w 0x232650c89611191 0x22824b0c1a9131d 0x2b9445048f791ee 0x9c414a80c6931f)) (q (w 0x29b44504a1984ee 0x1dda5edc96115cb 0x2e3449e8bdd80fa 0x232440d4bdf880e) (w 0x29628780a49193 0x1daa5f0c4070829 0x15a43f5476b80fe 0x26525f1c7e90f8a))) (q (q (w 0x1eb44188a6f0312 0x29447f8afb0de6 0x3d4230418981e2 0x17c3d6861b0c2a) (w 0x3d657d833f0de6 0x205c30ac9270ef5 0x7b415a82bf1022 0x118452d84a30022)) (q (w 0x1bcc3d6818901ea 0x2bec12f832f0a26 0x186c1b280f111fe 0xb42878505014a) (w 0xad40f386f281eb 0x97c19e82cf00c2 0x3c420a80c5017e 0x6261b480a501ea)))) (q (q (q (w 0x16c40f381eb09b9 0xcf41678061056a 0x29407880c504be 0x62428480f5082a) (w 0x27441d8418986d2 0xed42088b53059e 0x3c412f80f50312 0x7cc15e40a5814a)) (q (w 0x62613385b081eb 0x118c1d5811100c1 0xfbc43e492788c2 0x1f2c2ad87cc93a3) (w 0x3d613280f494df 0x26c24e4c2651391 0x262a22fc5af08be 0x8ec00949b18bf6))) (q (q (w 0xad235dca5b0d76 0x2eb40524be5859e 0x21364268810975b 0x2eb41978505102e) (w 0x29419183250d76 0x16ce2d987b297cf 0x2f9c2338a5b1771 0x2941918017175a)) (q (w 0x1c5656b87149773 0x4a5dcc50f1771 0x2925f3c4a3094e 0x1a9c42d4be98676) (w 0x120c40c85e10e32 0x1d842ec485b8956 0x4c5f4885a97d7 0xf0c11d855917ce)))))) (q (q (q (q (q (w 0x2ee422c832f1042 0x2a4a11dc0a5064a 0xf0e22d8b5304be 0x141440b88ab1099) (w 0x8ec22d80f1065e 0xed45f484810276 0x15ec58f40f19772 0x12ac2fc83650026)) (q (w 0x3c442180a50952 0x15a43e740a59772 0x14142898bd281e3 0x296287823b014a) (w 0x8ee01e80390865 0x1f821b2c4cf09e9 0x83c5f2443385be 0x1f12410c3b104be))) (q (q (w 0xb8c5ec484d8352 0x2fa4052899290b7 0x2454d84e8963f 0xcbc49f81f90dae) (w 0x2faa004c33f0032 0x2bf4004883b0422 0xd6c1b48b251086 0x11cc5d6811b00f6)) (q (w 0x29458f8469002e 0x23fc5dc83b5067e 0x1414004c50f17d2 0x4c08b8468814b) (w 0xaec11c81f68237 0xeb416781f99156 0x17c4f7421188d2 0xd6e1c68078867f)))) (q (q (q (w 0x1cda1b4ca9316a5 0x3c469438d8ae2 0x4ec1d6848089d3 0x2a4c15b846916a6) (w 0x105a36bc119109e 0xd2c19647378142 0x464108884e91a7 0x2d4c20c421184be)) (q (w 0x237e46f85e293df 0x2c82457c267115d 0xd6c4184afd8952 0x2c7e5e2884e86b7) (w 0x2062592cb5308c5 0x3144f74bad85d2 0x10d41b0842e93df 0x2076222881c86c3))) (q (q (w 0x2ee619b854509c9 0x140d1834709e9 0x68e5648752800b 0x29f23a9c20f0d49) (w 0x210c5b542498492 0xd401984f494fb 0x28e441d801a978b 0x7ac0304bd383d6)) (q (w 0x69c2b389c097cb 0x209c5648620834f 0x130a4e0c493092a 0x1c025f3c08b010e) (w 0x4445f2470189b2 0x97c5f4c2b7056a 0x8bc29b4beb859e 0xf9a2d0c9830b42))))) (q (q (q (q (w 0x11c41dd49838d32 0x2fb62a4838b07da 0x4925f7c45d0575 0x101425e84bb03f6) (w 0x3c52741259086 0x7ac5f78536949f 0x123c5e94bef96a6 0x2fbc4278b6b14e2)) (q (w 0x2f4e24182cf04be 0x2fbe04380890629 0xfb419e846b0775 0x2e6a1ddc54b0716) (w 0x2e6e5a989ef018a 0x234e26c839311a5 0x2daa5dac1e91769 0x208c2e64bf196a6))) (q (q (w 0x1bb45dc482394ae 0x213c3794bf38a8a 0x47c03084811472 0x15642b388270c42) (w 0x2fd63d187790e92 0x257c44d81a71381 0x2fde41187190e2e 0x26a65f58bf51351)) (q (w 0x1f7a5fac66b12c1 0x2fcc5fb89a917b6 0x2e74249849511a6 0x131c3d187790e92) (w 0x205c41187ed014a 0x1eb45e649a98906 0x14dc0e882a4979b 0x23dc38285590ce6)))) (q (q (q (w 0x1f7c17182c51142 0x234c23480fb179a 0x120c4d4838b173a 0x1bca4d4c817014a) (w 0x5a425f4bf7915e 0x1ba25fc82707ce 0x188435084bf0aca 0x1b240d38ac9009a)) (q (w 0x1c5c38e895f1136 0x1d2416e85e50e32 0x16825fcc7a30ef2 0x45c56345a18bfe) (w 0x15c42f084e90e2e 0xfb42d085590ade 0x2fe45f5805f0716 0x208c263825f17e6))) (q (q (w 0x1f7a2d0c7cf102e 0x1f3c4d485a1131e 0xa922d0c7ed102e 0x19cc07d800503be) (w 0x1c2c382846312be 0x47c53c82c70902 0x1a3432d85170c42 0x69a163c8270c5a)) (q (w 0x131c16385671162 0x16862d0880a858f 0xeec5e9855900dd 0x29e64a287bc9353) (w 0x179438e86c9103a 0xeec5f582dd1352 0x2fc25a823a9353 0x2e7421b88d3082e))))))) (q (q (q (q (q (q (w 0x26a43ef8bb10906 0x1f3c2d0881d0f7a 0x8ee40b80a51016 0x1b5a0d1c2eb0345) (w 0x99441e45a184ce 0x8ec5e8483d89b6 0xaec08b8abc8477 0x1bcc4e482651472)) (q (w 0x29f416981eb115e 0x231434683469353 0x1ad436f862d07e6 0x954334866d0ace) (w 0x131c0d4896100de 0x1e8c3bc89a90fbe 0x1254249848f0f9e 0x120c5ce80a511a6))) (q (q (w 0x11b4538468d8fda 0x1a360528b9d0d1a 0x7ac51c883b17ed 0x26842ec88430b1a) (w 0x8ec0528bed1536 0x1dbc5fa87188b1b 0x1f3c2c687df1353 0x8ee405823b0d1a)) (q (w 0x202c11d80f11021 0x8ee34d84be81e3 0x18844af81a7104d 0x171c5f988230e16) (w 0x2c943f68493092a 0x1e8c3bc87490906 0x44408f853d098e 0x69c4658af88b1b)))) (q (q (q (w 0x257c44686c90d36 0x1c2c382870f0c42 0x1fb42e38bf31046 0x131c3d187790e92) (w 0x205c2c6811f0a7a 0x278c5cd880b0f9e 0x16365e880f10a9a 0x2fcc41182f3058d)) (q (w 0x1fb42478493092a 0x131c3d187790e92 0x2e6c24187df102e 0x152c578811f0f9e) (w 0x14f4405854d13c6 0x16343ef881701e2 0x2a6c2ed42c797a2 0xb1c2aa85531086))) (q (q (w 0xc0a078c0f10b22 0xb1e166824f03d6 0xbce12f8b2900c1 0x46a181c11108d1) (w 0x13641c986bf071a 0x1b5c58e800e8b1b 0x4e4030468d84ce 0x1eb2465c38b0daf)) (q (w 0x22843ed47ad8716 0x13641c986fe9393 0x442b881148dff 0x11a2563c4db0d7e) (w 0x15341634af1979a 0x2be614887bc858f 0x1ce039816d0169 0x62258ec2271215))))) (q (q (q (q (w 0x144c078418992aa 0x278c2b889fa81e3 0x4bc5c6841892ab 0x3bc2eb88b3110e) (w 0xad2097c46d11fa 0x19c4141488783c6 0x8e415b48fd8dc2 0x3c607888189653)) (q (w 0x2db25cdc38b059d 0x120f3c1e70332 0x180434d84bf0922 0x187c31081bd0d12) (w 0x16442ee4005898e 0x152c3d641bd8bb6 0x1a261a088c4897f 0x1efa3d6c44515ed))) (q (q (w 0x248257bc7b11142 0x66c0304921938e 0x2cbe59780ee938f 0x2db611b8185036d) (w 0x2f3623882d50bb1 0x153c23988410bb5 0x2f4e06b803897a3 0x2eac009800f0ded)) (q (w 0x17e45974bed85f6 0x2fd614c8272965f 0x1f5a5a1ca051685 0x17ba5fbc7fb1142) (w 0x16c4f74bf9894a 0x117e22f830093df 0x26e608c89b9115d 0x1aee26c83930d75)))) (q (q (q (w 0x1da5fdc7770831 0x1eea5fec2f9107a 0x162c4954bff920a 0x4c49a458b8bde) (w 0x2e3c4214935975e 0x2d8c0de458b8b16 0x15ec5bc41bd9256 0x2fe41b08afd0602)) (q (w 0x2ffe5ff87f696f3 0x3006427833f0421 0x26bc1a780dd002a 0x21444e2836105f2) (w 0xda622d83689807 0x1fea22dc4a516f1 0xd0c59a4b79904a 0x1f7c5298816966b))) (q (q (w 0x144c4b087ce980b 0x301433487df1016 0x301e57e84e8980b 0x1afa604c57b0be1) (w 0x17e42c546bf93c6 0x1164077458b81e2 0x6f2605c23916aa 0x1a8c1a281c9024a)) (q (w 0x1bc441f86c70d9e 0x17b460588110c62 0x9542c5848312a6 0x202c26387a30e92) (w 0x4bc3f683ef0fbe 0x30142fc845b0ff2 0x2df44a9412581e2 0x3c460281250602)))))) (q (q (q (q (q (w 0xe442c68af0824b 0xa1c0c78aee837b 0x1b4c335885510ea 0x2094544870b07f2) (w 0x1e8c3bc874908d6 0x1820e4c53f098e 0x444155838503ce 0x213c231846106b6)) (q (w 0x20441de82dd0392 0xbec2748591037a 0xca45e741c985f2 0xb340f343298656) (w 0x1841c2846083cf 0xca426e81e716a6 0x72412989ef0b62 0x202c0de8b270ff2))) (q (q (w 0xbe417d84e9102e 0x2940788595024a 0x25c43fc41c98b22 0x9f404f8c03000a) (w 0xa240d48b910506 0x1dec3e78193066a 0x18642898bb910ea 0x195c335895f0d92)) (q (w 0x1c3c38886d30d4e 0x6f440888250e16 0x1d242c881c90fda 0x202c26387a30ef2) (w 0x15e41de82dd102e 0x49417c82fb09d2 0x24143de400581e2 0x9c405780c3050e)))) (q (q (q (w 0x190c43a818f04ee 0x2094166870b0da6 0x2bf20c9c7f916a6 0xbe417d84e9000a) (w 0x2412002c0f1024a 0x144c3de874f015e 0x4940c9881d0832 0xc020c9c811102e)) (q (w 0x14da002c0f1000a 0x15ec17c838d08be 0x16444c541bd83e2 0x6443e741bd837a) (w 0x1b4c289888f10ea 0x2a24385809f0282 0x209451b841f097a 0x1e8c3a487ed07de))) (q (q (w 0x1abc29f87f9098e 0xb3c44341418d8a 0x64c00483b70aae 0x97c48186410282) (w 0x1fe424188171016 0x204417c8223094a 0x4940028953037a 0xbec603400581e2)) (q (w 0x262fc85f305f2 0x254c0a0c2f916f9 0x49400280098012 0x2fec231400581e2) (w 0x1fa442685b281e3 0x1f5442689fc824b 0x6f61d684688327 0x4ae0a7812b175d))))) (q (q (q (q (w 0x53e17d85a100e9 0x11820e4c9611015 0xe2c5cb41e78772 0xca61ef8b3e8603) (w 0x1eea195c07d1561 0x25843e6435b82da 0x28cc3fc43859012 0x1cec16f8a84871b)) (q (w 0x11a21fcc255058a 0x1fc222dc4611676 0x1fda22fc7eb0ab6 0x1f1a2abc7fd0ab6) (w 0x5fc01d458b9502 0x16364b1828282ff 0x30c14a844701c1 0x16ce2478bb081c3))) (q (q (w 0x29ec2f6c66712c1 0x2282367c7c70f6a 0x2e7c4c747cd8e16 0x21362878004907f) (w 0x176a42ac0fb16b5 0x210c5b2490596c6 0x100a4f7c5fd171e 0x16cc3d94a339506)) (q (w 0x1fbc3f887c50fca 0x1f16247898e8b67 0x9542df46cf8d9e 0x291445084c70b7f) (w 0x25d2367c6cf14f7 0x131c5ea82550512 0x206c3e887fb1742 0x1b3c3a6877d0f4e)))) (q (q (q (w 0x2c6c46b45b38b66 0x2a063f187e10d9f 0x1f6c406883f101d 0x1e3454087d6907f) (w 0x1f143f24a858e62 0x2bc63f787f11563 0x1ed430c828b14a1 0x263c450848f0e22)) (q (w 0x211c3df4b3b85c6 0x2cec3fd8ba1108f 0x29ee53d881a9677 0x29ec57885c31675) (w 0x2a043ea4b3f907e 0x2a06398878d0fae 0x20fc53d84491675 0xa542d94b5b95e2))) (q (q (w 0x20fc540883f167e 0x27222d9c5bd12d6 0x203c5de87b914d6 0x16ca535c7db101a) (w 0x2bc43ea45b3909a 0x2bc658d88d49503 0x2cfe5408b5b1509 0x2cfc14a884d0b81)) (q (w 0x2a0459d8a7a967f 0x2cfc542ca81150a 0x16ac42982729677 0x10f459d485384a6) (w 0x19ac43a8384967f 0x23243ee870b0da6 0x63c35281830a6a 0x120409c8a491072)))))))))) (q (q (q (q (q (w 0x2a7c2c9858f0766 0x2bb4490834b005a 0xcfc2d98b450526 0x213459f85c1085a) (w 0x23f446245b39676 0xa4c3e182e90352 0xd042d987e3050e 0x10bc21685c10192)) (q (w 0x16ce59d884d167e 0x1704143829514d5 0xa5c2e046a5887a 0x2134352883e9193) (w 0x4b406345b38b66 0x1a741f340c78146 0x17042248a848d4b 0x21344b348fd909a))) (q (q (w 0x1fd247ec8fd12cf 0x1c1444688c312ce 0x20344078bbd1392 0xa5454248fd91fa) (w 0x10ba4b3c8fd107e 0xa54231843d0f4a 0x16ce4b388fd0b66 0x1bc412a89290f85)) (q (w 0x257c534819307de 0x1f7438587050cd6 0xfbc54e4193927e 0x1fa440487f50a7e) (w 0x64e49f81930fb6 0x23f612a8a9712c1 0x156446c82930325 0x10f42de828705ba)))) (q (q (q (w 0x17cc430884d1366 0x25920c9c5b30bf6 0x16b4338884b12c2 0x1fbc3fd83ef04aa) (w 0x24fc0c987e1101a 0x16f414382dd11b2 0x17cc42689b3087a 0x27320c9c5b30bf6)) (q (w 0xdb22d9c7110c32 0x1b424b2c34107ca 0x1702368c2550516 0x199c3684967852a) (w 0xa2c3f287b314a2 0x17d24e4c2df0f66 0x1f143e04a858656 0x133c1c24b3b8f6a))) (q (q (w 0x294259fc66b0c62 0x1f045ec87d30bda 0x22840158a54968b 0x275e4eb87e48057) (w 0x64a52ac647020d 0x1a9c429419393de 0xa5446d4b5b8e32 0x92e125831291b7)) (q (w 0x13ca5b1c48f1395 0x179a279c55f035a 0x1d525cbc2eb0ace 0x22418b4baf8922) (w 0x87c0274317810e 0xc8e1918ada809f 0x2caa18ec39f0639 0xa6c42d439f80fe))))) (q (q (q (q (w 0x27ce26d89f290b7 0x2ff2397c72f1219 0x16c4aa4adb8b06 0x2cae2528b3c92ab) (w 0x2e4211fc019047d 0x10445ef4b3d899e 0x208602f88209723 0x2d3a4efc25f13bd)) (q (w 0x97c5b94b4f80be 0x7e612f81f896e7 0x22fa011c0230329 0x4643464195868a) (w 0x9601286fa8d1b 0x2cb2265c0210995 0x8e429d8ba7075e 0x12bc3ce85010e46))) (q (q (w 0x134c04088c10bde 0x115a11cc57d17f2 0xa445c2445787e2 0x860108b428df7) (w 0x1ff2265c3f10995 0x11244d94723931e 0x4437b48bf8a1e 0x57c0aa80f69183)) (q (w 0x10c28a89f90972 0x17ec60440f78892 0x3c00988c082ab 0x27e64a187c09183) (w 0x2df2055c0ab15ad 0xb7c4ba4b439816 0x2e1645f89c896fb 0x1fba5d8c4491159)))) (q (q (w 0x2a025c2cb8513de 0x2cfa540cb8513de 0x19ac53483ef04aa 0x2df259fc7dd0e16) (w 0x1d343d3877d04aa 0x29a259fcb3f0ff6 0x1c2c2df866b07de 0x9544ba45bf8e76)) (q (w 0x1fec3a687a70efa 0x8cc2ce853d0b7e 0x15b42f882dd05fa 0x143c2de8287167e) (w 0x12ac24189370bf6 0x16fe4f785fb0326 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,0x7c03a41cc0db),(3,0xcc04b0238088024004),(4,0xff07e83e01b60bb),(5,0x7d01f00f0070020),(6,0x15602f015c0aa019),(7,0x6702b813c093),(8,0x6702b814609e),(9,0x67030c15c09e),(13,0xd60610288124056),(14,0x610288124005),(15,17716936713),(16,0x2c005e0270130058015),(17,0x1540a602c0140094044006),(18,0x2c806c033813008402900e0048020006),(19,0x1600a8017c098020),(20,0xd081880aa013),(21,0x7f03e80ec070019),(22,0x6e835018a0c2),(23,11275534473),(27,0x610288124089),(28,0x61028812e092),(29,0x61029c144092),(30,0x638308144092),(32,0x14402a013008a042),(34,0x610288124011),(38,0x33204c0160070020004),(39,15906611389),(40,0xbf01fc0bc01f),(41,0x17f02f015c0aa016),(42,0xdf05e02ec15409f),(43,0x1a103e81540a4032),(44,0xfd07703ac1c40ca),(48,13691617436),(54,0x32a04e0170078020006),(55,69826371182633),(56,0x13001e80c405c028),(57,0x58022806d026807002a012),(58,0x61028813e092),(59,0x6102bc144092),(60,0x678308144092),(64,0x10007f83ac1ce0be),(65,0x14003680e005a020),(70,0xbf01fc0ae01f),(71,0x7f03e81b807c03c),(72,0x6a82a4140099),(73,17114800341),(78,0x11a02d0070036017),(80,0x61028812e095),(82,0x7603a41b60c5),(83,0x610288136097),(84,98416895131799),(85,0x1d40e605e82e813c09b),(90,0x11400e006002a012),(91,0x11402a007002a012),(99,0x6a026c130095),(105,0x22c05600f006002e012),(109,0xd7061028813e097),(110,0xde06b831813c092),(111,0x6b0278130097),(112,0x1f20d606a82a0132088),(114,0x34a05e02b8154042019),(119,0x8003f41d60dc),(120,0x3781b80db06a831017409e),(121,0x1b00d505c0280132096),(122,0xeb05f02ec14609a),(123,0x1fc0f906f8358152099),(124,0xfe05e01e00ec05401a),(126,0x31804e02600ec05c02c00d804000c004),(138,0x1dc0ec075833814609e),(141,0x3781b60ce065030c1760ae),(146,0x136073035015009802b8150070032),(147,0x14001f00e006001d),(149,0xce05d02b814209b),(151,0x8003f41b60d5),(154,0xd806a828413a094),(160,0x7f83f41760af),(161,0xbf01fc04201f),(162,0xff075836c19e0be),(163,0x3741b00b804e8264128088),(166,0x6740bc03e010007c034016),(167,0x7f83f01bc0db06102ec14409f),(168,0x8003fc1dc05f),(169,0x75838818409f),(170,0x7f83e417c0af),(171,0x5d0270136097),(179,0xb0017803e019),(183,10805821596),(184,10805821592),(185,10805805208),(187,0x12a03500b8056025),(190,0xd603b01c00a4046016),(191,0x61029c14a092),(196,0x750398176093),(197,0x7703b01d60db066030813e09b),(201,0x1f20e606f036c1a80ba),(202,0x7f033815c0a404f),(206,94569275629730),(209,0x2f807f03e813809803f016004000c004),(211,0x16603f819c05e029),(217,0x74039c15e0a3),(218,95668787273890),(219,0x7302b814e0a2),(222,0xde06e836c19a09a),(228,0x13607c0398076029),(230,0x3a017e0b805782a414c088),(243,0xed06f036c19a0ca),(247,0x7783a81960c5),(250,1892515),(252,0x1d40bc05d82b014409a),(255,0x15a02f016c0aa01a),(256,0x14001c00b404a020),(257,0x7f839c1c40a6),(258,15772475579),(261,0x1a903580ec05a029),(264,0x3a81bc0db05d82b0144093),(268,0x2000ee074034015c0a8),(275,0x12a01d00b0056027),(277,0xb001fc0ae050),(284,0x10007f83ac1ce0d7),(285,0xc405800bc04e02600b8020006),(287,0x1d00e7063030c1660a8),(292,0x28007d01f00e005a029),(293,0xa004c007c03c01700b0050020),(296,97318457409704),(308,0x1b00b804e0264128088),(316,0xbc05c02b4152094),(355,0x7582ec15a0a9),(359,13691756731),(362,0x7e833017a0bb),(365,0x7e033417a0ba),(374,0x8003e41ae0a9),(377,0xdb06602ec1580aa),(378,0xbf01fc0dc02f),(379,25636626463),(383,17047216314),(384,0x1dc0eb07103741b60cd),(385,0xde06d832817609d),(387,0xb0017807e03d),(390,0x17e06b02e80fe06e),(395,0xa000f0070011),(398,0x14a02d0138096045),(401,0x6d03381960c5),(404,0x3fc1de0de06d835c19e0ba),(405,13893099706),(408,0xaa015409c02e016008803c01c009004000c004),(412,0xfe06202d815c07c032),(415,0x7e03741a80ad),(419,0x14602b013808e042),(420,0x75839c1940aa),(427,0x3a01cc0d806b034019c088),(429,0x7502600d4021),(432,0x7483781ae096),(433,0xee076036418a0b0),(434,0x166035819c08c026),(436,0x37c1ba0db06a82f81760b2),(437,0x3fc1d40de06e036c18a0be),(450,0x26c0ea07302a00d403b),(454,0x34a0f806b01880aa032),(463,0xcf065830c1580ab),(472,0x6602ec148094),(477,0x75836c1aa0cd),(481,0x1be0dd06d835417c0bb),(482,0xbf01fc0a204f),(485,0x33a07f03501980bc05b0290078020006),(488,0xbf01fc09e03e),(499,0xa8014409c04c),(508,68726724976666),(509,0x15602f015c036013),(515,0xdc06d8328174095),(519,25636626523),(528,0x61409c0310148078020006),(537,0x7e02e80f803f),(544,69827377856603),(555,0x15a02d815409401a),(557,0xde06d8328174097),(559,0x1fc0ea06a01bc0ce054),(562,0x10007f837817e0af),(572,0x7e03741b40d4),(574,0x6602b0136095),(590,0x17e03f819c0b604f),(592,0x19d03f815c0a404f),(600,0x7f037c1b40d6),(602,1925283),(607,0xeb06d83341760a3),(613,0x6842fc07f03781780b60550210054020006),(614,0x77039c1c40d7),(616,0x1a50358154086032),(628,0x7c033815c09e),(630,0xe907382b814e0a2),(632,0x9b00ec070016),(633,0xb301ac0ce02f),(645,0x7c839c1b00a9),(661,0xd605d0260074017),(662,0x3bc1d60e305f02ec16409a),(679,0x7e83b41d609c),(680,0x14409c04c0170078020006),(683,0x1fc0ea06b01bc0ce056),(692,69826169856041),(709,0xd606a02a00a6028),(710,0x17f01f00e004c016),(715,0x6f82e8136095),(720,0x1f80de06d82f8176093),(724,0x68431a05502100cc00c004),(726,0xd801880a4032),(729,0xbe81f4076019),(730,0x75839c1c40d7),(732,0xd505e02c8148099),(735,0x3fc1f20e606d83581a80ba03381880aa03b),(737,0x8003e4152099),(740,0x1dc0ec07583881760a3),(742,25502392365),(746,0x1fa0ed06e82e0164099),(758,0xa0819c076029),(768,0x30a042011004800c004),(769,0x6e0354188093),(770,0x312042011004800c004),(771,0x75037c1960c5),(772,0x31a042011004800c004),(773,0x322042011004800c004),(774,0x32204c0160070020004),(775,0x33204e0170078020006),(776,27985420396),(777,0x16603f81ac0ce046),(778,0xe603e81ac08803c),(779,3514709),(780,3547457),(781,0x7e83b01b80bb),(783,0x30804c0160070020004),(784,0x31204c0160070020004),(785,0x31804c0160070020004),(786,0x7783ac13c093),(787,0x6940c40320150098048023),(788,0x30a04e0170078020006),(789,0x1ac0b604e02580b805801e00e004000c004),(790,0x31804e0170078020006),(791,0xd401880a4032),(792,0xd281880a4032),(793,22817710085),(795,3252501),(797,3350805),(798,3252503),(801,3449113),(802,2810137),(803,3186971),(804,3219739),(807,0xd601880a4032),(808,3514711),(809,3514715),(810,27717001326),(811,3449129),(812,3186987),(813,3219755),(815,3547451),(819,2629943),(821,3449143),(824,3547447),(825,3383611),(826,3416379),(828,3383643),(829,0xc4014409c04c),(833,0x1b101f00f0070020),(834,3416411),(835,3252549),(836,0xb3031c0ce026),(838,0x7e03781b60ce05d82b8128093),(839,0x9b01bc0ac04e01f00e006401e00c0048020006),(840,3187019),(841,3219787),(847,3285329),(850,0xc6014409c04c),(851,3449173),(852,2924885),(853,0xeb06f036c18609a),(854,51682885648409),(856,3449175),(857,0x19c0c4057029011804c016),(858,0xd081880a4032),(859,0xeb074039c1c40a6),(860,0xda061028812405a),(861,0xec07583701b60c3),(863,0xeb071036c19e09c),(864,0xe606702b813c066),(868,3514721),(869,0xce0570278130018),(871,0x1fc0fa06702b8154020004),(872,0x9b015c076019),(873,3449189),(874,17181909145),(875,0x6e8330158095),(876,98417969004711),(878,0xd505902a4148099),(879,3481959),(881,0x7d03701ac07802a),(882,3416427),(884,3481963),(885,0xea061028812406a),(886,23958888556),(887,0xfe061028812407e),(888,0xce81880a4032),(889,0x7c0308144092),(890,0xfc061028812407c),(891,0xd40610288124054),(892,0xe8073835c1860a8),(893,0xfd06b8354152099),(894,0x6701e00ec060029),(895,0xee075836c1860ad),(896,0xeb06d83181880c3),(897,0x7c839c1aa0b8),(899,2892119),(900,0xb805902a0144094),(905,0x6e036c19e09a),(906,0x1740b20520278136092),(912,0xda04c01680ae017),(913,0x1fc0d603e81780ac03b),(914,0x1fe0e7071031815e0a9),(915,0x13603f80e0064026),(916,0x7c83601700a9),(918,0x1d00e707103181500a2),(919,0x1d60de06d830c17e0ba),(921,0x7c839c1ae017),(923,0x1b00d50620308144097),(925,0xbe01f40d803b),(927,0x1dc0ec07583881620ad),(929,0xab016c0ae016),(931,0xfe07e03a80fc044),(933,2924887),(935,11275534393),(937,11476992165),(938,23623090207),(939,0xee074039c18c0c3),(940,0x6f835812e092),(942,15772180658),(944,0x10107583a41c40ca),(946,0x1fc0df06c0308144092),(947,0x15603f816c0ae016),(949,0x7f037c1ac0af),(951,0xbf01fc0bc03b),(953,0xb201b00d6044),(955,0x5d0278136095),(957,0x16407301f40d6044),(959,0x3fc1d80eb071033015e09c),(961,0x1f00b20540288130094),(963,0xd0815c0aa044),(965,0x27013005c02c010804000c004),(967,0x13603f80ec070026),(968,0x15602b814809e046),(970,0x6702b814e09e),(972,0xda06702b813c05a),(973,0x73019809c04c01700b003c01c),(974,0x6702fc14e09e),(976,0x73838c12406a),(978,10403119255),(980,0x5d02b01560a7),(982,14765695129),(994,69827377684539),(998,28186746939),(1006,0xbe03a817407d),(1038,14295793817),(1039,0x166063819c0c4026),(1040,0x5f02ec15a094),(1041,68726389317673),(1042,25502392427),(1043,0x31004e0170078020006),(1044,0x4e02100b804401e009004000c004),(1045,0x33813808402700f0048020004),(1046,0x7c839c1bc0d7),(1047,0xbf01fc0dc03b),(1048,0xff06e036c19e0ca),(1049,0xff07583701b60cf),(1050,0xb202940d8062),(1051,3383607),(1052,0x1f20bc05902b0144094),(1053,0xec075836c1860aa),(1054,0xee07582f81760a3),(1055,0x1fc0fc0730358174066),(1056,0xfd07683ac17a0bb),(1057,0x7e83741b60ac),(1058,0xbc05702a814808c014),(1059,0x7e02600fe07c02f015c0aa03b),(1060,0x26c06701f00e0064029),(1061,0x26c05701f00e0064019),(1062,15638249691),(1063,0xde06e036c176093),(1064,0xff077035c17609f),(1065,0x15405e02e00aa033),(1066,0x1a104d81fc07803b),(1067,0x7f83f41dc0de),(1068,0x7f83f41bc0cf),(1069,17046167611),(1070,0x16a03701ac09402a),(1071,0x14409c04c0160070020004),(1072,0x7f83e41dc0de),(1073,0x77831c17e09e),(1074,0x16a03e81b80d604a),(1075,0x7e82f817609a),(1076,0xee07583281760a3),(1077,0xf906f035c1aa096),(1078,0xb201b00ce024),(1079,0x15602f015c08a043),(1080,3383655),(1081,0x7e82ec148094),(1082,0xb201f40d6024),(1083,0xea06d831417e09f),(1084,0xaa016c0aa005),(1085,0x156033816c0ae04f),(1086,0xfe06b03381780a4032),(1087,3137879),(1088,0x5982ac067031015c0a404f),(1089,0x73835c1aa096),(1090,0x7f839c18c0a6),(1091,0x17c0bc05d82c815e0ad),(1092,0xb2019c088024),(1093,0xff06d835c18c096),(1094,3383679),(1095,0x6702b811c05c02200f0048020004),(1096,3416405),(1097,0x6c035c0be017),(1098,0xbf01fc0b603b),(1099,0xbf037c0fe03e),(1100,0x7d01f00ec070019),(1101,3416445),(1102,0x8003fc1ce0be),(1103,0xeb06d835c19e09a),(1104,25502392379),(1105,0xaa015c0aa005),(1106,0xfe07501f80fa06d),(1107,0xce81fc0bc03e),(1108,0xf807503980fe06f),(1109,0x5f02f017609a),(1110,16711876777),(1111,0xdb05e02ec154093),(1112,0xb381fc0dc03e),(1113,16980484252),(1114,3416421),(1115,0x8003e41ce0d8),(1116,0x26010805202500e0048020006),(1117,3137889),(1118,0xb081fc0dc05e),(1119,17114800281),(1120,0xd406702b813c054),(1121,0xbf01fc0ae03e),(1122,0xb3019c08c026),(1123,0xb301b80ce046),(1124,0xf90740360152099),(1125,0x1d60dd06d832c158095),(1126,0x1b60be05d82c8154093),(1127,0x3b81d80eb05f02f01760aa),(1128,3383639),(1129,0xeb06d835c1880c3),(1130,25636626526),(1131,25636626519),(1132,0x7f83e41d60de),(1133,0x7c83a01ae099),(1134,0x7f03e81b80d803b),(1135,0x7f03e81b80d803e),(1136,0x8003e41d0099),(1137,0x8003e41ae099),(1138,0xee074039c0c6027),(1139,0x6f035c132096),(1140,0xee073838808e027),(1141,0x13603f815c064019),(1142,0x6f035c1a2096),(1143,0x77833814e09e),(1144,0x2000e807383401600af),(1145,0x16603f81ac0ce026),(1146,0xe606f835818e0c2),(1147,69827377872955),(1148,0x7f03e81b807803b),(1149,16644956259),(1150,0x670310148076029),(1151,14228742341),(1152,0xd201ac0bc05b02900f807803b019004000c004),(1153,27985420395),(1154,0x8003f41da0dc),(1155,0xc405e02b8148076019),(1156,0xb001780a0019),(1157,0x16a0a501b80d606202d013808402a),(1158,0xeb06f03701b60c3),(1159,0xbe01f40d603c),(1160,0x1d00b805802a414c099),(1161,0xfe06e01f00e0064026),(1162,0x7f83f41bc0be),(1163,0xaa015c0aa014),(1164,13624697010),(1165,0xfd06f036c1aa0ca),(1166,0x6f8358130097),(1167,0x7e83e41ce0b8),(1168,0x6f03601ae0b3),(1169,0x10007f837818e097),(1170,0x6d03641aa05a),(1171,0x1bc0dc06d83141760ac),(1172,0x166037019c0c4029),(1173,0x7f83f41d80dc),(1174,0xe80630310110051),(1175,0x28007f01e00ec070019),(1176,0x7f83f41d80bc),(1177,11946729635),(1178,0xea06f036c19c0cc05d02b813c09c),(1179,17181909161),(1180,0xb0016c0ae050),(1181,0xaa015c0aa044),(1182,0x7503381960c5),(1183,15705358435),(1184,11946778787),(1185,0x15602f015c0a4019),(1186,23623090201),(1187,27918057497),(1188,0xde06b831817e09f),(1189,25502916733),(1190,0x1d00d806a0318184088),(1191,27717001310),(1192,0xfc06702b813c07c),(1193,0xff07c037c1b60ae),(1194,0x75832815e0ad),(1195,2810167),(1196,0xb301b80ce023),(1197,0xee07603ac1ce0ca),(1198,0xf906e035c1aa094),(1199,3449191),(1200,0x9b019c076029),(1201,3137847),(1202,0xe806c03100a2047),(1203,0x7c83a01b0099),(1204,0xf9073835c1a0088),(1205,17181909207),(1206,0xd606a02e80a603a),(1207,0x10007f83ac1ae0cf),(1208,0x55028005702a80f807001d),(1209,0xbf01fc0dc05e),(1210,0x19c0c405e02b815407c038019004000c004),(1211,0x6a82f0148093),(1212,0x8003fc1ce0de),(1213,3121505),(1214,23690453052),(1215,68725785460768),(1216,16711876792),(1217,0xc2014409c04c),(1218,0x7f03e81b80d605e),(1219,25703718972),(1220,0x8003e41d00d5),(1221,0x8003fc1760af),(1222,0x9b00ec070026),(1223,69827377741883),(1224,15168004259),(1225,0xfc06f036c1a80c5),(1226,1851579),(1227,0x3a81bc0db0670330176093),(1228,17114800343),(1229,28790358048),(1230,25703464992),(1231,0x7f83f41ce0de),(1232,0x7e83b01b80cc),(1233,1851539),(1234,0x7c839c1b00b8),(1235,0x77039c1c40c6),(1236,0x7f0338178076029),(1237,0x10007f83ac1ce0de),(1238,0xba059827813809b),(1239,0x6702b813c097),(1240,0x7f83e41760af),(1241,0x7f83e41d00d8),(1242,0xd201f40bc01d),(1243,0x7383781ae0d5),(1244,0x3ac1c60de06d82f0176093),(1245,0x7e83741aa0ac),(1246,0x5502280b004401c009004000c004),(1247,0x13a03f80f007601a),(1248,0x2f807f03e817c09802e016004000c004),(1249,0xda06a015c0a8053),(1250,0xff077036c1ae0be),(1251,0x6602a414a09c),(1252,0x1ac0d404c01f40a803b),(1253,0x17e03f81ac0ce05e),(1254,0xa001f4076019),(1255,0xff075839c1bc0be),(1256,0x1fc0d606702f015c0aa032),(1257,0xbf81f40d803c),(1258,0x17f02f015c0a4019),(1259,0xd606a02600a8017),(1260,0x15602f015c066019),(1261,0x1d60be05e02ec1640af),(1262,0x4e826c06f02b013807c03c01d80e006401e00c005c020006),(1263,0x1da0ea05e02ec14409a),(1264,0x1fa0eb05f02ec1640ad),(1265,15906726044),(1266,0xdf05e02ec16409f),(1267,0x1b40d403f817c0ae054),(1268,0x1b00b80548280132094),(1269,0xea05702ac1520a5),(1270,0xff073837817c0af),(1271,16980582619),(1272,0xee075838819409c),(1273,0xee07582ec14609c),(1274,0x15602f015c08c019),(1275,0x14003e80ec070030),(1276,0x5581fc09803f01780ae052),(1277,0x1dc0ec075832815e0ad),(1278,0x13601f00ec070026),(1279,0x7f03681ac05f),(1280,0x15602f016c0ae016),(1281,0xaa01540a404d),(1282,23623090193),(1283,0xb604c02100ec05802200d804000c004),(1284,0xbf81880a403b),(1285,0x8003e41ce0b8),(1286,0x21008803801800a804800c004),(1287,0x13603f80ec070016),(1288,2318613),(1289,0x13601f00ec052026),(1290,0x2fe07f01e00ec070019),(1291,0xb605302700ec05c02200d804000c004),(1292,0x3e41a80bc0590290138092),(1293,23624032350),(1294,0xff075839c18c0a6),(1295,0x10007c83a01ae0d5),(1296,0xf906b83540be017),(1297,0x30a055029808800c004),(1298,0xc405e02b814808c03b),(1299,0x7583a01ce0c6),(1300,0x7c83701aa094),(1301,0x10007e83ac17809c),(1302,0xb203140d8024),(1303,0x1bc0db06502e813c092),(1304,23623090205),(1305,0x6202a8148088032),(1306,0xa804c015c050017),(1307,0x15602f015c0aa016),(1308,0xee07603ac15a0a3),(1309,0x1f20e806b8340188088),(1310,0x7503580c6056),(1311,0x8003e41ce0d7),(1312,0x5500aa04e01700b003c01c00a004000c004),(1313,16644915299),(1314,0xfe06b03500fc053),(1315,0x6801b00d703f80f8070032),(1316,0x6e82c814809d),(1317,0x312055029808800c004),(1318,0x15603f815c0aa016),(1319,0xce05702a013c028),(1320,0x28007d01f00ec070019),(1321,27985420347),(1322,0x30a05a00f0070036012),(1323,0x16403e819c05a029),(1324,0xee07603ac1c404b),(1325,0x6e036c19409f),(1326,0xe306f827c128093),(1327,0x2b405e02d814807601d),(1328,15772041379),(1329,2892123),(1330,0x7c839c170099),(1331,0x15602f015c0aa046),(1332,0x4d81cc0d605d02a00ac038),(1333,0x3f81f80e605d02600cc038),(1334,3121463),(1335,0x1d40e605401fc0de028),(1336,0x6e035c1aa0c4),(1337,0x9c04c01880b005202100e004000c004),(1338,0xfc06b03500f8053),(1339,0x14001f00c0052019),(1340,0xb003e013005e),(1341,0x3f81f80d606a01f80ce03b),(1342,0x1fa0eb06f036c1760ac),(1343,0xab015c0a4007),(1344,0x3e41b60d606a02e80a803b),(1345,0xaa81880a4032),(1346,0xff077037819e0ba),(1347,0x17d02f016c0a404a),(1348,0x7d03601880a4032),(1349,0x6e035c1aa0cd),(1350,0xfa06c031015c0aa032),(1351,0xea06e83381960c2),(1352,0xf906f035c1aa0c6),(1353,0xbe05d82c815a09a),(1354,0x1ba0bc05d82c815409d),(1355,0x9b81880a4032),(1356,0xc405201d80e0064016),(1357,16980213949),(1358,0x7d03601880a403b),(1359,0xf906c0340188088),(1360,0x17e03f81ac0ce03e),(1361,0x3f01ba0d505d02e0164099),(1362,0x15402b81540a204d),(1363,14966595740),(1364,25569247257),(1365,0x10007f836c17c09f),(1366,0x15602f015c0a401f),(1367,0x2f80be05d82c813407d),(1368,0x1ac0d403f81f40a803b),(1369,25502392397),(1370,0x6140fe06f0358078020006),(1371,0x15602d815c0a4019),(1372,0x6340aa045011004800c004),(1373,0x1fe0eb05d82c815e09a),(1374,0x7f03bc17e09e),(1375,0x1dc0e8073831815e0a9),(1376,28186763351),(1377,0xaa016c0aa014),(1378,0x7e83e41ce0d8),(1379,0xec075836c14609e),(1380,25502392349),(1381,0x12801c00b4052026),(1382,0xab016c0ae046),(1383,0x5581cc0d604c01980bc052),(1384,0x23005701c0080032014),(1385,0xd081f40d803b),(1386,0x3741b40bc05d82c8154092),(1387,0xbd05d0278136092),(1388,0x1f20d706a8308144092),(1389,0x1fe0eb06102ec15e092),(1390,0x1aa0a004c8258128088),(1391,0xdd05f02ec15409d),(1392,0x2d40ef03601ac0c404a),(1393,0x136073035817409801f00e0064029),(1394,20871880763),(1395,0xe706b8354130092),(1396,0x8003f41b80bb),(1397,0x17f02f016c0aa01a),(1398,16711622793),(1399,0x6602ec1700a4),(1400,0x3f81f40ce05e02b8154020004),(1401,0x7e82f81760aa),(1402,0x1dc0ec075838818e0c3),(1403,0x17c07e02e8130018),(1404,0x7c02e4152018),(1405,0xdc06d8328176093),(1406,0x8003fc1b60cf),(1407,0x17c0ad03b81d60e203e81780b6052),(1408,16711852201),(1409,0x7f02f014007c019),(1410,69825297252377),(1411,23019380823),(1412,16711868585),(1413,0x7c835c152099),(1414,0x1fc0dc06202f014807c032),(1415,0xef03f81f40d605e),(1416,0x1d00e705c02a4146088),(1417,0x2d40ab03701b00d6062),(1418,25569517662),(1419,69827377856606),(1420,0xc2051027c132097),(1421,0xbf81fc0fa06702b8154020004),(1422,0xb5052825406e03581880b404e02100e8058027),(1423,0x1b80db05d82b813c093),(1424,0x8003fc1bc0cf),(1425,0x1d00d00630310152099),(1426,0xde06d835415809a),(1427,0x6f035c1aa0cf),(1428,0x1780bb05902bc15609a),(1429,0x1fe0db06b832818c0ba),(1430,0x6d03301960c7),(1431,0x7f83f41d60db),(1432,0x3b81d80eb06502fc1740ac),(1433,0xfe06e033817807c026),(1434,0xd0819c0ae055026011c06602c00e004000c004),(1435,0x100076034017e0af),(1436,0x1bc0d806b8278130095),(1437,0x1fc0d604c01f4076018),(1438,0x166035819c05e029),(1440,0x1fa0ee075838815409c),(1441,0x8003fc1fa0ee075837c1b60af),(1442,0xfe05d02a013007e03e819c076038),(1443,0xfc06e82f41740a5),(1444,0x6f831c130097),(1445,0x76835419a094),(1446,0xed05e02c815a094),(1447,0x10007e82c815a094),(1448,0x6b8354188099),(1449,0x6e836c1aa0ac),(1450,0xfd07703ac1940aa),(1451,0x1dc0e8073833815c09e),(1452,0x3381540a604e0138078020004),(1453,0x17f05e02e00aa033),(1454,0x17f03f80f007601a),(1455,0x9b01fc052023),(1456,0x1f00d505e02c81500a4),(1457,0x17e03f81ac0ce057),(1458,17181941980),(1459,0x8003f41d80d5),(1460,17181941973),(1461,0x1d60de06e036c1760ac),(1462,15436439719),(1463,0x2fc16003f81780ae03d),(1464,0x73838c12e092),(1465,0xfd06e02ec170099),(1466,0xd606702b813c056),(1467,0xfe06702b813c07e),(1468,0x17c07e03580d6056),(1469,0x1dc0e7071035c1860a6),(1471,17114833109),(1472,0xff073835c1aa0ae),(1473,0x5f82a014e0a2),(1475,0x6e035c1aa099),(1476,0x7182e0148094),(1477,0x15406d03580aa044),(1478,0xea06e036c18a09a),(1479,17181941933),(1480,0x1d40db06a8314174095),(1481,0x7f02fc14e09e),(1482,0x1dc0eb071036c1760aa),(1483,0x17e03f819c0bc02f),(1484,15503605923),(1485,0xeb06d832c17a0bb),(1486,0x7f03e01ac05f),(1487,0xe606b01fc0cc05f),(1488,0xfe07e03580f805f),(1489,0xf905e02c81520a4),(1490,0x1f20dc06b835418c093),(1491,0xec075838817e0af),(1492,0x17f03f81ac0ce029),(1493,0xff06702fc1760a3),(1494,17047683135),(1495,23623032863),(1496,16711491737),(1497,15503679651),(1498,0x1d80eb05e02c015a0a3),(1499,0xbc05902a4132094),(1501,0xd083f01f00ea),(1503,0xff06d83601ae0c6),(1504,0x1f80ea07301fc0f806f),(1505,0x3a81bc0dc06d8314144092),(1506,0xb3019c0c4007),(1507,0x3a81bc0dc06d83141760a2),(1508,0x16703f81ac0ce03e),(1509,0x1d80eb06502fc1740af),(1510,0x2000fd07603741b60bb),(1512,0x2000fd07683ac1b60bb),(1513,0xd70610288132097),(1515,0x1d80eb07103281760ad),(1516,0x7f02e80fc03f),(1517,68726389432361),(1518,0x6782e8136095),(1520,0x1b80db06c03541940ba),(1521,0x1d40e606a02a00fe054),(1522,0xeb06602ec15609c),(1523,2883601),(1524,0x3ac1b60cc05f02f01760b2),(1525,0xeb06d833017c0bb),(1526,0x3fc1a80ce05f82ec15c054),(1527,0xa000f8070011),(1528,0x1d60de06d83541760ac),(1529,68726054101069),(1530,0x1f00bc05902a0130094),(1531,0x17c07e0358174056),(1535,0x4601d40d604c01a8070014),(1536,0x7e03a81bc0db06a02ec144093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cec39183ef120d 0x1fec423881a920f 0x28243b74847920e 0x1c8c1f78a7b120f) (w 0x206c4d487d08e47 0x120c42380f70e46 0x3de0c985bf13de 0x2d22dfcbaf111d)) (q (w 0x12f4300816d0c6a 0x21bc12e825b1462 0x228c49d891714fe 0x1a9c35886310d92) (w 0xfbc450870b0e1e 0x1ad44a588528e47 0x1b42423c8911136 0x2a02429c94312ae))) (q (q (w 0x2bc43f140f781ee 0x1f8435687b1117e 0x25b40c9848313de 0x1f5c3ea878d0e62) (w 0x17dc36a40f781ee 0x214c39187b9101a 0x64c24187f507de 0x203a36ac7e90fb6)) (q (w 0x1f6c1f786d5120e 0x120c07b87e90fea 0x1b5626380f78326 0x92455283c10041) (w 0x245c20f84bb0512 0x1b2430c87cb05be 0x1c4449b86a70d62 0x22842fd870b0e1e)))) (q (q (q (w 0x120c4f7880d107e 0x1fd43f487db0326 0x3de07b85a70daa 0x2d236ac6a70809) (w 0xf9c261816d02d6 0x1814305869b0c72 0x245c12e825b066a 0xe34364893b1406)) (q (w 0x1234385870f0d4e 0x1de43a487231142 0x1fb43ef87f907de 0x2414495438d81ee) (w 0x182e2fc8b8f1086 0x205a41fc3d708c1 0xe3607b838d0c16 0x73c0e58231036d))) (q (q (w 0x202c263838c836f 0x5a444741cb81ee 0xa940fe81d30626 0x187c32582c1013a) (w 0x97412d86010c12 0x1e8c3a48a030d6a 0x19d43f683ef0ef2 0x1864353844b0686)) (q (w 0x1c743648a310e3e 0x1c64358841f149a 0xfbc171876f0e2e 0x20645ce880b0fda) (w 0x202c0e584c70ff2 0x1b3a07bc0f70fbe 0x445ba801d008a 0x3c36088c10026))))) (q (q (q (q (w 0x240c38b41cb92a2 0xe4418186be839f 0xc0e224898083a7 0x178416e85591079) (w 0x21a403c438d8bca 0x1afe1c8856f0eba 0x11cc16a88b30bb1 0x21be2fe8ae908e2)) (q (w 0x14ea451c2f917d9 0x2b6c26c853b8726 0x46a482c58303e2 0x1454464411b8726) (w 0x12ac08d814e9193 0x53e08b80f500f6 0x241413381191575 0x53e17d814e920b))) (q (q (w 0x2302495cbcd0bad 0x17ec57e88a31556 0xbec2f948a39362 0x1b2c4a5c4ab1183) (w 0x255e4d885fb15fa 0x25ca4d4c6c90455 0x7da4b9c81b1742 0x117415c4a099526)) (q (w 0x29ee42387168573 0x24740fc826b0159 0x7e612f82110232 0x2b2540c3ef0d59) (w 0x9ca552c0b901d6 0x11a4154838b0dae 0x46412f8b6b0b42 0x2aae18080608daf)))) (q (q (q (w 0x22ba56dc99501ed 0x86e3a9819d0436 0x1bbc03b80750395 0x25ca0e5c75d0d7e) (w 0x7c45ca46bf8b96 0x35405649738ae2 0x247434640d58172 0x1b5a346c119015a)) (q (w 0x1a3413788af13ca 0x46412f807d01aa 0x223438586be84df 0x1afe48b86a30d4e) (w 0x1fc43f7898711ad 0x206c03787d08daf 0xfbc42248af901a 0x1a641f3822a908b))) (q (q (w 0x281456785670c52 0x224446886c513f2 0x245c01a83cf0d46 0x1a661f786bf108a) (w 0xa2c453863f01d1 0x1fc44eb87b305d2 0xe2c23484830d32 0x2bc15f803f0736)) (q (w 0x1a345d181b715de 0x1f409f80d504de 0x4641498511058e 0x3dc12f89ef0396) (w 0x3a60e18370807f 0x1a8c46880d1146d 0x2a9405789170d32 0x1b5c07481b71712)))))) (q (q (q (q (q (w 0x120c47a82bf0b3e 0xb4027839b07d2 0x2c7c5f585a1056e 0xfc3128305001e) (w 0xa4c28885c109b2 0x27bc56d81cb0232 0xbca01fc0f704be 0x1dac0f884690716)) (q (w 0xb1c0e58119007e 0xfe4f780f704be 0x4644dc8b9b08d1 0xe6c34c86d681d3) (w 0x297415f82cf015e 0x97c09f80d513ca 0x35607484830232 0x13c128850f0b3d))) (q (q (w 0x2c7c54982b707aa 0x3a408c8305001e 0xfc0e580d50c4a 0x3dc12f89ef15b6) (w 0x2b6c0e580e90ed6 0xfe4f780f704be 0x45c15d84bf059d 0x25cc5ca856f0022)) (q (w 0x35612f84db03e6 0x120c35688bf12ad 0xfc45188d907de 0x182201fc0f701aa) (w 0x16fc27a41b784b2 0x1b2412c8257167a 0x1c2c3878a8d12be 0x2cd20e1c8250352)))) (q (q (q (w 0x1ac4364841f1462 0x150438c87170e3a 0x204c46b887d0a86 0x206c5d087a70efa) (w 0x23520e5c3ef0e9a 0x72c452848f14f6 0x1a520e5c3ef127e 0x147c1a183810b52)) (q (w 0x1ac43728a03083e 0x21f438c87170d4e 0x204c46b8bc1032a 0x1d3440d8ba10efa) (w 0x20d413a426f87de 0x1b4c3538917015e 0x72c13785c70e16 0x97c22581cb927e))) (q (q (w 0x27bc01f829301ee 0x9d629f8b1684df 0x202440683d5973e 0x27bc01f826f101e) (w 0xfa62fd893684df 0x1fac3f7848f1309 0x9bc3f487f108be 0x9be4f7803f07d2)) (q (w 0x12fe40d8bc1115d 0x22943a2879f0d9d 0x2cc01245118a7e 0x235c3d587d30f82) (w 0x245c53f83350136 0x1ac4446893b1406 0x1c2c38286d30d4e 0xa542888a8d0b8e))))) (q (q (q (q (w 0x12fc1f7893f0396 0x203c1ea8808804b 0x97c22584bf004a 0x9bc4f7803f01ee) (w 0x7429f81c2804b 0x4c52786eb008a 0x3c00889510d82 0x26c42fd8afd1296)) (q (w 0xfc49f80f7004a 0x1fc200ec26f13de 0x9bc00e88a317c6 0x92a00ec0f7007e) (w 0x199430c816b0596 0x209c03687110c42 0xbdc46a85671382 0x9617485e307a2))) (q (q (w 0xa2c0f0806901a5 0x6ac14287270c4e 0xba42d583f30c12 0x16a201fc63d0cd6) (w 0xfc2048631066a 0x9c432c80af031e 0xafc311861f1072 0x226c01485cb1592)) (q (w 0x9438c87170d4e 0x9626385450a8e 0x100c12c82571571 0x34a01fc6a70c62) (w 0x2d6414287270516 0xfc17485ab07ea 0x178c2b3862d0c7a 0x1254249866b111a)))) (q (q (q (w 0x171c58b870b0e0a 0x6e414982c7004a 0x1e4c39c825f0536 0x131c3f285170ed2) (w 0x1a0a012c2e90fea 0x1884388816b0596 0xbdc46a88271382 0xfc311404585d2)) (q (w 0x226c3938ac90b56 0x11438c87170cd6 0x6a45f985650ace 0x1f1c411806f0512) (w 0x1fec26380d5004a 0x1e4c39c80f713de 0x1ff43fa87e50ed2 0x19543824025803a))) (q (q (w 0x155c4f787fb104a 0x1fd43fe80250fee 0x252c5ba4025803a 0x944d885fb15fa) (w 0x272a00ec0f7003a 0x27ac3a9402580a6 0x1a615c8bd680a7 0x174c16a838b15f5)) (q (w 0x34e5e8892a80db 0x11a20e1c98711a9 0x10b421783270f4a 0x130445d89ca8397) (w 0xdcc192894c83c3 0x11a454784628497 0x1eca142c7a504df 0xd3c14242b98516))))))) (q (q (q (q (q (q (w 0x72e216842f0396 0x72142c26514c1 0x8d412843259612 0x2f4a1eac5a50b36) (w 0x14464c9842f11a6 0x9ac2abcb290575 0x129c5a4800f015a 0xa1401e811901d2)) (q (w 0x155a074c25f0b62 0x16fe12f8a190222 0xcbc0e186151029 0xafc16783ed1476) (w 0x129c00881830b7e 0x62425f84dd0906 0xd3c1a580e90396 0x2bb414a85b10496))) (q (q (w 0xc9443785c104be 0x60e287801d087a 0x1f2c3dc828f14d5 0x1f844b087d08313) (w 0x16fe4a28af68497 0x1c7436487171136 0x189640d861591aa 0x1854313cb450fc5)) (q (w 0x10f42e082870c4a 0x62628788db0312 0x92c30ac96311a9 0xc940c446259036) (w 0x64c241801d13de 0x10f439441838306 0xf401c84348313 0xc9622f87e88327)))) (q (q (q (w 0x2efc21785fb1245 0x740c184a5087a 0x1ec03e811a803b 0x168407a80748237) (w 0xad20c1c11b022e 0x85e128820d042e 0x90a22fc9d30bc9 0x99c466424383a2)) (q (w 0x148626785208b43 0xa5e28a82971221 0x13f627e88ef09f1 0x11cc2a781eb00d1) (w 0x1a623882d51086 0x64a11fc34d047d 0x64a28ac4d509ae 0xf20c9c0130022))) (q (q (w 0x2c3c27f463d864e 0x6c01e86f5091e 0x135c3d086ef0076 0x218c27d403b89aa) (w 0x265a31fc4fd0f3a 0x6f608c884f037a 0x300401dc5150075 0x21bc4ca84d709a6)) (q (w 0x14d228ac01d0a06 0x13ea32ac1eb0a9a 0xaf211ac2350462 0xf8427c46599412) (w 0x1d4c15d466587ba 0x1d413386588d07 0x8dc2d0468d80f6 0x1afe18286588d33))))) (q (q (q (q (w 0x1b06056826b0b81 0x1e8437782750de9 0x1b0213ac4d709aa 0x1a62214c42b0852) (w 0x155c21484ff0f3a 0x1afc03f85770ed6 0x145424182750232 0x265426984d70b5e)) (q (w 0x9d6437801d0a06 0x9d408b81610d19 0x265426a84d709a6 0x13e213ac01d0a2a) (w 0x27b21a9c58506a6 0xd343ab442985f2 0x299228ac58700ee 0x15cc5ab4585852a))) (q (q (w 0x17ec4d88afd0d33 0x1afe13a801d0a06 0xbec03d825f0cb1 0x273c5d986c1822e) (w 0x9d435f84ab05f6 0x140c34c46bf803a 0x212c3338a508d33 0x1c0430180768ccf)) (q (w 0x1b5e53686d08d9f 0xcac17e879d0399 0x5bc0998134839b 0x1bae2b98860826b) (w 0xaea380c5fb1415 0x97c1d882cd041e 0x9bc02e81568e4f 0x1ec21cbc45b072e)))) (q (q (q (w 0x14fc40b472985be 0x13541a947399022 0x4be2fc812e86a7 0x1d3610e821f12ed) (w 0x440f68bab0569 0x2be43e741ed84ca 0x167a3b5c1c90da2 0x62a3cfc537041a)) (q (w 0x118c1c5810b13c6 0x13a23e5c90d08c2 0xd34196414f829e 0xe8e1d184ba8fd3) (w 0x7b2409c32711e9 0xa2c56841ed859e 0x45c549483582da 0xbe4443486385f6))) (q (q (w 0xf5c193826e90df 0x1f41c88a2e910f 0x229e0278b4c9147 0xa62457c4b500ed) (w 0x19020cbc273032e 0x1fe43de88351206 0x2bc320c811102e 0x1294049812f106b)) (q (w 0xf0a45dc419103a 0x1b5c3ee48cd85f2 0x1f7c40b87f90f7a 0x12ec4bd87dc8daf) (w 0x1b5a477c3e5102e 0x24c09788bb119a 0x254a45dc81d094a 0x1c5245dc8bb0126)))))) (q (q (q (q (q (w 0x2e343d68ad7032e 0x7b45c882610126 0x12ac19e833b00ee 0x2b7436b41978952) (w 0x167c553875906ce 0x2d4c12688a7014a 0x7b45c8819708de 0x24c2bd807704c2)) (q (w 0x12ac25484a5025e 0x254c45d833d0676 0x247405640a58126 0x7b62828004832f) (w 0x167a38ac2130b3d 0x233412688a711de 0x120c0f687ad16a6 0x12a4255800f0af6))) (q (q (w 0x2fc1318093025e 0x1d341b14759814a 0x2f840878061049a 0x1d3619e8b8d15f6) (w 0x129409787590dad 0x15ec303874d119a 0x12a4255800f1176 0x72a052c093014a)) (q (w 0x221c234474d886e 0x24c09786408eb3 0x10640578a710f5a 0x66441a82768c83) (w 0x97c5e38927059e 0x24f4593812f067a 0x1eb405284610c82 0xbf41b548bb8126)))) (q (q (q (w 0x24f403e807f1176 0xdae05284610c82 0xec445382150b3d 0x21bc27483eb106a) (w 0x13a42bc825f059e 0xb3c431886f0e9a 0x24c0f6812f04be 0xdac2358b53014a)) (q (w 0x1d3436b4215903a 0x85440e80a50c83 0x2b7210ac093025e 0x5bc14c80370072) (w 0x9cc0cd81990232 0xb3c1d8872710c6 0x167a01cc09304be 0x2b74453824d06ce))) (q (q (w 0x11bc0b789ad126a 0x9bc208846b16a6 0x17d20b7c33b072e 0x24c0f6816f10ee) (w 0x85419d84110072 0xdac2378b5308d6 0x104401c8a85014a 0x2d4c23582150676)) (q (w 0x5be052836b08de 0x19ac534876b0fbd 0x205c59587dd0e16 0x2b74048828706ba) (w 0x11a422d812b01e6 0x15cc0f7857b0af2 0x24c097840d02de 0x85419d84110072))))) (q (q (q (q (w 0xdac2378b5308d6 0x24c0978641014a 0x85419d84110072 0xdac2378b5308d6) (w 0x278c3bf4039814a 0x2d4c22c89548123 0x101c28a8812814b 0x129420c86030d9e)) (q (w 0xd8a079c4b5120a 0x4ae4f18061049a 0x1054095810f032d 0xcec03b8263017e) (w 0xeec2b684b501e6 0x24c252803903da 0x254c01c80a50f5a 0x134c31f40a58126))) (q (q (w 0x3ce03d807f139e 0x1054095810f115d 0x2434231877701e2 0x15b4482807b0776) (w 0x1cda078c0a50072 0x10dc216842f06b2 0x1fe4572876a8257 0x37c55188170fbe)) (q (w 0x1dc09580bf015a 0x2b1c2d7845d0b3e 0x24437f8955049a 0x3c42378b5313c6) (w 0x4bc03d890501e6 0x7b401c83bb0ada 0x13a2048c0a50126 0x1f2c04888330126)))) (q (q (q (w 0x3c601c80a50ada 0x4ae1f583910f3d 0x278c095809109d1 0x7b40788b5308de) (w 0x24601c856d0126 0x2fc056815d0be9 0x24403a818b04c6 0x28e437f80a50776)) (q (w 0xe42b6846f13c6 0x2afa01cc0f116a6 0x91412140918a1a 0x299c26288e8814b) (w 0x19ac358863104fa 0xebc57d40f187de 0xb3c1f6859f009e 0x4642d088ab045e))) (q (q (w 0x1c8a095c57b05f2 0x1fe440b87df0992 0x145409587ed1022 0x120c30581ed0366) (w 0x1fba095c039094a 0x1542097c7d51392 0x299c25d8baf068a 0x1a9c35886c91406)) (q (w 0xfbc412870b0e1e 0x1fe440587ed102e 0x5043bc87a31022 0x4ac01c82230906) (w 0xe409580f7094a 0xd7c478412b894a 0x8f411988b709fe 0x740aa85fb0a06)))))))) (q (q (q (q (q (q (q (w 0x4ae01c857b0256 0x50619a88b910e9 0x1c940cf8a130f9d 0x107c16f8341143a) (w 0x234441b87f909a6 0x160c2fc8b4282df 0x22840b787048317 0x1fb43ef881707de)) (q (w 0x2414241818b0ff2 0x3dc01c84a50256 0xe4252812b120a 0x12a4284863e82df) (w 0xe400e84d30956 0x4ae0b7812b02aa 0x1a6400e415592a6 0x12a4255812b02aa))) (q (q (w 0xc9c517412b8072 0x55600b84d50a02 0xa7a0b7c2c10c41 0x62e160830f03fa) (w 0x65e095857b10ad 0x8f40d9c4d30405 0x132454e41ef93da 0x204440b873907de)) (q (w 0x10a40f787ed0fbe 0x7be01c81970256 0x17d20fec4911559 0x223c3c842038af6) (w 0x1ac401f81fd0c5a 0x2a34385825904ae 0x1de43a48739104a 0x204426783ef0f46)))) (q (q (q (w 0x1fb448281fd902e 0x65c0f7880b01ee 0x7be1118039083a 0x9da10ac34b01b9) (w 0x16445d342438336 0x852079c4d301e6 0x7343e74215802e 0x21340e480eb01da)) (q (w 0x221c0aa888b085a 0x90403d807f04de 0x11a417c87df047a 0xddc2c98ac681d7) (w 0x1f3c21f80430a22 0x3cc016884d0392 0x1ef423180eb0e5e 0x95415189cd01f6))) (q (q (w 0x1fe42f782dd00f6 0x1c2c33582c50482 0x1c4430c87050ce6 0x80c17c87df1142) (w 0x65c40b812b03de 0x4ac43040eb8072 0xe4075801d0b0e 0xd142468a6681d7)) (q (w 0x212c06780b481db 0x188c31c85a904fe 0x280c2e683350c1a 0x25c444d889107de) (w 0x45c00c826e81e7 0x135c38441558d82 0x7362b985f4832f 0xc7431181d50a45))))) (q (q (q (q (w 0x18b449d89711406 0xfc35386e90d2a 0x2094264870b0e1a 0x1e8c3bc87490e72) (w 0x75640b881107de 0xcbc1a083eb1645 0x9ec283893b0846 0x1bc43de87cf0d4e)) (q (w 0xa2c144870b0e0a 0xef40ea88250992 0xfbc22582fb09d2 0x2ebc357867f1022) (w 0x205c0758bbb0d8a 0xb7401c87f90fda 0x756095860b039a 0x48404c81db1419))) (q (q (w 0x95415182a109a2 0x1fe43bc87490da2 0x1c143538673122e 0x1f7c16288a10e16) (w 0x1fb40e682dd03aa 0x2eec33488171022 0x4ac01c860b0ff2 0x1a5418e8864839b)) (q (w 0x1a9c01f86e91276 0x20942af870b0e1a 0xfbc3bc874903fa 0x112c40884cf102e) (w 0x2eec357880b01da 0x7343f6860b0ff2 0x26e403440ed8072 0x34c03a884f00da)))) (q (q (q (w 0x14da034c11701ea 0x20c453e85cf03d6 0x1b62c085ef0722 0x1a2069c4d90601) (w 0x1b4274811b05f6 0x18406986f280d3 0x11a419f81110232 0x16041c888691062)) (q (w 0x4ac01c8069029e 0x54a034c0ed01d6 0x6a40df406d8e5e 0x54e2c08a8481a7) (w 0x134c4e7806d09d1 0x4ac01c80f701d6 0x1a40a980ed00d2 0x64a034c12b01da))) (q (q (w 0x3ac09581bd02aa 0x1d64445406d80d2 0x239a076c15d02b2 0x10fc21640f781b2) (w 0xca419589c482a7 0xe4600807882ab 0x278c41d41938256 0x6fe08b826e837b)) (q (w 0x8540c9801501b9 0x4ac036807d069e 0x1bca036c00900d2 0x44408c82b1037a) (w 0xe4444f814510d2 0x3ac036814f0b02 0x2452004c00900d2 0x1a407584e901da)))))) (q (q (q (q (q (w 0x1a409581550256 0x2282036cb2f0012 0xefc2a840dd8b66 0x5b403084c30736) (w 0x11a43de833f0216 0x7641bc80f708c2 0x1a409586e310ca 0xb1409f87a30ef2)) (q (w 0x1c3c364870d0dd2 0x205c00487df1142 0x27142ac803900da 0x3ac09584e901da) (w 0x4ac0aa881100d2 0x2d2076c00900d2 0x27343de414f9422 0x1c4407b861902ab))) (q (q (w 0x1f7c034812b1142 0x13a403688170012 0x79c59840eb81d6 0x228c087833f0902) (w 0x16041c8889f1066 0x240758039028a 0x1a4095806d01da 0x1a609c88388013)) (q (w 0x22036ca491431 0x7409589790bf6 0x9f2004c0090072 0x2c7201cc6b511ca) (w 0x1672075c65d0d2a 0x1ef2076c54d0e7e 0x95c00340f78516 0x5161fb8ab68257)))) (q (q (q (w 0x26545d984d50ddd 0x64e4038275017e 0x64c07386450e85 0x27fc3564193815e) (w 0xfc440341bd883a 0x8bc11982b4839b 0xfbc3f941d584a2 0x7be20281e787e2)) (q (w 0x12e20fec3b908f5 0xcb2101c4b30012 0x7bc3f6423d8b5e 0x9be0af8202849b) (w 0x27f213dc04f16cd 0x25143da429f90b6 0xc060f389c28583 0xc76402853f1001))) (q (q (w 0xa0a193c8a51035 0x2f62194c9fd0a56 0x79c3f2434585d2 0xad41a241e78602) (w 0x56455e430185ba 0x243a1acc2bb056a 0x240f3435d94da 0x21fc533435f948a)) (q (w 0x1a3a1b1c48f1186 0x1c2c24984950cd6 0x2fdc47b898f0512 0xfbc1fa87930ed2) (w 0x29d44b6835f0b56 0x29d44b6835f1562 0xdae146802a86cf 0x25b44f78a7506ce))))) (q (q (q (q (w 0xd141af858b03ce 0x1f5c3a7802a86cf 0x230a1cbc7fb0ffa 0x19fa1ddc48f13aa) (w 0x1f8c4e6825500ae 0xd141cb83bb1036 0x1f143df412f825e 0x4bc3e087b10f6a)) (q (w 0x1eea097c3670b0a 0x1c6426480f10ad6 0x1edc12a88d70672 0x1f043d887b30f6a) (w 0xe2078c9ff068a 0x1c6438b856b0cd6 0x95448388d5147a 0xe64ff88530ffa))) (q (q (w 0xd1401c86ad0fad 0x247c14380f113fe 0xd9c2c2812f13de 0x4c434140398a06) (w 0x17644598a4901e3 0x97c2fe8ae905a2 0x1ab446a87fc825f 0x5b425e86c3111a)) (q (w 0xe435f81e713fe 0xe5e41287ea86cf 0x1d3c49d80f30809 0x1e1439587b30f7e) (w 0x19ac30c85850eb6 0x1c6438b871f0d4e 0x3ce0f388d705d2 0xd9c07985850f81)))) (q (q (q (w 0xe601c86bf025e 0xd9c01c85850f69 0x134c2b58a588073 0xac3ea40f388a2) (w 0x4be3d987f10572 0x263c0a583d113b9 0x1d6c3c2888d0ce6 0x23e43828255141e)) (q (w 0x1d3c16288a10056 0x52e335841d068a 0x52e0a580dd0f81 0x11419883f51405) (w 0xc4412482470596 0x186417b83d114ee 0x5b43828711111a 0x12d44d1803c848f))) (q (q (w 0xcc62818a2709a6 0x1ec43a78b5f048d 0x1f8c3b1878d0f86 0x4bc0a587dd0e62) (w 0x4be33586a7068a 0x1f841458733141d 0x19ac09787bf1036 0x2354241882c825f)) (q (w 0x1c2c38c87dd1036 0x1be435f8331025e 0x4be281803911b6 0x52e244899d081d) (w 0x206c402824782da 0x10843e443678f7e 0x124c24a861f0eda 0xc541d280830912))))))) (q (q (q (q (q (q (w 0x171c25e84c317ce 0x1b2430c86331592 0x1c7438f86a71136 0x25a2041c7190e2e) (w 0x89402243bb87ca 0x171c2e683150a8a 0x1b14366889b0c32 0x1cf43cb83bb0986)) (q (w 0x103c1e885e30eda 0x20e174816d0106 0xbc041814b0fcd 0x140c46d874f02da) (w 0x1a1407987ba8107 0x110438b853d0a7e 0x1edc244840f07e2 0x140c46d80830f66))) (q (q (w 0x1b241dd84c28107 0x81419340f38e1e 0x3cc45085c70fc6 0xd9c04187c102da) (w 0xe446d802f025e 0x10f456240838a06 0x1cb201cc0390106 0x276447540f38642)) (q (w 0x3ce26a80f2825f 0x89627c858f06e9 0x1c6433586b1025d 0xc86247812f91ae) (w 0xeee40d8ba1025d 0x1f043f1874f0ccd 0x101e1a2881b0ffa 0x6f640383f70379)))) (q (q (q (w 0x1efa206c7fd0f82 0x137c42343bb8776 0x1ecc38b893b07de 0x4bc58b88d70d4e) (w 0x2a043f8412f9582 0x10741dd812f0f82 0x4be380891f0e06 0x15ac4f9863d13e1)) (q (w 0x1e1c3574421944e 0x4be2c2812e88b7 0x2692240c43d0ff5 0x263c3eb448d887a) (w 0xafc4be82c08923 0x7bc05782730b0a 0x1234248825f0d7e 0x247c381812f0902))) (q (q (w 0xec21041ef934a 0x12c406080b90fee 0x224436282c116f2 0xd6a01dc6a70e16) (w 0xec46d8205104a 0xafc12f86bf04e6 0x1204353870b0b96 0x1c0448f8703025e)) (q (w 0x16fa01dc503134a 0x12f401d8bf711b6 0x224435386c50e16 0x140c48f812f03de) (w 0xec21e87fc8077 0xee4d28701025e 0x22841cb82050fa9 0x5b425e86c51136))))) (q (q (q (q (w 0x1fbc3f288db0f66 0x1c0c281812f0076 0x1224402403b923e 0x10f44ff412f9036) (w 0x1c0c38089a50d7e 0x1b443f141ef8076 0xec0f7848f0f82 0xa2c01544818e02)) (q (w 0x7bc3fe87d70f6a 0x247c380803b1742 0x226c33484808517 0xa2c24787e31142) (w 0x1c0401d8ba103de 0x5ba01dc585123e 0x10f401d416f8586 0x2bd4198403b934a))) (q (q (w 0x14f451384d30ad6 0x7be28185c70fba 0x12f2145c21b12ed 0x2c540f7433186b6) (w 0x2e943ce84b70786 0xfac2c784ff02be 0x26dc1a8888315ce 0x2bb414a850312d2)) (q (w 0x177c0418443116e 0x7be01d82930b8a 0x2bc062842117fd 0x8941a6817f04ee) (w 0x5fe12f87a109f6 0x20e41da805b08fd 0x2fc1458417082a 0x5fc112c25f002a)))) (q (q (q (w 0xa5414982870a06 0x110c45b803b15da 0x5fc1a2832882ff 0x134c2b584fb033e) (w 0x190c33586c90662 0xafc46a87190e3a 0x140c58a85cb104a 0x17140418295050e)) (q (w 0x177c01d81ef0526 0xa2c16681f882ff 0x2e6426984d50036 0xac3eb825f132a) (w 0x123c4db87f30f6a 0xa4c14384830912 0x177c041817f052a 0x6e2e2803b0526))) (q (q (w 0x5fe19380090639 0x5141a085c7144e 0x1b1c35885c513ea 0x5b425e86c51136) (w 0x1eea0f7c01b0a06 0x17144128af7040a 0x168a0fcc03b052a 0xf9427f82190462)) (q (w 0x1b2420f84bb0682 0x7e4385870f0d62 0x17ec2b987b707ee 0x140c0f787c10012) (w 0x6c01d82950526 0x1f044cc87b483df 0x7e600d803b052a 0x97c15d820d03a9)))))) (q (q (q (q (q (w 0xde407d895b0fba 0x172c15f845108a6 0x287c5bc87f683ab 0x2dd2118c5c5072e) (w 0x204332823502c2 0x8c446c84d30472 0x1b1434281d507e2 0x16742cd83e50976)) (q (w 0x17ec14985c70a7a 0x7bc0fc8aa90ae6 0x20020eac5030076 0x7543f98239104a) (w 0x7e400485fb1552 0x81440a41d583de 0x226c45088250fc6 0x7540b684bd0d8a))) (q (q (w 0x75600d81ef03f2 0xa4c04189b70ff9 0x120c00d85c50076 0x95420341ef83aa) (w 0x17c1d841f98fc6 0x1354377821b0422 0x64c4ca8b9909a6 0x10744ff81f904be)) (q (w 0x1f040f7816d019a 0xa1c0ea84830dd6 0x171401d82950526 0xf241c1401b8036) (w 0xc04c845703fe 0x2d404d80568007 0x4a41d3860d0c72 0x172c2e384030412)))) (q (q (q (w 0x15e44d889107e2 0x4a63cb80090f55 0x64e1be855d0a3d 0x75619a84cb0bc1) (w 0x13f20f7c0b30809 0x1fea102c42b02be 0x111c46442118776 0x120c1f28b048437)) (q (w 0xa4c01789b712d2 0x10e42e087bf1036 0x89437a42318422 0x89621c82cf050a) (w 0x19b454886df0d11 0x6a4312824b0906 0xed44ae42358fa2 0x1bd405f824b882e))) (q (q (w 0x97c142875d044a 0x203421c84bf046a 0x140c11842258422 0x72112c8ad044a) (w 0x142c11283670106 0x20e1128367003a 0x253201dc2930075 0x3843654225887a)) (q (w 0x86c58186ca81c3 0x2dd41f282e9091e 0x24c56c837516ee 0xf401b850f0886) (w 0x8c60088013001e 0x8d60668b071499 0x1bdc11a83e916ed 0x44009800f0462))))) (q (q (q (q (w 0xf401b82248517 0x143c0088013001e 0xa5c2cc8374844b 0xa2c36584490b86) (w 0x1e54118822516ea 0x4c007803d006e 0x2532118c50f0022 0x3c01e80370a1e)) (q (w 0x1ab2145c0110026 0x243cc8297890a 0x1124365823516ee 0x3c37b83ef0516) (w 0x8d65ba80110026 0x1c64358814501c1 0x2ddc5ba8231081e 0x3c11a80370126))) (q (q (w 0x1dda070c0130022 0x516231841517d6 0x104456e83210d95 0x440078037135e) (w 0x5145e142318026 0x38435c81350462 0xdcc5bb8305067a 0x80c11a84430126)) (q (w 0xf401b850f16ea 0xde0088013001e 0x3c01b8ad90449 0x13a4007c0130022) (w 0x4e40c088388023 0x84c4dd806100da 0x176c1dc825f15aa 0x1a2009c2d10bb2)))) (q (q (q (w 0x28c5a7403780b6 0xdc515806113be 0x176c1dc825f002a 0x9d201ec2d10bb2) (w 0xf4009800908da 0x4e2fe82d10bb6 0x1eec40083f70d59 0x16e21e842e807b)) (q (w 0x17ca034c07f0609 0x1b619585f107c2 0x3862f0822d0bc9 0x4d625784ad0021) (w 0x2a220a2c6790e09 0x224c507418187e2 0x8961bf84508427 0x12bc1a880910021))) (q (q (w 0x134c4f84091895a 0x1f6c36887b8845b 0x8d626986b68463 0x9d62bb85750021) (w 0x13e2085c10b08cd 0x1dc008428b8a4e 0x252203ac07500f2 0xd4421a407782c2)) (q (w 0xebc596828a80f3 0x199427e428b89a6 0x87610e819c8653 0x205c40c88f70fbd) (w 0xcc619d836c8657 0x178a1adca870b8d 0x1f8a178c56705e2 0xdb640787d312c2))))))))) (q (q (q (q (q (q (q (q (w 0x213c03a439791aa 0xbe400843a7921a 0x56418243af85f6 0x105a1ddc2bb056a) (w 0x9ac20a83c3876a 0x1214390426b859e 0x2ce21e4c41f0846 0x31c08e84390946)) (q (w 0x10ba203c0a3025a 0x1046256896f0b6e 0xeec0ac87a50022 0xc1220fc2b50576) (w 0x16a208c07d0822 0xadc208801102c2 0x136403a80a10146 0x1d4c0f982770b62))) (q (q (w 0x4202dc25f083e 0xad415d8159080e 0x16c13882730ea6 0xa143b2405b84be) (w 0x31c21c875d10d6 0xad43d282f90146 0x101e12f855703e2 0x3a402f839513f5)) (q (w 0x10c40ce821d09b2 0x1fc12f82850b62 0x27ec35f839481d3 0x87426c843900be) (w 0xa142d880e9033a 0x1e94203827704e6 0x7c42ab82b50482 0x16e02d825f00fe)))) (q (q (q (w 0x3a612a8a9713f9 0x188210ec25f0575 0x1a2120c6050666 0x15c4008406980fa) (w 0x99c03a43338ade 0xf861f0820284cf 0x1d205ec0bd00e9 0x167a203c26104c6)) (q (w 0x3040a3441184a2 0x61e0c38b98828f 0x7f62ed81fd0bb1 0x17c1d9893707a9) (w 0x175c2ec8a9b0bfa 0x24cc01b43b38bfa 0x19c41cb40379492 0x94c31885ad0e32))) (q (q (w 0xe5e4ff81e7006e 0xe5a0e6c1cd0fe1 0xe5e01c893f087a 0xf2419783410479) (w 0x194453481251716 0x16b432786710c2e 0x1fa2092c93f04a6 0x98c03a812501e6)) (q (w 0xdc1cc85af04c2 0x177c4cc806d06be 0x4c49b88e1072e 0x152402788b30aa6) (w 0xecc2aa89bb1086 0x17f42dd85bd050e 0x13e0b085f0806f 0x44101857b10c1))))) (q (q (q (q (w 0x17c40b085ee81e7 0x2b60568074824b 0xde2fe803716c9 0xda11ec4890fcd) (w 0xb7c07440378a1e 0x584036820284c3 0x18aa040c0811356 0x160c008426386fa)) (q (w 0x12b459043978b02 0x130438389428767 0x107e17d80108793 0x13fa210c3550ead) (w 0x10e4456442384ea 0x115e22189808857 0x11f2240c0c304d1 0x104c20a8b8d067a))) (q (q (w 0x35c5b8447d96a6 0x176c23b8a2a81af 0x21044dd85d6891b 0xeea169c48d05a6) (w 0x5ac539449180f6 0x2314188830f079e 0x257c30c8a571252 0x172c38587110da6)) (q (w 0xc3e26381a90512 0x99a1e7c4470b81 0x43c03a426584ca 0x268c3ae8074821f) (w 0x1f5444c87b284cf 0x230400744a58fde 0xba440d44a9826a 0xa5e1fb82968957)))) (q (q (q (w 0x47200ac0150239 0x25403a4017802e 0x28e0518074812b 0x1d208cc11900e9) (w 0x2ec03a40b98172 0x44e08980748177 0x1d2086c10d00e9 0x15f44ad4075817e)) (q (w 0xe601d8038817f 0x1a3208ec56b0459 0x133c0c9422d8226 0x6f619081bc8327) (w 0x12c626a84d70141 0x15e44880571585 0x1f5a0b3c49502cd 0x122424287e31332))) (q (q (w 0xf9c34f864c8967 0x1d5425d8105077e 0x114c22880990242 0x2b0c20183370966) (w 0x1c3c35386790d92 0x1f541f8870b0e0a 0x4140358382896f 0xfc422984510006)) (q (w 0x22fc24e87e28007 0x1b1438b85bf0042 0x191c34880030d0a 0x209456485cd0c3e) (w 0x1e345018335096e 0x100c56184010e62 0x8601b87e107e2 0xe841df820910bd)))))) (q (q (q (q (q (w 0x114425d85cb0b8e 0x19e4362870b136a 0x8435188910d4e 0x1cc43c6801b0fb6) (w 0x861f880370fc2 0x101456580b30c45 0x1a9c32b803f1406 0x12cc2df406b851e)) (q (w 0x6a403586c70e16 0x1e343b182950f62 0x1f0c1f884c70e62 0x1f643ea87db0526) (w 0x16f2059c037003a 0x2ce05985fb0a1e 0x821dfc50f11b5 0x1f6405987e30912))) (q (q (w 0x2352010c7d5003a 0x1c6c059c2831442 0x127637086df0ce2 0x120c064858d11a9) (w 0x23141a08a910862 0x17041438345093a 0x1f0c0d4850f0872 0x843f187db0856)) (q (w 0x2354144858c8857 0x1f6c0d487e3068a 0x10ac56087d6893b 0xc843d844b38fc6) (w 0x231210dc7d70436 0x2d7c06880cf111e 0x19ac4af81a7093a 0x1f8c24787310f1a)))) (q (q (q (w 0x12cc3ed81a90fae 0x1f8c010821b0f86 0x9ec07740d18856 0x24c010421b891a) (w 0x12d403a402181a2 0x1f8400d802081a3 0x8e40404021806e 0x8e61a08acc8103)) (q (w 0x1e2a028c49f00a1 0x9ee25d84bd074a 0x1faa215c53f0f75 0x14fc3fb448d8a7e) (w 0x36406b8328893b 0x4206bc431085a 0x20fa194c4a70946 0xa541e743dd87ba))) (q (q (w 0x171400d8738879f 0x123c242817e893f 0x26c41d984a882ff 0xd2c19844a98bf6) (w 0x120614884808663 0x25ac24e817f0d59 0x100400e831d07e2 0x171439c85fb093e)) (q (w 0x12f44a786c282ff 0x74123831c8967 0x5fc193849f0802 0x12720bfc5c50e72) (w 0x123404983270642 0x91e2e2873902fe 0x1ce404984b3064d 0x110c0e5449d8b8a))))) (q (q (q (q (w 0x1274244831d0906 0xc9c071816d048e 0x1ce40bf848d0126 0x143c4b3417f8b8a) (w 0x5fc21581cb8892 0x17ca0bfc5c50e72 0xc762bc8247883e 0x17bc2f882f90269)) (q (w 0x119c35d8118864f 0x3541c5854b08d6 0x126c316441f97d6 0x15ac29a442b892e) (w 0xb7444b83a6891b 0x1d224bc41f01aa 0x65a24dc4d509ae 0x16bc26b84d500ea))) (q (q (w 0x116e22d8a66832f 0x10a224ec0371035 0x10a603f807b0406 0x14d429c83db0729) (w 0x2ee05d841487b7 0x85c1dd871516a5 0x1a41ee83df059e 0xd5c1ba833d00fe)) (q (w 0x143c00e8443153e 0x78c08b8010842f 0x2fa415a82b708fa 0xa0c4cd866e856b) (w 0xfac16782b505ba 0x7e410b83e507da 0x103400e8443006e 0xbc3e0816d019a)))) (q (q (q (w 0x1f4c144880f0352 0x16a066c1cb0ffa 0x20942e58815057e 0x4c40d806b0e16) (w 0x740e682610042 0x1eac3a887810fe2 0xa2406683bf0f82 0x203c26387d30352)) (q (w 0x1b6c40f837280d7 0x1d1c2878611065e 0x206c21e84c702fe 0x85e135805a839b) (w 0x10f40098981039a 0x6a406683bf005e 0x1ae035880f0fa6 0xefc03586270939))) (q (q (w 0x203c3e98289019a 0x57c0e580a880d7 0xd0421e89210862 0x72c01b81f88153) (w 0x19b436f84f50152 0x1ac12f836d0352 0x1ae3e9880f098e 0x206a054c23f080d)) (q (w 0x1ae03580370036 0x299a066c2650b61 0x24ec19784bb12ca 0x7e64f387e4839b) (w 0x69c2b382eb1161 0x42c1c980ac834f 0x1142085c13b026e 0x8fe1a383c7079a))))))) (q (q (q (q (q (q (w 0x12135c48b0ea9 0x10fc1b7837706a2 0xad63ae8074800b 0x20a21abc4d30919) (w 0x10d21b6c7790e92 0x74206436f814e 0x110c21e84490072 0xdcc456806a86e7)) (q (w 0x9e01384bc80d7 0x105a1b9c4d30b69 0x8bc12843758676 0x8be29a859d01da) (w 0x94601b801b0f4d 0x1e9a1bbc0c90159 0x9443d143bf806e 0xc0e181878484a3))) (q (q (w 0x1e6c044808501a5 0x19c023804b04a2 0x195c03180650092 0x27941f040478d02) (w 0x12a42fd85f30be2 0x1e3412f82e90f56 0x2fbc15f82c505ba 0xc0a023c047062e)) (q (w 0xefc0238287051e 0x123c09440478f46 0x4340304049890a 0x11c0c487888097) (w 0x11c3c482930f46 0x2ec43c440638f46 0x11e3c287a3008e 0x22c1fb80490791)))) (q (q (q (w 0x11c0318793010e 0x18c19087928093 0x11e0248129008e 0x200a024c6970705) (w 0xe240304063806e 0x7cc0f581130212 0x19e08780ac80cb 0x1aca042c257036d)) (q (w 0xcc0188035098e 0x1092043c76d07ee 0x1e042478031006a 0x243c08b070012) (w 0x107c3ba4087810e 0x12243b6801d1206 0x178c2f0802105ba 0x1b6c36f871b105e))) (q (q (w 0x13bc019803509ee 0x22601b877d098e 0x1d4235872716a5 0x22e00e84970232) (w 0x1364045840f0ed9 0x97c27782850b62 0x22c45087628117 0x1b6c36f889b0e36)) (q (w 0x231401b877d0f02 0xd4044855b0eea 0x1de42fd87810066 0xba42548780806b) (w 0xa0414182550042 0x19c40198031051a 0x1da43bc88e30eb6 0x1b843af8035010e))))) (q (q (q (q (w 0x1de401a82ed178a 0xc626380870ed2 0x1df4018801b0ee1 0x10fc06b4031806e) (w 0xc43bc403386a2 0x111406183748063 0x48c04e4035880e 0x36a043c2a1054e)) (q (w 0x1f7a044c4d509ae 0x2a540fe408b84aa 0x23f43e740d385a2 0x56c1f040d78fbe) (w 0x202a084c5f1057a 0x35e40584c701ae 0x68a087c6d31111 0x11442a386530e1e))) (q (q (w 0xd0c5f9838306b6 0x11c01884c70932 0x116c0ea86ae8247 0x1a5c091884514ce) (w 0x272c07080510c1e 0xc40ca84990bca 0x11c4154051808e 0x4a6023861e8247)) (q (w 0x188a0d1c0470c41 0x11c02641b7808e 0x756023860c809b 0x7ce02380310c51) (w 0x94601880470c59 0xa060188047104d 0x1822146c0310c01 0x11c50b42ed8062)))) (q (q (q (w 0xc448043038062 0xc43024317808e 0x11c0188a4086eb 0xefe0188a228713) (w 0x22e21e4c0311495 0xf2a1e6c031008e 0x2d621e5c031008e 0x11c58d43dd808e)) (q (w 0x11c018897487bf 0x11c01880fc881b 0xc40238ab481fb 0xc40238a06883f) (w 0x11c01889c0884b 0xc4023823a8863 0x8e01880228477 0x11201fc031007d))) (q (q (w 0x502022c031008e 0x26f20a0c0470062 0x90222dc031008e 0x5ba120c0470062) (w 0x11c02b416f808e 0x11c018830e80af 0x11c0188262861f 0xc4023827a84c7)) (q (w 0xc4023842a84f7 0x11e023836c8857 0x4a2018c0310109 0xa34094408583e6) (w 0x8c611887f4851b 0x732024c04d0091 0x2954094404d8d92 0x200a0b4c16b02d2)))))) (q (q (q (q (q (w 0x1fe45ce84850012 0xdb604586f0839b 0xb3c0f581190439 0x464233447d81aa) (w 0x3d40858060891b 0x45c15b8a930716 0xaf44a0822c81eb 0x1f40df8161022e)) (q (w 0x3d452d410b84ca 0x9940b0815f06d2 0xb3424840f58216 0x24132810b03d6) (w 0x3d608b80f5164a 0x152085c17f0b8d 0x2d4c0f58bd7043e 0x46c1c984d914b6))) (q (q (w 0x2464234405581ea 0x15412f865902c2 0x1ec08b80f50032 0x1d042ad874480ab) (w 0x111420d40f58ea2 0x87e4d98082837f 0x120c244891b1005 0x4423285f2845b)) (q (w 0x5bc15143698406 0x105603a841482df 0x104213cc29104f1 0x2c9a232c07f0af2) (w 0x174c13c4497895a 0x98a24ec0c31376 0x1a44094426385c2 0x14142ba820485c3)))) (q (q (q (w 0x81626689b71106 0x4e609c82d904e5 0xb6603f807b0405 0x17ba24fc9250fcd) (w 0xc7601089b1063a 0xa4c2638847128d 0x10f44ff840103ce 0xec3ff443d915a)) (q (w 0x3221ec3e9087a 0x6243f9400d8d62 0x36149800d0313 0x24dc2fb876f00d5) (w 0x4c010800d0e32 0x24da006c43d100a 0x201420e89ff0bee 0xa4c0c4800d087a))) (q (q (w 0x62619087f2801b 0x360068bb10f6d 0x360068b010fcd 0x13635386b10099) (w 0x38c05a85ab0811 0x18dc4248b5f08b6 0x1a9c335802900b6 0x1c6438b8021036e)) (q (w 0x11415f82c50596 0x156c2b2830f1002 0x208c0d3806f17e6 0xa2401c87ff098e) (w 0x343e4873d05d2 0xa603588050802 0xe43ff83df11a9 0x100403588050e7a))))) (q (q (q (q (w 0x18c01487f313fe 0x342b487c88053 0x85c0c487b6808b 0x342218457052a) (w 0x6c3ff80451002 0xa43f38063100a 0xdac3e4402980d6 0x20140148021001a)) (q (w 0x1eda014c06b00c6 0x2e2014c0290396 0x31c0968015002e 0x9c43a9821d0922) (w 0x2012022c25f04e6 0x2732031c0370036 0x2a0424f40e38bda 0xc7425484830fe6))) (q (q (w 0x16ec3db80e30042 0x17ec00687c911c2 0x1ffc01b88050052 0x1202006c50f00c6) (w 0xa60218291028e 0xda2031c20f1375 0x17cc2f782fb0af2 0x1ac004800c81c7)) (q (w 0x1fdc096c48f090a 0x69e4c486be8313 0x1fd210bc12d0f8d 0x2ea4550412d825a) (w 0x1ac174801b173e 0xa4e49b82170012 0x1bac096835d12c1 0x841628937042e)))) (q (q (q (w 0x120c14989ff01c6 0xa4e29e8ad2825b 0x1ea43c783570cd2 0x134c11a80ed033e) (w 0xa4c2ce40ed8536 0x1bf44b082450cd2 0x143c14480ed173e 0x62446c82c500d6)) (q (w 0x85a076c483025a 0x1c5a076c0ed126e 0x3b42ac830d14a6 0x120c46c806b0536) (w 0x82076c12d0312 0x23644ff80ed034e 0x120c287812d0312 0x17c37f847c81db))) (q (q (w 0x1542418bf10666 0x6240e78aa0825b 0x1ac17486bf025a 0x6c5cf412d8012) (w 0x4b6004806b025a 0x85c00d8bdb173d 0x4b4010800900d6 0x4b4580801c825b)) (q (w 0x17ec4ff412d8036 0x17d2076c12d01da 0x13644ca412d85b2 0x2414b800c8313) (w 0xe5429b41a78ff6 0x25ac0d387be839f 0xd9a0d3c5fb117e 0x69c10f8439003a)))))))) (q (q (q (q (q (q (w 0x87e28783ce842f 0x260a03ac1f500e9 0x4a2149c3c503e6 0x69c108430d883e) (w 0x69c0414211843e 0x20e108821f0872 0x1a9c202812108a5 0x84638b86850e32)) (q (w 0x1c7210fc3371275 0x1efa026c719009a 0x13425e844901ca 0x1b2438c80830fde) (w 0x236c10b404d8e3a 0x12ac46140e58a1e 0x4bc07287fb009a 0x69c00e850f1036))) (q (q (w 0x69c04180390106 0x20e0998172809b 0x15a01cc4010071 0x1b2443c84bd02da) (w 0x1c6438b871d0d4e 0x7ac063883881cb 0x97c16e8301056e 0x122407285e5071a)) (q (w 0x1ac2e582bf0216 0x100401c801d001a 0x11614a8044825f 0x8458a81cb025d) (w 0x100400e800d0912 0x12244c7803900d6 0x100401c801d001a 0x484082401d80d6)))) (q (q (q (w 0x61c5c140398132 0x13ec36c85b0825f 0x17ec51f412d825a 0x4bc27d4133803a) (w 0x4b62be84d3025a 0xe8c01e81410f5d 0xb044a28a310132 0x1b24202840308a6)) (q (w 0x1c3c36986a70cf2 0x4b4085870b0e0a 0x74004800d07e2 0xec2c2813301da) (w 0x4d4123403b8a12 0x86201ec98b0766 0x143c07983e107d6 0x4b62fd898b01c6))) (q (q (w 0x8c453484cf0e45 0x1f343a7866b070a 0x1b402780f2825f 0x4bc46c856d0bf6) (w 0x22fc1f4803b0042 0x742fd896b01da 0x6447a8370809f 0xf542b681f7076e)) (q (w 0xb342f8810907da 0x4b44f28161059e 0x13c12f80e31316 0x22fc287896b005e) (w 0xec00e85fb07d2 0xee04b827e803b 0x1a52027c0310d39 0x5ac4bf406d85da))))) (q (q (q (q (w 0x38e1bd8450812f 0x9f2079c0d5074d 0x2212084c1ad05ca 0xa443a9412d86a2) (w 0x7f42ea80d31492 0x24168825f1262 0xaa42ec40d396ca 0x152442c83d90a6e)) (q (w 0xbec17c80110af2 0x297c1318450825f 0x193c3188653062e 0x50631883168267) (w 0x131444d868515fd 0x126c2d841738b4e 0x6bc2038266830f 0x143427c84fb069a))) (q (q (w 0x1bc20d3c57d09a6 0x6be19a84e10062 0x1eb20fbc2e70501 0x12a014c4450052) (w 0x1940088387073e 0xf6a025c1f103d6 0x67c052406597ca 0xb144c689f70542)) (q (w 0x17e444e40a584aa 0xf5c1b7821c83fb 0x136c26c853107b2 0x17e409785f0842f) (w 0x1b41c0412f8ada 0x8660618bb680db 0x9c00f830b0381 0x81c10484ea803f)))) (q (q (q (w 0xfd405a863903aa 0x22d4201840b0b4e 0x17e406941c19122 0xee04d803a81a7) (w 0x1722006c00d1005 0x68c33d420789b6 0x88612782208413 0x8c61bf837b0519)) (q (w 0x1f7a123c06b1031 0x4c02642638042 0x43415d427d803a 0xb0213fc4d90a52) (w 0x1c3c35886c90ece 0x1d0c160428d8e16 0x1c6438e86b10d92 0xbee01b804c8583))) (q (q (w 0x106205dc4470175 0x87416783ad0756 0xe5c55e43018a62 0x14dc5a582ce8617) (w 0xaa441c430f843a 0xc04185830f03d6 0x265406880ad02ba 0xaa612f875d050a)) (q (w 0x2ea125c4390495 0x92c06f84470786 0xb4e2fb82d28603 0xe5419183ad0831) (w 0x2d2c5a68060861f 0xc2c155830f0a6e 0x464051810d02b2 0xac4157875d050a)))))) (q (q (q (q (q (w 0x2d2c29b42ab8552 0x464155847f070e 0x5641858a29021a 0xa14157875d0146) (w 0x73a155c2a90562 0xb4c2a7847500d2 0x4341858a290556 0x1d7414281190146)) (q (w 0xaa415782b102b2 0x278423f8a28821b 0x195408680610b5e 0x4345148adf00c2) (w 0xee41d6853682b3 0xaf20acca2902b2 0x56412f875d0146 0xaf20acc10d107a))) (q (q (w 0x9920e7c75d0232 0x5640e785af0a76 0x1d720acc10d107a 0xf64389848d0566) (w 0x1545f88b530022 0x20e202ac1f103d6 0x1d740f580a3055a 0x28e0ac810d107a)) (q (w 0x1f406883010159 0xadc09d80610eba 0x20f40ac81eb0146 0x20f415a407d821a) (w 0xa342e541cf821a 0x9bc07685f500d6 0x2b412580c91632 0x13403e800f039e)))) (q (q (q (w 0x7ac09d89bb00c2 0x56402a800d03e2 0xadc15f883d0eba 0x2352007c10d0146) (w 0x57c2fa806b0582 0x3c05d80c901be 0x56402a800d0eba 0x134076810d107a)) (q (w 0x34405640558872 0x20f43ae80a300aa 0x3c20a8013021a 0x97c086883d0eba) (w 0x99429680cc801f 0x156007810d0312 0x1540c481130665 0x9fa007c00f050a))) (q (q (w 0x11402d40558b5e 0x1eca022c00f0d7e 0x1b240228b0b128a 0x226c2e582bf0e3a) (w 0x1ac11e88d50e2e 0x13400e800f0d7e 0xf1c21340458026 0x41418c80cf0706)) (q (w 0x1a44139813f0172 0x4a414a83050c8e 0xe843d982b70aae 0x114c22881bd01f6) (w 0x1140f384b50fca 0xafc16482cb04be 0x1ac444d86850b96 0x110446a87190e2e))))) (q (q (w 0x145c14d806b047a 0x3c39a86bf001a 0x116009804d003a 0x62405c8bb10e11) (w 0x1ecc12f84b5052a 0x79c07687e50d5a 0x4c026801d0d7e 0x904140400f801e)) (q (w 0x114254800e80b7 0x6e00d804c801f 0x2c245f140458026 0x7402284a900d6) (w 0x1f60078037009a 0x12a403582e911bd 0xdc026800f02fe 0x147)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,0xad052823406a02f016c0aa04c02100e8038015),(2,0x3e01b60d70680310132088),(3,0xcc04b0238088024004),(4,2089179),(5,0x7d01f00f0070020),(6,1785946),(7,16712032443),(8,13825851550),(9,16980582587),(10,0xda051827813809b),(11,0xda061827813809b),(13,16913473767),(14,16711131221),(15,0x2c0150094042009803d01c00a4048018),(16,16711630906),(17,0xaa05301600a004a022),(18,0x1fc0d606702f015c0aa016),(19,0xb00540098020),(20,14295572633),(21,0x7f03e80ec070019),(22,0x6e835018a0c2),(23,11275534473),(24,0xc68108066004),(25,0x74039c1ae099),(26,14295654553),(27,2072825),(28,0x11a01d0078036015),(29,0x13601f00e002a013),(30,0x8003fc1ae0bb),(31,0x34a18d03101540a4004),(32,0x14402a013008a042),(34,16711999675),(35,0x3e009c042017008803c012),(36,0x35013809804b02100b0038004),(37,0x1d60cb05d82ac14409b),(38,16913473660),(39,0xa88108066004),(40,0x17e03f81f40ce05b02b81540a4004),(41,0x7502b81560a5),(42,0x3b41d60e305e02ec14409d),(43,0x34207d02d8154030004),(44,0xfd07703ac1c40ca),(45,0x4e02280b805802200f0070024004),(48,13691617436),(49,0xfd06e83541560a5),(50,0x7603ac1c40da066030817609c),(51,0x36c1840b2051027412c094),(52,17047347391),(53,17047691390),(54,0x2d013809804b0210088024004),(55,69826371182633),(56,0x13001e80c405c028),(57,0x58022806d026807002a012),(58,0x738354184095),(59,0x6b831817e09f),(60,0x7383781ae096),(62,0x7c835c1a80bb),(64,0x10007f83ac1ce0ba),(65,10805772437),(66,0x13809802e0160078038004),(67,0x9d04680b403e01d80c8054017),(68,0xe7071835c13e097),(69,16644522035),(70,0xbf01fc0ae01f),(71,0x7f03e81b807c03c),(72,0x1fe0ee073837c1ae0a9),(73,17114800341),(74,13020446739),(75,68725785460765),(78,0x11a02d0070036017),(80,0x61028812e095),(81,0x7c835c17606e),(82,0x28013a09b03b817c0af03e80f8076038),(83,0x610288136097),(84,0x74039c1660a8),(85,0x1d40e605e82e813c09b),(86,0x1840b2051026812c094),(89,0x17e09b03e41ae0d503f80f8070026),(90,0x11400e006002a012),(91,0x11402a007002a012),(92,0x610288132095),(94,0x61028813a095),(95,0xff07603ac1ce0ca),(99,0x6a026c130095),(104,0x758354184095),(105,0xff07e8350176099),(106,0x75836c1760a3),(107,0xf807302e8150052),(109,0xd7061028813e097),(110,8389091353),(112,0xbf01fc0bc02f),(113,0x2b406b02f016c0a404d),(114,0x17f03e81780b6055),(116,0xc405201f00ec070026),(117,0x6302d406e03581880b404e02100e8058027),(118,0x7c83580fa05f),(119,0x8003f41d60dc),(120,0x3741780bb05902a014a09d),(121,0xeb06f03701b60bb),(122,0xfe07503980de005),(123,16644243513),(124,0xfe05e01e00ec05401a),(126,0xc6013809803b01700b0036004),(132,0x13603380e006402f),(133,25503285373),(135,0xd2819c088024),(138,0x1dc0ec075833814609e),(140,0xdb06102ec14409b),(141,0x1d60de06d830c17609f),(142,0x75839c19409c),(145,0x19c09c0420138078024004),(146,0x8003fc1dc09f),(147,0x14001f00e006001d),(148,0x18402600b0038004),(149,0xcc04b02380cc024004),(150,0x7f839c1ae0a6),(151,0x7f83f41d60bb),(153,0x1ac0c405e02d814807803b01900b003c004),(154,0x7f837c1ae0ae),(156,0xfd06e82e016409d),(160,0xd606202f016c0a403e01e00ec064004),(161,0xbf01fc04201f),(162,3121499),(163,0x1ba0d805c0274132088),(165,8523571232),(166,0x6740bc03e010007c034016),(167,0x11b00e006002a012),(168,0x8003fc1dc05f),(169,0x6f035c18c099),(170,0x14007c02600fa03b),(171,0x5d0270136097),(179,0xb001fc03e019),(180,0x16809802c010806c024004),(183,0xc484e809803e01d80c8034004),(184,10805821592),(185,0x6841dc0eb03e818c0bc05b),(187,0x12a03500b8056025),(190,0xd603b01c00a4046016),(191,15704498285),(192,0xfa06c031016c0aa032),(193,0x3f01d60de06d82f817609f),(195,0x738354164095),(197,0xa004e807c03b01c00c805a01a),(201,0x2d406c035819c0b604f),(202,0x7f033815c0a404f),(203,0xe707183541700a8),(206,94569275629730),(209,0x18902600b0038004),(211,0x7f83ac1ce0a9),(215,0x67431a055029011404a004),(217,0x7f83ac1ce0a6),(218,95668787273890),(219,0x18c02600b0038004),(223,0xdc06a8310132094),(224,0xd0815409804401e8070030004),(225,69827377741884),(228,0x13607c0398076029),(229,2039961),(230,16644751455),(233,0x1d60e206f036c19e0bb),(234,0x19102600b0038004),(240,0xfe06b03381780a0020),(246,16644907227),(247,0x15402a814803a019),(249,0xc2813805c01e),(250,1892515),(251,0xc4013807e02e),(252,0x1b40d606a01fc0be054),(254,0x7f83f41ce0be),(255,0x15a02f016c0aa01a),(256,0x14001c00b404a020),(257,0x6f835819c09e),(258,0x7383881ae0d5),(259,0xee07603ac1760a3),(260,0xa204e02600b0038004),(261,0x1a903580ec05a029),(264,0x2fe05e02d81540a401d),(265,0x4d81b00d703f817c076038),(266,0x6f035c18609e),(267,0x3ac1c60d7067832c1780bb),(268,0xd505e02c8152099),(269,0x8003f41d60d5),(270,0x5e02ec15409a),(271,0xaa015c0aa04d),(272,0x1d80bc05682a81520a4),(274,0x2b406b02f016c0a4043),(275,0x12a01d00b0056027),(277,0xb001fc0ae050),(278,0x1fa0f806a83280fe05f),(279,0x4001dc0ec07583a01c40a8),(280,0x35816c09602c0110070024004),(282,0x7583a01ce0a6),(284,0xab031c0b6057),(285,0x31016002f013809802e),(287,0x56828c05b02b014808e042),(289,0xbc05902b4152094),(291,2080894),(292,0x28007d01f00e005a029),(294,0x2a80f806d03581a8014),(296,0xc6013805c01e),(304,0x6202900ec070026),(305,1523770),(306,13020651699),(307,0x7583881640a2),(308,0x1b00b804e0264128088),(309,23623065631),(314,16040911006),(316,0xbc05682a4132094),(317,0x5800da05e02700b8058004),(318,16711639125),(320,0xc4013805c01e),(325,0x1da0eb074039c1b40cb),(329,0x2fc07f028813005c01e),(331,6107619353),(335,0x13607f00ec070026),(348,0x6a02600a8039),(355,0x7582ec15a0a9),(359,13691756731),(362,0x7e833017a0bb),(364,14967029935),(365,0x7e033417a0ba),(368,0x14b02600b0038004),(374,0x18d0210088024004),(376,0x17e03f819c07602f),(377,0xdb06602ec1580aa),(378,0xbf01fc0dc02f),(379,25636626463),(381,2039932),(383,17047216314),(385,0x2d814c09c03b0170088036004),(387,0xb0017807e03d),(390,0x3f81bc0d604c0160078038004),(400,8523538457),(402,0x1fc0ea07303500de054),(403,0x10007f83b81ae0bb),(404,0x6f836c1ae0ae),(405,0xfe07e03e017406e),(408,0x1d00d806b83541a00c3),(409,16040943774),(412,0xfe06202d815c07c032),(415,0x7e03741a80ad),(418,17047175231),(419,0x14602b013808e042),(420,0x75839c1940aa),(425,0xff074039c19e0c3),(428,0x1fc0ef05e02ec1640aa),(429,0xfa06c02f016c0a404a),(431,0x6b03500fc053),(432,0x7483781ae096),(433,0x7f02b815408c03e),(434,0x166035819c08c026),(438,0x19d07c02e80c4052),(441,15772475607),(442,0x1890210088024004),(443,0x1840b20510268128017),(452,0x15402a813805c02c00f0070028004),(465,0xb0017809a045),(471,0x7f833817e0bb),(472,0x6602ec148094),(473,0x8003fc1ae0cf),(477,0x1fc0bc05d82c815c0aa),(479,0x18502a814c044004),(484,0x18902a814c044004),(485,0xce81fc0d406602f016c0a401e),(486,0x980420148094038012),(488,0xbf01fc09e03e),(494,0x19c0aa053027009c03c004),(495,0x5fc0fe07d033815c0aa004),(499,0xa8014409c04c),(500,17114800297),(508,68726724976666),(509,0x15602f015c036013),(515,1589427),(518,0x6703101780ae05501f00e0064004),(519,25636626523),(520,0x3b81d80e806802b81580a8),(527,0x18503f81bc0d601e),(528,0xee074039c1ae0c3),(529,0xe8073831814c09e),(530,0x2d813008403b0160088036004),(532,0xff07383581760af),(533,0x18c02f816c0ae02e),(536,0xbe01fc0fa05f02600b8058004),(537,0x7e02e80f803f),(544,69827377856603),(559,0xfe07d036017807c03c),(562,0x3fc1d80e8068033c1580a8),(572,0x7e03741b40d4),(584,0x1fc0bc05d82c815409f),(587,0x7f835c1aa0cf),(590,0x2020fd06e8354152099),(592,0x19d03f815c0a404f),(594,0x3f01a80ba04c015007c038),(596,0x7f83e41ae0bb),(600,0x73838c12e095),(602,1925283),(616,0x1a50358154086032),(630,0xe907382b814e0a2),(632,0x9b00ec070016),(633,0xb301ac0ce02f),(656,0x2d406e03601ac0ce02a),(679,0x7e83b41d609c),(683,0xbc05d82c815e09a),(715,0x6f82e8136095),(726,0xd801880a4032),(732,0xd505e02c8148099),(742,25502392365),(771,0x75037c1960c5),(776,27985420396),(777,0x16603f81ac0ce046),(778,20871897182),(780,3547457),(781,0x7e83b01b80bb),(791,0xd401880a4032),(792,0xd281880a4032),(795,3252501),(797,3350805),(801,3449113),(803,3186971),(804,3219739),(807,0xd601880a4032),(809,3514715),(810,0xee07583881760ad),(811,3449129),(813,3219755),(815,3547451),(821,3449143),(825,3383611),(826,3416379),(828,3383643),(834,3416411),(835,3252549),(840,3187019),(841,3219787),(850,0xc6014409c04c),(851,3449173),(852,2924885),(853,0xeb06f036c18609a),(854,51682885648409),(856,3449175),(858,0xd081880a4032),(863,0x7c836c1a80bb),(868,3514721),(873,3449189),(874,0xd281540a4014),(878,0xd505902a4148099),(882,3416427),(884,3481963),(886,23958888556),(892,0xe8073835c1860a8),(893,0xfd06b8354152099),(895,0xee075836c1860ad),(913,0xfa06202f015c0aa03b),(915,0xcc05d82b4134094),(916,0x5d026007e018),(924,0x7e03e01d406d),(925,0xbe01f40d803b),(933,2924887),(935,11275534393),(939,0xee074039c18c0c3),(942,15772180658),(944,0x10107583a41c40ca),(951,0xbf01fc0bc03b),(953,0xb201b00d6044),(957,0x16407301f40d6044),(961,0x1f00b20540288130094),(967,0x13603f80ec070026),(974,0x6702fc14e09e),(978,10403119255),(980,0x5d02b01560a7),(982,14765695129),(1040,0x5f02ec15a094),(1041,68726389317673),(1051,3383607),(1064,0xff077035c17609f),(1066,0x1a104d81fc07803b),(1070,0x16a03701ac09402a),(1074,0x16a03e81b80d604a),(1075,0x7e82f817609a),(1077,0xf906f035c1aa096),(1078,0xb201b00ce024),(1080,3383655),(1081,0x7e82ec148094),(1082,0xb201f40d6024),(1085,0x156033816c0ae04f),(1086,0xfe06b03381780a4032),(1088,0x5982ac067031015c0a404f),(1089,0x73835c1aa096),(1092,0xb2019c088024),(1094,3383679),(1096,3416405),(1098,0xbf01fc0b603b),(1100,0x7d01f00ec070019),(1101,3416445),(1103,0xeb06d835c19e09a),(1104,25502392379),(1108,0xf807503980fe06f),(1113,16980484252),(1114,3416421),(1118,0xb081fc0dc05e),(1119,17114800281),(1121,0xbf01fc0ae03e),(1123,0xb301b80ce046),(1125,0x1d60dd06d832c158095),(1127,0x3b81d80eb05f02f01760aa),(1128,3383639),(1129,0xeb06d835c1880c3),(1130,25636626526),(1131,25636626519),(1134,0x7f03e81b80d803b),(1135,0x7f03e81b80d803e),(1142,0x6f035c1a2096),(1145,0x16603f81ac0ce026),(1149,16644956259),(1151,14228742341),(1155,0x7f03101780a403b),(1156,0xb001780a0019),(1157,0x16a0a501b80d606202d013808402a),(1161,0xfe06e01f00e0064026),(1162,0x7f83f41bc0be),(1174,0xe80630310110051),(1175,0x28007f01e00ec070019),(1180,0xb0016c0ae050),(1181,0xaa015c0aa044),(1182,0x7503381960c5),(1183,15705358435),(1186,23623090201),(1196,0xb301b80ce023),(1199,3449191),(1218,0x7f03e81b80d605e),(1223,69827377741883),(1224,15168004259),(1231,0x7f83f41ce0de),(1232,0x7e83b01b80cc),(1235,0x77039c1c40c6),(1236,0xd681fc0ae050),(1243,0x7383781ae0d5),(1245,0x7e83741aa0ac),(1247,0x13a03f80f007601a),(1251,0x6602a414a09c),(1254,0xa001f4076019),(1256,0x1fc0d606702f015c0aa032),(1261,0x1d60be05e02ec1640af),(1263,0x1da0ea05e02ec14409a),(1265,15906726044),(1268,0x1b00b80548280132094),(1273,0xee07582ec14609c),(1280,0x15602f016c0ae016),(1281,0xaa01540a404d),(1287,0x13603f80ec070016),(1290,0x2fe07f01e00ec070019),(1293,23624032350),(1298,0xc405e02b814808c03b),(1299,0x7583a01ce0c6),(1301,0x10007e83ac17809c),(1302,0xb203140d8024),(1304,23623090205),(1305,0x6202a8148088032),(1306,0xa804c015c050017),(1313,16644915299),(1315,0x6801b00d703f80f8070032),(1318,0x15603f815c0aa016),(1321,27985420347),(1324,0xee07603ac1c404b),(1329,2892123),(1331,0x15602f015c0aa046),(1332,0x4d81cc0d605d02a00ac038),(1335,0x1d40e605401fc0de028),(1340,0xb003e013005e),(1345,0xaa81880a4032),(1348,0x7d03601880a4032),(1349,0x6e035c1aa0cd),(1356,0xc405201d80e0064016),(1357,16980213949),(1360,0x17e03f81ac0ce03e),(1365,0x3b81d60e206e836c15809c),(1367,0x2f80be05d82c813407d),(1369,25502392397),(1373,0x1fe0eb05d82c815e09a),(1382,0xab016c0ae046),(1392,0x2d40ef03601ac0c404a),(1393,0x136073035817409801f00e0064029),(1394,20871880763),(1397,0x17f02f016c0aa01a),(1401,0x7e82f81760aa),(1408,16711852201),(1412,16711868585),(1414,0x1fc0dc06202f014807c032),(1416,0x1d00e705c02a4146088),(1417,0x2d40ab03701b00d6062),(1419,69827377856606),(1427,0x6f035c1aa0cf),(1430,0x6d03301960c7),(1432,0x3b81d80eb06502fc1740ac),(1433,0xfe06e033817807c026),(1435,0x100076034017e0af),(1438,0x166035819c05e029),(1440,0x1fa0ee075838815409c),(1443,0xfc06e82f41740a5),(1448,0x6b8354188099),(1450,0xfd07703ac1940aa),(1453,0x17f05e02e00aa033),(1454,0x17f03f80f007601a),(1455,0x9b01fc052023),(1456,0x1f00d505e02c81500a4),(1457,0x17e03f81ac0ce057),(1458,17181941980),(1460,17181941973),(1462,15436439719),(1463,0x2fc16003f81780ae03d),(1465,0xfd06e02ec170099),(1469,0x1dc0e7071035c1860a6),(1471,17114833109),(1472,0xff073835c1aa0ae),(1475,0x6e035c1aa099),(1477,0x15406d03580aa044),(1479,17181941933),(1481,0x7f02fc14e09e),(1483,0x17e03f819c0bc02f),(1491,0xec075838817e0af),(1494,17047683135),(1495,23623032863),(1498,0x1d80eb05e02c015a0a3),(1499,0xbc05902a4132094),(1508,0x16703f81ac0ce03e),(1509,0x1d80eb06502fc1740af),(1513,0xd70610288132097),(1518,0x6782e8136095),(1521,0x1d40e606a02a00fe054),(1522,0xeb06602ec15609c),(1525,0xeb06d833017c0bb),(1530,0x1f00bc05902a0130094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa2433487170165 0x5fc0d482e90c22 0x29bc03e8037009a 0x12a403580450146) (w 0x16a059cb09001e 0x6ec18a81270286 0xa0c37684e709ca 0x964241886b0192)) (q (w 0x291c5af824911aa 0x1844334867f0e2e 0x1f421c817f127e 0xba401b80f5009a) (w 0xa2440485610ac6 0x1140518a6f0166 0x2c2400784a900d6 0x24c58b806a80b7))) (q (q (w 0x134076800f02fe 0xbea03ec05b006e 0x1140358be3003a 0x1eca051c07d001e) (w 0x9f43f28297117e 0x1afc006805b0146 0x7e44c240a380fa 0x16c1f4806b064a)) (q (w 0x1143f580a30d7e 0x4c007804d00fa 0x28d4534400f84fa 0x8412a8ae3141e) (w 0xdc00d4013801e 0x8416f84a48037 0x116026801d001e 0xd143a786150025)))) (q (q (q (w 0x291a009c06b001e 0x134035834514a6 0x1d3c12a80370126 0x2c040e5800f0042) (w 0x3b4009400f8886 0x3c01b804d0126 0x3e00d81cb1602 0x134022801d0571)) (q (w 0x3e0e5800f006e 0x1152009c0090019 0x95454c401b884a 0x1bec1678b46803b) (w 0x2d441da82190dba 0xb340f1821c8043 0x40c07f8230806f 0x3c3a487df1022))) (q (q (w 0x74c26c8118808b 0x2b2026c329113e 0x5840ae84691196 0x136437f8aaa80b7) (w 0x14d4025853280d7 0x1f619d832c8097 0x1fe41fb81cd08a1 0x24e0078009001a)) (q (w 0x3da032c13d00c9 0xa7435a40a3801e 0x114c44d81730b96 0x82425d40ad8d0a) (w 0x860108b868167 0x2cc205dc37908a9 0x3bc54d85f1075a 0x4bc2b68b8f0bb2))))) (q (q (q (q (w 0x276a066c5490bf2 0x16c206fc1350bd6 0xb3c12f84b500aa 0x1ef202ac9e30a96) (w 0x3c40b87df1132 0x27343ef40ed8146 0x1ca421986110cfe 0x29e2076c00f01da)) (q (w 0x15407640f5801e 0x1fb2076c0cd0a7a 0xdb43e783f10052 0x1c2c382866b0392) (w 0x1f7c40585c7098e 0x2400680ed102e 0x3c02a853d019a 0x3de1fb8a8881db))) (q (q (w 0xa2c11a87a90691 0x15407680810b22 0x228202ac0090a9a 0x205c3ef8093028a) (w 0x13b45134081801e 0x8dc0c2805f165a 0x14d400481b30f52 0x15405f856d09a6)) (q (w 0xd341328266817f 0x15b410384d3134e 0x19205fc055017e 0x5b400582bf042e) (w 0xe3c1c388170f7a 0x28417e800f0e9e 0x11e41f1838f014e 0x10fc21b81710022)))) (q (q (q (w 0x241b0842d00ee 0x19609a85f505ba 0x14d203bc07705f9 0x165403284db1322) (w 0x4d42f78055019a 0xf4c23240658ada 0x4d403b85f481db 0x195407640778ada)) (q (w 0x3b602a856d0a66 0x13640508bd30f05 0xebc21a80ed0b5e 0x1540328077040e) (w 0x3c2b681350bea 0x834476859e80cb 0xebc02a85371662 0x104203bc56d0bea))) (q (q (w 0x1dc596805f0752 0x440ae80550012 0x4d42fa8065069e 0x3c06b40778ada) (w 0x5741b0807681af 0x17d4032834f0022 0x2fd2032c56d026a 0x17ac1b08bd30142)) (q (w 0xb6c1d48b370b3e 0x2f2c2d784d9072a 0x2417c8ba70466 0x15b403d8115019a) (w 0x3c032807f00aa 0x1f3c57281c880ef 0x3c40b800f0fbe 0x205a03fc0cd017e)))))) (q (q (q (q (q (w 0x1154329870f0b96 0x16bc1bc8abb01f6 0x233c29a8537057e 0x17d4241807f03e2) (w 0x24006806500ee 0x3c02a80cd0ada 0xde40a2845480cb 0xafc29b80fb0b96)) (q (w 0x4d406f81f11576 0x29e203bc009001a 0x54a03fc00f0432 0x25143de80df869e) (w 0x3b6007870f0d92 0x82425d803f0d8d 0xef426387ed07e2 0x40e0078749036e))) (q (q (w 0x190c158837701cd 0x1b1c29b80b702da 0x1fc10b80950f7a 0x99c3ae80d10432) (w 0x6dc31b81030802 0x173415f82cb0a8a 0x3407685cb0b8e 0xebc405874900ca)) (q (w 0x1dc05f82070bea 0x205c004803d04be 0x3c2b680cd00aa 0x1fc06f80a280ff) (w 0x205c03b85f5075e 0x15412f803d019a 0x4f203bc00f0ada 0x29c1c38061059e)))) (q (q (q (w 0x11e41f181710142 0xfac10a80df086a 0x17d41d7834f164e 0x214416380770906) (w 0x3342b68009040e 0xdb203bc06500aa 0x202c26387ed07e2 0x3c3ef88a10e0a)) (q (w 0x1fc014815480ff 0x1f7c45087110c32 0x3403b800f102e 0x240668065017e) (w 0x1de007880a80cb 0xfec327865308a5 0x1fe50083f7013e 0x12ec020810f0d8d))) (q (q (w 0xf340db82090d0e 0x1b141ce84ba816f 0x3462a2861106b6 0x21ea04bc2cb012d) (w 0x10405b88890e96 0x1060db8687079a 0x22842298baf0209 0x1ac444d86850d8e)) (q (w 0x1041a18acd0d5e 0x208c04b81290c8e 0x1f7a020c3f701a2 0x1fc10386af015a) (w 0x131c3a48041012a 0x7343e7800f07ee 0x1dc20088170ff2 0x1060078009001a))))) (q (q (q (q (w 0x1fe401482970f79 0x19405f8041001e 0x342b680cd00aa 0x94c55740418012) (w 0x12c1d786310e1e 0x131c1fb86bd0ca6 0x202c3fc80930102 0x64004800d102e)) (q (w 0x1364299838f06f2 0x15b40208019801e 0x2fc0328055019a 0x251453180028083) (w 0x9345c580b5066a 0xe00787ed039a 0x234436288810165 0xc351889110e2))) (q (q (w 0x18dc1318207012a 0x6dc39186470d22 0x131c04b88230252 0x643f687cf01a2) (w 0x205c40587f9039a 0x2400685170e92 0xe00785df06be 0x21ec25d85cd0411)) (q (w 0x1a9c46886c50e16 0xdc200cc6a31122 0x15c02186af0472 0x12ec4a283e50f7a) (w 0x24a025c00f0e92 0x1a1443d85cd0092 0x1b1c36286b11136 0x645c583350096)))) (q (q (q (w 0x1fb406880970a26 0x205c40587f9039a 0xd7c004800d0e92 0x24ea024c00f0bbe) (w 0x25c068832f0032 0x1fe40e687ed0092 0xc3a488171016 0x2fc032804106be)) (q (w 0x342b680cd00aa 0x3c28b85df0012 0xfbc3a480508007 0x3c001824701ca) (w 0x1b0c18385ca8013 0x179400483cb0e0a 0x91c28b80e505ee 0x822004c3ef0006))) (q (q (w 0x24ec1d184bb0782 0x1c6438e86a70d92 0x2fac16e85e506c6 0x6600787490592) (w 0x10617b80e103e5 0x474405819507be 0x1741cd838b0252 0x340e182c90032)) (q (w 0x25c4c782630012 0x1d243fc81cd07de 0x205c3f68003048e 0x7144f44009801e) (w 0x143e785a50172 0x7c0f688d3087e 0x187434d84e3065e 0xe9406a81a30382))))))) (q (q (q (q (q (q (w 0x1ef40b2830907ca 0x12f425d853d0592 0x342e385cb128a 0x39432b889b0d92) (w 0x1d2438c87170e3a 0x91c4c78263012e 0x235400787ed0006 0x16a002c003048e)) (q (w 0x440c181170236 0x2acc2188223009a 0x97c07980d5067e 0x22842e582630592) (w 0x120c00488170e92 0xc1238489001a 0x16c0084019801e 0x7e44f85570d56))) (q (q (w 0x126088806b0231 0xe2c5f582cf003d 0x35419f804908d2 0x29200fc25f01e6) (w 0x2f4c00880a305fe 0x18405e806701b6 0x118c1c58407067e 0x205c44f84690d56)) (q (w 0x3c12387df05c6 0x100c19a80468093 0x16ac12e825b0452 0x3c3ef82a3054a) (w 0x41c04c84048097 0xa82026c6490792 0x13414082290116 0xcfc0ba8061023e)))) (q (q (q (w 0x11a423180490716 0xb8c162804b01f6 0x186400f87df0656 0x1c44353866b0ce6) (w 0x1d2400c870b0e0a 0x3424a84930906 0x2400282470912 0xc2ff88170fda)) (q (w 0xcfc1794019801e 0x11a4231838b0a5e 0x1564199832b022e 0x120c244800d0032) (w 0xc12385ff000a 0x160078009102e 0x1fb2004c00f0f79 0x3c3fc4019801e))) (q (q (w 0x1260078816803f 0x2042025c00f0bfd 0x3c3a4404d801e 0x15600787ce80a3) (w 0x23ea02bc00f0531 0x3c5b0405b801e 0x1960078bac80bb 0x1ce2033c00f0391)) (q (w 0x3c521406b801e 0x11e00780468103 0x1e0a045c00f0115 0x3c1b64095801e) (w 0x2b6007822c814b 0x22a2059c00f0399 0xc2425e400f801e 0x2f6234800c816f))))) (q (q (q (q (w 0x2a2a05fc4610019 0x10dc19840cd88ea 0x36e26a8b7a81ab 0x38a06fc05f0e4d) (w 0xfc410840e187e2 0x3961c5800c81c7 0x32073c3930019 0xe4400640ed8946)) (q (w 0x40e253800c81e7 0x32086c4710019 0x45c006410f88da 0x446088800c8227) (w 0x3208ac45d0019 0x11bc006411788e6 0x476235800c8237 0x3208fc4590019))) (q (q (w 0x118c00641198232 0x36233800c824f 0x5a097c44b0731 0x112c00a40178896) (w 0x4d6225847a802b 0x108a09dc44b08fd 0x1414019413d8362 0x50e14480548067)) (q (w 0x1ad40ff825b0849 0x51634282250d0a 0x1b14135808b0265 0xafc1688263028a) (w 0x14f45bf85d90032 0x132420e80b300a2 0xfdc2fc85430a82 0x96c02241338026)))) (q (q (q (w 0x4cc035404584c6 0x1b1450d4153809a 0x98c17e8145166e 0x7c19385f1024a) (w 0x1324028853d0266 0xfc42fc85430a82 0x4962fc81510026 0x8fc212816f0d15)) (q (w 0x197c35e88c712b2 0x16b431886db066a 0x22c16e86b51466 0x12bc01e891504c6) (w 0x54c03b8011003e 0x15642bd85730af2 0x15042648051024a 0x13403585f90a86))) (q (q (w 0x62092c01307e2 0x1ac2fc812516d2 0x4ce38b8894824b 0x115408080ff0109) (w 0x2162b085630a32 0x11440ed83fd0035 0x113c153401b8a4a 0x11458641018b56)) (q (w 0x1224042404588a6 0x132400d40858d0a 0x150c04286e50d0a 0x1224028804d0a82) (w 0x11200dc125048e 0x21400d851d0202 0x132402886750d0a 0x122402685430a82)))))) (q (q (q (q (q (w 0x49412382e30536 0x6e09282470266 0x179438e86c904f5 0x116123848900a2) (w 0x3ec02282dd10cd 0x1ac00d82630a86 0x49412385630ac2 0x1b1413d4045809a)) (q (w 0x122402884550d0a 0x146412385630ac2 0x4940268543008a 0x14445e827a808b) (w 0x91c244804d0a86 0x1f2042c045024a 0xaec2d782650696 0x7c06682d5025e))) (q (q (w 0x14941fb80fb03a2 0x1a14372845108aa 0xef424485e10e2e 0x214131804d06fa) (w 0x494123804d0992 0x11403580190036 0x16e40318af280fb 0x1a430d82d104be)) (q (w 0x98c4a280090032 0xbac2f3871d0d92 0x1242031c2470912 0x97c2dc89bb041e) (w 0x98c004861b05a2 0x251411180110032 0x179c38e86c900c6 0x6c022807d05d6)))) (q (q (q (w 0x494123853d0912 0x43c30d401b80d6 0x3ec5ae85e4808b 0x18e087800d015a) (w 0x18a034c3ab1341 0x1064034826305c6 0x91c08785dd057e 0x24f45ee812680c7)) (q (w 0x165c006407d8c0e 0x28c4974085817e 0x30c15f80ad8012 0x7c461871f0c32) (w 0x98c1718103019b 0x28c50a4101848e 0x80c21d800911aa 0x91c24183d90202))) (q (q (w 0x1d2080c263057e 0x55c066843506aa 0x1f42098101024e 0x17740318137010a) (w 0x91c13182e3021e 0xafc07d89be80c7 0x144c2cf407584c6 0xa3c12283e500aa)) (q (w 0x5b4497831303c2 0xb642c484450012 0x1dc550871f0c32 0x120c12382e3009a) (w 0x33421d80ac819b 0x104c03a812707b2 0x19d415f808500fa 0x2a8438f86190e2e))))) (q (q (q (q (w 0x98c171804d00ee 0x56c0554075848e 0x106403480bf001a 0x1774022806300ea) (w 0x49429e801b021e 0x22a00dc06b0032 0x1b2451840458536 0x17a41df871d0252)) (q (w 0x3e2031c051161a 0xbb409480fd0586 0x1441fa83f3077e 0x15842b1851b120e) (w 0x12f2031c2ef00c6 0x19d436482a702d2 0xfc43b787170e3a 0x241c00082ef00a2))) (q (q (w 0x1504264806303b6 0x42000c2470a86 0x2031c10301da 0x134092801b008a) (w 0x2a6c12180608003 0x49c04a8117021a 0x7d45e980a70962 0x1e4034c5b109aa)) (q (w 0x5f41fa804680eb 0x1540a180e90446 0x36c283819f036a 0xd5418c84c90eae) (w 0x28c33584f080fb 0x9d42f180d90e32 0x10d4064807d0ab2 0x7d403a840706aa)))) (q (q (q (w 0x122424984950906 0x21612382e30166 0xa8448582c305c1 0x7640ed8046814f) (w 0x19d437283f5014e 0x1c6438b863109a2 0x21403b800f1542 0x134264805105c6)) (q (w 0x124c24a8489008a 0x150c2a08001048e 0x6c026812500d6 0x12c403180788003) (w 0x18408c80df006e 0x16c408b810d09aa 0xde30d825f03ea 0x1ac00082630a7a))) (q (q (w 0x28c418685e0808b 0x18c43638719011a 0x11400f80b307de 0x150c2a084c900a2) (w 0x6c0268125048e 0x4140a485e8808b 0x11440ff85190132 0xfc431886bd0e32)) (q (w 0x7fc09081d50c9a 0x14420286310d7a 0x12242a185410992 0x132454183f1048e) (w 0x134092804507e2 0x21f2022c0010036 0x184a046c48907e2 0x132442e890b063e)))))))) (q (q (q (q (q (q (q (w 0x23ca04cc2810d26 0x196c04c81dd02f2 0x1b9c04682eb0502 0x132435a86db0c62) (w 0x3c43e8493092a 0x2a84123804d00ee 0x150c26486310e32 0x1dc000801b009a)) (q (w 0x2660928247008a 0x1441ee8bc911e5 0x2ae24a8b32814f 0x2ac0d582ed01d5) (w 0x12542f487170dca 0x2342a18051014e 0x2361f983f50992 0x89c42e83c70c25))) (q (q (w 0x1440d582ed0cba 0xfd40078077009a 0x1b94599824707e6 0x17a438c871712be) (w 0x1342a1808d0926 0x11400780770002 0x6c04c8125048e 0x1242022c12500ca)) (q (w 0xa0203dc07b00a6 0x2d6c046c2f707a2 0x2e4111831906ea 0x14410781990776) (w 0x94c1398271048e 0x14a04cc25904ae 0x2e2053c21d0aae 0x1840868017002a)))) (q (q (q (w 0x1ec05380c70132 0x94c13882730272 0x6c02280650802 0x14f430d82d1024a) (w 0x5e000826300d6 0x5ac38e86c9004d 0xdd434e81b7011a 0x4d408c83190062)) (q (w 0x1004028819d00be 0x9e12c82570262 0x664018c10d00c1 0x9a00ac131002a) (w 0x20840cd83050446 0x2bac2074027848e 0x9c030810d0912 0x5409880fb048e))) (q (q (w 0x94c136807b014e 0x23200ac26305a2 0x7a013c5e30ac6 0x230c2078077006e) (w 0x16ac36a87191542 0x5443980af0a7a 0x98c123861b002e 0x6c000804500ca)) (q (w 0x15042a1806b024a 0x102000c53d009a 0x244a00ac88d0942 0x2cc4e840178286) (w 0x6a400b401b803e 0x5e02a85df00ca 0x14ca020c0e5017d 0x3dc00f404581e6))))) (q (q (q (q (w 0x1ae072806080bf 0x14ca03dc5330caa 0x15fc022406b80d6 0x2154006404589a6) (w 0x39c26c8532811b 0x2644f981188133 0x3cc05f40a78222 0x2e042c380908157)) (q (w 0xb940fb4091936e 0x3362458280815b 0x50a06cc2d704f1 0x6fa06dc0a30052) (w 0xcbc3b940e9867a 0x22cc062841901d7 0x5b418882bf0bba 0x40268b870012))) (q (q (w 0x1c7c30c87190da6 0xc843d68008818b 0x179406d80c5003e 0x220a076c2e90906) (w 0x2a8409380770f4a 0xba402680c5081e 0x31607680db170e 0x3a606180e91341)) (q (w 0x31400f83210012 0x106c0c78a2c81db 0x174401a84450b72 0x30c0008b6501da) (w 0x1c6436983210012 0xd6062801f11ae 0x1c74364848901e9 0x31601a810f081e)))) (q (q (q (w 0x13406280eb16a1 0x103c38c86d30002 0x37a062c035021e 0x114c04580c301f6) (w 0xc841fb83390012 0x1c5c34280c5003e 0x43c4dd840f0912 0xd61748081006a)) (q (w 0xd601a8b7f048d 0x103c07d80e50019 0x19f433a888d0546 0x98c15f892f0cfe) (w 0x186c4d085dd0116 0x3140a5810e818b 0x152406d800902da 0x2dfc0328247006a))) (q (q (w 0x3ec05d8b54818b 0x97c0f580df06b2 0x17428280a88177 0x134c2b58b41041e) (w 0x1a1405d826300ce 0x15438c87170cd6 0x174c24e840f0912 0x3a408789bb08ee)) (q (w 0x152412380c50186 0xd601a821b16fe 0x66413b819b0129 0x22cc30d40a984ee) (w 0x29c08983328177 0x36072800d014f 0x280a035c54f00d5 0x1c418840c587e2)))))) (q (q (q (q (q (w 0x10ac0ff4071862a 0x36e19a82ed084a 0x28aa074c0650bc5 0x3bc08b810d1536) (w 0x106086804081d7 0xb44459811113bd 0x7fa01bc1f5006e 0xe634284050072)) (q (w 0xf9c05a863b0d41 0x26e25d809b06fa 0x9c4060810d138d 0xb441488bb716e6) (w 0x80427340b584be 0x132426182090a86 0xdc04282628183 0x2cc02680350032))) (q (q (w 0x12445c984fe810b 0x147c0e8855915e6 0xb4400385050a46 0x13bc028808b04ae) (w 0x64526809f04a6 0x299c1a08247006a 0x1c5c35886310dca 0xd400c88d50e32)) (q (w 0x18c2003c01f048e 0x235401b87190116 0x2040428007048e 0x2b82003c001009a) (w 0x101c05e807d06f2 0x1e406480690f4a 0x641f7801f03ea 0x124c2418065006a)))) (q (q (q (w 0x1b940198247092a 0xd400c83ef003e 0x1084203807480d3 0xf245af80550a0e) (w 0x1c5c07480270ab2 0x14424180690cd2 0x641f7801f048e 0x3d2013c065006a)) (q (w 0x235438e86c90066 0x91c01b8263004e 0x7c040804d0002 0xd400c800707de) (w 0xd0c0bd806c800f 0x280c53385210a3e 0x1c5c35386b10dca 0x2d8c0ca809f0e32))) (q (q (w 0x7c059801b004a 0x2a4018401b80a2 0xaec08880c70176 0x148416880b503a2) (w 0x18c437282530116 0x1bc38c871700aa 0x3c123803501d2 0x134040800700ee)) (q (w 0x198a012c2470002 0x42403881ab0792 0x24051816d1226 0x21b2013c5ab00a2) (w 0x98c0eb81db0046 0x18642908027016a 0x1c7c369866b0dca 0x5c03787190e2e))))) (q (q (q (q (w 0x16ac123806501d2 0x3c01280350032 0x1340038077048e 0x251404d40078002) (w 0x1b24501840508a2 0x38c35386310d0a 0x235438c87170e3a 0x641f882470912)) (q (w 0x1c0268081006a 0x5e3308070800f 0x8e1f888910071 0x2e4050808302c5) (w 0x79417f82770022 0x1ac03d81e9041e 0x268408b811f022a 0x14d407284071536))) (q (q (w 0x134c02280590132 0x9600385490ad6 0x87408b810d17c9 0x152405382d10c36) (w 0x5ac1618310804f 0x18c41ee829e8063 0x1cc1c440378cd6 0x5dc45a889109d6)) (q (w 0x41c3c782a70cd2 0xcdc51983f507ba 0x18d4324865b0252 0xbc426381f30502) (w 0x1a0436387190062 0x1840fd80370cee 0x125402089a1022e 0x152428b84830926)))) (q (q (q (w 0x19401a801900a2 0x9403b84c70116 0x91c003802704c6 0x2740c581de8063) (w 0xbb4325865d010e 0x283c0848a310356 0x19d43648619053e 0x1c7c1f983f50cd6)) (q (w 0x241c38c87170e3a 0x14428b80310bca 0x22c03280350032 0x98c0128077098e) (w 0xc61238007004e 0x2db40738761038d 0x9c411080b90b5e 0x93c06c819b176a))) (q (q (w 0x2a6c4d0811700c2 0x10201bc0eb0a92 0x23438b40398906 0x177415f80390bca) (w 0x28c01b810d01ca 0x98c01882870286 0x1c2a48025004e 0x53a012c065048e)) (q (w 0x38c20280230076 0x19ac353871707e2 0xa1c13940238e32 0x4fc2028023015e) (w 0x3ec4338557060a 0x1a143648453128a 0x1c6438b871d0d4e 0xfc420782d104be))))))) (q (q (q (q (q (q (w 0x6403282630912 0x8e0128035048e 0x131402d8a5908a1 0xfc448387170d0a) (w 0x91c00c8489112a 0x1c2a480350046 0x6bc1284007804a 0x1c01a80d28047)) (q (w 0xd4c1d78af2804b 0x2edc13880b900a6 0xa44168825f0852 0xcbc4968938804f) (w 0x1ad451983410d8a 0x9c131808b144a 0xa442868b110102 0x2cc35680090086))) (q (q (w 0x4c01a801907e2 0x1c0d3801f000e 0x1014354886c804f 0x2edc13880af031e) (w 0x641f882d104be 0xa440038013006a 0x2dc206403180ee 0x29416f81410d86)) (q (w 0x13401882630116 0x1ab400480510002 0x4c01a801907e2 0xc03b84c7000e) (w 0x7c00380b3004e 0x1ab40128008804f 0xd400c83f10166 0x960038013003e)))) (q (q (q (w 0x194c105833701b5 0x28cc0d081a5019e 0x98400e864f0c5e 0x20401282630116) (w 0x7c1f88051009a 0x1c00980350032 0xc01380550286 0x121c066401d800e)) (q (w 0x5843ce812c804b 0x17e41d981fd133e 0xf2013c01d000e 0xc6003801d0bf2) (w 0x28c058812304c1 0x9a201bc0510012 0x10fc0218291028e 0x2bc2fc8b65006e))) (q (q (w 0xcd4202826b0326 0x28cc35186c30dd2 0x22c06b80a50c5e 0x4026803104c6) (w 0xd400c801d07e2 0x1dc26380070026 0x1e0038003004e 0x2ac09381130021)) (q (w 0x9422a401180c6 0xffc1ba83030462 0x278c053401d87fa 0x2cc0e140258222) (w 0x9e00382470092 0x220c044813d00c5 0x141c10289b706a2 0x15ac282822e8063))))) (q (q (q (q (w 0x14f40bf803589a6 0xbbc10985e4806f 0x219201cc837111a 0x152c006403b8ab2) (w 0x1c024400d823a 0x106003804a807b 0x4ea002c0070009 0xbd40f94007800e)) (q (w 0xdcc0004043883e 0x12608d8060808b 0xcc0188057032d 0x46406f4031840a) (w 0xcec03083b10332 0x1eb420b811b023a 0x122025c0c3088a 0x155c10e801103d6))) (q (q (w 0x97c0068025059e 0x1340078984801b 0xaa008c03d048e 0xf400482630146) (w 0x2372012c2470052 0xf41238001001e 0x15457280668057 0x140128263007a)) (q (w 0x2fa012c2630056 0x237a015c8ff005a 0x14016c001001e 0x97c12380650042) (w 0x1ba024c03d004a 0x1dc0068053801e 0x14029405780aa 0x1dc024805500ae)))) (q (q (q (w 0xec2024c025048e 0xed4167800701e2 0x30c5c38b510042 0x1242448011000a) (w 0x1e012825f048e 0x4601e802d048d 0x194008800d0009 0x5b4123814b004a)) (q (w 0x22003c0070012 0x1c00f804b0642 0x6a006c247004a 0x7c00c83ef098e) (w 0x140268001001e 0x1dc1238007001a 0x4a400a86c2801b 0xf4028854704f6))) (q (q (w 0x2ebc149822a801f 0x3c30886c50e2e 0xfdc0ca849901a2 0x8244d4400f807a) (w 0x2e5c047871d0592 0x25c00782eb0ace 0x12641fb80d1032a 0x91c01e8051003e)) (q (w 0x1e003800d00ee 0x75c0ed81d90039 0xb7c1fc82a101fe 0x98c04580a5058a) (w 0x1c1433c8673099e 0x171c38686e90326 0x3601e805100ee 0xdec1bf804f07cd)))))) (q (q (q (q (q (w 0x1c3c364835b1212 0x3e01e80510b8e 0x1e942ac8b130579 0x3c241842f0bea) (w 0x1ba421b8497075e 0x97c00985c70e1a 0x133c318803d0012 0x1c3437481930e16)) (q (w 0x4c00680770b8e 0x3ec0a6400f807a 0x11c15e80ad0196 0x13740ba818d06ea) (w 0x1c1448483e501aa 0x1ba40c9870f0d92 0x1dc02685c70e1a 0x97c2d880010026))) (q (q (w 0x14424b83af02da 0xec2fa4011807a 0xebc0088483089a 0x1c3437484970a26) (w 0x4241fe83ff0012 0x19ac03b800f0b56 0x8405185c70e16 0x134000800d04be)) (q (w 0xf400380130006 0x2c17380468023 0x24007816d07fe 0x17418d8b51057e) (w 0x63c0c88365065e 0x21d40d484f30ef6 0x1b4c00880550286 0x1ba40c9870b12be)))) (q (q (q (w 0x97c03b85c70e1a 0xc0268001001a 0x3601e80070026 0xa411d8b3d00a9) (w 0x95c12c800906ea 0x17c14b837b06fe 0x3400f80b30126 0x19e4385895f099e)) (q (w 0x64c38786c90e0a 0x1342e3870d0dd2 0xc000801300ee 0x3601e8051000e) (w 0xd1c2af81ad09ed 0xdfc1ba868b0476 0x1c2c4af835b01c2 0x1c3c36487050cf2))) (q (q (w 0x171c38686e90326 0x60412c825707e2 0x3e01e8051099e 0x21d427980230ef5) (w 0x1c1420e800f0916 0x64c385895f0da6 0x1342e3870d0dd2 0x3400c801307e2)) (q (w 0x1c001800100ee 0x1a92007c03d00a2 0x7c10f8939007e 0x3400c83f1001e) (w 0x1a9c37486c90326 0x171c385870d0e1e 0xc02684cf0002 0x144003801300ee))))) (q (q (q (q (w 0x10ec01c4007807a 0x1cec22f87050166 0xb140208007006e 0x50c123826305c6) (w 0x36025803d0052 0x2c5c29e80350001 0x1c020800d0912 0x3601e8029048e)) (q (w 0x2a007c033000d 0x92411882cb02d6 0xdf41bf8375015a 0x17c049825904ae) (w 0xa402a8143001e 0x1c1438886790c32 0x13400080810b8e 0xf400680130006))) (q (q (w 0x1104018400380a2 0x1c190801f008a 0xf412380030012 0x61c04880948017) (w 0xa5c131801f04be 0x1c009800901ba 0x7d401e80030016 0x2dbc0134003800e)) (q (w 0x2e123801f0166 0x28c0218563002d 0x91c0dc806501d2 0x1be40158370801b) (w 0x14141a8800d005e 0x59c3888619009a 0x91c4a284930906 0x240b684c307ca)))) (q (q (q (w 0x1c3c364800b001e 0x140858705111a 0xf400380030026 0x251424380c08017) (w 0x24051816d03de 0x1341f880070066 0x186438786c90da6 0x1c2c35380c50e22)) (q (w 0x6400280010b8e 0xf4028800b0006 0x1fc0958a668013 0x7c059805f0126) (w 0x91c35886790012 0x171c220870b0e0a 0x13bc00280010102 0xc00c800b000e))) (w 0x3d00a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2422393 : Store4 := (node (node (node (node (node (lf 286739) (lf 0x25403a01700b0056022) (lf 1712209) (lf 17249067261)) (node (lf 0xce0570278120086) (lf 483379) (lf 0x7e83741b609d) (lf 3277151)) (node (lf 0x6c82e4132095) (lf 516127) (lf 1892455) (lf 11274616849)) (node (lf 2214830105) (lf 15638143175) (lf 0x2dc07e03781a809c02e) (lf 2214830105))) (node (node (lf 172037) (lf 3020251173) (lf 5704925252) (lf 3244301)) (node (lf 5570224147) (lf 4228276247) (lf 8523604047) (lf 1106053)) (node (lf 0x6d82ec13e09b) (lf 0xfe05f82e815c09e) (lf 1908967) (lf 17046839422)) (node (lf 12013854883) (lf 58829979607107) (lf 0x7f83bc1ce0af) (lf 12013854883))) (node (node (lf 1122313) (lf 12684992677) (lf 51682885648454) (lf 3211543)) (node (lf 0x6a826412a093) (lf 0x3e01d80c805401a) (lf 0xdf06d035819c09e) (lf 15435874309)) (node (lf 14832345243) (lf 15235326147) (lf 0x75838c1960ab) (lf 0x6a02e80a803a)) (node (lf 3154452519) (lf 5436448837) (lf 811059) (lf 3154452519))) (node (node (lf 1679533) (lf 11745452199) (lf 51683154083914) (lf 3178813)) (node (lf 0x6b826412e093) (lf 8389107757) (lf 6913024035) (lf 12483354682)) (node (lf 6375858207) (lf 0x28c056027011c084006) (lf 15906726093) (lf 0x7e03580f8056)) (node (lf 26940786647049) (lf 5302214727) (lf 0x8003f41d80bc) (lf 26940786647049)))) (node (node (node (lf 1204357) (lf 0x5d82b41560a3) (lf 1712333) (lf 3195139)) (node (lf 401425) (lf 3959840787) (lf 0xdd06d035019809c) (lf 3195245)) (node (lf 0x1b00b804c8258128088) (lf 4228341807) (lf 0x6e033818808c026) (lf 14227767313)) (node (lf 88521290481808) (lf 14027366537) (lf 16040943823) (lf 88521290481808))) (node (node (lf 1220741) (lf 4094042157) (lf 5704810516) (lf 3162383)) (node (lf 12013707411) (lf 3355754518) (lf 52232909938719) (lf 10200743941)) (node (lf 0xda05d0270136092) (lf 4161241136) (lf 1925227) (lf 0x6d02600b4018)) (node (lf 1351717) (lf 0x75833c19a0cb) (lf 17248936169) (lf 1351717))) (node (node (lf 0x150098048022410c084) (lf 1433647) (lf 0x6f835c18e097) (lf 3244315)) (node (lf 14295441557) (lf 0x5f82ec15609b) (lf 770128) (lf 16912449541)) (node (lf 14832345237) (lf 0xe206503181880c3) (lf 0xec07583881940aa) (lf 0x7502e80d403a)) (node (lf 56628003266595) (lf 13758980293) (lf 1851570) (lf 56628003266595))) (node (node (lf 647185) (lf 16040452263) (lf 0x6f83741b60cb) (lf 3195205)) (node (lf 0xd604c025c124086) (lf 12685107357) (lf 15504007363) (lf 14362402902)) (node (lf 14966595743) (lf 14430101703) (lf 16980484301) (lf 0x7e03680f805a)) (node (lf 26391030824968) (lf 7449731143) (lf 69826438225983) (lf 26391030824968)))) (node (node (node (lf 1335431) (lf 0x7582bc1560a3) (lf 5704933395) (lf 3326211)) (node (lf 1450129) (lf 12550824099) (lf 1826911) (lf 3285391)) (node (lf 0x23403a00f0070036012) (lf 69823216705567) (lf 0x7783a41ce0a7) (lf 14630920282)) (node (lf 2885984291) (lf 0xd80680318188088) (lf 16040911023) (lf 2885984291))) (node (node (lf 73735) (lf 7315365933) (lf 0xdc06c0354188094) (lf 3293455)) (node (lf 0xb204d0258128093) (lf 1531963) (lf 0x6f836c1ae0cf) (lf 12482723845)) (node (lf 4093878299) (lf 1597507) (lf 0x6e03601ac0c402a) (lf 0x5d02a0074028)) (node (lf 0x24802c0140094044004) (lf 0x75836c19e0cb) (lf 17248886993) (lf 0x24802c0140094044004))) (node (node (lf 1286289) (lf 7449485359) (lf 0xde06c035c18c096) (lf 3309861)) (node (lf 1677910035) (lf 0xbc05d82c815409a) (lf 655392) (lf 1187847)) (node (lf 2214846491) (lf 5704884293) (lf 7315742797) (lf 0x6d03500b4054)) (node (lf 0x7382bc1520a7) (lf 14832738501) (lf 1024060) (lf 0x7382bc1520a7))) (node (node (lf 1433745) (lf 3288719401) (lf 0x6f03701b609a) (lf 3342663)) (node (lf 18143619768329) (lf 16980091053) (lf 0xea073038c1840a2) (lf 15436144742)) (node (lf 12819095703) (lf 0x73833c18e0c3) (lf 69826438324327) (lf 0x7f03980fc066)) (node (lf 0x5c82c41520a5) (lf 14966989007) (lf 0x8083fc1de0df) (lf 0x5c82c41520a5)))) (node (node (node (lf 1597603) (lf 0xea05702b01560a2) (lf 6107586627) (lf 3227913)) (node (lf 1812111379) (lf 0x5e02e0164094) (lf 6376087583) (lf 3187075)) (node (lf 0x6d8274136093) (lf 0x7f82fc17609f) (lf 0x1dc0e8073838818c0a6) (lf 15704662122)) (node (lf 11208532131) (lf 0xe806c0340188088) (lf 0x7783ac1ce0cf) (lf 11208532131))) (node (node (lf 1122439) (lf 12684992683) (lf 0xdc06c0354188094) (lf 3227925)) (node (lf 46731190542357) (lf 0x7c03c01d80c805401a) (lf 0x7f837c1b609f) (lf 14362001413)) (node (lf 0x3c0100074034014) (lf 6644342851) (lf 0x7683ac1c60cb) (lf 0x7302a00cc028)) (node (lf 0xac0540294144084) (lf 1679437) (lf 0x10007703b01a00b0) (lf 0xac0540294144084))) (node (node (lf 1417349) (lf 7449600047) (lf 14564384921) (lf 3178801)) (node (lf 5838675991) (lf 4094124061) (lf 811075) (lf 10201653272)) (node (lf 2080595991) (lf 0xd40660314184084) (lf 8389501005) (lf 0x7f03500fc054)) (node (lf 1384489) (lf 5436465227) (lf 0x8083f41da0bd) (lf 1384489))) (node (node (lf 1695879) (lf 11879702697) (lf 0x6e836c1aa0cd) (lf 3178833)) (node (lf 17593863946248) (lf 516155) (lf 7248560164) (lf 16912539772)) (node (lf 1318945) (lf 14027382981) (lf 69826438324271) (lf 1318945)) (node (lf 0x1d00b805802a4148088) (lf 14966972615) (lf 0x8003fc1dc0be) (lf 0x1d00b805802a4148088))))) (node (node (node (node (lf 548883) (lf 0x25406a01700b0056022) (lf 5436465229) (lf 17249059068)) (node (lf 1187857) (lf 417827) (lf 0x7e83741aa0cd) (lf 3318163)) (node (lf 0x1700a004c8258128088) (lf 1040447) (lf 56631493189671) (lf 11275477032)) (node (lf 270365) (lf 14564253833) (lf 0x2dc07e037819809c02e) (lf 270365))) (node (node (lf 303109) (lf 4094009387) (lf 5704925204) (lf 3260685)) (node (lf 3422773267) (lf 3422871575) (lf 8523603999) (lf 1187845)) (node (lf 0x6d82ec136093) (lf 0x7f02fc15c09e) (lf 15638257833) (lf 0x5d0260074018)) (node (lf 15235080355) (lf 0x29406a0270130096042) (lf 0x1fc0ef075039819c0ae) (lf 15235080355))) (node (node (lf 0x210018008002400c004) (lf 15906218149) (lf 51682885648406) (lf 3227927)) (node (lf 10537312403) (lf 0x5f82f41760ab) (lf 0xfe06f83681ac09e) (lf 15436128358)) (node (lf 10805813397) (lf 13624729795) (lf 0xee07603ac1c40ca) (lf 0x6b02e80ac03a)) (node (lf 56628003282983) (lf 7315529805) (lf 679987) (lf 56628003282983))) (node (node (lf 0xcc0560270120084) (lf 12819226795) (lf 51683154083866) (lf 3244349)) (node (lf 0x6b827c132097) (lf 8389107741) (lf 7181459523) (lf 14227767303)) (node (lf 10805829787) (lf 0x28c066027011c084006) (lf 15906726061) (lf 0x7f03580fc056)) (node (lf 26391030841380) (lf 6375989323) (lf 0x8003f41b80bc) (lf 26391030841380)))) (node (node (node (lf 1335429) (lf 0x7582b41560a3) (lf 5839167571) (lf 3219847)) (node (lf 663569) (lf 1532083) (lf 0xfc06e83681a809c) (lf 3342701)) (node (lf 0x1b00b80500264128088) (lf 4228341791) (lf 56631426072614) (lf 14228267092)) (node (lf 88521156264080) (lf 15638143173) (lf 16040943791) (lf 88521156264080))) (node (node (lf 1351813) (lf 7315267629) (lf 0x6e83641aa095) (lf 3211535)) (node (lf 10403111059) (lf 4161060886) (lf 69825364451407) (lf 10201636888)) (node (lf 1286173) (lf 4161241120) (lf 59930565173323) (lf 0x7502600d4018)) (node (lf 2751766563) (lf 0x75836c19a0cb) (lf 17248936145) (lf 2751766563))) (node (node (lf 630813) (lf 3288719403) (lf 0x6f03601ae0c6) (lf 3277083)) (node (lf 14295474325) (lf 0xbe05e02ec1640aa) (lf 770080) (lf 16912523388)) (node (lf 14832607389) (lf 1613893) (lf 0xee07583881940aa) (lf 0x7e02e80f803a)) (node (lf 6912532515) (lf 14832738507) (lf 2072701) (lf 6912532515))) (node (node (lf 647199) (lf 16040583343) (lf 0x6f83741b609b) (lf 3162439)) (node (lf 0xd604f026012e086) (lf 16980091067) (lf 15504007331) (lf 14630469639)) (node (lf 10671579287) (lf 15503843527) (lf 16980484269) (lf 0x7f03680fc05a)) (node (lf 0x5c82a414e0a5) (lf 7449862223) (lf 8523726942) (lf 0x5c82a414e0a5)))) (node (node (node (lf 1597575) (lf 0x7582ec15e0ab) (lf 6107619411) (lf 3350935)) (node (lf 1712273) (lf 12550824083) (lf 6376087639) (lf 3309935)) (node (lf 0x23405a00f0070036012) (lf 8523341871) (lf 0x77839c1c60c7) (lf 15435874321)) (node (lf 3422855203) (lf 0xe80680318188088) (lf 17114718415) (lf 3422855203))) (node (node (lf 188423) (lf 0xd803c01800b4054024) (lf 0x6e03601aa094) (lf 3326223)) (node (lf 1220629) (lf 33539064487963) (lf 0x7f837c1b60d7) (lf 12483338298)) (node (lf 2214830101) (lf 4765294659) (lf 0x6c035818809402a) (lf 0x6a02a00a8028)) (node (lf 11342749859) (lf 0x75836c1960c3) (lf 17248886961) (lf 11342749859))) (node (node (lf 1417361) (lf 7449468971) (lf 0x6f035c18c096) (lf 3162411)) (node (lf 47830433718291) (lf 0xbe05d82c815409a) (lf 1859683) (lf 1105937)) (node (lf 2214846487) (lf 0x2880540260114084004) (lf 7315742765) (lf 0x7303500cc054)) (node (lf 0x7382bc14e0a3) (lf 15906611405) (lf 8389492796) (lf 0x7382bc14e0a3))) (node (node (lf 1695889) (lf 3288703017) (lf 0xde06e036c19409a) (lf 3162443)) (node (lf 0x2000c8058028008) (lf 16980091037) (lf 7315677253) (lf 15704342535)) (node (lf 14966579351) (lf 0x73835c18e0c3) (lf 61030076833871) (lf 0x7e03a80f806a)) (node (lf 0x7482e41520a5) (lf 13893198023) (lf 0x8083fc1be0bf) (lf 0x7482e41520a5)))) (node (node (node (lf 0xc2051024810c084) (lf 0xea05d02b81560a2) (lf 6107586579) (lf 3326217)) (node (lf 3422724115) (lf 0x5c02c8148094) (lf 6376054863) (lf 3219847)) (node (lf 0x6d82ec13a09b) (lf 0x5f82e815c09e) (lf 0xe8073838818c0a6) (lf 16912449553)) (node (lf 11476967587) (lf 1663051) (lf 0x7f83bc1d60cf) (lf 11476967587))) (node (node (lf 1237127) (lf 15906218155) (lf 1761367) (lf 3277077)) (node (lf 0x22801c00c0054024004) (lf 0x3e01e00ec06402a) (lf 0x7f837c1ae0cf) (lf 14362386518)) (node (lf 10805813403) (lf 0xc40520250118088043) (lf 0x7683ac1c60ab) (lf 0x7502a00d4028)) (node (lf 1368103) (lf 5436448843) (lf 0x10007703a01a00b0) (lf 1368103))) (node (node (lf 1679493) (lf 11879702699) (lf 14564368537) (lf 3211569)) (node (lf 5838659603) (lf 8389107771) (lf 811043) (lf 11274616839)) (node (lf 6375596059) (lf 1630279) (lf 8389500973) (lf 0x6d03580b4056)) (node (lf 26940786663461) (lf 5436465223) (lf 0x8083f41ba0bd) (lf 26940786663461))) (node (node (lf 1433759) (lf 11879686313) (lf 0x7e83741b60d5) (lf 3211601)) (node (lf 17593863929864) (lf 4228341791) (lf 6577225764) (lf 17046683655)) (node (lf 2214846489) (lf 14564253893) (lf 69826438291535) (lf 2214846489)) (node (lf 1400875) (lf 16040714439) (lf 0x8003fc1bc0be) (lf 1400875))))) (node (node (node (node (lf 548899) (lf 0x5d82bc15a0ab) (lf 0x1500288138098010) (lf 3162371)) (node (lf 139273) (lf 417811) (lf 0x7e83741aa09d) (lf 3342687)) (node (lf 0x1b00a004c8258128088) (lf 8523341871) (lf 60480052543558) (lf 12482723857)) (node (lf 270361) (lf 14564335813) (lf 16040943847) (lf 270361))) (node (node (lf 565253) (lf 7315234859) (lf 46734747664404) (lf 3293453)) (node (lf 10134659219) (lf 4161159206) (lf 52232909938767) (lf 1089553)) (node (lf 0xba04f0270136092) (lf 4228358177) (lf 15638257833) (lf 0x6a02600a8018)) (node (lf 12013887651) (lf 0x29406a02d013809804b) (lf 16040960233) (lf 12013887651))) (node (node (lf 0x210028008002400c004) (lf 15906349229) (lf 47834259308566) (lf 3162395)) (node (lf 14295408787) (lf 0x5f82f417609b) (lf 0xfe06f836819c09e) (lf 15704342533)) (node (lf 14832378013) (lf 15235342531) (lf 0xee07603ac1c40aa) (lf 0x6d02e80b403a)) (node (lf 6912548903) (lf 7315497029) (lf 6577340466) (lf 6912548903))) (node (node (lf 253969) (lf 16040452267) (lf 51683154018330) (lf 3277117)) (node (lf 0x6b827c12e093) (lf 0x27807c01e80e805801c) (lf 7181459491) (lf 14228185172)) (node (lf 10805829783) (lf 14430036163) (lf 0x7e83b41d60cd) (lf 0x7303680cc05a)) (node (lf 22542538801160) (lf 7449731147) (lf 0x7e83b01b80bc) (lf 22542538801160)))) (node (node (node (lf 1597573) (lf 0x7582ec15a0ab) (lf 6107603027) (lf 3227907)) (node (lf 1187977) (lf 1466531) (lf 0xfc06e836819809c) (lf 3162479)) (node (lf 1269787) (lf 8523341883) (lf 60480052314150) (lf 14362001425)) (node (lf 1335331) (lf 15637979273) (lf 17114718439) (lf 1335331))) (node (node (lf 1613957) (lf 4094009381) (lf 0x6e835418a095) (lf 3244303)) (node (lf 12013723795) (lf 12416524441) (lf 69825364451359) (lf 11274616837)) (node (lf 2214830107) (lf 4161142816) (lf 61030076801067) (lf 0x7e02600f8018)) (node (lf 3020202019) (lf 0x6d833c1960c3) (lf 17248936113) (lf 3020202019))) (node (node (lf 630829) (lf 3288719399) (lf 0x6f03601ae096) (lf 3178789)) (node (lf 0x1a809c04c0254124084) (lf 0xbe05e02ec16409a) (lf 6308888608) (lf 17046683653)) (node (lf 0x1b80bc0500274134094) (lf 46734412128323) (lf 1941613) (lf 0x7f02e80fc03a)) (node (lf 6912598055) (lf 15906480331) (lf 1024108) (lf 6912598055))) (node (node (lf 0x21c04e0170078020006) (lf 0x1dc0be05802bc1540a6) (lf 0x6e836c19609b) (lf 3211591)) (node (lf 0xd604f025c124086) (lf 0x7e82f41760ad) (lf 15772442819) (lf 14630838362)) (node (lf 12819095707) (lf 15503909063) (lf 0xfc07683a81980ac) (lf 0x7503980d4066)) (node (lf 0x7482a414e0a5) (lf 14027448523) (lf 8523726910) (lf 0x7482a414e0a5)))) (node (node (node (lf 1335443) (lf 0x7582ec1560a3) (lf 5839151171) (lf 3178761)) (node (lf 1204243) (lf 12685090995) (lf 6376087631) (lf 3342703)) (node (lf 0x6d827c13a09b) (lf 8523341855) (lf 0xee074039c1c40c6) (lf 15436226662)) (node (lf 2886000675) (lf 0xe806c0318188088) (lf 17114718383) (lf 2886000675))) (node (node (lf 319495) (lf 11879686315) (lf 0x6c0354188094) (lf 3178773)) (node (lf 46730922074131) (lf 34638576050203) (lf 0x6f836c1ae09f) (lf 14227767301)) (node (lf 4093911069) (lf 5033730115) (lf 0x6e035818809402a) (lf 0x6b02a00ac028)) (node (lf 11611185315) (lf 0xda06703301960c2) (lf 0x10007703b01d00b0) (lf 11611185315))) (node (node (lf 1679505) (lf 4228243495) (lf 14564384981) (lf 3260715)) (node (lf 2080579607) (lf 1548349) (lf 843875) (lf 1187975)) (node (lf 4228128799) (lf 14295802051) (lf 68726792478797) (lf 0x7503500d4054)) (node (lf 0xae054029c144086) (lf 0x1d80dc06803341940c4) (lf 8389492796) (lf 0xae054029c144086))) (node (node (lf 1302663) (lf 0x26003101700b0050010) (lf 0x6e036c19409a) (lf 3195211)) (node (lf 17593863946260) (lf 0xfc05e82e815809c) (lf 7315431461) (lf 15704580202)) (node (lf 14966841503) (lf 0x73835c19e0c7) (lf 61030076833839) (lf 0x7f03a80fc06a)) (node (lf 0x1700b00548298148088) (lf 14966972619) (lf 0x7f83bc1be0bf) (lf 0x1700b00548298148088)))) (node (node (node (lf 1089541) (lf 1417261) (lf 1744981) (lf 3178765)) (node (lf 1812127763) (lf 0x5e02c8148094) (lf 8523604055) (lf 1105925)) (node (lf 0x5d827c136093) (lf 0x7f02fc1740ae) (lf 0xee074039c18c0a6) (lf 16912621692)) (node (lf 15235063971) (lf 58829979623499) (lf 0x7f83bc1d60af) (lf 15235063971))) (node (node (lf 1368199) (lf 11879686309) (lf 47834326425623) (lf 3326229)) (node (lf 0x22805400e0054024004) (lf 0x3e01e00ec06401a) (lf 0x7f837c1ae09f) (lf 14630469637)) (node (lf 10537361557) (lf 13356277955) (lf 0x7683ac1960ab) (lf 0x7e02a00f8028)) (node (lf 2751782947) (lf 5167996997) (lf 0x10007603a01a00b0) (lf 2751782947))) (node (node (lf 1417373) (lf 11879702695) (lf 0x6c83581a8098) (lf 3244337)) (node (lf 5838725143) (lf 68723570860077) (lf 7181492323) (lf 11275395112)) (node (lf 4228112407) (lf 56630687883331) (lf 0x2d807c03681a809802c) (lf 0x7303580cc056)) (node (lf 22542605918217) (lf 6376005711) (lf 0x7e83b41ba0bd) (lf 22542605918217))) (node (node (lf 1695903) (lf 0xb105702b0150090) (lf 0x6e836c1aa09d) (lf 3244369)) (node (lf 0x5c826412e089) (lf 8523341883) (lf 59380205125668) (lf 17046757502)) (node (lf 270367) (lf 15637995717) (lf 69826438291503) (lf 270367)) (node (lf 58827831877675) (lf 16040845519) (lf 0x10007f83b81bc0be) (lf 58827831877675))))) (node (node (node (node (lf 0x204042011004800c004) (lf 0x7582bc15a0ab) (lf 1712335) (lf 3187075)) (node (lf 270353) (lf 3959840803) (lf 0xfc06e83681a80cc) (lf 3178861)) (node (lf 0x1b00b8050026412c094) (lf 8523341855) (lf 60480052543526) (lf 12483436602)) (node (lf 88521290514576) (lf 15638077637) (lf 17114718443) (lf 88521290514576))) (node (node (lf 1122437) (lf 3288703013) (lf 46734747664404) (lf 3326221)) (node (lf 10403094675) (lf 4161159190) (lf 69825364451415) (lf 1187973)) (node (lf 0xda04f0270136092) (lf 4094042145) (lf 1908905) (lf 0x6b02600ac018)) (node (lf 15235113123) (lf 0x6d833c19a0cb) (lf 17248936173) (lf 15235113123))) (node (node (lf 11342651529) (lf 0x1d80bc05802b41540a4) (lf 0x6f83641ae097) (lf 3195163)) (node (lf 10537345173) (lf 0x5f82ec16609b) (lf 0xfe06f835819c09e) (lf 15704563818)) (node (lf 12684861589) (lf 15235375299) (lf 0xee07603ac1940aa) (lf 0x7302e80cc03a)) (node (lf 3154436131) (lf 14027432139) (lf 1859763) (lf 3154436131))) (node (node (lf 385041) (lf 12819226791) (lf 50033282596890) (lf 3350935)) (node (lf 0x9e04c025c124086) (lf 12685107373) (lf 15772475619) (lf 14362001415)) (node (lf 12819112095) (lf 15503777987) (lf 0x7e83b41d60ad) (lf 0x7503680d405a)) (node (lf 26391030841352) (lf 6375989319) (lf 2089087) (lf 26391030841352)))) (node (node (node (lf 1204359) (lf 0x5d82bc1560a3) (lf 5704933443) (lf 3260675)) (node (lf 1319057) (lf 1466515) (lf 0xfc06e835019809c) (lf 3244399)) (node (lf 50031738724379) (lf 69823216705583) (lf 0x74839c1c60c7) (lf 14362484822)) (node (lf 2617548835) (lf 0xe806c034018c0c4) (lf 16040911055) (lf 2617548835))) (node (node (lf 1105927) (lf 7315234853) (lf 0x6e03601aa0c4) (lf 3260687)) (node (lf 12013756563) (lf 12416516248) (lf 0x5780fc05f02d015809c01e) (lf 11275378728)) (node (lf 1946378261) (lf 4026925088) (lf 0x6e03601ac0c404a) (lf 0x7f02600fc018)) (node (lf 3020234789) (lf 0x75833c1960c3) (lf 17248919785) (lf 3020234789))) (node (node (lf 0x21804c0160070020004) (lf 4228259887) (lf 0x6c035c18c096) (lf 3227941)) (node (lf 1237015) (lf 0xbe05e02ec15409a) (lf 6308888608) (lf 17046741118)) (node (lf 1302559) (lf 5704818755) (lf 8389501035) (lf 0x6b03500ac054)) (node (lf 0x7382a414e0a3) (lf 14027432133) (lf 8389492796) (lf 0x7382a414e0a3))) (node (node (lf 1302673) (lf 1450033) (lf 0x6f03701b60ca) (lf 3227975)) (node (lf 1253401) (lf 0x7e82f417609d) (lf 15772442787) (lf 15435874311)) (node (lf 14966579355) (lf 0x6b833c18e0c3) (lf 1957999) (lf 0x7e03980f8066)) (node (lf 0x7482e41520a7) (lf 14027448519) (lf 8523595838) (lf 0x7482e41520a7)))) (node (node (node (lf 1597587) (lf 0xba05702b01560a2) (lf 5839151123) (lf 3211529)) (node (lf 1543675923) (lf 0x5e02e01640a4) (lf 8523604059) (lf 3252619)) (node (lf 0x5d8274136093) (lf 0x7f82fc1760af) (lf 0xee074039c1c40a6) (lf 15704342545)) (node (lf 0xc40320150098048023) (lf 0xe806c034018c088) (lf 0x7f83bc1d60e7) (lf 0xc40320150098048023))) (node (node (lf 581639) (lf 11611234469) (lf 0x6e0354188094) (lf 3195157)) (node (lf 46731190509587) (lf 32439015923739) (lf 0x7f837c1b60cf) (lf 14228168788)) (node (lf 4093878293) (lf 5570601027) (lf 0x7783b41d60cb) (lf 0x6d02a00b4028)) (node (lf 11611218085) (lf 0xea06703301960c2) (lf 0xee07603a01a00b0) (lf 11611218085))) (node (node (lf 1286277) (lf 7449468967) (lf 0x6c835c1aa099) (lf 3309867)) (node (lf 47830836387863) (lf 4094124077) (lf 876643) (lf 10200743943)) (node (lf 6375612447) (lf 14295867589) (lf 68726792478765) (lf 0x7e03500f8054)) (node (lf 0x1cc0ae054029c144086) (lf 1695823) (lf 0x8083f41da0dd) (lf 0x1cc0ae054029c144086))) (node (node (lf 1433735) (lf 11879702701) (lf 0x6f036c19409a) (lf 3342667)) (node (lf 0xc8058028008) (lf 1564735) (lf 7248560196) (lf 16912449543)) (node (lf 0x1bc0be050027c134096) (lf 0x1cc0d6067031c184086) (lf 69826438324303) (lf 0x7f03f00fc07c)) (node (lf 0x1d00b00548298148088) (lf 16040714443) (lf 0x8003fc1dc0de) (lf 0x1d00b00548298148088)))) (node (node (node (lf 73733) (lf 3288703019) (lf 46734814781461) (lf 3195149)) (node (lf 3422740499) (lf 0x5e02e0148094) (lf 6376054815) (lf 1089543)) (node (lf 0x6d827c136093) (lf 0x7f02fc17409e) (lf 0xee073838818c0a6) (lf 17046683665)) (node (lf 11476983971) (lf 58829979639883) (lf 0x7f83bc1ce0cf) (lf 11476983971))) (node (node (lf 1630343) (lf 12685025453) (lf 52232641372183) (lf 3162391)) (node (lf 10268876947) (lf 0x3c01d80c805401a) (lf 0xfe06f83681ac0ce) (lf 14630821978)) (node (lf 12684861595) (lf 13624713411) (lf 0x7783ac1c60cb) (lf 0x7f02a00fc028)) (node (lf 56627600613411) (lf 7315497035) (lf 811091) (lf 56627600613411))) (node (node (lf 1679517) (lf 12819243183) (lf 1794139) (lf 3309873)) (node (lf 0x4580ac01e00c005c024006) (lf 68723570860061) (lf 6913024067) (lf 12482723847)) (node (lf 6375596055) (lf 56630687948871) (lf 16980484331) (lf 0x7503580d4056)) (node (lf 26940786663433) (lf 7449747535) (lf 0x8003f41d80dc) (lf 26940786663433))) (node (node (lf 1695919) (lf 1466419) (lf 0x7e83741b60cd) (lf 3342673)) (node (lf 0x6c8284132095) (lf 516143) (lf 7248314404) (lf 10201735192)) (node (lf 2214830105) (lf 14564335815) (lf 0x2dc06f035019809c02e) (lf 2214830105)) (node (lf 58827831861283) (lf 0x1dc0de068033c1940c6) (lf 0x7f83b81bc0be) (lf 58827831861283))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a3bcc0c90869 0x1b23bdc341067e 0x1a6c315477d8c56 0x1dfe003806d0c12) (w 0xd223c0c1cb039a 0xdb42254783875a 0x1e1e18685ec8f0b 0xec43c4c4b708dd)) (q (w 0x159c2b280628f17 0x18a434c86788acb 0x15340d484f88acf 0x181434c861c8f1b) (w 0x6a3c7c007009e 0x15223c8c4ed09de 0x1a3c9c4ed0766 0x182c30f47958c0a))) (q (q (w 0x187e315860b809e 0x152c12283cd00c5 0xa4c00d462b8a8a 0x11fc03147978522) (w 0x1e6e27385c88f33 0xa9a3cec1c50549 0x48c238479f81b2 0xc6425e85fe8f43)) (q (w 0x1e9605984228f47 0x1e9e06e80db0f01 0x164c3d4c6010bed 0xd6c1a583488f57) (w 0x81416747ad8842 0x14d626b85348f5f 0x2023d8c4eb0035 0x16142a547b384d6)))) (q (q (q (w 0x1ede10a854a8f6b 0x10ca3d9c3fb0f65 0x135427c47b9818a 0x1ef61e880628f77) (w 0x195632586910ca9 0x16ea3dfc40d0d69 0x115422747c18b1a 0x1f1620684248f87)) (q (w 0x104c252835f0881 0x19be34b866e894b 0xd7c22083eb0a09 0x1f261b687c28f8f) (w 0x1f2e290858d0a39 0x13ea3e6c27f0b89 0x9401187cf89aa 0x1f4e25984528fa3))) (q (q (w 0x7923eac4b508a5 0x17ba3ebc023003e 0x843e247d9892e 0x16342fc47c5804a) (w 0x12c41d884768fb7 0x1f7e16d85d08fbb 0x94010840b0849 0x1f8e17582cc8fc3)) (q (w 0x132a3f2c49d0bdd 0x1a6c32347e78922 0x1fa614582cc8c8f 0x1fae2f783eb0bd9) (w 0x19123f6c1750645 0x15ac03146458d32 0x1fc61ef85ea8fdf 0x2023f9c4a1099e))))) (q (q (q (q (w 0x7c07d47f584ce 0xdb428a47f78042 0x1fde0c287f68ff3 0x1fee25d859f0bed) (w 0x14123fec4d50a15 0x124c26547ff89aa 0x1fbe2b487ee9003 0xb4a401c57b0bd5)) (q (w 0x61407d48058246 0x20263e886c0900f 0x118a405c12308ed 0x18ca406c4130926) (w 0x1f5a309c06d0c26 0xf743f84633838a 0x203e18185ee8fe3 0x203c3664811893a))) (q (q (w 0x205627385149027 0x1f5c26981bb0a2d 0x1f5e012802309f6 0x1b3440bc3030bd9) (w 0x1b043eb856f0b1a 0xab43ebc6ad0c66 0x1f9a40cc7f70d52 0x324083844d02f2)) (q (w 0x1f9e3fb86a9019e 0x113425984911025 0x1f9c35a87c50d7a 0x1f5a3e2c0cf0d72) (w 0x1ad40648109008e 0x1aa406787c50fc2 0x10a23ebc8190fee 0xcb23f3c0250042)))) (q (q (q (w 0x1f9c35a481384a2 0x1fdc35486b908ae 0x20662a786c48fcf 0x1ad240dc30d0fc9) (w 0x1f9e3f387e108b6 0x1f5e3eb87f70d52 0x1ab431985210d81 0x18ce3fb86a9055a)) (q (w 0x18cc084838d0869 0x1fdc35480cf0192 0x18cc3e2481d8fae 0x207435a87e10fae) (w 0x18ce3fb86a90fce 0x113a3e2c5210a2d 0x115c22747d786da 0x1e6624087988fcf))) (q (q (w 0x2076226837f08a5 0x145a40fc3d106b1 0x39a0e9c59103a6 0x12143f740ad815a) (w 0xd62410c5e30bc2 0x19ca411c33f0792 0x1a0c34946738d32 0x2096036857f0c62)) (q (w 0x17b42f783eb0946 0x20a62a785cc904f 0x1c423cac6070f29 0x20ae248849708de) (w 0x1082416c61d009d 0x18043e0482f881a 0x3d23e0c0930122 0x149c1c94831830a)))))) (q (q (q (q (q (w 0x24c04684fb0696 0xd6c284483389ae 0x7dc1c9856f0376 0x24404685270b76) (w 0x3543c045098126 0x1b44351808301a2 0x20de0c280f8906b 0x142241cc0cf08a5)) (q (w 0x1c6426b84f70696 0x149c2de45098352 0x24c04885090a9a 0x20ee414871c8a13) (w 0xcb241ec7210c02 0x205a41fc17d0602 0x1c6441e88418ae2 0x11ec26045098a12))) (q (q (w 0x210e06c82a8907b 0x181c0bf86350179 0x89c19740bd81f2 0x15b42db4845845a) (w 0x154029858d0f82 0x1112423c0930122 0x173c38e484986b6 0x8b411383289097)) (q (w 0x187e30f806c909b 0x1a6c304484f8306 0x214618182aa8c13 0x16ec2b685d90595) (w 0xa042b787070b6e 0xc0c15285ed04fe 0x1bc02a80530646 0x1c84049809100e2)))) (q (q (q (w 0x73c10c8523108e 0x14c29181f70376 0x6a4048808d00e2 0xa5a284c5090e2a) (w 0xa042e2456d85aa 0x211e17587070bb3 0x20c05a80b90f1d 0x173a429c6d10d46)) (q (w 0x215e38e88558a9e 0xa5c14f828f0199 0x3ea42cc0510d4e 0x216e0c2832f03c2) (w 0x135c2a8835109ed 0xa34147801a90bb 0x2cc429829b0662 0x217442d86d50d4e))) (q (q (w 0x6a4385885905aa 0x216607781ab035e 0x145c39088410e29 0x17942d385af0c02) (w 0xa3421585e303aa 0x1b5414b829f0b8e 0xcaa42dc71900e2 0xbac383818505f2)) (q (w 0x216442d82d510bf 0x142438181a90e32 0x103c208878e90b3 0x216422c86fe90b7) (w 0x142a42cc7191076 0xd2c21b4861838a 0x1c3c157885890c7 0x216638784590a12))))) (q (q (q (q (w 0x40608088470539 0xa7408082d51095 0x108c27a80b30536 0x10ec0d4845d0842) (w 0x135c385840b0f9a 0x1c62423c8590e32 0xa3c076484b90ae 0x1b54064829b0206)) (q (w 0x2196047808d00de 0x219437f885f1095 0x6a442c843b108e 0xbe4153484b85aa) (w 0x77407b485f81b2 0x9fc05980d90552 0x1bfc4258297053e 0x142438181a910ca))) (q (q (w 0x3de42388590876 0x1c84425c6010bf5 0xbdc2658491093a 0x219e20a879490cb) (w 0x3c419688651075 0x1c64059883103c2 0x201c284870310b2 0x2f430240f18166)) (q (w 0xaa4003883103ba 0x1f3420a841701b2 0x1a8c078829d04fe 0x6a438c84d70da2) (w 0x1c0c423841d0356 0x1bfa05ec8590a12 0x2f642380bd08b6 0xbe415281db0651)))) (q (q (q (w 0x40417585c30e0e 0x215c14a82d50352 0x1c52078c2d509ae 0x17e42b7858d0a0e) (w 0xbf40ed87210c02 0x614195832f05ee 0x215438e82eb0e0e 0x3c437f82d509ae)) (q (w 0x142438180f7017a 0x15c428340bd8e32 0x3de14082a681e3 0x20c220ac5c70539) (w 0x12742f5450981b2 0x1412418c7210f9b 0x714283483b8ae2 0x215e27885c8908f))) (q (q (w 0x13e242cc015002e 0x2f438c886589ae 0x21ae30085de90d3 0xbf4436c1850655) (w 0x1c3c3e9871090df 0x1414205840d06b6 0x33438a8423014a 0x10ac2b7858d0e16)) (q (w 0x1c84300886b0b72 0x1c74175870710de 0xb54434854d0a9e 0x24c04880510d4e) (w 0x3bc059871909ae 0x21ce30085e090e3 0x29c43ac3b708ed 0x132c0668491002e))))))) (q (q (q (q (q (q (w 0x6142f2842b0912 0x1a9c2a6854f0e3a 0x1c64039805500a2 0x21c6434887101de) (w 0x108a43bc40b0b89 0x2cc38588798816 0x21c437f80c910f7 0x21f422c870e90fb)) (q (w 0xe4a438c8710dfe 0x15bc282487d86b6 0x2206205842090ff 0x2442c3855f0b71) (w 0xbac18d48838126 0x221e06c8442910b 0x1c3c444c40b0885 0x1c2c24880cf1117))) (q (q (w 0x223e0c284ca911b 0x21e2448c2d50ba1 0x223c37f81050166 0x2234248808f011a) (w 0x1ec2446c70b0e1e 0x1ec636a86a709d2 0x1eec30e8553009d 0x1c30280bd0c0e)) (q (w 0x1b443518083031a 0x6e408046058e32 0x1c5430280bd1066 0x40c3c887190f62) (w 0xccc1e081830162 0x33c04b835b0166 0x21e421084c90996 0x14c35384430882)))) (q (q (q (w 0x102c047808d0daa 0x1c2c387845d09a6 0x5c27841018b92 0x12440804605802a) (w 0x1cc260846b111a 0x72c283410180de 0x1eb4220460789aa 0xa34147801b0816)) (q (w 0x1b5435381010b8e 0x11a4385870f0922 0x123c03780730982 0x123a080c05500a2) (w 0x150a30ec05500a2 0x153427b47ad89ce 0x16ec2eb85b69067 0x1484446c0930122))) (q (q (w 0x17ac2b785710e2a 0x17aa449c7190e42 0x225e44688958ade 0xb3444cc2f70bdd) (w 0x150c0d385c7042e 0x14c2ed85a90a8e 0x225e44b855f00e2 0x24c2af88950b71)) (q (w 0x11ac44988970122 0x144390848908d2 0x187630e849100aa 0x40430e84b30911) (w 0xaba080c05500a2 0x32437f461d8192 0x13dc1a58435111e 0x135c08084910a9a))))) (q (q (q (q (w 0x123430088830e32 0x21a402880550966 0x123430088830a9a 0x21a602880550966) (w 0x224e0e285270e05 0x1c5438c84dd0a0e 0x16f42dc856f0b1a 0x244300888310d2)) (q (w 0x154259848d0126 0xabc14d486980a2 0x225e062829c912b 0x1eda43fc35b10fd) (w 0x32408247b789de 0x227644786fe9137 0x153444fc6030b71 0x22862f585cd0ade))) (q (q (w 0xb5416d87e90e0d 0x203c39048a38ba2 0x21a643488a58922 0x20f2430c4d510c1) (w 0x21a4080807300de 0x1c5426e87188203 0x16e241ec58d0b0e 0x1c62453c7190b0e)) (q (w 0x22ae2c388a99052 0x16e4456c54d0b99 0x1c7445580930122 0x228a455c101114a) (w 0x22ac2f984c108d6 0x2294434807300de 0x1232080c1010e3a 0x1722434c05500a2)))) (q (q (q (w 0xa2c16548a3834a 0x22ae2c385fe914b 0x21d2457c28b0b91 0xb42458c0170246) (w 0x48c23b85411122 0x40436a86a70f22 0x1c7445485c70e3a 0x154028848d115e)) (q (w 0x22ce249888e9153 0x1c3a45ac18509a1 0x116c37f84551166 0x1c4402880550912) (w 0x18b6316806c916f 0x22e615387a70549 0x85a45dc28f0b91 0x73c28b48bd8f2e))) (q (q (w 0x230624b880e917f 0x17dc2d288850bc1 0x1bc46087210bf6 0x21a4388810100e2) (w 0x16e42af87188b4b 0x24c048856f0ae2 0x18044608720910b 0x16962d288690e22)) (q (w 0x112c461c35b0a09 0x1c5426a88b70202 0x21a42d2888d0ade 0xe641aa837690d3) (w 0x23436a8073072e 0x22dc2d288690126 0x18042c685f68b4b 0x110c067889a90d3)))))) (q (q (q (q (q (w 0x104c249888f0dfe 0x1c4445b808f011a 0x226c3c2870e9137 0x169645b81010b4a) (w 0x122244dc28d0b91 0x169602880550b4a 0x39c05680ab0599 0x17da45bc06f0daa)) (q (w 0x2bc09248c58b2e 0x1460378051118f 0x1c1a464c3030e41 0x1c74454c7df1152) (w 0x5c05588749197 0x1b5422c80e6919b 0x112c22988cd00de 0x15bc41e850506b6))) (q (q (w 0x220c43485f70e2a 0x1cc02a88cb0c02 0x223241ec5a50202 0x85a289c50f0a26) (w 0x157c2c28545034a 0x1e5c0288477076e 0x1541b985130b92 0x14c35386d500e6)) (q (w 0x144e2d2810100e2 0x15141d981a51179 0x142a3cbc5c90a86 0x1e5c26988939126) (w 0x1a9c36a88410e32 0x1c541ad807100a6 0x175c44287fe917b 0xd6c2d2888d117a)))) (q (q (q (w 0x15bc40b47ff8e2a 0x144c39087ff111b 0x22142f64513907a 0x22da3ffc7150e42) (w 0x1e5c383879101c2 0xa9c38c856f0502 0x175c19188410bda 0x1b5438a87ff0bb6)) (q (w 0x1c403780530d4e 0x144c22980cf0606 0x20f439085a50202 0x14a445887b08f23) (w 0xa04413851f0e0e 0xa9c2b782570376 0x1cc02a85ed0556 0x1e4428086d10106))) (q (q (w 0x144c22980cf0606 0x1c3c41e87210202 0x20f430145138b4a 0x1e5e09a84ca8f23) (w 0x17342a6888d0b71 0x1c743c880930122 0x1e123c8c83d0e42 0x144c3c8478588aa)) (q (w 0xd6c1c845138e1e 0x11123c8c093011a 0x1e9e3e3850b0f4e 0x10841a5834f0f22) (w 0x102c36880830d46 0x2ea3c8c70b09aa 0x19ec3ffc69b0c6e 0x60c04186a3080a))))) (q (q (q (q (w 0x110c26484cb012e 0x209e1af80ef093a 0x15342dc856f108d 0x149c05e870309f2) (w 0x209c39086011106 0xd2c1a883930846 0x24c048808d0842 0x117426a870b0816)) (q (w 0x169423d843b0f22 0x1e9a3c8c51306b6 0x13543c88421069e 0x102c36880830d46) (w 0x144c2d2847b0e16 0x1e9e08088688f23 0x4cc1b187ff0cd9 0x1324265809707b6))) (q (q (w 0x1b4435184410886 0x1e9c390436381de 0xd3c2118363093a 0x11ec385840b0842) (w 0xd8e38a85130b4a 0xe623d3c8690e41 0xd8c1a5845d0a42 0x10ec049808d0842)) (q (w 0x144c23d870b0816 0xd8e3c885a50e2a 0x10da289c6990d19 0x1fba2d2c029005a) (w 0xeda346c029028e 0x1a643144791867e 0x135426b876c8c53 0x209e0b884528fff)))) (q (q (q (w 0x20f6014802d0869 0x22162ca83170bf1 0x17223fac03d0fe9 0xbe415248b784fe) (w 0x1d22465c281117b 0x51c06648cd85b6 0x18a467c29b052e 0x1742468c4850906)) (q (w 0x1ec18e48d38f2e 0xc3415e431d863e 0x1a64335431f8502 0x23562a685448cd7) (w 0xb4c165813f0c55 0x235e26a85068c57 0xd2246cc4130ea1 0x10041c848db875e))) (q (q (w 0x237e25985fe91bb 0xb2a470c3650895 0x125c2f548e3842a 0x10142b3806c91cb) (w 0x239e2cb85fe8acf 0xb2a474c2370595 0x11c08148eb8432 0x19a634d866891db)) (q (w 0x1142477c2130595 0x1a478c0cf06b6 0x16fc27b46098c12 0x13c341862491e7) (w 0x23d625185ee8c4b 0x95c15248f7862a 0x8ec10c48f984b2 0x18a6314806c91f7)))))))) (q (q (q (q (q (q (q (w 0x18a47ec20d0595 0xb3247fc5610ac6 0x11c085490182de 0x24161d8846e9207) (w 0x241e0d981b70431 0x6ec2e188490a39 0x212606c82ab054e 0x1e42411c02d1045)) (q (w 0xac0dc47918792 0xd6601683588373 0x61a0ebc03d03ad 0xec0764187811e) (w 0x75601e81d481db 0x3aa074c03b01d1 0xec07340eb8076 0x1ece01f87b281cf))) (q (q (w 0x1220c5c08f0315 0x23c0c440498072 0x626048827c811f 0xdda066c0290199) (w 0xec056427d807e 0xdde016881e815b 0x2ea40fc6011105 0x7c02240bb8042)) (q (w 0x10160458404808b 0xd4a00fc01f0085 0xdc1b04043804a 0x6c601181b086a7) (w 0x1ed213ac08904e9 0xcc06f436189ce 0x74e27581d281bf 0x21623dac28b0fc5)))) (q (q (q (w 0xd43c040af815e 0x183630680068f03 0x1a307c60f000d 0x188c02740078c22) (w 0x1886310804e8c23 0x1b2027c627009d 0x18c403646238c5e 0x189e34c863e80db)) (q (w 0x18da317c6990ca5 0x1a6c33a46318d36 0x18fe34d86888c6f 0x18e230cc6970c31) (w 0x1a5c32146398d2e 0x193e34b864e8c87 0x183a306c6970c19 0x1a44308460f8d22))) (q (q (w 0x188e34886228c23 0x18f2036c68300d9 0x199c30d463d8cce 0x1e33380068c37) (w 0x6a027c667009d 0x1e400d403b8076 0x194e34e801a80f3 0x6a017c02f0035)) (q (w 0xf400d40398072 0xfe01f801a807b 0x6a03ac0750035 0x1b4c00d407780ee) (w 0x19d636a801a8ccf 0x6a341c6ed0035 0x1b7400d46898dc2 0x1a5e378801a8d23))))) (q (q (q (q (w 0x6a34cc6d90035 0x1bf400d469b8dea 0x1b4e37c801a8d3b 0x6a36ac6e50035) (w 0x3c040401b8dd2 0x460088080801f 0x202009c0130101 0xc402240818d42)) (q (w 0x7e018801e808b 0x7a022c0850089 0x9c024401f810a 0x21600e86528093) (w 0xe2017c69f005d 0x1a943334039804e 0x199e35386748ca7 0x1a0a040c6a70101))) (q (q (w 0x1acc34446758d7e 0x1a2635786908d07 0x1a62348c6c30d2d 0x1b1c34d46978d56) (w 0x1a6e367869c8d33 0x1b5234ec6cb0da5 0x1aec00d46a18d6e 0x1a9e0d787ba8037)) (q (w 0x152a35fc185065d 0xd2211dc5430476 0x9040dc43498766 0x314120c29b0532) (w 0x11f411d80628d97 0x10f415446d388d2 0x13540e285c50a16 0xfc01e851e887b)))) (q (q (q (w 0xac014829e8dab 0x1b7602f81248db3 0x1b2e00a828f0d95 0x1b4a370c2350a89) (w 0x11d2080c10108f2 0x32c3c886d3824a 0x1452372c433085e 0x5cc07646e989d2)) (q (w 0x1bb627685c881db 0x1bc62d485af0a85 0x12fe261807d097d 0x1dc2261c4ef1135) (w 0x17ba37ac73f10c2 0x135c27b46f9861a 0x21523f1c6990dfb 0x153c27b485985b6))) (q (q (w 0x1dd2441c7ff10c3 0x5bc092489b8dfa 0x242e2a787749213 0x1374078489b9136) (w 0x24361fc827c81e3 0x113a487c17301d5 0x1692488c03f0076 0x169602d8057091a)) (q (w 0x85a489c5210a29 0x1fc1fa854b0476 0x245e47f8542922b 0x246610a88ff0a89) (w 0x16da48dc8550d31 0x18aa1c2c3850716 0xb6c194462b842a 0x247e1038546923b)))))) (q (q (q (q (q (w 0x1daa490c2810549 0x1d6a491c7630926 0x248e4918497093a 0x1712492c4930e85) (w 0x13543a9492789aa 0x24ae1a884209253 0x1a9a496c6430c59 0x154c119492f8aa6)) (q (w 0x27409681108467 0x4433a493182a6 0x1c463888013001e 0x24ce0458087099d) (w 0xb5c13981fd0465 0xc3c30f4233835e 0xc3415349358622 0x3c60e280f0926f))) (q (q (w 0x1dfa49cc4010991 0x171249dc1c3037e 0x138e271893d8832 0x24fe38986ef0c3d) (w 0x1a2e2ae804f0d15 0x1e524a0c41b0c19 0x13ea4a1c40f0822 0x145220fc5bf083e)) (q (w 0x15e42f649458b0a 0x25261fa8790928f 0xf24a5c5650bc1 0x132a4a6c013001e) (w 0x5f4195494f8306 0x13bc105854492a3 0x255626b875e92a7 0x195608986550405)))) (q (q (q (w 0x37a3f8c7f10991 0x24b615388f9125a 0xd36207834d0841 0x18a441683510851) (w 0x256619c85c492af 0x256e128825703c5 0x1d8a3ebc4590fad 0x67c10b495d8816)) (q (w 0x18341a6882c92bf 0x18224b0c6290c5a 0x18224b1c40f0822 0x2e405a882d069a) (w 0x25944b1842292cb 0x6bc4b2c6290efa 0x25a629087f892cf 0xd3c41680b70c11))) (q (q (w 0x258c211842106a2 0x3ea4b5c6290efa 0x12843f840fb8172 0x14b629682028fe3) (w 0x110a4b6c6451059 0x1a224b7c417013a 0x126c3be49718022 0x274089497382c2)) (q (w 0x514085497582b2 0x25e616d886c92ef 0x25ee16e855b0b9d 0x1a9a49bc281126d) (w 0x89415d497d8ab6 0x1512112c2dd0b9e 0x1e143b242dd83f6 0x26060e2892092ff))))) (q (q (q (q (w 0x118a4c1c16f08e9 0x260c2374985821e 0x261e20584409307 0x10ca4c4c4130b89) (w 0x115c219498b88f6 0x263e04b80de931b 0x141a4c8c455085d 0x108a270c4e1037e)) (q (w 0xa9c4968411012e 0x61419649938502 0xb7e16f85d0932b 0x17124cbc04f0cfd) (w 0xcc222499989ba 0x135c2e2499b806e 0x6441108202933b 0x80e20684628323))) (q (q (w 0x200a110c5850a2d 0x4c01d44ab8956 0xd5c4c8499f8022 0xa9c12a82a89343) (w 0x26960b0877c9347 0x5ac07349a787ce 0x34406a87809353 0x171415382a509be)) (q (w 0x26b630589a69357 0x194631286510361 0x25124d6c0371359 0x5fc197494589ce) (w 0x98c47d49af85c6 0xb4a47dc7e905a2 0xb424d8c2cd0472 0xbcc3de49b38282)))) (q (q (q (w 0x1ef62f085df05e2 0xbce17882f300c5 0x1dfe1ae835f0efd 0x17524dac2d50539) (w 0x61a4dbc55b05c2 0x26e6081816982d2 0x11d24ddc28b0d05 0x1f7c4dd49bd87ea)) (q (w 0xd441a7878e937f 0x270e03f831a9383 0x150a4e2c5970bf1 0x5940c349c78abe) (w 0x1e520b2c10b0212 0x61a4e4c4d909b6 0x9c085810901c6 0x6c2084c0570052))) (q (q (w 0x19364a1810b8c9a 0x1aec33a84130bb1 0x1b1c25e84b909ba 0x164c2c386910102) (w 0x17e42fd858d0b2a 0x2417b830d0d9e 0xa2c359800d0016 0x273613f879e9397)) (q (w 0x3b44e689b90d55 0x15c01480270012 0x1a5a4dcc6bb1396 0x59c0b881030f3e) (w 0x17dc2ca85930102 0x9c35d89b90bf6 0x2c004827f0052 0x114a4dcc9cb001a))))))) (q (q (q (q (q (q (w 0x1b1c0b884dd1186 0x164c2c386910102 0x17dc2b7858d0b2a 0x3400580090bf6) (w 0x111c08448c39372 0x5a443686ab0206 0xa401389b91186 0x272c36c82d500ae)) (q (w 0x11ec24b86748207 0x340058009086e 0x2582084c02d0052 0x65404e812d043e) (w 0xcac194815b04a6 0x17b43f58921054e 0x1a7c00e831f0576 0x1adc096c27f0d4a))) (q (q (w 0x1b3c17a880f0212 0x1acc16a89cb0206 0x16402b828b0db2 0x5d40b782ce80b3) (w 0x94e0aa861e8207 0x1714223c4f30841 0x1b662c2896889e7 0x19d2279c4f30b99)) (q (w 0x12f425c86bb1312 0x230e006800b0012 0xa9c35d80db0efd 0x5c42298607039a) (w 0xd6c46185fb05ee 0x13740a785070a0a 0x161c34880810d8e 0x742c685950b26)))) (q (q (q (w 0x2413f86a50d3e 0x1b1e2b7800d0016 0x1b1e363888d0d9d 0x6ec446c3030549) (w 0x61434b48c384fe 0x3400580091313 0x7dc137832d055a 0xc0c15281c50d5e)) (q (w 0x1a4413f80270056 0x171c02c88c30a2e 0x34004800b0d8e 0x72c4b189aa8d5f) (w 0x148c15686910d2e 0x34005801d0012 0x2672461c6a50d3e 0x7140de857f12c6))) (q (q (w 0x7400488c30d12 0xa9434f800d0016 0x1f7c34e48c391f2 0x1a5446186a10212) (w 0x57c47c877d0c26 0x1acc40787870fd6 0x1abc18182a70516 0x2413f86a50d3e)) (q (w 0x1abe02c800d0016 0x19d4350847b086d 0x2c00484130816 0xb60168029001a) (w 0x1a440e681cb0efd 0xb4220835b0a3e 0x7435d80db01ba 0x242e386a50d3e))))) (q (q (q (q (w 0x17dc248800d0016 0x9fc15281bb054e 0x1abc36785f905ee 0x115c355402d8d8e) (w 0x178c244888f107a 0x16c01684b3052a 0x1b3c2fb849100ae 0xb602c86c70d5e)) (q (w 0x2043ef88850d05 0x3400580090976 0x1b1c2fc85f702ea 0x104c27986b680af) (w 0x1a7413f86750b4a 0x166004800b001a 0xb6c2ea88d51235 0x20444282630d66))) (q (q (w 0x5d42e38059096e 0x1aec36385f90bee 0x34016869d00ae 0x1abc36780090016) (w 0x18044df869c805b 0xb4004800b001a 0x15e1098544805b 0x96446982530995)) (q (w 0x1a9434f801d0bd2 0x1663f885eb0bde 0xc4c02dc8f90bd9 0x24d402d877c8103) (w 0xa2c35982df0c16 0x15643f880590946 0x742e885cd0462 0x1b3c13f86a50d3e)))) (q (q (q (w 0x4244074059805a 0x16434e802d0d9e 0x166006800b0012 0x136c0c7841f0b89) (w 0xb5c16c896512ae 0x2484096899311f2 0x9fc352869f003a 0x128c3f280590d6e)) (q (w 0x1b3c3c382fd0bde 0xb436787f1005a 0x24005800d1376 0x16616d85ce805b) (w 0x113202dc17d0995 0x4dc43c410988b2 0xcac0998878825b 0xf044404253825a))) (q (q (w 0xcb409a8328852b 0xc4618888f48627 0x173220fc0dd0885 0x184433245a58ab2) (w 0x19d608682cc8ccb 0x1abe18a80d5054d 0x17ba359c0990221 0xc5618a82a702be)) (q (w 0xb4a363c5770c51 0xc8a367c213062e 0xf9c282483d84d6 0x235629185169187) (w 0xa9247ac1d10a39 0x103421141c18382 0x5e4082898891f3 0xac14e82d50656)))))) (q (q (q (q (q (w 0x9c006800b0012 0xa9c067802d0052 0xbac448869c9237 0x246c17c8683053a) (w 0x3400580090056 0x108248dc02d0052 0x26d42e84935869e 0xb4014802b1327)) (q (w 0x1a5c06c82aa933b 0x26e6175829c9357 0x26ee01680290056 0x1a0c4dd899d0d39) (w 0x3448d8281133b 0x222248dc0090016 0xbe44ce49bf81b2 0x2676004800d0016))) (q (q (w 0x272e26883dd0809 0x26d24e6c185111e 0x26d601680290056 0x1a0c2ea89bb0d39) (w 0x2c004899d1242 0x149c0fb49bb801a 0x22524e7c0270056 0xb4014802b08b6)) (q (w 0x157c2db40299236 0x175428c869d06fe 0x135c29086990b0a 0x71427c86c309a6) (w 0x6ec4e7868903b6 0x26d4194826f1376 0x24005899d1236 0x10442e2402d801a)))) (q (q (q (w 0x116400d4519850a 0xa9c06880db0d56 0x2c004891b050a 0x2622355c99d001a) (w 0x34005800908b2 0x6f44b046c39236 0x221c155844507ce 0x1a7c00e80d902f6)) (q (w 0x2256205899d0d4a 0xd3c0f281bd0c19 0x7c05d842509ea 0x1a7c00e86190c72) (w 0x1adc0c188950816 0x1aec34482710052 0xca411586ab0d86 0x26744da832b005a))) (q (q (w 0xa6006800b0012 0x188424d83c30991 0x60c0be80290c5a 0x1a7c00e868904e2) (w 0xca4016822b0d4a 0x26d419586c30d76 0x2674006800b0012 0x6ec15689aa803b)) (q (w 0x7429389cf03f2 0xcac13786c30d76 0x9c01589b50652 0x340058009133a) (w 0x17fc2d485fa8013 0x5540ab85ee8017 0x166c25b85fe801b 0x9e1fe8542803b))))) (q (q (q (q (w 0x102c222402988de 0xec42c485428057 0x104c2498442805b 0x1a7e25385ee83f3) (w 0xe4a253c4a70885 0x9bc2db46a58802 0x15c42f646ab8802 0x129e20984a68d6f)) (q (w 0x78a35dc2e30ba1 0x1a5a139c273035e 0x124c22046c3911e 0x18042fc48958826) (w 0x26260d5878e9237 0x256c283499d835e 0x8ac30549ab8386 0x24ee49d877d03c6))) (q (q (w 0x26263dd86a71311 0x26d622283e70885 0x26744c489ab1275 0x265434b493b89aa) (w 0x139c2cb851e9377 0x26961ee89a4939f 0x4124e8c13f0249 0x50416749d388b6)) (q (w 0x242b242cf8296 0x18e00480628acb 0x1fba3ccc0090f31 0x2441047ef8012) (w 0x233e00488ce9043 0x234247fc00911fd 0x2436a48d18012 0xfe004803e8dab)))) (q (q (q (w 0xf2488c0091221 0x2403c403d8012 0xee004803a80f3 0x40203ac00900e9) (w 0x2448b41018012 0x1de0048076922f 0x2462315c0090c55 0x244a649198012)) (q (w 0x252e004894a929b 0xbca4cfc009133d 0x243de42f38012 0x1d744c087428013) (w 0x4c00786968f7b 0x11c24eac6ff0022 0xa0c30649bd937a 0x148c0ea49d78a32))) (q (q (w 0x276e45e874a93b3 0x74629181d10a2d 0x178c2ef82ef0fdd 0x277e14385c493bb) (w 0x1ba407084eb0079 0xdb43e489690a3a 0x106620c894093c3 0x25061e9814b00c5)) (q (w 0x18a4f1c6130d29 0xba403149e5848a 0xa2c14b89e785ce 0xa5c0a389e493d3) (w 0x8542a441478536 0x1d34078874893cb 0x229617588a481e3 0x1dfa4f5c0c90865))))))))) (q (q (q (q (q (q (q (q (w 0x96406b80d30326 0x129c47285c50882 0x20c35184130d3e 0x1c62069c4d50da2) (w 0x153c45344a78b0e 0x1a7e04980910a9a 0x199a453c12308e9 0xedc23884ef0156)) (q (w 0x125c41583450e22 0x1274387844b089a 0x1bc03980550922 0xd041ac49ed80e2) (w 0x15b60d4856c93df 0x27c627780c50ccd 0x199a4f9c53f08dd 0x21c406284ef09da))) (q (q (w 0x17c42de49f5886e 0x16f604980910b6e 0x13dc2a789f10e31 0x16f41c584330be3) (w 0xd2c269805513de 0x31421b49f78682 0x27ee33d840493f3 0x11841e2860b07b2)) (q (w 0x10342e688d30842 0x27f626480830d46 0x4cc4cbc9970809 0x102c43c82950f8e) (w 0x27f438884b30e1e 0x1cc4be84c90996 0x20c038806f0d46 0x2272099c49109a6)))) (q (q (q (w 0x4cc385842f08b6 0x1c5429387030922 0x4ce4fb85bd0a42 0x4ca14ac9f5085d) (w 0x2444504133915a 0x1c8424885cb0126 0x153c27c41338266 0x134c38c80bd0b7b)) (q (w 0x1c2c47c87109143 0x2cc05380c508e2 0x4cc038806f00e6 0xe4c43f85b68267) (w 0x23427c854d0a4e 0x21fe26980930122 0x171c43f81a91325 0x6e44c9487f8266))) (q (q (w 0x14c02a89ef10fe 0x139c38a81330b8e 0x21fe27684ef0cce 0x16dc2b785871061) (w 0xe2c22a854d0e1e 0x21fc21b834b09ee 0x134c04980910266 0x228427684ef0cce)) (q (w 0x153c43f87188267 0x4cc21988318b9a 0x20c620e883090ff 0xd2c43f84d30be1) (w 0x20c4385842f0682 0x172c45441338266 0x48c16841338266 0x1c741b182948be3))))) (q (q (q (q (w 0x264413e42958266 0x4cc40f871c9063 0x1c444f985b690ff 0x1c84263849d01a6) (w 0x13dc27d854d10fe 0x1bc03984e70e2a 0x134c049809100e2 0xd2c099871d06c6)) (q (w 0x1c3c22d86ff0716 0x13ea069c29508aa 0xd2c26980d3017a 0x20cc43540d3852a) (w 0xd8c26988110e42 0xa541a581330e3a 0x131417586e490ff 0x13dc2a685e510d6))) (q (q (w 0xd8c269806f00e6 0xa541a581330e3a 0x1f0c22580a501a6 0x34c219829506fa) (w 0x1c3c099871d06c6 0x18042dd46e590fe 0x20ec28287210ade 0x1c7426980930122)) (q (w 0xdb438a835b0266 0x34c049808d072e 0x1c6443f870f0dca 0xd04069843313e2) (w 0x4cc38e8363052a 0x7bc14d887b01a7 0x1c40d181d703da 0x11720ebc5010b8e)))) (q (q (q (w 0x2340fa80d3055a 0x232412941ed8122 0x7b4381899d103e 0x1c7436880830d46) (w 0x34c385870f0266 0x13b433380950352 0xd441a780bd09de 0x1c2c26984f70f76)) (q (w 0x8ac19441ed81a6 0x18844ef860c83df 0x134c36880830d46 0xbac383870f0816) (w 0x1c741b1854d0bca 0x1c2c1a783510266 0xa242e241f581a6 0x94c269840b03ea))) (q (q (w 0x1c1c17c83290456 0x34c385870f05d6 0xd8c2a685e505aa 0x22040f681330e3a) (w 0x34c385870f03ae 0x7b61a2827c83af 0x2341c981d70721 0x34c02a89ef0126)) (q (w 0x75e039850103da 0x63c0fb89670e05 0x23404186a30352 0x34c38586d10122) (w 0xd3c41a41ed8376 0x95c37f81ed09f6 0x1414285845907d6 0x1134229835b0702)))))) (q (q (q (q (q (w 0x75c26980cf02be 0x7b6069870b0922 0x21ac39085e910d9 0x179416a84590dfe) (w 0x4cc38e83630a9a 0x27b4435872083eb 0x1c741b1854d03ea 0x1534435427d8266)) (q (w 0x5840ab832a852b 0x1c741b185e505aa 0x61407941578266 0x70c0038045016a) (w 0x1bfc0ab862d0392 0x19c433784590c36 0xd6c1f383530896 0x20c351827d0a0a))) (q (q (w 0x12440eb843b0da2 0x1c2c27d834f03da 0x134c27c854d01a6 0xd6c0fa844a800f) (w 0x13e4003850b0a0e 0x1e24881d709a6 0x2592079c27d03ad 0x116437f8157039a)) (q (w 0xd6c1f3818f0896 0x8bc07985050a0e 0x1b4404186a30a9a 0x1c2c24881d709a6) (w 0x199a079c00701a6 0x182427784ed012a 0x63c225866d017a 0x141c1ad83e706a6)))) (q (q (q (w 0x134c36886a30a0a 0x72624881d70876 0x55c388853908dd 0x142c12b862d0932) (w 0x1824306866d06a6 0x13bc2768667012a 0x1bc3518073017a 0x134c368808300e2)) (q (w 0x10ec099871d06c6 0x7241f5849103ae 0x27b43d4872082af 0x1244099871d06c6) (w 0x64c15441f58ade 0x7240fa8157031e 0x1c07984f7069e 0x7b4069870b09a6))) (q (q (w 0xe441ad8892800f 0x24c04680f38732 0x34c02a89ef09a6 0x75c22c889c82af) (w 0xe4a003c157000e 0x3bc22e836d0a42 0x34c4f78093011a 0x55e003871500aa)) (q (w 0x1c2c06780e11115 0x1c38a87b101a6 0x148443e84408327 0x24c046870f0816) (w 0x15406989ef0e16 0x64c3eb80070e2a 0x55c37f80070e2a 0x124441587a682af))))) (q (q (q (q (w 0x4cc38e836302ae 0x1c5427384e9076e 0x4ce02a8073000e 0x2341cc850f0721) (w 0x15406989ef0126 0x1e09980070e2a 0x11ba069c18d0ccd 0xa2c14e41338766)) (q (w 0x1724145805082af 0x34a028c00708e2 0x15f42f640d38766 0x157c2ef4193860a) (w 0x75e2b785ec8393 0x146407849100a1 0x227a0f6c8ad0e39 0x179c04980910ade))) (q (q (w 0x7b60f683030bda 0x1cc46080510e21 0x7b41b1806f00e2 0x7b626a884680a3) (w 0x13e20fac1990371 0x153c26b88550ada 0x14e618385ee84fb 0x15b630684a30c59)) (q (w 0x182a2ddc22904e9 0xf0c268461b85c2 0x8ac118832e8ccf 0x1b9647984208cdb) (w 0x10da3d3c4d509ed 0x1f2438747b190e2 0x1f12415c0cf01b2 0x111438747c58b1a)))) (q (q (q (w 0x1f1241ac35b06da 0x14439080070376 0x1443e287209077 0x63c27c4871800e) (w 0xa2c3cd418f89b6 0x1ec63d8842e90f7 0x1c41588b70551 0xd543d8482b9076)) (q (w 0x11741ac83988f63 0x15428a87f906ce 0x16340038093011a 0x20ac028872101de) (w 0x1446288887080ab 0x540d08199119d 0x147c03882af03aa 0x210c3874199800e))) (q (q (w 0x20d23fcc83b06da 0x1fe438785c301b2 0x1494288819906da 0x156077882b00aa) (w 0x182c0ccc67b1399 0x17342ad85590d76 0x144638e80830d46 0xa5602882950e41)) (q (w 0x6ac0ee8853100d 0xd6c381850b0d4e 0xd3c1cc83910a4e 0x1eec27b80bd0696) (w 0x2174049808d052a 0x1c5426a881f0e32 0x144390851100aa 0x77628883630e16))))))) (q (q (q (q (q (q (w 0x2f41a588310721 0x23403987bb09ee 0x153438a84d50126 0x207c3d886010bbe) (w 0x1541b180510e42 0x93c13a405583ba 0x1c1a0eec32b065e 0xa562e4828b00b2)) (q (w 0xa5202ac0550a21 0x1a7c3904295800e 0xa5638e829500a2 0x13e41a580bd01e5) (w 0x2342ef854d09ee 0x1c6426b83630126 0x2360288721103e 0x14439085210f81))) (q (q (w 0x240a046c08d0e2a 0x2f6156845b0192 0xa72079c2f901ed 0x23414a40f78192) (w 0x153c25385b6811b 0x1c8404980910a9a 0x1512048c5cd00a2 0x149c0484093842a)) (q (w 0x34c38842958e3a 0x108c47c882d1286 0x32405f870b0d76 0x1bc35180730166) (w 0x1bfc368808300e2 0x6e414e405580aa 0xb5438382150516 0x151402985d10fbe)))) (q (q (q (w 0x1bc402a85a90b5e 0x153c38c80070122 0x2342e6855b0ab2 0x14e22d8432800f) (w 0x1e38e8295000d 0x1a02ac66505c9 0x144390808d0c02 0x14617585e4800f)) (q (w 0x200a037c19b0371 0x5f442740718942 0x20e186892080e7 0x1fd2046c0111299) (w 0x4436a4091800e 0x34e003800f0026 0x4400780130d21 0x2ac4d44295800e))) (q (q (w 0x129e130895e86c7 0x269a288c4ef13c9 0x22c4d24665806e 0x7462c881d08d3f) (w 0x24fa351c3fd1229 0xdc3bf46d18d82 0x1bfe011899c8dab 0x122a381c5c113ad)) (q (w 0x18a243c48700be 0x220a245c007027a 0x1c04647078a52 0xd62134c269011b) (w 0xe5e1ca8397079e 0x44009800f0d39 0xf44247470b800e 0x208c23b846f0282))))) (q (q (q (q (w 0x1c007899e8e1f 0x1c6617c89788e2b 0x123a38ec0ab0249 0x504092472180ba) (w 0xc6a3bfc47708de 0xf2c1db47b182e2 0x1fd626b88608f83 0x118412c83e51049)) (q (w 0x1df21f2c5ef0bd6 0x28c088461b8c36 0x39607280748147 0x16e23fcc40b0bb1) (w 0x164c2fb481f84ee 0x11840ad86b29057 0x5b423846b388ce 0x20d61b4844a9063))) (q (q (w 0xb4241dc4a30c3d 0x5d441848438236 0x5ae0b5871c9063 0xed238ec5a10bfd) (w 0x252a427c3f30686 0x1c23f848105e6 0x2186131821690a7 0x151c2fc887189de)) (q (w 0x21f60038587122e 0x151a43fc2f91171 0x1a0a438c54310e2 0x1c008800f0026) (w 0x150c13282169107 0x5d4480488b8a92 0xb2c13285fe9127 0x294073489d862e)))) (q (q (q (w 0x22a60a0816a9143 0x22de23b87d308de 0x4c4b848c987ee 0x116407348f3800e) (w 0x1512480c44b08a6 0x265a48ac0070aca 0x279a49fc4c9129e 0x90c14e494d800e)) (q (w 0x16f626b85bc92bf 0x10d20a2c1450865 0x11e4031496588ae 0x151a4b3c00708fa) (w 0xdac04849718abe 0x25e62c687c50a2a 0x4c008803f0a39 0x264e003808d001e))) (q (q (w 0x14842c7836b0a39 0x103c2088780933b 0x15960038564933f 0x1eca031c00700c5) (w 0x1c02447b3800e 0x1e6600387988093 0x20823f7c0070fdd 0x1c3464821800e)) (q (w 0x23fe00388fe8d1b 0x4a468c00711a1 0x1c0074013800e 0x460038010801f) (w 0x18aa48bc007122d 0x1c48c462b800e 0x252e003894a9233 0x22179c00705e5)))))) (q (q (q (q (q (w 0x1c4ee4009800e 0x269e00389e8934b 0x25020a3c007028d 0x3040294007800e) (w 0x16242c5800e80a7 0x250616488608183 0x5b417682090595 0x22324d4c12700c6)) (q (w 0x7ba4ebc283037a 0x1fac41241ef8462 0x16bc02848258bda 0x187414e49dd934a) (w 0x18044d249e5852e 0xbbc1768062934b 0xb440b6812685df 0x846108801093cf))) (q (q (w 0x177c2b4c56905e5 0x120c17949e98bc6 0x15a44f6c5e10bbe 0xbb447e49f19042) (w 0x46c1d5806291fb 0x91a4f9c47108de 0x1fba4fac5b30b5e 0x1444fbc299018e)) (q (w 0x17744fb49fd85d6 0x1b1e2bc86c68bbb 0x151c2a181a7042d 0xa3c146869a93ef) (w 0x162c13c85b693ff 0x13ac274803a84f3 0x34c28784529403 0x4400d450f9326)))) (q (q (q (w 0xfa4c9c013001e 0x280e1b98375001e 0x3ea445c3b31115 0x4c34d40fb82fe) (w 0x97c2dc417f801e 0x281e1b9851e940b 0x2352504ca010076 0x197c0ee48d58b1a)) (q (w 0x20d622a883483bb 0x442505c5951235 0x48414a4a0d8c8a 0x284630089f0941f) (w 0x114a4f0c52113c1 0x3244b24a1381c2 0xbcc0db829e942b 0x32421983d111a2))) (q (q (w 0x27aa50bc457142a 0x171c14d4a1988ae 0x27fe4ff829c9437 0x28764de879108e9) (w 0x17824dcc28b1371 0x5fa50fc2f10ad6 0x15d4283417f8022 0xc2c3be4a218386)) (q (w 0x99c19143098612 0x210e4a688428617 0xa2c2a2856111fe 0x18c1d589169447) (w 0x289e1e98542944b 0x11ba514c4eb0b91 0xab40664a2b9046 0x1d72516c297053a))))) (q (q (q (q (w 0x12743b04a2f893a 0x62444f4a318eee 0xff403f8051113f 0xf3c29387891456) (w 0x641ac882300c2 0x28ae2108758879f 0x10cc30e81b5134d 0xe9c1c5852700c6)) (q (w 0xe9e4de811b0f12 0x1caa30ec89b0eed 0x28bc2f7489b932a 0x1874064889b0d6e) (w 0x10cc30185b904de 0xd2c41a85e505ee 0xfdc1f6838b0a42 0xb141d3846f0762))) (q (q (w 0x226244dc3cf137a 0xe9c44cc61d0922 0x226c1fa85110696 0xf3c4de82c50bca) (w 0xc8425b8472874f 0xd64411805f024a 0x1fc03e8019002a 0xdf422543cf874e)) (q (w 0x102c3a0489b8716 0x13743a949a78e86 0x13742834a338eaa 0x147c0d085c88a0f) (w 0x28d61c584328343 0x26f451bc125027a 0xf3c1d3807d002a 0x4f609e8124874f)))) (q (q (q (w 0x11ca1e7c0150da5 0xf3c239c17502da 0x1b4e3ff84fa879f 0xd64411805f079d) (w 0x1e743b843cf8032 0x98c2a249bd8e7e 0x17bc30e4a3984d6 0x144451ec4911477)) (q (w 0xb1423a4a3f85ee 0x14451f4a418bca 0x11bc0ba8011062e 0xf3c1d3834b1046) (w 0xc5c18c8010879f 0x5451b8a1c947f 0x28e251bc07b079e 0x4451b8a4389de))) (q (q (w 0x91a51bc3a71062 0x98c1ab8063036a 0x2874162811b04be 0xe9c1e788310022) (w 0x20c40088a43146e 0x18417a43a7874e 0x113c26343cf80be 0x16e42f98602946f)) (q (w 0x290e12f826b070e 0x4f2522c3410b91 0x290c2374a47814e 0x17cc2ef4a439046) (w 0x5ac09f85e49493 0x1fc1be84c7089e 0x290c2378a490716 0x290e03d882308ea)))))))) (q (q (q (q (q (q (q (w 0xd62524c9d10bc9 0x11d4009800f0dba 0xc8441187890dbb 0xc86521882308e6) (w 0xb1c521ca4500ed 0x208c1d384750246 0x153c3f14a458642 0x292e38587e38d32)) (q (w 0xd2c3c48013001e 0x11ba526c82308e6 0x208c17b834b147a 0x6242dc4a4d949a) (w 0xe9c5228a4c949f 0xc8619088231482 0x5b4520ca471469 0xa62190c321143a))) (q (q (w 0x15c43b74a45855a 0xcfc03c4a4d8ee6 0x4c5254a518f22 0xc8a525c3170f12) (w 0x20c41a58a4b1486 0x294416285e5058e 0xc841d38a1d0246 0x1d0c44387228643)) (q (w 0x1fdc3544887934e 0x1cd63de87348fef 0x3c63a380f10e61 0x229a3dec28f112d) (w 0x11ba44bc00f07ea 0x1a6a521c7a114a2 0x247c4384a4b8bde 0x208c36e4a5184d6)))) (q (q (q (w 0x27bc03088708dbb 0x1b7423786a307fa 0x1a8e411847314a2 0x1dec03b838b0f71) (w 0xe9c19086a304d6 0x1b7652084708d47 0x16e413789eb1375 0xc6a3dcc013001e)) (q (w 0x3a351c8310d46 0x1dec03b4905920a 0xb2423a49bb84d6 0x12445254a418a8e) (w 0x17d41fe80131497 0x229c23789bb1482 0xe9c17b882308e6 0x27d2239c6a30642))) (q (q (w 0x17dc4fac4fb0352 0xa5426a85c90a7e 0xf4237834b139e 0xfc16389f3041a) (w 0x1e44188471058a 0x1a8c3d0813300ee 0x75a01ec3a70642 0x1ee20ebc69b05ee)) (q (w 0x75c2a284d313ea 0xb141c58387007a 0x11c403b8079041a 0xd2c09987a113e6) (w 0x1a8c19083a705ee 0x131a01ec4731062 0x14c21988a10f86 0xc5c4dd838b06fa))))) (q (q (q (q (w 0x1a8c19083a700fe 0x14e01e84731062 0xe1c1c582f70f71 0xe9c2f985f5096e) (w 0x11cc418803d00a6 0xbdc1aa8a4a83af 0xf40298897074e 0x75c23988310d46)) (q (w 0x14e4a6829c807b 0x75e0a0816d0249 0x17d425b8a050025 0x75c23b81750be6) (w 0x22043b04321802e 0x75c23b43a78eae 0x208c1bb801708e7 0xd2c1908a3d007a))) (q (q (w 0xddc1c3882305ee 0xbcc2f04321807a 0xc8423b831d0be6 0x208c1bb801703ae) (w 0x2ba0ebc03d07a2 0x11dc09280af8a42 0x11f403f807b0f22 0x11da190c03d03ae)) (q (w 0x1a8e03e816d0f22 0xc8635183210635 0x4c008800f0fc5 0x28143f1c70b0f73) (w 0x12dc2fa85f302ea 0x11ec1a58321070e 0x75e18e803d03ae 0x13ea135c26b1409)))) (q (q (q (w 0x174416a829d0352 0x1dbc4c0873c8643 0x171c19088318e96 0x148417b8a3909a6) (w 0x1b2c03a43218a4e 0x1ec40b38105055e 0x254c29383210636 0xd64216847b12ce)) (q (w 0xf441a585870ef6 0xf40eb838d0716 0xc86058807483af 0xe3645d84c300e9) (w 0x75c18e453f8a7e 0x1d044d3842083af 0x5240a5829c8f63 0xa3414789109143))) (q (q (w 0x5c1d984729223 0x11a42fa854288e7 0x1f363e687428beb 0x1a824c0c1710e29) (w 0xddc01e49a79102 0x14e14580529377 0xb4409187cf0d21 0x14c0d48237036a)) (q (w 0x28164b3828b129a 0xc862e384ef0641 0x10b40eb834b1409 0xf41e885211376) (w 0x1a8e0ba86a29377 0xffa502c49d0ebd 0xc6400984b70b26 0x16240094a3d862e)))))) (q (q (q (q (q (w 0x5d444c8a390ef6 0xe1c51e83410696 0x75c4dd833f067a 0x6a436948998e1e) (w 0xc8c131825f048e 0xd2c35182ed147a 0xe1c4dd833d067e 0x75c01e87990a42)) (q (w 0x8342a446d39132 0x22643cc86d3147b 0xd0419f81d7007a 0x6dc123403d9376) (w 0x26ec1aa803c83af 0x98c12f8246807b 0x1b4e1a088ae848f 0x22662e888291199))) (q (q (w 0x16542fc85b304d9 0x13c40d380110346 0x1b7403e8790834f 0xbe4418426d88de) (w 0x16ce44c84f18e96 0x3c09249bb8a42 0x26ee29389ba9497 0x21ac529c47b06ed)) (q (w 0xbf43a449bb9376 0x295e17e874a94ab 0x3c417e87e50e69 0x1484293889b0c3a) (w 0x13ea078c9bb0696 0x1fd43a44a5989ae 0x1dcc2b887868feb 0x1fd252dc74b0ede)))) (q (q (q (w 0x1fd652d85ef061a 0x29542b887070edd 0x1fd430e4a5b8bd6 0x1fc1fe889e8feb) (w 0x296c51d4a5d898e 0xd2c24887f49477 0xd2c29087f494b7 0x3c607884911376)) (q (w 0x9b6237826d1045 0x262c0b7c16f148d 0xfa418447f5943a 0x235c15281ab0c12) (w 0x171427d840f0dea 0x1cfc3ac8281038a 0x1b3437d874d0ee2 0x2bc484498b8e3e))) (q (q (w 0xd64411847500be 0x294c136838b0fea 0x168c44f40af81e2 0x1e72078c07d00f6) (w 0x1a44344868305f2 0x168e523829c84db 0x1841e784750372 0x1a0a3fac3591046)) (q (w 0x27ac06286970e32 0x172427787f50866 0x149c290838b09e2 0xf4057800b0972) (w 0x10cc054826c9377 0x1bc42a28823034a 0x17e44dd85c704fe 0xf405785210b0e))))) (q (q (q (q (w 0x1d2054c38b0a4e 0x122c05381a592a6 0x2a4ddc4710dba 0x8e414e4a5f807a) (w 0x11a42e38547046e 0x259c2168a5f0202 0x2bc054858706ee 0x11bc0b784748153)) (q (w 0x1a6c37c868282df 0x32c062806312a6 0x26ee4dd8a618922 0x150c46384ef0fe9) (w 0xd64411805f08ea 0x10cc53086dc8feb 0x2a41c587f506ae 0x7b414a46dd815e))) (q (q (w 0x162c060858911e6 0x2bc29086dd0ade 0xd64030889e83db 0x26ec21946dd80f6) (w 0xe2c05486dd06ae 0x1b760f680af070e 0x7b436e853f1305 0x69403141ed815e)) (q (w 0x7b20d2c115023e 0x10542a241ed8a4e 0x16e411a823d047e 0x10563ef8682847f) (w 0x162400886dd8d3a 0x180c11f858b0182 0x8fe301823e8183 0x1fd6277820b0a91)))) (q (q (q (w 0x11dc0b9828f0161 0x14fc3fa8075023e 0x259c1c380c1047e 0x2bc0f68377085a) (w 0x8442a240a98152 0x161c48d40c189de 0x2ac03f8a3683db 0x11d44c189f71212)) (q (w 0x208c02f806108de 0xbca108ca5306b2 0x17942d4821106ae 0x2a452981ed0392) (w 0x2bc1be838b007a 0x2be1fb87908153 0xa720f6c28d1451 0x11ba0f9c29903e6))) (q (q (w 0x1d2108c5ff015e 0x81c2a2411f823e 0x167448f423f8b3a 0x14fe37c874686fb) (w 0x9962a182650a91 0xea3fac2af0481 0xbcc2f240a5814a 0x46403b8216913f)) (q (w 0x1084350491b80ba 0x1cd24fbc0111377 0x9b239ac74305f2 0x18a136c27f051a) (w 0x12e452f4a29847e 0x294e24e8742946f 0xa2013c3b1004d 0x1e1c3e640298762))))))) (q (q (q (q (q (q (w 0x25764ae87588f9b 0x28aa52fc2fd0e8d 0xbe43a64a2b92ba 0x2ae055803a94c3) (w 0x17bc52a857114bd 0x297e2e8877294ab 0x298e3af88810ea9 0x9b2532c15d0ef9)) (q (w 0x714465426d851e 0x291a534c73314cf 0x5bc50e879100fa 0x29b60b7843294d7) (w 0x187a512c5871449 0x4dc2e84a6f8326 0x103c20886ff0852 0x1d426a89f709f6))) (q (q (w 0xbc329869d00f2 0x1a84344869100ee 0x28dc0d388ae8dff 0x149c37f85110f12) (w 0x14445383590772 0xf405488230696 0x3c452e846e93ef 0x1bfc030851100a2)) (q (w 0xd2c45383590772 0x15c42f540f180a2 0x187452f87070ede 0x4410782cb05aa) (w 0x11bc4c184910962 0x1bfc28889f701e2 0x229c145834b0a4e 0x1441c3803d1046)))) (q (q (q (w 0x14841ac83b90152 0x1e43dc40f186ee 0x83410281210d3a 0x18c16587e90412) (w 0xa2c1a58357129a 0xf421980cb018a 0xe2c054805101e2 0x2534474805286ef)) (q (w 0xddc1e8842d12ce 0x2a401e828b01e2 0x3c610a82d28153 0x18a1bbc2930b91) (w 0x11bc23883c90236 0x3c614880f08717 0x4a1e4c29111c5 0xa64c1802904ca))) (q (q (w 0xfc61f883fd0b71 0x9762dc825d0a3d 0xfc6009818907e1 0xa2c288c94d0595) (w 0x1b4c05445b9840a 0x1bfe52a85ea8da7 0xfc42c8838704b9 0xcf452d85230c06)) (q (w 0x11d400b890900ba 0xcfc4c183410052 0x297a12ec0a90da6 0xe9c19ec707119a) (w 0x1b4c1a583550a42 0xcfc25983410052 0x2922014c25d0152 0x1b4c01484751306))))) (q (q (q (q (w 0xa6054833f002e 0x168a12ec54f0e91 0x135c3b943f193a2 0xcfc014846e8b47) (w 0x12d400940298152 0xd54054433f8962 0x12442f58a2a8e0f 0x1bc42f047b98972)) (q (w 0x4c38387b88de3 0x9c132856f067e 0xa4234834b0ef6 0x26c2013c0a90682) (w 0x99623589670516 0xd0644c888f0e59 0x14841d387e90679 0x9c235803d0696))) (q (q (w 0xf44383848f0296 0x1fa451d433d8052 0xcf4259861d0a42 0x11ac248803d0696) (w 0x1c1c247814b004e 0x1fa219ec02907a2 0x1bfc515461d85da 0x12441a585210c3a)) (q (w 0x4c2ca881e8c3b 0x12dc25c8601070e 0xa419e87990152 0x11ac01e861c870f) (w 0xcf43cc8707004e 0x1eba30ec3870052 0x10444c547af85da 0xd2c37f87590842)))) (q (q (q (w 0x148429387ff0922 0x187419f87af0e0e 0x11ac19e87990152 0x9c1c3803d0052) (w 0x174416d874c804f 0x2a60d48052807b 0xcf601f803b08a1 0x1d2a19fc5870ef5)) (q (w 0x8dc288438785f2 0x264a288c0530516 0x1ec230ec011134e 0x29823bdc3a70fbe) (w 0x20a43b647af85fa 0x1c1c013870e8f63 0x2417989f48f73 0x641a587ff0436))) (q (q (w 0x8e4378400986b2 0x1e644f780090f26 0x1204369812500f6 0x9c3dc8477002e) (w 0x208c01483d106b2 0x9e29080098e0e 0xa6009812108ed 0x1fa416882630431)) (q (w 0x11dc1e5894d024b 0xd6603087208437 0x259a1d6c3ad00f1 0x28e447746d39362) (w 0x15e2c580568de3 0x52c383c3cb091d 0x26c4166847712ce 0x10d2390c1230f42)))))) (q (q (q (q (q (w 0x86c3d047b9814a 0x10da10dc28b0246 0xa4c2f8481f92ce 0xb34235800a8be3) (w 0x233625b882a9047 0x1e821d6c3ad0f11 0x259c2384897912e 0x207e065881e91c7)) (q (w 0x1132474c14108ed 0x14121c0c4530702 0x116c3bc490989be 0x260e3c387408ef3) (w 0x25aa4c5c4550895 0x13842f683e702c2 0x262a4d3c5eb0a0a 0x17ac282835b0922))) (q (q (w 0x27d6251896a93df 0x1b0437787130aa6 0x27de2f685790fd6 0x1c4c37e834f0ad9) (w 0x27dc3f586c10dde 0x15b62f685790a32 0x16bc0138991145d 0x15b237ec47b13e2)) (q (w 0x1ffc181875313ae 0x203c414876f0dfa 0x269a2b6c8410e72 0x1b1437987170bd2) (w 0x1c5c41d46fd8eaa 0x1fac35d86c50de6 0xd442ac84f69077 0x6fc1a9850a9083)))) (q (q (q (w 0x1bf441d49a7800a 0x1d54420819312fa 0x17a44f78a048dfb 0x142c47882aa9077) (w 0x1cec22a88f1838a 0x124424e875f1076 0x1bf63b9873b0dfa 0x18640f486bf003d)) (q (w 0x1a9c0d7822b0462 0xc1427089f50c5a 0x8ae25184a10bd2 0x25ac35fc1ef0d4d) (w 0x15f4316866f134e 0x128424e822b0bda 0x16bc004483b8946 0x25ae23d89f11322))) (q (q (w 0x1d7c4b5883b0ea9 0x1c5c3ff86fd093a 0x1cec3b686c50de6 0x8dc037456d8ada) (w 0x1544a8877c8dfb 0x20cc00449518c16 0x15b440740098696 0x20ce33789a68adb)) (q (w 0x27ca4b5c3ab07a9 0xd428549f18f32 0x1e4c00d49f7806e 0x18a502c20d12a6) (w 0xd441d34a2b841a 0x15f446b43a78eae 0x1aec30541c38386 0x28de25084a30efa))))) (q (w 0x70c26a89f70fa2 0x134251dc97d0b4a 0x28ec045c08b010e 0x1c6c41d87569477) (w 0x13544fb87d11476 0x27d4419862c9077 0x1f4424e84a10946 0x20ce0e184d513ee)))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(3,0x76837417a0ac),(4,0xe9073036c18a062),(5,0x7f83a41bc0be),(6,8523096095),(7,0x6702b813c093),(8,0x6702b814609e),(9,0x67030c15c09e),(13,0xd60610288124056),(14,0xff075836c19e0be),(15,17716936713),(19,0x7603a41b60c5),(20,0x3781b60ce065030c1760ae),(21,47834460635158),(22,0xec07583881b60cf),(23,0x610288124007),(28,0x610288124089),(29,0x61028812e092),(30,0x7f02e80fc07d),(31,0x638308144092),(33,0x14402a013008a042),(34,17717067785),(36,11275534473),(39,0x33204c0160070020004),(40,0x7e83b01b80bb),(41,0x6602ec148094),(42,0x3e013007a03a0160070020004),(43,0xec07583881760af),(44,8389492795),(45,770079),(49,13691617436),(54,0x32a04e0170078020006),(55,94569476980901),(56,8523669583),(57,0x27013005c02c010804000c004),(58,0x61028813e092),(59,0x6102bc144092),(60,0x678308144092),(64,8523235375),(65,8523309094),(66,0x610288124005),(69,17),(70,0x6702b814e09e),(71,10805821592),(72,0x6702fc14e09e),(73,0x1dc0ec07583881760a3),(81,0x23403a019807803801b),(82,0x61028812e095),(84,0x6602ec128025),(85,0x610288136097),(86,98416895131799),(87,0x7783a81960c5),(93,0x11400e006002a012),(94,0x6a82a4140099),(96,0x1dc0ec075833814609e),(102,0xd404e026012a092),(105,0x1dc0e7071033815c09e),(111,0x22c05600f006002e012),(114,0xd7061028813e097),(115,86871620378770),(116,0x6b026012e092),(117,0x6b0278130097),(118,0x6f835812e092),(120,0xeb05f02ec14609a),(121,483350),(123,0xd505e02c8148099),(125,46731190542344),(128,0x3b81d60e206f83741b60d5),(129,0xdf05e02ec15409f),(132,0x6f035c132096),(133,0x18401600a004a022),(143,0xdb061028813e09b),(146,0x3a81780bb05902b014409a),(150,47834460561437),(153,0xeb06f03701b60c3),(158,0xba04f026c12a092),(162,0xd806a828413a094),(163,0xed06602e01640a4),(171,0x5e02ec148094),(178,0x1b00b804e0264128088),(180,14966595740),(181,0x5d0270136097),(183,0xdc06d8328174095),(191,0xfe06702b813c07e),(195,10805821596),(196,97318457409704),(197,10805805208),(199,7248076835),(200,0x12a03500b8056025),(201,8523669551),(204,26307297305),(208,0xee073838818c0a3),(210,0x7703b01d60db066030813e09b),(211,0xff07503a41cc0e3067030817c09e),(216,0x12401600a004a022),(220,94569275629730),(224,34088216289321),(225,69825900961833),(228,0x8003f41d60dc),(232,0x73838815e0a9),(233,0x74039c15e0a3),(234,95668787273890),(235,0x1d80bc05802b41540a9),(238,0x19401e00b0050020),(246,1892515),(247,7315374125),(249,0xe905e02c8152094),(250,94569275646117),(252,6107619350),(257,51683154108442),(264,0x3fc1d40de06e036c18a0be),(269,0x3a81bc0db05d82b0144093),(272,0xeb074039c1c40a6),(274,0x7d01f00ec06402d),(277,0x7f033817c0aa03f014804000c004),(281,58827831877673),(285,0xee07583881940ad),(287,0x1fe0ec075838815e0ad),(288,0xb805902a0144094),(291,0x1d80bf05e02bc15a0a4),(297,47834460569629),(302,0xea05d01f40da03a),(306,0x1be0dd06d835417c0bb),(308,0x77833814e09e),(309,0x100076034017e0af),(310,0xe606102e81660a8),(313,3020234790),(314,0x13001880b8058028),(316,0x1d80eb074034015e0a9),(318,0x5c02c80fa06b),(330,0xe606702b813c066),(359,0xdd05f02ec15409d),(366,0xee07603ac1c402b),(367,8389091357),(375,0x7e833017a0bb),(377,16980213949),(388,0x31004e01f80ec020006),(389,0x7f02fc14e09e),(392,8523309087),(393,4161142813),(394,8523235359),(398,17047216314),(399,69823015378970),(400,0x3ac1c60c204f826812c094),(414,0x1bc0d806b8308144092),(415,0xff07603ac18a0c3),(416,0xfc07502e813005e),(420,0x1d60e206d83181880c3),(422,5704884291),(425,0x14602b013808e042),(428,0x7e03741a80ad),(432,0x75839c1940aa),(433,10403119255),(443,15168135315),(446,0x1fe0ec075832815e0ad),(448,0x7483781ae096),(450,0xee076036418a0b0),(451,0x7e02e80f803f),(453,0x1bc0dc06d83141760ac),(454,0x75838818409f),(459,0x1d00d806a0318184088),(467,0xfc06b03500f804d),(470,0x1fe0dc06d833c144092),(484,0xeb05f02f01760a3),(487,0x7e033417a0ba),(498,0x7f03501980bc05b0290078020006),(504,0x1740b20520278136092),(514,0xa8014409c04c),(522,0xc205d028812407d),(524,0x31a05b029808800c004),(527,51682885648415),(542,56630687711273),(547,59930028187730),(569,0x3ac1bc0dd06d830c17e0ba),(579,0x7e03741b40d4),(581,0x6602b0136095),(594,56630956449871),(595,0x5d02b01560a7),(597,69825901322319),(607,0x7f037c1b40d6),(609,1925283),(624,60480052076579),(625,58829979541554),(632,0xfc07302e815007c),(633,68725181661234),(643,60480321019942),(644,5838675988),(647,0x77039c1bc0d706702b813c096),(648,0xcc05f02ec15a094),(649,3187055),(652,6577365011),(662,0x4a80de06301700b0056022),(666,60480320782378),(668,8523595807),(671,0xe605d01fc0cc05e),(690,0x7e83b41d609c),(691,0x14409c04c0170078020006),(692,16980484285),(694,0x1d40e9073036c15007f),(721,0x7e03a80f8063),(722,1024077),(729,0xfc07503981740a8),(732,0xcc05f02ec15e0ad),(733,0x13001e80c405c028),(734,8389484580),(748,6577340475),(750,0x1fa0ed06e82e0164099),(760,0xdb05e02ec154093),(762,0x7f83b01d60e206f83741b60bf),(770,0x7503981c6093),(771,7382818851),(772,0x312042011004800c004),(773,0x31204c0160070020004),(774,0x31a042011004800c004),(775,0x322042011004800c004),(776,0x32204c0160070020004),(777,0x33204e0170078020006),(780,3252489),(781,0xfa04e02600f405c01e00e004000c004),(782,0x6b035019c0c20570278124044),(783,0x4e02600b805801e00e004000c004),(784,0x31804c0160070020004),(785,0x32204e0170078020006),(786,0x32a04c0160070020004),(787,3186967),(788,0x30a04e0170078020006),(789,0x3b81d60e205f02ec1640a3),(790,0x31804e0170078020006),(791,3186987),(792,3219733),(793,188421),(795,3219787),(796,3252501),(798,3350805),(799,3219821),(801,3252503),(802,3186971),(803,3219739),(806,0x2a814c058028012808800c004),(807,3252517),(808,0x2600b00500250110070020004),(809,0x610288124011),(810,0xd405a01700b005602200f0070036012),(818,0x31005f02380fc05c010),(819,7315496992),(820,3219781),(821,3187015),(822,7315234848),(823,3252551),(825,3187019),(826,0xbe05e02ec16401b),(833,0xc205d028812403a),(836,0xc20540288124028),(837,0x3e01b40d404c0160070020004),(838,0x7e83b417a095),(840,0xe60610288124066),(843,0xc20510260124018),(844,0xea061028812406a),(845,0xfe061028812407e),(846,0xfc061028812407c),(847,0x31005f02880fc05c006),(848,0xd40610288124054),(849,0xea06d831417e09f),(850,0xe80630310110051),(851,59380540481577),(853,0xee07603a00a2031),(855,69822344060953),(857,0x4680b605202500e8038015),(859,69826169856062),(861,1024029),(863,56629009948713),(865,0xc2051026012405e),(867,0x6140fe06f0358078020006),(869,0x6a82e0150093),(871,0x1fe0eb05d82c815e09a),(872,0x73019809c04c01700b003c01c),(873,0x3741b60d505f02ec16409a),(874,0x6702b811c05c02200f0048020004),(876,0x75839c1c40d7),(878,0xfc06102e8144092),(880,0x1dc0ec07583881620ad),(882,7248453700),(884,0xee074039c18c0c3),(886,15772180658),(888,0x3b01d60e205e02ec1640af),(890,0xfe07302a00fc046),(892,8523595835),(894,11476992165),(895,0xea07302e80fe05e),(897,0x31a05502100cc00c004),(899,0xfc06e835019609c),(901,0xfc06702b813c07c),(903,0xfc06f036c1a80c5),(904,0xda06702b813c05a),(906,0x6702b813c097),(908,8389091353),(910,0xff073837817c0af),(912,0x3f01bc0db05f02ec164093),(922,0xe606b02e8150056),(956,14295793817),(957,0xfc06b0350174044),(958,0x31004e0170078020006),(959,0x1bc0db06502e813c092),(960,0x33813808402700f0048020004),(961,0x1c40db06783181880c3),(962,0x7383781ae0d5),(963,8523726907),(964,0xff06e036c19e0ca),(965,0xff07583701b60cf),(966,15906152546),(967,0x4c02100b004401c009004000c004),(968,0x7503381960c5),(969,0xec075836c1860aa),(970,0x30a042011004800c004),(971,6308732957),(972,0x7e83741b60ac),(973,15772475570),(974,56629009989673),(975,47832916967449),(976,0xde06e036c176093),(977,0xff077035c17609f),(978,9999917138),(979,7248601156),(980,0x7f83f41dc0de),(981,0x7f83f41bc0cf),(982,0xee07603ac1ce0ca),(983,0x7f02e807e03b),(984,0x7503980fa066),(985,0x77831c17e09e),(986,0x7e82f817609a),(987,0xee07583281760a3),(988,0x1b00d50620308144097),(989,7248601124),(990,0x6a82f0148093),(991,0x6a016c0a6005),(992,0xea06e83381960c2),(993,0x6b835418c096),(994,0x7f839c1c40a6),(995,0x67031015c0a404f),(996,0x73835c1aa096),(997,0x7f839c18c0a6),(998,0x6b02e80fe06e),(999,6912770084),(1000,843781),(1001,0xff06d835c18c096),(1002,0xdb06b831813e096),(1003,0x73835c132096),(1004,8523571262),(1005,0x8003fc1ce0be),(1006,0xeb06d835c19e09a),(1007,1024059),(1008,5839167493),(1009,0x1f80ea06702b813c044),(1010,8523538494),(1011,0xd706a8318132096),(1012,0x5f02f017609a),(1013,8523472958),(1014,0x7f037c17e0ae),(1015,16980484252),(1016,1040463),(1017,8523472928),(1018,0xb20540288130094),(1019,1245189),(1020,53881908928571),(1021,0x10007f839c1ae0cf),(1022,6912786470),(1023,15705358435),(1024,6107619360),(1025,69825901346895),(1026,0x1b60be05d82c8154093),(1027,1677885448),(1028,1884165),(1029,0xde06d8328176093),(1030,6107619354),(1031,1040478),(1032,1040471),(1033,61027056476192),(1034,0xee07583a01ce0c6),(1035,1040494),(1036,0x7501f40da005),(1037,8523538491),(1038,0x6f035c1a2096),(1039,0xdb06a831015809d),(1040,0x8003f41aa0bc),(1041,0x7f83a41ba0db05f02f01760b2),(1042,0x3f81a80cc03e0170078020006),(1043,0xde06b831817e09f),(1044,1024107),(1045,0x8003fc1bc0cf),(1046,0x30804c0160070020004),(1047,6107603012),(1048,0x1f80e605d02a00f803e),(1049,0x1fc0ce05f02a80b0052010),(1050,0x6f035c1aa0cf),(1051,1677901832),(1052,0x6f035c18c017),(1053,0x1f80d403f819c0be029),(1054,0x7f03bc17e09e),(1055,393247),(1056,68726054101069),(1057,0x1b60cc05d82c815409d),(1058,3020202016),(1059,60480052543529),(1060,0x1dc0e8073815c07c019),(1061,0x7f83f41bc0be),(1062,4161118245),(1063,0x6d03301960c7),(1064,8523137046),(1065,0x10007e83ac1ba0db),(1066,8389484604),(1067,0xea07303081640a2),(1068,8389484603),(1069,0x55029813005802200e004000c004),(1070,7181344845),(1071,47832715640857),(1072,0xbf05d02b01560a2),(1073,0x6e0354128045),(1074,7248633892),(1075,0x6140ae053011004800c004),(1076,0x7f83f41ce0de),(1077,0x7f83f41d80dc),(1078,4161241113),(1079,69823015378969),(1080,0x3b81d80eb06502fc1740ac),(1081,0x7f83f41d80bc),(1082,0x3a81bc0db067033018409a),(1083,53881908928562),(1084,5839167508),(1085,15772475579),(1086,0x8003fc1d80eb06502e815809c),(1087,0x6702b813808403b019004000c004),(1088,5839167556),(1089,0xce05d02b813c03a),(1090,0x8003fc1760af),(1091,0x1ac0d405d02600bc03a),(1092,51682885672982),(1093,0x7603ac1c40db06182e81580a2),(1094,8523235366),(1095,770073),(1096,1548413),(1097,0xdf05e02ec16409f),(1098,6107619398),(1099,0x1b80db05d82b813c093),(1100,15704998013),(1101,0x7483781ae0c5),(1102,0x1fe0de05e02ec1640af),(1103,0x7e83b01b80cc),(1104,0x6e82c814809d),(1105,15168004259),(1106,0x7e82f81760aa),(1107,0xdc06d8328176093),(1108,0x6e82e8136097),(1109,0x7f83ac1bc0be),(1110,1941629),(1111,1851579),(1112,0x3a81bc0db0670330176093),(1113,6107619353),(1114,655385),(1115,0x3fc1bc0db06b832818c0ba),(1116,0x6702b813808403e019004000c004),(1117,1851539),(1118,3959832614),(1119,0x1dc0e807383881520a3),(1120,1040475),(1121,0x6e03381880be04f),(1122,0x10007f83ac1ce0de),(1123,0xba059827813809b),(1124,0x7f83bc1bc0db06b833c18c0ba),(1125,483366),(1126,0x8003fc1b60cf),(1127,0x1a80b80590290130092),(1128,0x7e83741aa0ac),(1129,8389378077),(1130,0xff07383881520a6),(1131,7382818854),(1132,0xda06a015c0a8053),(1133,0x1d60e206783181880c3),(1134,0xd80630310110051),(1135,0xff077036c1ae0be),(1136,0x6f03601ae0c3),(1137,0xde06d835415809a),(1138,8523726939),(1139,0xff075839c1bc0be),(1140,0xde06e836c19409d),(1141,0x7502f81780bb05902b81580a2),(1142,0x1700a9050026412c094),(1143,0x1d60be05e02ec1640af),(1144,0x3781b00d7033818807c029),(1145,0x19c0ae0540278124028),(1146,0x1dc0e8073831815e0a9),(1147,1040415),(1148,6107602964),(1149,0x3b41d40bc05d82c814409a),(1150,0x1fa0eb05f02ec1640ad),(1151,15906726044),(1152,0xde06b831813c092),(1153,0x1b00b80548280132094),(1154,0x3ac1bc0dc06d82b813c093),(1155,0xea05702ac1520a5),(1156,60480052314179),(1157,0xfe07501f80fa06d),(1158,0xe606f835818e0c2),(1159,0x6f8358130097),(1160,0x6c035c1840b3),(1161,0x77039c1c40c6),(1162,0x1fa0ee075838815409c),(1163,0xee075838819409c),(1164,0x1dc0eb07102ec14609c),(1165,0x36c1840ba055828813a09b),(1166,68723637968944),(1167,0x1dc0ec075832815e0ad),(1168,4161232934),(1169,0x7f03681ac05f),(1170,0xd605d017c0b603a),(1171,6912884786),(1172,0x7303500c6054),(1173,5704925261),(1174,0xde05602700f806401e00c0048020006),(1175,58830784667689),(1176,0x11a01d0084036017),(1177,770065),(1178,5704925251),(1179,8523309078),(1180,1712222),(1181,0x19c09c04c02100a403c01c009004000c004),(1182,53882177216562),(1183,0xbc04e02600b0020004),(1184,0xbf05602ac14409b),(1185,0x30a055029808800c004),(1186,0x7583a01ce0c6),(1187,69826169520175),(1188,0x75037c1960c5),(1189,0x10007e83ac17809c),(1190,13691756731),(1191,770077),(1192,0x1f009c04c01f00e805c02c00e004000c004),(1193,0xee07603ac15a0a3),(1194,0x7503580c6056),(1195,0xaa04e01700b003c01c00a004000c004),(1196,45084607799346),(1197,61026049794084),(1198,0xfe06b03500fc053),(1199,0xed05e02c815a094),(1200,0x15409c02e016008803c01c009004000c004),(1201,0x312055029808800c004),(1202,0xd706a8310132094),(1203,0x6e836c1aa0ac),(1204,0x77039c1c40d7),(1205,0x3b01d60dc06d834019a0c4),(1206,0x23604c0160070020004),(1207,51682885197843),(1208,0xfd07703ac1940aa),(1209,0x6200be05701f80b8020006),(1210,0x11a02d0070036017),(1211,0x3741b00b804e8264128088),(1212,0x1fe0e8073838817e09e),(1213,8389091373),(1214,68726389317673),(1215,0x1bc0da06b83540cc05a),(1216,0x6702fc15c097),(1217,0xd405d01fc0dc054),(1218,0x5e02d814807601d),(1219,51682885673030),(1220,0xd8067026010805201c009004000c004),(1221,0x6f035c1aa0c6),(1222,0xdc06b8354132094),(1223,0x22c05600f006002e015),(1224,0x6e035c1aa0c4),(1225,0xd606702b813c056),(1226,4161142809),(1227,0x14409c04c0160070020004),(1228,58830784970802),(1229,5839142919),(1230,15503843494),(1231,0x3381540a604e0138078020004),(1232,0x6e035c1aa0cd),(1233,3355828246),(1234,0x7f83f41b80bb),(1235,0x5180ce06202b0138052023),(1236,0xfd06d03301760b20518270136092),(1237,0x6703100bc052024),(1238,0x5f026011c07e02e0160070020004),(1239,68722698199065),(1240,0xbe05d82c815a09a),(1241,0x1ba0bc05d82c815409d),(1242,47834259382294),(1243,1024045),(1244,0x7e82ec148094),(1245,0x1a80c205102480a4044),(1246,0x1fc0e605401f807c032),(1247,51682885672985),(1248,0x5502280b004401c009004000c004),(1249,0x6782fc17409e),(1250,0x10007f83ac1ce0be),(1251,0xfd07703ac1c40ca),(1252,0x185031804800c004),(1253,0xa8017c098020),(1254,22549200921),(1255,0xff075839c18c0a6),(1256,0xbd05d0278136092),(1257,0x1aa0a004c8258128088),(1258,0xce0570278130018),(1259,8523161635),(1260,0xe907382b814e0a2),(1261,0xfc05d01f0064026),(1262,0x7e83a41b80bb),(1263,53881573171235),(1264,0xee073835c1aa099),(1265,0x2de04e0170078020006),(1266,0xd505e02c81500a4),(1267,0x6d02fc1780bb05902a8138092),(1268,17181941980),(1269,0x6e03601aa099),(1270,0x8003f41d80d5),(1271,0x1ae0d503f81b80ce062),(1272,0x1fa0eb06f036c1760ac),(1273,0x1d60de06e036c1760ac),(1274,0xfe05f02a813805c02c011004000c004),(1275,6913015815),(1276,0x6e0354188093),(1277,0xc4014409c04c),(1278,0x1fa0dc05d82e0164099),(1279,0x1fc0c205e029012807e),(1280,0x73838c12e092),(1281,0x1ce0d706382b814409e),(1282,0xee07603ac1b60d605d82b4124056),(1283,0x1dc0e7071035c1860a6),(1284,0x3b81ce0d7053028812e092),(1285,0x7f83f417c0af),(1286,0x30a03a00f0070036012),(1287,0x3981b60ce05d82b8136066),(1288,17114833109),(1289,0xde06b8318132093),(1290,0x6b8354188099),(1291,0x1fa0d706a82e0152099),(1292,0x6e035c1aa099),(1293,0x7182e0148094),(1294,0xea06e036c18a09a),(1295,17181941933),(1296,0x6b033818805e029),(1297,0x1dc0eb071036c1760aa),(1298,0x1fe0eb071036c15809c),(1299,0x1dc0eb071037419a0ca),(1300,0x3fc1d80eb071033015e09c),(1301,0xeb06602ec15609c),(1302,0x3501780b20548290138092),(1303,0xe606b01fc0cc05f),(1304,0xfe07e03580f805f),(1305,0xea07303500c6054),(1306,0xe906e035418a094),(1307,0x7f03e817c09802e016004000c004),(1308,0xec075838817e0af),(1310,0x1d80eb07103281760ad),(1311,0xff06702fc1760a3),(1312,0x7703b01d60dc06d832817e0bb),(1313,0x3a81bc0dc06d83141760a2),(1314,0xbc05902a4132094),(1315,0x5d0278136095),(1317,0x19c0ba057027813809b),(1318,0x1f80ea07301fc0f806f),(1319,0x4001dc0ec06802b81580a8),(1320,0x1d80eb06502fc1740af),(1321,0xd605d01fc0be03a),(1323,0xfc05d01fc0f803f),(1324,7181205540),(1328,0x7f02e80fc03f),(1329,0xea06b03500d4044),(1330,0x62009c03f017005c020006),(1331,6912696361),(1332,0xd4054019c0a803b),(1333,0x1d40dc06d8314174095),(1334,0x1b80db06c03541940ba),(1335,0xfe067027013005801e00e004000c004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2422393,get4 yy_s2422393 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2422393 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13421a4c4ed0691 0x19e409a8a3b880a 0x64c2ad8a36826b 0x1c0439e85a50b9a) (w 0x20ec524c6ad0db6 0x18a409a86d09077 0x216a09ac6ef0e26 0x13d42148421026e)) (q (w 0x9540f146d18356 0x78e4ad85ed049e 0x15642ad81350da2 0x173425084a30ba2) (w 0x1b0439c87530ede 0x4d641d87130dde 0x27dc3e8822b03dd 0x22c41986a709aa))) (q (q (w 0x17a40ed832c8457 0x10c19985050a16 0x182c3d387bb0306 0x18fc33487d10aba) (w 0x13544fb84a10efa 0x1e9a021c4a30386 0x61433384d10782 0x1c9422c88f083b7)) (q (w 0x1d3c26a849103b6 0xc0c35f8043093a 0x8ac38485cb0a52 0x196413a83128457) (w 0x15f43be86290c16 0x48447942558bda 0xa4401686f105a2 0x1e4c2f8868909de)))) (q (q (q (w 0x157c4f8820d05da 0x76c05d89568c7f 0x9544fa804b0002 0x128c250877d0c62) (w 0x21340f784f884ab 0x1e1c2be84d504aa 0x1ccc31f87310606 0x8ac35686db0e02)) (q (w 0x24ac305422b8922 0x7c30a86171286 0xc4c4ca81ab03ce 0x17b4138895b04ae) (w 0xb420f3c4a3104a 0xa4401686f1141e 0x1e4c2f8869109de 0x157c4f8820d05da))) (q (q (w 0x20940d7895a84ab 0x14a4181878703ce 0x128c36086ef0e26 0x1ce43a982550e8e) (w 0x15b424881350456 0x6be3c986a0826b 0xb34165811b1455 0x8ae4a6828b03cf)) (q (w 0xf5212ac5b10721 0xb42189c3ab0812 0xf6c282463188da 0x19a600788f28c7f) (w 0x151a09ac135101d 0x18c64b3820d0c62 0x27cc4c8849d1409 0x253414586310f42))))) (q (q (q (q (w 0x4d42f6856f0922 0x28c2356c0270ada 0x28da368c4911316 0x1b444be87018b4a) (w 0x1ab42f4850506b6 0x13544fb87d1026a 0xbdc0f346d18386 0x224196894d0516)) (q (w 0x1b462b686d1010e 0x1c0439681db0085 0x70c26a89f70fa2 0x10dc0d2813c8087) (w 0x4f6238813313f2 0x21e04380890659 0x107429487790085 0x1f32021c6bf010e))) (q (q (w 0x1b4402185e913de 0x9c26a856d026a 0x2421b40439492 0x259c471848b09aa) (w 0x4d424880430ac6 0x11e41ea40438ada 0x15841d5840906ae 0x22418186ac8113)) (q (w 0x1d1a0e1c56d026a 0x1dbc0e1841d8fbe 0x15b409a80890086 0x122c44d84308387) (w 0x70c2b1896711c6 0x12440218a2f08aa 0x10e2b681350112 0x8ac37c888f0e45)))) (q (q (q (w 0x9c3bc85ef05ee 0x15b409a80890086 0x207c0658a348087 0x158c47f81c392ce) (w 0x15b409a80430863 0x11ec2af889e8087 0x15b409a80890086 0x4d64b389f28087)) (q (w 0x1df4202817d0999 0x133620284c88917 0x18aa2b6c2930e41 0x122a315c4ef0522) (w 0x132430583db0cf6 0x75a356c94f07b7 0x75e173827b041a 0x1afe145884300c5))) (q (q (w 0x18c4a68149053d 0xb402b80288da3 0x152202bc4ed0766 0x55a380c6bf0756) (w 0x29c14e41578352 0xecc11d4713851e 0x162c060472189da 0x64276888a8e73)) (q (w 0xb439c80108f9b 0x158c0eb473989de 0x28f42e382d083af 0x177a176c2ed041a) (w 0x227c1d583d50b62 0xdda40fc55f004e 0x149c02143778c0a 0x23fc2c5891e8087)))))) (q (q (q (q (q (w 0x4fc50e84368c0b 0x7242ef87ef0d1a 0xb2a2efc47b1042 0x98c166468d840a) (w 0x254c2f8869a9067 0xb4241dc20d00ae 0x84c2f848438522 0x216e39c817f0d36)) (q (w 0x2c423b81490e0d 0xb440b882150d36 0x1c1e090828b0fd2 0x17c416882910d35) (w 0x48438388e3041a 0x1a6c1d8880a8e0f 0x15c383873910b6 0x5240ab84f880af))) (q (q (w 0x15e02b854d11fe 0x55e3bb890b0b99 0x55c3ef80570e99 0x23fc39c40578eee) (w 0xf24168816d0236 0x4cc34d82150522 0x10c0ab469b8f42 0x1dc426a80570d36)) (q (w 0xbec08940578086 0x1dda0abc2bb057e 0x15e02b8043007a 0x10c02b88910eed) (w 0x20ec2d485e080af 0xafe2af869b0f32 0x19ac4a189a70e7d 0xf7420286790a4e)))) (q (q (q (w 0x4dc0c1842309a2 0x1c7c02a894f025a 0x1a6e26a86fb0d9a 0x15cc28283e70d59) (w 0x19ec0b0848a8d5b 0x20b430589510c52 0x2cc17b85108917 0x122c0c181390656)) (q (w 0x149c39f8a210d5a 0xac437d86cd0e3e 0x1a6c26a810d043a 0xac43ac821d10ba) (w 0x26f2245c0430ee2 0x2cc21185c30a4e 0xb4417b823700a6 0x172c145848b0fd2))) (q (q (w 0x11fc3cc80430eb2 0x122e021877508f6 0x2772288c5af0bc9 0x15c02182bf0916) (w 0xbee17d8566857f 0x1dc42938a670e7d 0x5f451d45678e9a 0x20b430586290cf6)) (q (w 0x134417d832a8d37 0x1ab434d818305b2 0x1c7c293873f1442 0x159a17dc6fb0d9a) (w 0x14442f145678086 0xafe15f85668a23 0xbca356c05705d6 0x8cc17d470788fe))))) (q (q (q (q (w 0x1d3426a85270e7e 0x1c1c1dc881f0eea 0xbcc02187710d5a 0x1c0202bc2bf00ae) (w 0x66e0dc819d0336 0x18fa119c45b13d5 0x182c33d840507be 0x1d64420894f0992)) (q (w 0x124426a86cd0e3e 0x223c3bc872e857f 0x1354004897d057e 0x1ddc02b84910ee2) (w 0x2ea021c0430e7e 0x149c02142bf8822 0x122c2b582ec8087 0x27743cc846908d6))) (q (q (w 0x159c021805705d6 0x1c8c3ef872c8087 0xbb6470891080af 0xaa211dc23b0269) (w 0xbee222835d0f02 0x7221efc1b700c5 0x48c03c448b90a6 0x15ae10685f08acf)) (q (w 0x116419e80e10701 0x250423b433d8966 0x1f1c49f45f18be6 0x18fe49987d112fa) (w 0x12e416a85d10e15 0x17c400e800b1046 0x13bc1d585470426 0x161c4508a25091e)))) (q (q (q (w 0xd640cd828b0086 0x221452746ad8a4e 0xd642c3848f0812 0x1ab4380c28b1142) (w 0x10c29383590336 0x85c05f80768d5b 0xeac0dc8547053a 0x123c17a85c709de)) (q (w 0xd643e68587144a 0x13bc0dc88a08e0f 0x9b414e471f8b8e 0x52c38f854500de) (w 0x1f342c387070292 0x149c02186ad06b2 0xe4622e839084db 0x17c400588df121a))) (q (q (w 0x13bc27683ab0a8e 0x10c2c38a25091e 0x149c0248359004e 0xabc36845f18b62) (w 0x66c38085f100be 0x66e29383590086 0x123c2f883ab10f9 0xa7a2f8c3590086)) (q (w 0x1c7c2a2806f055e 0x66c2f881490296 0x10c2c3852704da 0x38401d414b86b2) (w 0x9b644789d48337 0x3c350429f8922 0x17c618c8a3f0026 0x52c245c6010915))))))) (q (q (q (q (q (q (w 0x127c49d414b8086 0x94c31f828507d6 0x1e74423834f0816 0xcf4420861d1326) (w 0x1dc34482f709a6 0xbc042865300ea 0x1e4c1d6869d0d22 0xb9c2b581e71446)) (q (w 0x161c0308953041a 0x10c245828b0296 0x254c106856b035e 0x161c1898063129a) (w 0x6be0a580270086 0x25ac52085b10bf1 0x9c2c380630756 0x1a26157829883cf))) (q (q (w 0xb9c2b581af019a 0x52c02181e703ae 0x1c0c45c40cd8516 0xd3c4db87c70c42) (w 0x6c30e840b06a2 0xec01f84d50fa6 0x1a4401780850ca6 0xec41d9869d0d42)) (q (w 0xc645208215112e 0x8ac35f86cf05ee 0x17c095805d0236 0x122c2c3828b019a) (w 0x1cc2066c14b0086 0x1f7c129869b1356 0x10743e38841010e 0x6be205899b0fc2)))) (q (q (q (w 0x1f7c12989890e61 0x21041a784f5010e 0x20c43bd841d035e 0x6be205899b0fc2) (w 0x21040f3c933127d 0x2c20e84910f8e 0x102c0d784f105ee 0x1b7404a87350fc2)) (q (w 0x122c26984ed067a 0x12e4238461d8086 0xecc36e8713001e 0x8fc11c82370d5b) (w 0x1b4601685450a86 0x874066848b0c3a 0x52c189806312a6 0xc4e0218587004e))) (q (q (w 0x18763a98a690e81 0x1b72189c0cd0626 0xab42768a1b017e 0x8fc11c86ac8e03) (w 0x1c0401685450a86 0x122c2c38953036e 0xeac0b78a448473 0x289403182f50b8e)) (q (w 0x10c24583130472 0xe4211cc0cd0296 0x17e446f890d0b62 0x1d4a11fc0430016) (w 0x221c39a81af14d2 0x29c23884910966 0x1b7404a82af0482 0x171c276823f05ee))))) (q (q (q (q (w 0x3340a5802709a6 0x161c4a9821d0916 0x1b4204ac0490086 0x29e2c389530916) (w 0x52c05385270129 0x2560218239019a 0xeac4b585b110f9 0x9c021809500c6)) (q (w 0x10f204ac0cd0296 0x110c3a987330b86 0x124406787351112 0x1b7409f84710162) (w 0x10c063833d053a 0x1fd2053c05d0372 0x149c05386dd0186 0x10c24585c709de))) (q (q (w 0x25402e87cd0296 0x1f7c3a140a7819a 0x4fc444861c827f 0x12cc05880cf09e2) (w 0x1dc238828f0922 0x31c02e82171236 0x12e40d28470835f 0x52c24581af0e72)) (q (w 0x151406687cd00be 0x1740218587014e 0x218411f414b812a 0x233a0d7c04900ba) (w 0x6bc00a828d055e 0x1f34013806f0296 0x1514066809500ba 0x2560218587014e)))) (q (q (q (w 0x252053c13f0ec1 0x31c15740958a4e 0x1afc0378147053a 0x158c47f828b05d2) (w 0x1734278406f8ac2 0x12cc2fb40cd8916 0x153403780cc827f 0x1be2938043012a)) (q (w 0x36404ac1c50555 0x2644348801b0d2e 0xc643c983ad11e6 0x15ac31882f7062e) (w 0xa2c115894d041a 0x1b2a066c9530ef2 0x17cc23986dd055e 0x1b720a3c7790086))) (q (q (w 0x11a4276837d001e 0x2c25c81010297 0x9c2458147003a 0x406021858712a6) (w 0x5bc24883b30d85 0x161c21b89f9027a 0x52a09ec7790112 0x17dc46685f50972)) (q (w 0x33409e81010bf2 0x9c044858712a6 0x336021848b00de 0x334080c1c300c5) (w 0x10c4293806f0112 0x161c2fb406f80de 0x4f65238436819b 0x51e00780130db9)))))) (q (q (q (q (q (w 0x52e18b862b00ed 0x22640d7c52709e1 0x70e03780430c02 0x1caa10bc5090e55) (w 0x1bc44c422b911e 0x4c43a41af835e 0x287c3cc42399496 0x21ac2b48510847f)) (q (w 0x2c2ca898085eb 0x2e09f8381119a 0x70c0d7823f05e9 0x85c3af41af8086) (w 0x1d84284872c8387 0xbd60e582a4842f 0xa8e28582a30b89 0xc4e3d180e70701))) (q (q (w 0x90414d81b512cd 0x9f410b429b886e 0xc4c14d80b30386 0x18043bc82af0d96) (w 0x149c2d485af004e 0xd6410d43138516 0x240400a821b8f42 0xe0418b871506d2)) (q (w 0x26b219ec7a311be 0x10fc15586bb05fe 0x25f40e2863f0a16 0x1cec3af88410816) (w 0x1dcc38b86c50eaa 0x253a1c8c7ff0eda 0x1c0c36a8621093e 0xd7443b85190506)))) (q (q (q (w 0x28840e2850b04e6 0x1d5c3b083a70e7a 0x1b2437b871b0ede 0x10c29386011052) (w 0x149c189833d0722 0x16a40d7806f0ffe 0x1b4a139c0430c02 0x16e4080431388d6)) (q (w 0xd1c009831307aa 0x9c2d885c9034e 0x17cc25c84b70b5e 0x18fa080c28b0086) (w 0x1cec3af88410816 0x1ffc3b687730eaa 0x182c5328950834f 0x222451087c7125e))) (q (q (w 0xe9c39e894f0816 0x1bdc3b787570ec2 0x149c0d388290d92 0x124425981011266) (w 0x1ffc021860104e6 0x4060d782b100de 0x26ba005c4b30015 0x19ec314860b04e2)) (q (w 0x76c26884050cf2 0x127c24d818512fa 0x1de439d822b0e56 0x1d7c3b980090a4e) (w 0x1db438b86f30d8a 0x177c005806f0ffe 0x85a0d3c0430202 0xabc14d827d0166))))) (q (q (q (q (w 0x1ffc29380090ef2 0x6bc145800b00de 0x69c02181010bbe 0x69e11f89a48013) (w 0x2c0d7806f0722 0x149c00480430202 0x8fe41487608457 0x17f417b825312a1)) (q (w 0x24bc42387c70ade 0x1cf41d3840b1442 0x1bdc38d876f0eae 0xac4414823f0d92) (w 0x1ffc0d380430016 0x10c08081af00de 0x69e11585270012 0x24bc3e380dd0c3d))) (q (q (w 0x102c444894f1442 0x1dbc3ab873d074e 0x24cc11f86c90dee 0x287c3cc89dc84e7) (w 0x1244414827284fb 0x1ffc293822b034e 0x9f4004800b00de 0x2602181af0202)) (q (w 0x16415d854d05b9 0x23fc016400b85b6 0x10e30080cc805b 0x98c4b884690391) (w 0x3361d8823a80df 0xec401688e90f15 0x40618b8a0a805b 0x11da09ec13d08e1)))) (q (q (q (w 0x4ec52541a78796 0x15b403a413b82c6 0x1fe43b041638632 0x289a0d7c74b0eae) (w 0xa0443f422b8756 0x9ce1fd88c88477 0xcac12581510ca9 0x25b44ba41518652)) (q (w 0x9f603e89c28497 0x11da14dc1850e55 0x1d6216ec46f1152 0x39a189c7550ae2) (w 0x294120433d802e 0xe462b485e2868f 0x9fc2e187a50531 0xeb6140885e874f))) (q (q (w 0x10c60a68167011d 0x219a21ec27d0bfd 0x19140894569882e 0x15ae1ad86a48227) (w 0x141e2ba81cd0a0d 0xcec220849b0749 0xe9624f805a8677 0x1eba003c245000d)) (q (w 0x13bc48c456d8562 0x11ce23981328aeb 0x18120a5c59d0295 0x14844bc45a980ba) (w 0x17d625988b68b73 0x29aa2fec4dd1441 0x12dc0164605885a 0x187614588fa805b)))))))) (q (q (q (q (q (q (q (w 0x143a315c28b13f9 0x13ac0d0450f8e2a 0x49614581248343 0x4a2318c0230c99) (w 0x21c4a8463f9352 0x28e41e6884e8c9b 0x147c06982630a96 0x1fec2fb84bd0122)) (q (w 0x165c09f84e7138a 0x4fe206846681a7 0xc82131c2ad142d 0x5431f432189da) (w 0x79e01081e68c7f 0x3c00980110d41 0x1be0378a0a8cab 0x1a460c281830175))) (q (q (w 0x287c3cc839110d5 0x1edc03c43918c02 0x1a5e1d885890dda 0x152a2f8c3170be1) (w 0x84c0a584ed0766 0xecc014414b8b3a 0xa603d84b902c6 0x1b3a078c12101e2)) (q (w 0x52e0a582930246 0x132a2a5c31901e1 0xd7448441818302 0x8664d882188d4b) (w 0x3c2356c9e30b01 0x3c60a58011147e 0x264a35fc2850c19 0x1bf2014c0f10052)))) (q (q (q (w 0xd8c23b40f1920e 0x1b0e225844d0686 0x1b2e23b87c108e1 0x1134361836906c6) (w 0x19fc20246c38896 0x1b4e41982d08da3 0x114a20ec41d0edd 0x187a36ec03f0076)) (q (w 0x187e36286f30e2e 0x2012189c3130ea5 0xfcc1c746f38526 0x146c13485148e03) (w 0x13a427586dc84d3 0x4c00886dc8a37 0xdc61b887828e0f 0x1c4e074818b02ed))) (q (q (w 0x9a404887b30a2d 0x69e0d388b08123 0x1e82104c20905a1 0x15120d3c123034e) (w 0xb4a38fc20d0ac6 0xff428a42198432 0xc5c38e43f987f2 0x1dc1b386e88e67)) (q (w 0xa2c10c45a18b42 0x1dee090831900f6 0x1da3c1c3b30efd 0x220a1a4c34913f2) (w 0x50c0a2479985f2 0x4c01c4145830e 0x13b42b347a5801e 0x166c1d880cd08ee))))) (q (q (q (q (w 0x12e400940cd896e 0x6143914567896e 0x1e8421580b08f5f 0xa4c091816301d6) (w 0x8dc1684163802e 0x1e86145805305ce 0x5aa3d9c1830655 0xb741db86cb00be)) (q (w 0x1c2c414869880bf 0xdc4009416b8026 0x18042ef42dd89d2 0xede1d6876086e3) (w 0x90e12182450f79 0x441078a3f0595 0x8d42db420f8522 0x170c15e42458a8e))) (q (q (w 0xec43db80cc8bbf 0x23fc0d240cd8b36 0x11bc23883ab022a 0x20a40e141158266) (w 0xf0426441c3842e 0x1f061a1890c8783 0x2752107c94d041d 0x26c2284c9930a12)) (q (w 0x58a3e6c3190242 0x58e22a845b002a 0x1b2a3e8c3170d19 0x7523fdc3f30686) (w 0x4842844805808e 0x1f41d8877e8a13 0x3342a5800e9017 0x207e003895e819b)))) (q (q (q (w 0x1da1dbc3b70e95 0x6cc15748238986 0x2cc0e148318532 0x1de425983711067) (w 0xc5c132483b886e 0xdc441d834104cb 0x1c2a41dc7790922 0x12dc25c83711052)) (q (w 0x20ec2b380110d32 0xfc241dc4b9096e 0x287411989d11062 0x1dc1078605051a) (w 0x12dc25c835706aa 0xe244e9834087e3 0x9c2db816901da 0x11f44b38277103e))) (q (q (w 0xa34107860507e2 0x12441b8859500ee 0xd5425c84b70966 0xd2c3f1883b06ae) (w 0x12e425b83711076 0x3b648780b0804f 0x27e4062877908d6 0x5a601384b3051e)) (q (w 0x7da1f8c5210011 0x24e42db446b808e 0x8cc4b38277103e 0x3c2ca849107e2) (w 0x31414784b70972 0x90c1c24605804e 0x29b408c806304ee 0x90e1ab8a1d114e)))))) (q (q (q (q (q (w 0x12441b886050681 0x16544a4824304ca 0x12dc25c800f02d2 0x22641db4027804e) (w 0x1154361416980ae 0x11dc20387008487 0xdc40b181a70246 0x9963fd847682c7)) (q (w 0x264411983710385 0xa720e1c4370166 0xe2c4a681b51066 0xdc41ab828b1486) (w 0x11bc0e18791106a 0x8421a0c233004e 0x1f403f83410636 0x9c23781c30f22))) (q (q (w 0x5ae107816a8387 0x16dc2a685cd042d 0x10ac1cc804904f6 0x8f42db40498166) (w 0x101c0248053103e 0xa2c4a687d102d6 0x58c121816b0b26 0xa2c4a687cd0fa2)) (q (w 0x259c01383f106e2 0x1263bc81c308f2 0x9c0b1c24302d1 0x1261b880490ef2) (w 0xabc01c803b13a5 0x6dc0da8123030e 0x14c3d087cd0532 0x16da01dc28b129a)))) (q (q (q (w 0x274c40f82770712 0x11f40c388c70472 0x1b2c216847912ce 0x17fa0b4c35500be) (w 0xec1f881690d46 0x11e40248355085a 0x9c0e1847d12ce 0xd54216803b087a)) (q (w 0x11f44b384790092 0x16ca0b4c0270386 0x164c23b813b017a 0x5a42c680af0b2a) (w 0xd54216803b06e2 0x11f44b384790092 0xdc40b180270386 0x1241aa842d0076))) (q (q (w 0x70c23e896708f2 0x23fc5144027804e 0x259c23485a88093 0x5bc2d087c08277) (w 0x12cc21b89f90692 0xe120b1c4c30296 0x5a647f806304ee 0x10cc0b4811901d9)) (q (w 0xd5403b828f018a 0x2242c384c302c6 0x8cc259802707e2 0x412076c0270276) (w 0x2754064845b028a 0x1c5400887a5111e 0x12e425b849101da 0x239c273809081db))))) (q (q (q (q (w 0x208a048c07b00fe 0x4f421981690232 0x2240998471148e 0x9c2c3814b00f6) (w 0xde43dc410581da 0x4ee22a844b089a 0x13ec0d488910f79 0x1de405e834b09e2)) (q (w 0x4ec06280b101d6 0x171c23685b700ee 0x16a413b873909a6 0x23fc0c380490e42) (w 0x244082847d12ce 0x161c1b8807b0296 0x3b41f880270112 0x1424059803a8093))) (q (q (w 0x11c404481350236 0x4cc38a803f0fa6 0x124482878b0022 0x9c0768587022a) (w 0x441b881470466 0x161c08a80490f16 0x91205ec02701da 0xe52075c4070762)) (q (w 0x1e9401f842d0856 0xdc42a580cd0076 0x254c39080490112 0x259c23e88ff01d6) (w 0x9c2c383f1017a 0x1c2c3ef88828077 0x23fc075804906e2 0xfc405e896708fa)))) (q (q (q (w 0xee01d80270b0e 0x31405881710bfd 0xec03a81a5051e 0x254c39080ed0112) (w 0x9c2c3847d11fe 0x23d2013c0bd12ce 0x135c2ec403b8a4a 0x2260d684f88093)) (q (w 0x2f63aa88550ead 0x16dc00383cd114d 0x1fa412d894d0812 0x165418b81230de6) (w 0x1d5c16d80bc819b 0x21643b040eb8e82 0x3b64c3875f0e86 0x244c2698899035d))) (q (q (w 0x29a076c0ed06b6 0x16540764105930e 0x74c2d080cd01d6 0x12cc248839107e2) (w 0x20a43ab40cd804e 0xd743ca40eb8eaa 0x182c2a9808881db 0x36c06e877d0daa)) (q (w 0x1dbc4a7885d06be 0x2263ff82490ee6 0x253c42089b707b5 0x22244cd89330112) (w 0x1ffc12487e1130e 0x33424880eb0816 0x1d7a044c0270202 0x12cc04480dd847e))))))) (q (q (q (q (q (q (w 0x7fc0ab40898202 0x19142e184170ad2 0xa2414380ec8203 0x20b408085c50882) (w 0x234c02c85570aaa 0x1d4c3a0875705b6 0x1c2437187551466 0xe9430d40ed8d6a)) (q (w 0x220442a83c1129e 0xdc12484dd035e 0x1dca080c35f0fc2 0x24cc08087490fbe) (w 0xe440768105083a 0x9c044849108be 0x29a066c0cd0966 0x12cc04480cd0722))) (q (q (w 0x1674300806e8113 0x151413087c480df 0x1d0416d85d50a9a 0x16740a580270eae) (w 0x244a066c06f09ce 0x332076c4e70b3a 0x52c2598491020a 0x224076835b00de)) (q (w 0x1be0378088819b 0x24840ca896f02a1 0x1aec11282bb057a 0x1d0416d82f90502) (w 0x1b42076c74f0eae 0xe9426486130782 0x1d1c082835f1102 0x8ea080c6df0e0a)))) (q (q (q (w 0xd7c1ae87e11266 0x40420e8105006e 0x14a407680a70492 0x406306868e81db) (w 0x334037845f01d9 0x124425980890296 0x2343e5406f804e 0x159c007803f0113)) (q (w 0x1bc25b84b90022 0xd2c49c8392819b 0xe4004840b0842 0x1954008800f007e) (w 0x264c24880cd004e 0x12dc03785670966 0xd0c3bf40398972 0x1be00b84e90a3e))) (q (q (w 0xae2066c2d70c15 0x41616b8329043e 0x1ea208ac6a50475 0xd3c19d41338b2a) (w 0x4ce01c8132826b 0x36c28581350f01 0x127c26a840b087e 0x2f4273800a826b)) (q (w 0x1d5c3a082db0502 0x22642d181ae8017 0x4ee27387c4817b 0x1ccc05e871d04ce) (w 0x9c099843b0072 0x51624f841e827b 0x13e20a3c7b10edd 0x20b4118814b845a))))) (q (q (q (q (w 0x17fa096c7e1025a 0x55e18b80390b2a 0x58e3ab87df0e81 0x5a60ab80270266) (w 0x126c24f86ad0229 0x1c6c36486f70e96 0x1c0c09a82fa822b 0x18b405b8677026b)) (q (w 0x26dc382869b0c26 0x127c24d87e10fbe 0xd4443c840b1336 0x4540b5c881069e) (w 0x2f429480ed083a 0x9242f3845f02d2 0x55c21d80270266 0x25d408240ed827a))) (q (q (w 0x17c1b687d2820b 0x1e0c03b405f80de 0x1ec02f406f80f6 0x165446f826700fe) (w 0x3b40ab8133014e 0x92c153405f8072 0x17542aa8557057a 0x1d5416d82810d76)) (q (w 0x1ad438487570e82 0x4f644c874a822b 0x1cb42b980d5133d 0x11341ad84590a0a) (w 0x276c15380cf0fa6 0x1b243b982810b8a 0x45420e88990e36 0xe409e87ff08be)))) (q (q (q (w 0x237c17b805f004e 0x55c07680a70b2a 0x16bc51c405f8266 0x1eba048c4e70122) (w 0x100440e84d101c2 0x1ec39c85b700de 0x243a588ad04be 0x167446f85f70122)) (q (w 0x1e3413c406f8072 0x11341c1837f03ee 0x135415380cf0fa6 0x99c17b84f10502) (w 0x17dc048800904be 0x1bc3ef859d11be 0x237c2fb8091083a 0x17c2ce80ed014e))) (q (q (w 0x17e01c81570266 0xdc019802b0dcd 0x1be24d89868057 0x18a43ca80db1369) (w 0x1be1af806e8123 0x1cb2075c02701d5 0x21242758393100a 0x16e44ce836b080e)) (q (w 0xbdc2c6834b07e2 0x20a420584210e16 0x16342ff831900be 0x2ea076c0eb0072) (w 0x1c0c153879f01b6 0xd3c30886210c76 0x456205892b136e 0x298c43c813384a6)))))) (q (q (q (q (q (w 0x1f8407687170ee6 0x16342ff82f70056 0x9c1c880eb0072 0xe4405e839101ba) (w 0x11ac39e40dd804e 0x17ec2b785ad108e 0x3c40cf87130bfe 0x5416682d305d2)) (q (w 0x1c2c3bd81210632 0xa2c3ff805f0072 0x89c2a984f881db 0xbdc12983290c9a) (w 0x4b407685930bfe 0x51442e85070c52 0xe438d877300de 0x51c3ff840b0562))) (q (q (w 0x4d2076c02b0fc2 0x187c3168637016e 0x108c0a282ff12e6 0x26dc205892b0e2e) (w 0x79c0998881069e 0x20a438b892b136e 0x102c3e388810846 0x117c01580ed0fc2)) (q (w 0x2407581470ffe 0xb3205bc0dd0722 0x1342075c1210632 0x3b60be883f0d56) (w 0x73444780df0555 0x3b431484af05fe 0x3ac4c983d70b26 0x13c41686430d0a)))) (q (q (q (w 0xb842a685550c42 0x1aec2e6828b05aa 0x1d7426e851910aa 0x1b9c3a787610ebe) (w 0x117c05b86b90e1a 0xe44004805f0bce 0xe4405e80dd004e 0x6436540b7804e)) (q (w 0x90205ec77b0242 0x16342ff40dd89d6 0x24406d89a281d7 0x246310882d0c1a) (w 0x2da076c48b016d 0x452096c0391156 0x4c329802f010a 0x102c211800f0022))) (q (q (w 0x17c444082f704a6 0x17c18c870b004e 0x1a5a08ac12d01da 0xb423b85c70246) (w 0x2dc01c81150762 0x6c276822a805b 0xd6408d812300c6 0xec43db878908ee)) (q (w 0x3b401680290b36 0x2dc02f8039004e 0xa6239838c8037 0x2202016c19f03a9) (w 0x1c143a584230266 0x45620586b10dbe 0x148428b81bb1242 0x139c17b800b014e))))) (q (q (q (q (w 0x2dc01c88e70b2e 0x2e01380ed0036 0x1df4305816b129d 0x26dc037811505fe) (w 0x220c0a7888106a2 0x1ac436f87050e96 0x191c0828960822b 0x7340e5877d01b6)) (q (w 0x22f40438253054e 0x1bc0a2828105f2 0x45420587e10056 0xa04493408782c6) (w 0x29c043841c81b7 0x14a402f845f0016 0x9c076801b016e 0x46447f88708017))) (q (q (w 0x202c3c5847706b2 0x741d8859b004e 0x2dc01c80ed0016 0x2f4383400b8036) (w 0x2c02f8039034e 0x21e00787068037 0x1f4a053c0391095 0x2de0b8816d04ca)) (q (w 0x2c02f808701d6 0x1ffc28240bd8072 0x6c2b7835b083a 0x2dc05388df017a) (w 0xe4005805f010e 0x10441b805681d7 0x2bc06780e30726 0x29c07585f50faa)))) (q (q (q (w 0x2f42d5801b0012 0x21c05b88df0bf6 0x6e005803900be 0x6a053c0e30211) (w 0x2352021c0390086 0xc8401440af839e 0x123c0a4816d02e2 0x5b423884770756)) (q (w 0x10c455854b004e 0xe402f80870036 0x1164225401b8016 0x10e1bb89008053) (w 0x2de139827d11bd 0xe4013821b00f1 0x167c16e81a1017b 0x6c03e805f06ea))) (q (q (w 0x2c1c880390e1e 0x67451640eb804e 0xf4c2db81890b92 0xb1c16280bd091e) (w 0x241ac811b0246 0xfbc46f846f08ee 0xe41fd83f306de 0xe4400d800b00be)) (q (w 0x10a004c0eb004e 0x24075801b00fa 0x1e4a004c00b0072 0x48c164807911fe) (w 0x1f7400e87b70236 0x2c004859b0762 0x2c00d80b70036 0x48436540098072))))))))) (q (q (q (q (q (q (q (q (w 0x6e0ff82ba8017 0x4c00780110d31 0x158c37085b4803b 0x5540a982a6804f) (w 0x20842d385e48073 0x17e0708a088087 0x2de04d81370f1d 0x2254264834b0ad5)) (q (w 0x1d6a05ec4931102 0x108c075c40d0816 0x41625d844a81db 0x131a084c3d30911) (w 0x27b208ac4c10012 0x13942e24007800e 0x4b614882088233 0x2362099c56d1241))) (q (q (w 0x153c3b3413581d6 0x242c3bb413d8ed2 0x5561818a60828f 0x3ae09a80eb0e9d) (w 0xb44165816d1079 0x257400480ea826b 0x33616c80cc82af 0xe8a0b1c05d0919)) (q (w 0x4fc101816987c6 0x13ca001c0030132 0x184431d80bb0136 0x10841188137078a) (w 0x5ae20685d10b9a 0x9a20b7c0b90845 0x146a0c3c44902e6 0x1d2a0cac5151426)))) (q (q (q (w 0x264a0d0c9db0502 0x83448a41a58dba 0x135c00e41a780ba 0x3c01f808d139e) (w 0x17920d6c0110026 0x12740d241af8aca 0x44007880f0922 0xefc2e641a58026)) (q (w 0x1fa4416810d08ce 0x174416a82e105c6 0x273c14a84a50c52 0x194c042802f011a) (w 0x44009800f007e 0x5fc00487110826 0xba447541c3834a 0xa2c10c812700ba))) (q (q (w 0x70c0e7c011001e 0x2417b82ff0602 0xa520e1c1a502fe 0x74e2e281ad09aa) (w 0x1420e1c1c30f31 0x1ed42af81270282 0x1e640e7c00f039e 0x4400781c30d3a)) (q (w 0x6940bf80090026 0x240e741c385ee 0x6940bf879905ee 0x1f9c14f8086839f) (w 0x4c007803f0e2a 0x21e0e189930022 0x18a410183e3027d 0x20b417f8301021a))))) (q (q (q (q (w 0xb5417083c50fd2 0x1aec20a85cd0842 0x21c350840d0ba2 0xbc17b81cf0e16) (w 0x440078653010a 0x5fc00487110026 0x14ac2e24087834a 0xcd41f187030746)) (q (w 0x188432286730d66 0x174411883c5105a 0x108435d87df0b9a 0x194c042802f11f2) (w 0x10340098011001e 0x6940bf80090e22 0x194c0428054827f 0xa920e1c423026e))) (q (q (w 0x18343be8703038e 0x2640ad86490c8e 0xd341de84670d66 0x27520e3c40d0842) (w 0xcb40e7ca45030a 0xb5404382290516 0x70c24a81c683cf 0x3c3298085005e)) (q (w 0x4fc04380130022 0x1c442068423026e 0x79c0d2817f0012 0x1c4420684230166) (w 0xac40d2817f0012 0xa2c17581ce8387 0x1a7404381c30656 0x44009800f027e)))) (q (q (q (w 0x1c4420684230166 0x4fe0d2817f0012 0xce414a84950f01 0x57c04b85c5035a) (w 0x1a0c07982811242 0x2142118421027e 0x1c4420680870ca6 0x3c0d2817f0012)) (q (w 0x13ca09fc0110026 0x291413641ad881a 0x2cc0d6869d05d6 0x1034008800f0846) (w 0x6940bf80090e22 0x6b6009828b027e 0x1140bd815901f1 0x18ec30a81110176))) (q (q (w 0x1c0c30787950c92 0x118c230812f066a 0xa1414184230842 0x21401782b1035a) (w 0x7640098011001e 0x5fc0048711081a 0x74a09fc13f034a 0x5fc0048711081a)) (q (w 0x4fc3418281034a 0x4fe009800f0022 0x1a840d28a1102fd 0x44009800f027e) (w 0x7341f58580827f 0xcd4285850508c2 0x171414287950666 0x193c0d8841909f6)))))) (q (q (q (q (q (w 0xbd20acc4d50a26 0x273c14a81590506 0x153c310882d003a 0xbc046855903de) (w 0x76401f8653010a 0x1aec00780110026 0x6940bf80090e22 0x1734043813f0e16)) (q (w 0x21ca043c13f0e16 0x4404381b905e2 0x2cc21186a0811b 0xbac14589b913ca) (w 0x4c0088a670d06 0x2340438669001e 0x27a445087ee811b 0x6a44cc827f0c02))) (q (q (w 0x15342af87bb003a 0x2dc2e9401d811a 0x2104210834f09ea 0x22444f2408d91f2) (w 0x6a40d5808d0d42 0x25f43298085005e 0x171413f80870cd2 0x24388801d0e16)) (q (w 0x4c008800f09aa 0xccc0808580811b 0xa0c4d587fd07d2 0x13540e28847050a) (w 0xbc04685bd0f9e 0x179c0438669010a 0x135400e870b0b8a 0x760098011001e)))) (q (q (q (w 0x1034350803f0f85 0x3c00e84131326 0x2438880130022 0x17a43ce401d8e2a) (w 0x2362e185bf108e 0x200c2bd83e70a19 0xccc22a89ba8203 0x264c3be84510c12)) (q (w 0x124421f815f0afa 0x203c08085ed0a16 0x22342e085c3050a 0x71418189d70556) (w 0x194c042802f0e2a 0x44009800f007e 0x21c334801d02fe 0xbe1e08420803b))) (q (q (w 0xa52042c5550b99 0x3c01f801d0112 0x6940bf80110026 0x464f388a4801f) (w 0x4e3a888790eb5 0x4614582eb0021 0x17ea00ec07f0645 0xfe13e85f907fa)) (q (w 0x21e2f582590bdd 0x18244b183330849 0x4062c689688113 0x12f41b6803b001d) (w 0x139c48b403b8976 0x5662738220827f 0x5fe2c8858f001d 0x14520d2c5cd0eed))))) (q (q (q (q (w 0x1dc00741ad8a6e 0x209a03ac07500f2 0xdb4229407782ea 0xf3442781ac80f3) (w 0xfe413441ad89ce 0x70e1aa838e8363 0x17b20e3c4df1279 0x210a0e7c57d061e)) (q (w 0x299c3a641d3842a 0x3a0f3c7710e7e 0xc5c00741f7897a 0x25b449841ff8632) (w 0xb2c0b683228413 0xa2c168416d85a2 0x7603e801c841f 0x8462c4858b001d))) (q (q (w 0x1d210bc29300e9 0xa3c03a40c38186 0x6242db4219851a 0x88606389768437) (w 0x4262f181090bc1 0x752112c54f0e75 0x68e28e85150346 0x452058c0b100e9)) (q (w 0x231401fc175007e 0x16740074175938a 0x12ec41541d58b36 0x8ae18c800e844f) (w 0x59211cc3730dd1 0x38450041658192 0x178c242894a81c3 0x8f603d816c8477)))) (q (q (q (w 0x11ec06282370021 0x85a008c14911a2 0x1bb403a41498522 0x61439642179176) (w 0x9061818776847f 0x90e3b484930ec1 0x3a200ac01501cd 0x5c09340e7802e)) (q (w 0x5e00b812881d3 0x1d2091c12300e9 0x47403a40bf817e 0x45e08b8074823b) (w 0x1eb203ac0c500e9 0x161409f40c58b2e 0x4a610c8346824f 0x29205bc021016d))) (q (q (w 0x23e209fc4e909d6 0x1694537416b82d6 0x44403583a2848b 0x103423184610006) (w 0xfac12886288007 0x170428182a880d7 0x8ec00381c88497 0x8ee2618074800f)) (q (w 0x14e2069c0d302e9 0x15ec4614175895a 0xf0c03942659006 0x1caa039c4c90996) (w 0x153c3aa42678a9e 0x9b62a7875e84d3 0x9ce2a7855b0c3d 0x112c07180e10361))))))) (q (q (q (q (q (q (w 0xa0c08c40e1889e 0x6c62a7876c8233 0x51a13bc08704e5 0x172c00784bb0bde) (w 0x23dc13b42798922 0x125c46987f10ab2 0xc6416a867484ef 0x22642e884630516)) (q (w 0x2409e84930826 0x9ee2e58811028e 0x9ca13ec58d0f45 0x1aec19685ed04a2) (w 0x9f40a383030fe6 0x156438c818504ba 0x172c13d826d029e 0x1f541b9800a829f))) (q (q (w 0x9dc407813d0922 0x38c03e827d028e 0x9ec136814f04ce 0xf64232400b8b96) (w 0x9243698273021a 0x170c0e0407d8ab2 0xe6c2918461044a 0xdd41ff8273032a)) (q (w 0x1f4007827907ae 0x10040be832504ce 0x156426484cb111e 0xb8c16a800b02fe) (w 0x2409e828b0ba2 0x65203ec8990b96 0x143c1ba82670a42 0xb541458491113a)))) (q (q (q (w 0x174444c800b02fe 0x148c11240e380fa 0x9bc13884010b6e 0x38c0c2832d09a2) (w 0x12642ff827305ee 0x153403e8491092a 0x2264005817f0ab2 0x2409e85d105c6)) (q (w 0x18cc104407d8b96 0x104c0fc84cb08c6 0xb8c03e826d0926 0x4f42e8808b0462) (w 0xac42e585590012 0xdd441c407d9132 0x92412b800f0556 0x1fac136849104e6))) (q (q (w 0x23dc40786bb0bda 0x1f40a383031022 0x172c2ac88990016 0x1f613a832c8017) (w 0x2832071c00b0361 0x54c04f882d0566 0x132c04585c508c6 0x53e20984430f2e)) (q (w 0x53a0a9c4bb03ed 0x53e24985d10462 0x70a0bfc6bb04e5 0x23dc0bf419586ca) (w 0x38c0c9855900e2 0x38e156816480e3 0x19c268866d132d 0x614447849504e6))))) (q (q (q (q (w 0x4f435d88190ab2 0x172c03881470012 0x2409e888f0932 0x5962e58071028e) (w 0x54c41a80a7001d 0xf440a0848c82ff 0x5fc50c8a150da6 0x226413682d50516)) (q (w 0x20642ac814f0ba2 0x51c004813d0ffe 0x2e2e5800b00e2 0x194033806904e5) (w 0x2c13440658ab2 0x4f440c826702d6 0x172c03881470012 0x110a005c6bb00ca))) (q (q (w 0x19620984a901ae 0x17ea005c1650015 0x100c26440678456 0x30c0584069892a) (w 0x35e2c2854480e3 0x51e27484eb00e9 0x1e120b2c10d0161 0x1d406e403b8076)) (q (w 0x3762e384eb09d2 0x1cca0d8c0750531 0x45603f807b022a 0x15142a483f70769) (w 0x6600c84ef0383 0x16a0e1c4db13bd 0x2cc214405b8932 0x211a0fbc2f3053a)))) (q (q (q (w 0xcdc4ac42098ae6 0x35e27380d6844b 0x1892115c0ab08a5 0x17442e682e30ab2) (w 0x99e4e584ca84bb 0xd4a134c4e70db1 0x13840df87fd07d2 0x9b61aa8434837f)) (q (w 0x16d4013825b0311 0x2c2e640278a8a 0x96e1aa842e8313 0x1da439688b30ec1) (w 0xf24376811c84e3 0x1afa08ec319059a 0x104c4cd42738506 0xd401b87fc84ef))) (q (q (w 0xc40198836806f 0x10ec01586e284f3 0xdb422c80e08057 0x1b5a13dc52501c3) (w 0xac373827b04f2 0x1bda015c0370dde 0xa0436f89b90b9a 0x108c15484f50166)) (q (w 0xcc0f281a90842 0x1bac20680350062 0x1b8c01586db0012 0x1bec01988508057) (w 0x2782015c0350056 0x1bbc13b86e70b1a 0x1bec00486eb006e 0x9e436b82ab0606)))))) (q (q (q (q (q (w 0xae01580350066 0x86422d80c904d9 0xb0409889748063 0x19ec13340338576) (w 0xb04111852c806b 0x27432b85c5063e 0xfac496806d0142 0xc3449b8081062a)) (q (w 0xac14087870df2 0x66c08340378116 0x149c1c740a1817e 0x4c629f8770820f) (w 0x79617589b30211 0x20b2111c08b0f01 0x22c305426d8116 0x9e6045862084ef))) (q (q (w 0x1892027c08b009d 0x22c308428d8116 0xac045806c851f 0xac045862280db) (w 0xac04586128527 0x22c0158628852b 0xac045862c853f 0xac045877c8567)) (q (w 0xb0601587948573 0x1822162c02b0c19 0xac30742c78056 0xac045892c8593) (w 0xb4e01589428597 0x1b5216ec02b12c5 0x22c33242f18116 0xbee015869e85eb)))) (q (q (q (w 0xc36045802b1275 0x152187c02b0831 0x22c1f240558116 0x22c4cf43158056) (w 0xac04586c6863f 0xc9601589c88643 0xc26045802b0611 0xcce045802b1049)) (q (w 0xcde045802b146d 0x1a2a19cc02b0c61 0x22c048433b8116 0x22c32840918056) (w 0xac04589c08683 0xac04580b68687 0x33604580cc816f 0x5aa044c02b0111))) (q (q (w 0xac122416b8116 0xac03542458116 0x22c039406b8116 0x22c12e40738056) (w 0xae01582728117 0x9b212ec29f04d9 0xa8c22242738582 0x5f4089826c868f)) (q (w 0x15c436241138306 0x1d121a4c6cd0d82 0x116c21c434d914a 0x2b60b980ac86a7) (w 0x1a320b9c6370571 0x1d42194247848e 0x58e030816286b3 0xd7e03f85930435))))) (q (q (q (q (w 0x13121b8c4bb1069 0x5cc1d141038206 0x14842c7818682e7 0x61e4b487850f92) (w 0x17521a3c5c3068d 0x197a1b9c2e10cda 0x8840714375851a 0x13fa071c047055a)) (q (w 0x82c00c42218352 0x6624188d108f6 0x11ec177863f0259 0x1fba096c48311a2) (w 0xdbc46d42ef890a 0xbc628382f086df 0xb3c2a383cb0919 0xb3e00483170426))) (q (q (w 0xb21bbc00904e1 0xd44440402d84c2 0xe740fe827286f3 0x14bc29882870742) (w 0x50c0c541fd8b8a 0x132c0c2816a8287 0x264097811086ff 0x89c0a980668133)) (q (w 0x842134067910a 0x25c1534021804a 0x7bc42687ba8223 0x20c0de8036825f) (w 0xa8c21f80de844f 0xacc2e082850c86 0x64c04a879d011a 0x23618187eb101e)))) (q (q (q (w 0xe618080390655 0x7360e682ff0549 0x1bf2151c7bf061d 0x17740f288a1055a) (w 0xbac14588730212 0x17820f2c9e90012 0x1eac1fa85470586 0xc5c00785930abe)) (q (w 0x86410b42c38632 0x171414481fc8633 0xe0e169842083fb 0x1af4117826d09ea) (w 0x63c14182a4845f 0xc0618082b8831f 0x38e22d80e30465 0x91626a82650489))) (q (q (w 0x996027867f04cd 0x88a1c2c55904ed 0x34649b86af01a2 0xd620e0ca2b0381) (w 0x584444425b84b6 0x35407a415d82ba 0x1f943ad40f582f6 0x4b6242812c82c3)) (q (w 0xfd41f9822b041d 0x5ee27784ed0a82 0x8ae25782930d01 0x161c30082c30bf1) (w 0x92e12584448587 0x1da21acca110ed5 0xd64261813d0b9a 0x2be27580ae827b)))))))) (q (q (q (q (q (q (w 0xd643b4887b0311 0xe2e0648a448713 0x19fc1c589cd0e51 0x156416a82e3009e) (w 0xa2c2e685d1136e 0x1da435e87df0e8a 0xf74368438d86b2 0x76c1c7c4d1009e)) (q (w 0x1d940c28373111e 0xb6c17187450712 0x17441ac87690d7a 0xe461ac87690e52) (w 0xe4e1ac85d10ed1 0x6e43e7816310c5 0xe2414e87650352 0xb5416d87450516))) (q (q (w 0xe341c880c90726 0x4f61ac8769027a 0x99c00f832703d1 0x7c0d5822e803f) (w 0x13c33f82790c32 0xb8435e82e30ab2 0x13cc05b842283d3 0x2de2e6855905a6)) (q (w 0x116405083650729 0x63400080bb01da 0x11c2938179016e 0x9b41a5834f04ce) (w 0x13c33f82790c72 0xb8435e82e30ab2 0x17340f48737055a 0xafc21440a181de)))) (q (q (q (w 0x9e431c80a10842 0xb8417185cd0ab2 0x28607787510d7a 0xa3c116823109f9) (w 0x16fc20880bb0c76 0x147a05bc4210852 0x28fc3b2859f06d6 0x6e41a686a7033a)) (q (w 0x291437e81f50e6e 0x1d14145821d1372 0x108c2df84f881db 0x8b411880ed0166) (w 0x1da416a876b05ae 0x3b609e87510142 0xd9422780cf01e5 0x6fc3b2419d88b2))) (q (q (w 0x66c52287d70e6e 0x6340ce8219017e 0x108c43c801305a6 0x3ca0f4c7510d7a) (w 0x19bc0f480bb012e 0x15413c826d0c72 0x1af405b834f01da 0x1d4405082d501de)) (q (w 0xda40074097827a 0x227422c80a70896 0x1d1400984910516 0xb5416c8137129e) (w 0x6a43e787648027 0x8640cd81f70fae 0xb943a880eb033a 0x18e41698663031a))))) (q (q (q (q (w 0x104421480bb0c6a 0x1341dc892b06a2 0x1dac35e8013012e 0x1d44050876901de) (w 0x5741954013827a 0xd0c210404d82fa 0xcac0f78183012f 0x1da41758872814f)) (q (w 0xbea05bc54d0ab6 0x1084268834f058e 0x2dc04b8183129e 0xa0c3a280a705fe) (w 0x1af42e282810a32 0x4f43a880130ed6 0x124417b884a814f 0x60c4a787690656))) (q (q (w 0x9ec39b40ed8d76 0xaa40e581bd0eca 0x9e432182c501be 0xe417c8745016e) (w 0xa9a05bc0ef0d7a 0x5f413c864301be 0x1af405b832b03de 0x102c20885c301de)) (q (w 0x29c07580ed081e 0x1dac09e87510026 0x1da41798872814f 0x2de2a683b90ab2) (w 0x1d4405385bf088d 0x29e3b580b7027a 0x87c0a8885d0225 0xaec0c78183013a)))) (q (q (q (w 0x3cc1958329057a 0x29c35e828105f2 0x3ae009813d0ea2 0x3ac3a2860103c9) (w 0x4c05385cf0ed2 0x2192009c13d0ed6 0x157c45087670352 0x180443989e90212)) (q (w 0x3ae17c8744814f 0x29e09e80a70ed5 0x1dac053854d10e5 0xbac075832a814f) (w 0x1ca40c280a705aa 0xf7411540a78026 0x35444784d101d7 0x3cc1d6832d049a))) (q (q (w 0xa2c3a282f91196 0x4c3948185014e 0x173405b8264814f 0x1af43b486bb06e6) (w 0x4c39481850ed6 0x2740894013814e 0xaf41958329043e 0xa0417c80f30576)) (q (w 0x9b40ed897e814f 0xcb416b82d900d6 0xbf435e818510de 0x1be449184910f0e) (w 0x89c39b40b78bce 0x248c05b872904c6 0x179c47b86f90fca 0x1f7c3b4801305fa)))))) (q (q (q (q (q (w 0xdc00082ca816f 0x23dc000c7eb0502 0x4c17e87e50f0e 0xd4433386e4806f) (w 0xb5c16c806b04da 0xdc0c2886f065a 0x23dc3a882fd0d7a 0x4c05b86f90f0e)) (q (w 0x1da405085d0806f 0x21443d87668143 0x2340f18765066e 0x17bc2e884a305c2) (w 0x14c1c581a90e6e 0x286450a83d1129a 0x1d1414586bd0192 0x1da40b080ef006e))) (q (q (w 0x21605080130606 0x2862e184110595 0xa7c4c782570555 0x26c08840b78c4e) (w 0x2ec09b87b281ab 0x108c05b863501aa 0x17b43f580a18142 0x1d4405bc8f71022)) (q (w 0x17c22640ed8026 0x248c3b2845703da 0x40c47b880f011a 0x4d411e801d0616) (w 0x279437e8737069a 0x21417580ed0716 0x4c2f380ef0606 0x17e01b87450516)))) (q (q (q (w 0x19e4172804b1475 0xcac03582290cc2 0x12e0c285cb065a 0x94419b86670b99) (w 0x1af42e882e1065a 0x1da2035c1850026 0x17b43f5806b0096 0x17c39480370bde)) (q (w 0x4a01bc01311ee 0x24a009c0370606 0x9dc4fd403789de 0xe742c1852e8097) (w 0x1a3c13c80690aa2 0xe74139405f89ae 0x45c16840698742 0x151a035c4ed0a76))) (q (q (w 0x1aa042c3d30796 0x2b43e1406b8b8e 0x23610c82ed06ca 0x83a049c0090025) (w 0xd0a056c2e7040a 0x3b621084230172 0x1d5a081c2950d29 0x42600480130406)) (q (w 0x702088c7df1249 0x136c0484113829a 0x36c3b7409189b2 0x17e41e5887081b7) (w 0x287c2f081c905e6 0x157c30082c30b0e 0x54c2f988ee822f 0x130c03585c8827b))))) (q (q (q (w 0x23fc2b0894d0516 0x106c160810a80d7 0x42e2e281c70f3a 0x13540e582810f76) (w 0x1d2c3b781a1025e 0xe1a0a6c5cd0fee 0x24009814d0b9a 0x45c2a6806b029b)) (q (w 0x1d5c20680da82a3 0xd2c50a415d8e96 0x17343b7815d0f4e 0x45c0a880090026) (w 0x36a0a8c06b0a9a 0x17343a587610826 0x45c2a6806b02a2 0xd820a8c0090026))) (q (q (w 0x16bc0d68159094e 0x158c035815101a6 0x27644a2406b8012 0x9840cf8061109e) (w 0x1514004813b094e 0x1ac062858709ce 0x34e05f88ec818b 0x244c1b38149042d)) (w 0x3142c3803709ce 0xc580d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,0x1fc0de05601f00ec03c018),(1,0x52823406a02f016c0aa04c02100e8038015),(3,0x8003f41d60d5),(4,2089179),(5,15704498285),(6,8523096095),(7,13825851550),(8,0x1fa0dd06a82ec14a095),(9,1785946),(10,89620802109591),(11,0xda06182e813809b),(12,0x1fa0ec07583741aa0a3),(13,0xd603e01e00ec064023),(14,17047347391),(15,0x54021004c01e80a4048018),(16,5704925189),(19,0x4001dc0ec07583a01c40a8),(20,0x6f035c18c099),(21,0xc68108066004),(22,11476992167),(23,51682751430733),(24,14295654553),(25,0x4680b403e01d80c8054017),(26,26307297312),(27,0xee07603ac1760a3),(28,4026941471),(29,0x1fe0ee073835c1aa0a9),(30,0x7f02e80fc07d),(31,0x2000ff06f835817e0ba),(33,0xfd07783701aa0bc),(34,17717067785),(36,7181320251),(37,0xa204e02600b0038004),(38,47834460553247),(39,0x19902600b0038004),(40,0x7e83b01b80bb),(41,0x6602ec148094),(42,0x1f009803d01d00b0038004),(43,0x7e02e8130018),(44,8389492795),(45,745503),(47,0x18c03f01ac0cc05b01700b0038004),(49,13691617436),(50,50033617788953),(51,0x8003fc1ae0bb),(52,0x35816c09602c0110070024004),(53,17114702059),(54,0xca813805c01e),(55,56630687998031),(56,0x1840b20510274134096),(57,0xda05e02700b8058004),(58,0x6a8308144095),(59,0x6b831817e09f),(60,0x7383781ae096),(62,0x26003e01700b0050020),(64,8523235375),(65,8523309094),(66,0xee075837419a0aa),(67,8523595823),(68,0x6240aa0470110050024004),(69,0xca81f4058004),(70,0xd806b8354166098),(71,10805821592),(72,0x6302b81480980320160078038004),(73,2089050),(74,56629009915926),(75,0x1540a402c0110070024004),(76,0x11a01d0078036015),(80,0x1bc0ac05502700f803c018),(81,0x23403a019807803801b),(82,0x61028812e095),(83,0x5a02600f0076004),(84,0x6602ec128025),(85,0x610288136097),(86,0x5d82bc15a09a),(87,0x7f839c1520a3),(88,0x1840b2051026812c094),(91,69824693125144),(93,0x11400e006002a012),(94,0xe8044016c0ae055),(95,0x610288132095),(96,0x1dc0ec075833814609e),(97,0x61028813a095),(98,17114685671),(102,0x18902600f4076004),(104,0x7f033813808403b019009c032004),(105,0x3081700a90510280132096),(106,4160921619),(107,0x7603ac1ce0aa),(109,0xfc07301f00a403b),(110,0xe707183541700a8),(111,0x22c05600f006002e012),(112,0x74039c1ae099),(113,14295572633),(114,0xd7061028813e097),(115,0x6b030c130097),(116,0xda061827813809b),(117,0x1f80be05a02b014405c01e),(118,0x1540a402c0110064024004),(120,0x7502b81560a5),(121,483350),(122,2080579604),(123,0xd505e02c8148099),(125,46731190542344),(128,0x7f839c1c40d7),(129,0xb7813805c01e),(130,0xff06c035c19e0c6),(131,0xd806803181880a9),(132,0x1fe0fc06a01f00bc01a),(133,0x67031016c07c0320160094044004),(136,0xd605d01f40be05b),(137,0x7603ac1c40dc06d03301840bc05d8280134094),(138,0xff07383581760af),(139,17114833131),(140,7181320227),(142,0x1fe0eb05e02ec16409f),(143,0xdb061028813e09b),(145,0xdb06102ec14409b),(146,0x1d40bc05d82b014409a),(147,0x75839c19409c),(148,0xc205c02a0144097),(150,0x1fa0dd06a82ec1640a3),(151,6912720941),(152,0xfe07302e80cc05e),(153,17046134822),(154,0x1fc0ef05e02ec1640aa),(158,0x8083fc1d60df06b82f01760b2),(159,0x73838c12e095),(161,10805772437),(162,5839142943),(163,0x73838c1aa095),(165,59380205068333),(166,0x1fe0fc07302e813006c),(167,0x1f40da06202d815c098004),(169,0x7f837c1ae0ae),(170,17047175231),(171,0x6b03500fc053),(177,0x7e03741b40ad),(178,0x1840b2051025812801b),(180,0x29406a02f8130096042),(181,0x7d02d8154030004),(182,0x1fc0bc05d82c815c0aa),(183,46734747344921),(185,0x1a809c04c025810805c01e),(186,8523571231),(189,0x3ac1c60d7067832c1780bb),(191,0xff06b835415c099),(192,6308470809),(195,0x7383881ae0d5),(196,1917053),(197,10805805208),(199,7248265251),(200,0x12a03500b8056025),(201,8523669551),(202,0x1d00d806b83541a00c3),(204,26307297305),(205,0xd70610288132097),(208,0x7e02e80f8026),(209,0x1dc0e8073831815c0a8),(210,0x7f03f00fc06c),(211,0x1fa0ee07583881760ad),(215,0xfd075837017809c),(216,0x1aa0c205e02e01640a2),(220,94569275629730),(223,0x28c06702b0108052023),(225,5503410211),(230,6912622639),(231,69825901060143),(232,0x73838815e0a9),(233,0xeb05e02ec14609a),(234,0x7f83bc1d609e),(235,0x7582ec15a0a9),(237,6912843801),(238,0x19401e00b0050020),(242,0x2000ff07e8350176099),(243,0xfe07302e815007e),(246,1892515),(247,7315374125),(249,0xe905e02c8152094),(252,6107619350),(254,0x6e03601ac0c405b02900ec038004),(255,0x7f833817e0bb),(257,51683154108442),(260,0x6b033818809e029),(263,0x5e02ec15409a),(264,16040943774),(268,1589427),(269,0x3b81d80e806802b81580a8),(272,11073847364),(273,0x19c09c0420138078024004),(274,4631060530),(281,14765695129),(284,0xee074039c1ae0c3),(285,0x758354184095),(286,0x1fc0bc05d82c815409f),(287,0x7e02600f8021),(288,0x7f03f00f803f),(289,0xfc06d03580f805f),(290,0x1fc0fa0670160078038004),(291,0x3b01780bb05902bc15a0a4),(293,0x67031815c0a4016),(297,47834460569629),(298,0x2020e906c0318188088),(301,0x6e03601aa0a2),(302,0x13809802e0160078038004),(307,22549200928),(308,15772475607),(309,0x100076034017e0af),(310,0x18402600b0038004),(312,0xfc06d035813007c),(314,0x13001880b8058028),(315,0x18902600b0038004),(316,0x18c02600b0038004),(317,0x73835c152099),(318,0xff073835c17609f),(326,0x19502600b0038004),(327,0x19102600b0038004),(329,0xc8813805c01e),(330,0xcc813805c01e),(333,0x7502600d4021),(335,0xc2813805c01e),(337,0x18d06a016c0a6022),(345,0xc6013805c01e),(348,0xc4013805c01e),(352,0x1850210088024004),(354,0x18d0210088024004),(355,0x1890210088024004),(356,0x1910210088024004),(359,0x7f83f01dc0ec07583741760af),(361,0x18502a814c044004),(366,0x18902a814c044004),(367,8389091357),(375,0x7e83b41ba0d5),(376,0x35819c0ae0470110078024004),(377,16980213949),(378,0x18802f811c07e02e),(381,0x18802f814407e02e),(384,0xc4013807e02e),(388,0xc4013807e03b),(390,0x67027013008402900f0070024004),(391,0x18d02d814c044004),(392,8523309087),(393,0x1fc0ea07303500de054),(394,0x1fc0d406602f016c0a401e),(396,0x7583881840a2),(398,17047216314),(399,0x19c0aa053027009c03c004),(400,0x18503f81bc0d601e),(402,0xc2818c024004),(409,0xfe06a03300f805c01e),(412,0xaa05301600a004a022),(413,0x1f00da06a02600b0038004),(414,0x618278130097),(415,0xff07603ac18a0c3),(416,0x1300580280128088038004),(417,0x15408a02c0110070024004),(419,0x67031015c08c033),(420,0xfe07503980de005),(425,0xdc06a8310132094),(431,0x3fc1d80e8068033c1580a8),(432,0x75839c1940aa),(433,10403119255),(439,0x1d60e206b833c1880c3),(440,0x7f835c1aa0cf),(442,0x13102600b0038004),(443,0xff07e035813007c),(444,5839167565),(446,0x1fe0ec075832815e0ad),(447,0x7d02f016c0aa004),(448,0x7483781ae096),(449,0x18502a8110044004),(450,0x31207d03680b0038004),(451,0x7e02e80f803f),(453,0xd505e02c8152099),(455,0xbe04c0160080038004),(459,0x1d00d806a0318184088),(466,712735),(467,0x5e02e00aa033),(487,0x7e033417a0ba),(495,0x6602a414a09c),(514,0xa8014409c04c),(526,0x7e0398174066),(536,0x37017e0bc04e8268130094),(579,0x7e03741b40d4),(594,56630956449871),(597,69825901322319),(607,0x7f037c1b40d6),(609,1925283),(614,0xa8017809c04c),(625,58829979541554),(632,0xfc07302e815007c),(643,7181492271),(648,0x7e83a41b80bc),(652,6577365011),(666,60480320782378),(690,0x7e83b41d609c),(694,17046167611),(698,0xee07582ec14609c),(721,0x7e03a80f8063),(722,1024077),(733,0x13001e80c405c028),(751,0x5301f00f007601a),(766,58830784684073),(771,7382818851),(782,0x1da0ea05e02ec14409a),(789,0xfd06e02ec170099),(791,3186987),(798,3350805),(802,3186971),(821,3187015),(822,7315234848),(836,0xbc05902a0130094),(840,0x8a008402a012),(851,59380540481577),(857,0x4680b605202500e8038015),(859,69826169856062),(861,1024029),(871,0x1fe0eb05d82c815e09a),(873,0xbc05d82c815e09a),(884,0xee074039c18c0c3),(886,15772180658),(888,0x3b01d60e205e02ec1640af),(890,0xfe07302a00fc046),(892,8523595835),(894,11476992165),(895,0xea07302e80fe05e),(911,0xee07583881760ad),(921,0xff07383781760af),(922,0xe606b02e8150056),(963,8523726907),(973,15772475570),(974,56629009989673),(976,0xcc05d82b4134094),(977,0xff077035c17609f),(989,7248601124),(995,0x67031015c0a404f),(996,0x73835c1aa096),(999,6912770084),(1004,8523571262),(1005,0x8003fc1ce0be),(1007,1024059),(1010,8523538494),(1012,0x5f02f017609a),(1013,8523472958),(1014,0x7f037c17e0ae),(1015,16980484252),(1016,1040463),(1017,8523472928),(1018,0xb20540288130094),(1020,53881908928571),(1022,6912786470),(1023,15705358435),(1024,6107619360),(1027,1677885448),(1028,1884165),(1030,6107619354),(1031,1040478),(1032,1040471),(1033,61027056476192),(1034,0xee07583a01ce0c6),(1035,1040494),(1037,8523538491),(1038,0x6f035c1a2096),(1047,6107603012),(1056,68726054101069),(1058,3020202016),(1059,60480052543529),(1062,4161118245),(1063,0x6d03301960c7),(1067,0xea07303081640a2),(1070,7181344845),(1076,0x7f83f41ce0de),(1078,4161241113),(1080,0x3b81d80eb06502fc1740ac),(1085,15772475579),(1088,5839167556),(1092,51682885672982),(1094,8523235366),(1095,770073),(1096,1548413),(1097,0xdf05e02ec16409f),(1098,6107619398),(1100,15704998013),(1103,0x7e83b01b80cc),(1104,0x6e82c814809d),(1105,15168004259),(1106,0x7e82f81760aa),(1111,1851579),(1113,6107619353),(1114,655385),(1119,0x1dc0e807383881520a3),(1120,1040475),(1125,483366),(1128,0x7e83741aa0ac),(1131,7382818854),(1134,0xd80630310110051),(1138,8523726939),(1147,1040415),(1148,6107602964),(1150,0x1fa0eb05f02ec1640ad),(1151,15906726044),(1153,0x1b00b80548280132094),(1162,0x1fa0ee075838815409c),(1163,0xee075838819409c),(1166,68723637968944),(1172,0x7303500c6054),(1173,5704925261),(1175,58830784667689),(1178,5704925251),(1179,8523309078),(1187,69826169520175),(1190,13691756731),(1191,770077),(1194,0x7503580c6056),(1202,0xd706a8310132094),(1204,0x77039c1c40d7),(1207,51682885197843),(1208,0xfd07703ac1940aa),(1213,8389091373),(1214,68726389317673),(1217,0xd405d01fc0dc054),(1218,0x5e02d814807601d),(1219,51682885673030),(1222,0xdc06b8354132094),(1232,0x6e035c1aa0cd),(1243,1024045),(1244,0x7e82ec148094),(1247,51682885672985),(1251,0xfd07703ac1c40ca),(1254,22549200921),(1264,0xee073835c1aa099),(1266,0xd505e02c81500a4),(1268,17181941980),(1279,0x1fc0c205e029012807e),(1281,0x1ce0d706382b814409e),(1283,0x1dc0e7071035c1860a6),(1288,17114833109),(1290,0x6b8354188099),(1295,17181941933),(1301,0xeb06602ec15609c),(1304,0xfe07e03580f805f),(1308,0xec075838817e0af),(1314,0xbc05902a4132094),(1318,0x1f80ea07301fc0f806f),(1320,0x1d80eb06502fc1740af),(1321,0xd605d01fc0be03a),(1323,0xfc05d01fc0f803f),(1324,7181205540),(1331,6912696361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2422393 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x90c09dc41308c1 0x5ec08941498ec2 0xebc1d485d105aa 0x1dbc04a873c8227) (w 0x2ac052831b0226 0x3c24383ff075e 0x33c22c8455011e 0x241c0844b00ee)) (q (w 0x23e0a985ff05ee 0x151203bc0770635 0x16c404784ef1146 0x17dc062806b022e) (w 0x1342047c58702a6 0xfb41af40958096 0x54c03b85fe8157 0x1c7c05540778b0e))) (q (q (w 0x2ae03585870a86 0x13b4052819b0fe9 0x7fc22980ab0b8e 0x1ac0478077006e) (w 0x1de2c381530bfe 0x21c411a881d0b6d 0x17fc0ff806b0a8e 0xf1c10d408f8b0e)) (q (w 0x24047884f00c2 0xda4007817100d6 0x161c0a985ff00ee 0xda400781710702) (w 0x161c0a985ff00ee 0x66c052868880ef 0x9ac2db85f30702 0x13b41da83cf078e)))) (q (q (q (w 0x28e412f8a510b8e 0x30408b8009062e 0x1fc035858700f6 0xfa4039407b80ee) (w 0x156c0e287fd11ae 0x173435887470e62 0x1ce12484f10fbe 0x1ca02bc88f00ad)) (q (w 0x31403b85ff0922 0x1ce03d8587022e 0xe6c367810d08c9 0x84c2a285470b8e) (w 0x1ec2ff849100e6 0x161c004801300ee 0x224409e407380d6 0xa61b4802880ef))) (q (q (w 0x1ca03dc67904cd 0x2734391407f81c6 0x9dc33d87df00fe 0x15642e882e30ab6) (w 0x23e06288090b9a 0x23c3a089cd02d5 0x1f7c17182770cf6 0x17342e8855b0ab2)) (q (w 0x31400480131012 0x8fc0f7807c811f 0x1d5c32e807f029a 0x7340e5840d061e) (w 0xe1c14082a50b8a 0x202426a81d90e96 0x1cc0048013083a 0x1f60478117018a))))) (q (q (q (q (w 0x181c3fe83e90b01 0x17140e6830f0396 0x96c167800e80ff 0x1e8c01b845506e2) (w 0x1f42c3806b022e 0xf541bd83fe811f 0x7c42db40ab8752 0xa2c029829903e6)) (q (w 0x2ac03180c3129a 0x75c2c3806b006e 0x45c243807300fa 0x412039c4bb0012) (w 0x1ce203807306d2 0x124408680770211 0x7fc00785ff0d9e 0xdba03bc28b0f46))) (q (q (w 0x1dc03984ed067e 0x1ac03e8067022e 0xc92039c08f0b0e 0x9b40a7846312de) (w 0x17442ad855905c6 0x1d7420984930b9a 0x8ca03bc6c10ede 0x151427781b902c6)) (q (w 0x1f610c80f70dfa 0x1fd202bc11100ad 0x1f402b803700ea 0x2400985d105aa) (w 0xeec18640378432 0x1184231835d013a 0x7e41d284c90306 0x135420988950f8e)))) (q (q (q (w 0x1d84121873d0996 0x240098077006e 0x53c2e640379012 0x1aa426a80578b4a) (w 0x25203ec493111e 0x76c24a82e305c2 0x1c9c0c2888f0ba2 0x1f6138807d0d72)) (q (w 0x45c03980c500ee 0xdc07180090026 0x314039806b0b0e 0xac03f4037822e) (w 0x22c2ac869304f2 0xb8c17088090b9a 0x179c29484d50ba2 0x4ea03bc0090026))) (q (q (w 0x4c03b875d0926 0x2400981490012 0xcc427685430736 0x1ac08b8587006e) (w 0x28a01bc0c500e6 0x1de230846702b6 0x1bf414e80bf00f9 0x150c2a384ef09da)) (q (w 0x191413f80770736 0x156426a826d0b8a 0x20243ef85cd02ae 0x174417082e305aa) (w 0x1d4c249837e80ef 0x1de40480770eba 0x253c4b7835d0619 0x16c44a84a506f2)))))) (q (q (q (q (q (w 0x1dbc3ab81090e7a 0x202403b87610486 0x1de00480130bce 0xd440b5804b1169) (w 0x174421082e305c2 0x15a03ec37f092a 0x15e03e874f1252 0x9435a88810d71)) (q (w 0x149c02380bc80ff 0x15c3b0875706ee 0x55c004801300fe 0x1cc01b80770bce) (w 0x161c08b806b018a 0xde23b80128013 0x4b2023c46f0025 0x120c4d040578522))) (q (q (w 0x1ce22a819480d7 0xa203bc4e9140d 0x1843d040298976 0x8e011834080c3) (w 0x23203fc0250685 0x140df408b8062 0x2362e08090800b 0x4a047c3ab0025)) (q (w 0x12c400940918766 0x2761d88012812b 0x4a051c4b50025 0x11ec00940ab88fe) (w 0x3060908012817b 0x4a061c11b0025 0x120400940c588da 0x44623e8012820b)))) (q (q (q (w 0x4a089c4790025 0x48c009411788d2 0x47e08f80128237 0x12fa009c4750025) (w 0x117c1da412188be 0x3a622f80e88247 0x122200bc45f002d 0x117c246412d88be)) (q (w 0x22e22a808a8277 0x23209ec5c1068d 0x240c4408d8b7e 0x38629080e08293) (w 0xa940e5884d0215 0x14cc15b84668217 0xe9a0a6c5c30b82 0x2d403f414f8bb6))) (q (q (w 0x261408785de816b 0x60c0be825c821f 0x28c04a800e82a3 0x2b409f8079012b) (w 0x13a4031811b00c2 0x7b42e481050156 0x3c2051c0510516 0x18a056c20f0da6)) (q (w 0xcc416040f18156 0x3c608280f0827f 0x150a023c08f008d 0x1164481409d813a) (w 0x566047806282a7 0x150a0adc5430e3e 0x166404e415982b2 0x13ac45f409d89ce))))) (q (q (q (q (w 0x244276854282bb 0x5842ba811a82c3 0x23c2a441638186 0x13bc27681b082f7) (w 0xbfc180418d8b8e 0x66e24c82b8832b 0x6762f280cb0fdd 0x25c20cfc35706a5)) (q (w 0x1f6439741ad8422 0x279400887f48363 0x176c468828b03ae 0x6f62af8019000e) (w 0x6fe376823b0539 0x1dd20cfc0c9033d 0x1bfa0e0c7d914b2 0x22cc3b141c7892e))) (q (q (w 0x6c60aa87d90362 0x72624984970ec5 0x14c0dbc1b70fe9 0x6dc14e41e38516) (w 0x234402b81e2836f 0x6d40db41e38906 0x81c00741b7853a 0x84448b8915075e)) (q (w 0x5c0bb41e989da 0x62c0de80e7063a 0x484468848503d2 0x48c0d64017817a) (w 0x18411e801d01d2 0x7614588fd041a 0x1004073c1c90991 0x27942e48345020e)))) (q (q (q (w 0xa2c02b801100ea 0x67405e842b085a 0x3a60ce80bd0362 0x101c00788930895) (w 0x1d4293836500e6 0x15c008824713ca 0x1ac03184550516 0x61a008c2ef0196)) (q (w 0x1ce0e38057828e 0x138c20d82230549 0xa0424c84950b8a 0x1cbc3a68771111e) (w 0x55403986cd0eea 0x2f402b87ff0022 0x215a008c0e9033a 0xabc0d981eb0a3a))) (q (q (w 0xdec10c829d0532 0x1444219843706aa 0x6c2021c0110086 0x10c00880bd03c6) (w 0xd5410c81b680af 0x234402b8455086a 0x8cc008c0110086 0xbdc45281548087)) (q (w 0x10d41a581c100af 0x1bf40d48043017a 0x116c018838b01ee 0x4650880110192) (w 0xd5410c82210539 0x17942a684370696 0x10e00881af0196 0x5543ec88070e5d))))))) (q (q (q (q (q (q (w 0x10412a839480e7 0x5c0de836500e6 0x10ac21680b3017a 0x1c2eb801900ea) (w 0x69a00cc0110086 0x1ce145811d03aa 0x5a00cca110031 0x6dc10c808b1422)) (q (w 0x4402188d10032 0x35c3ec81e6802f 0x121424185d7003a 0x15c02180bd11a2) (w 0x32414e86fd000e 0x5c018838b0022 0x1cc26984fa8033 0x2c4086880c803b))) (q (q (w 0x7439a81f9019e 0x48c1be401d8126 0xd5400e802902fe 0x6d421a879b0696) (w 0x10c46884830bae 0xe2c0d480190126 0x32422d8031053a 0x1e0088007002e)) (q (w 0x1c9a008c86d0e5d 0x1ac00887e510da 0xbac0aa82f305aa 0x232008ca11000e) (w 0x72408785c5043e 0xa0401c82bb0826 0xca4366874d0ec6 0x67c00840178fb2)))) (q (q (q (w 0x1e00382f30906 0x460b180c10421 0x2002009c08f0026 0x54426840198306) (w 0x1f6c01f8868803b 0x40c2bf40298c02 0xe62b281588063 0xcaa01fc40d1255)) (q (w 0x1d32021c32d0b76 0x204199406b8ff2 0x13dc095807e80e7 0x9b203ac54d0fde) (w 0xbac2f0408b85a6 0x11e0558046811b 0x2f64f48a1f01e1 0xbac3f780c30c39))) (q (q (w 0x13e2051c1ed0146 0x72060c553109a 0x19e442e80c1080a 0x1ae4003874f003b) (w 0x15e419085e9093a 0x255440b84a10946 0x1e206bc49d0ebe 0x3a649b8079819e)) (q (w 0x1ac400e40f18e82 0x1c07880e909ae 0x1d22078c5790642 0x17a405180f101d2) (w 0x35c25184a10922 0xc4c40b40d7902e 0x15e4190801c81d3 0x762f484a30942))))) (q (q (q (q (w 0x1cac14d81db04cd 0x128425182950cfe 0x3c407780a081e3 0x127400e876d0afa) (w 0xd242f484a30942 0x1c07488170ffe 0x76407849701ae 0x80a026c0550099)) (q (w 0x19fa04cc4230132 0xe7c20280bb0c7a 0x135c06080968143 0x53c31540bb84a6) (w 0x4fc30a40d7855a 0x104022835b072e 0x61406c80f9088a 0x76406b872f08ba))) (q (q (w 0x1d8c0ab87590d9a 0xcc405989fe8083 0x111416380890dfa 0x2ec150819500ae) (w 0xbac05e85210082 0x171408c849b00d6 0x146436681570ec6 0x743ac877509ae)) (q (w 0x1e40794041800e 0x10424880a30e9a 0x4641784041803a 0x1162e2813d0a32) (w 0x127c022406b89ae 0x135c36681570ec6 0x11600387590ee2 0x1e62a988450f75)))) (q (q (q (w 0x2372044c18501da 0x53c268834b01fa 0x1d40a880510842 0xd6c1f3892f08a2) (w 0x35c22c86f50e7e 0xa043a680890e5e 0x1b3428c81190a0e 0x17143b8885d0922)) (q (w 0x2f43ac877509ae 0x15414681dc80eb 0x134407a80ea8113 0x1bd2051c1850172) (w 0x9dc0ec879d05ea 0x1b3428380a30112 0x1dc40c2807910ba 0xac421d87590b96))) (q (q (w 0x31c05583de8147 0xab4522862b052e 0x65a05ec28b05d6 0x15c16e81fb0356) (w 0xf9c3ce81c5032a 0x1cbc05e86f50e7e 0x1c3ac86cd0146 0x28e2e1877109ae)) (q (w 0x29c02180cd0cb5 0x1d3436681550a0e 0x28c3ac885d03b2 0x1dc40c2804500ea) (w 0x1c00e87750082 0x19ac00282d2818f 0x65c16e40d784da 0x77c0f082fb056a)))))) (q (q (q (q (q (w 0x1344197832b0272 0x35c16c80fb0172 0x1e4063873f0bfa 0x217426b86cd030a) (w 0x170c21d87590ee2 0x1c03a80a30e9a 0x743ba8041008a 0x37c06686408173)) (q (w 0x2e407980a702be 0x1d420880a30e9a 0x1c3ac885d0d9a 0x1dd402080450876) (w 0xa8405d4041803a 0x27c3ac86cd0232 0x1d8c44484d70b8a 0x1163ac877502ae))) (q (q (w 0x223c03ac0e10e5d 0x104003801d008a 0x1c4df8758808b 0x24bc026830c8147) (w 0x28c39780bd0e7e 0x253c36685cb0562 0x222404f806f10ba 0x1c3ac898706ba)) (q (w 0x1e404b404d8ee2 0x1d3403581c302fa 0x1714444809f009a 0x135c36681570ec6) (w 0x1c3ac8771129e 0x224104804a809b 0x1b342e584cf00f2 0x1d6442e894f09ae)))) (q (q (q (w 0xf8429a406b8562 0x15cc00285050402 0x9b414f862f0cd6 0x2f439f892f0bfa) (w 0x1ac0be81850e5e 0x21744a784d70d9a 0x1ae158843b0eb2 0x4cc09781cb0115)) (q (w 0x1ac3a6804902aa 0x1143b8885d009a 0x1044a787750d9a 0x106003801d0eb2) (w 0x1162a9884509f1 0x12626b84d10096 0x1b34024818500e9 0x19e4127829e809b))) (q (q (w 0x4dc133832f0656 0x136026806b8306 0x61439782ad02a5 0xc34024873f02f2) (w 0x1dc405986cd00d6 0x26c0e48495009a 0x118405084c88093 0x1034024894f111e)) (q (w 0x108c1a7809b00b6 0x103401f85c50842 0x1d643ba84d70082 0x147200ec007003a) (w 0x10a020c52106da 0x262024c1850cb2 0x50c0bb404d881a 0xa7400780bf014a))))) (q (q (q (q (w 0x82c11b8207063a 0x45c062803902b6 0x864179889f020a 0x271c0b08545011e) (w 0x157c2c284e7013a 0x2ac515400f803a 0xbac028820f020a 0x12201cc55f0022)) (q (w 0xc441f58001053e 0x1be4533881b039e 0x1d4c18187411306 0x1be425180728093) (w 0xaa037c7470502 0x2232015c5c3126a 0xacc01585c5063e 0x64c2f784a10946))) (q (q (w 0x2039c6b109aa 0x1e7413a832d030a 0x64c14f8659093a 0x18c10e84a30942) (w 0xa04023889f020a 0x1cc40b855f0922 0x1240aa852900de 0x1c007801d0072)) (q (w 0xd442ae4047901e 0xce434387bb09f6 0x1eea024c4d505a6 0xcaa011c0230676) (w 0x8a037c18305b2 0x72c03780491256 0x1d34097813314ce 0x3c3b8803902aa)))) (q (q (q (w 0x172c02386cd0eb2 0x3e00e8529000e 0xab43974023892e 0x19b402b81850dfa) (w 0x6a43dd833b025e 0x1dc44dc829900d6 0x108c43d83510166 0x103424a84990842)) (q (w 0x172c01186cd0eb2 0xbac0078529000e 0x3a011c01d0516 0x21409640399182) (w 0x1bf416881350282 0x1cbc05989b9148a 0x1d64206888f0846 0x14414580230072))) (q (q (w 0x742af800705d6 0x1f643a64023801e 0x8e007802302aa 0x1fc13482d7002d) (w 0x135406a806f0ee2 0x10842e281c306a2 0x1d6420682810846 0x8c2b682b11182)) (q (w 0x3e007801d000e 0x21c255833502e5 0xc54017842108c2 0x5e24b840d11ee) (w 0xb24133863b0d21 0x1084015834f0cfa 0x46428c85c5007e 0x5bc05a401d91f2)))))))) (q (q (q (q (q (q (q (w 0x1c94459874e8047 0x180404981e500ce 0x17a017c007001e 0x42c151852f04ae) (w 0x30427c818f00d2 0xe626b85c50836 0x9e416a801b061d 0xe42a685510bc2)) (q (w 0xa0403785c50182 0xbc3a082f91196 0x18042f380070d6a 0x6e007809309ae) (w 0x1fbc45081410159 0x27a4175828b011a 0x135c358801c805f 0x15bc0fe401d881a))) (q (q (w 0x124413385f70306 0x5341cf803f099a 0xd3c14382c50cfa 0x135c2e282890842) (w 0xe6049840d0042 0x25c16381830069 0x841448553069e 0xe40e1803f0842)) (q (w 0x135c300801d0b8a 0x6c0078093081a 0x1ffc08080288037 0x103414085c509a6) (w 0x1c00d87550e92 0x3c300802f0126 0x492003c00f0012 0x3e1b180a500c2)))) (q (q (q (w 0x17aa00dc4950335 0x4200ec4a10aee 0x9a008c0c311fe 0x2c27385850a42) (w 0xc144a340218a9a 0x156c0a585ce804f 0xbe35d82448053 0x1aec01ac3750085)) (q (w 0xa4017800d060e 0x360c985a509aa 0x4e08985610025 0x1d2a014c55b0709) (w 0x1c39e4039800e 0x11e0038760807f 0x1dba024c0070eed 0x1c3ab4051800e))) (q (q (w 0x17e003872c80af 0x1dca033c0070c05 0x1c3644069800e 0x1ce00381a080d7) (w 0x13c203ac00714ad 0x1c526407f800e 0x21e0038a30810b 0x692045c0070b45)) (q (w 0x1c120408d800e 0x266003823e812f 0x36a04dc0070211 0x1c1c3409d800e) (w 0x1e003813a813f 0x912050c811008d 0xa051c2df0622 0x343a6400382d2))))) (q (q (q (q (w 0x2682052c7470d62 0x1f7c05240a78226 0x64427d40a583b2 0x195c32582250066) (w 0x1b4149800101a2 0x1adc1888083126e 0x64c3ec85ed0fd6 0x12403a84d50502)) (q (w 0x603580510072 0x1cc44be88f7005d 0xbe40487470e9a 0x972019c97b0145) (w 0xc4414080810942 0xcc09885a505be 0xc22019c80912f6 0x211c3ce827707d2))) (q (q (w 0xa042d282df12fa 0x1dc439f86f509aa 0x294404802f0066 0x621d8001005f) (w 0xe402480870df1 0x524000c001005e 0x15c206809c805f 0x401c809301c6)) (q (w 0x1bc01a4033805e 0xe4035809f0a0e 0x1a402881db00f2 0x17c0ec80010012) (w 0x601780330132 0x6000802f00fd 0x203a017c24b0b89 0x162019c74d14a6)))) (q (q (q (w 0xcc03380010042 0x16d4137891c8043 0x19c00088990b0a 0x17342a6803302aa) (w 0xd615780dc8067 0x244291802d06c1 0x130c18c80770472 0x50a016c58509ce)) (q (w 0x11340bb80b101fe 0x86404a80e5023e 0x8e40e8815d1406 0x148c2c284e7102a) (w 0x24c291831d0066 0xb401040338002 0x8601980010126 0x96447b87f10061))) (q (q (w 0x428087d911ca 0x2401e80210a52 0x6ec03940218312 0x1be42b780870082) (w 0x12401c80010f0e 0xd44b4402d8042 0x15c02389e10076 0x1634049840d0826)) (q (w 0xa04004808b0b8a 0x8401c8001005a 0x1084012816a8003 0x9ec408874e8043) (w 0x76435a800d0ea6 0x244069402d81c6 0xc8c0b3803702e2 0x224436987e90fda)))))) (q (q (q (q (q (w 0x400882ad0516 0x25342b0817a8063 0xce10a81d309de 0x62400080110062) (w 0x14f4038815a8063 0x5c42b785410122 0x1fb419185ed006e 0x83c36987e905ee)) (q (w 0x4008828b1122 0xce0088032806b 0x2da01bc001006a 0x38c02b8039812e) (w 0xc401dc04901de 0xb420680208063 0x5ac3ac402181de 0x3bc07180210d9a))) (q (q (w 0x182010c03b0062 0x18c02981b50236 0x10d4088811306aa 0xb6064845b0466) (w 0x6e2018c0370311 0x14c02e814103a6 0xd5c0c4894d000e 0x1e064898d142a)) (q (w 0xc201bc2e30489 0x6ac1c1403b9182 0x185c33d801f09ea 0x174435d802904da) (w 0x1b343ac808d136e 0xf64025401f8b4a 0x39c209801908c2 0x1c3b181c9136e)))) (q (q (q (w 0x1cfc2d2801f005a 0x3bc000803b0d9a 0x5d401b40078042 0x25c3ec40198ea6) (w 0xb4003801f8092 0x3bc01c40218002 0x1c01080570092 0x1f3a010c149000f)) (q (w 0x25941a583d10152 0xb600080c9131a 0xb1c324801b0099 0x46402d834f0056) (w 0x103428c84210b8a 0xac4283802d00ae 0x14200dc06b0002 0x1a4049801b01c2))) (q (q (w 0x8400380090116 0xb629081a28037 0x1ba404d80bf02c9 0xb4057852301c6) (w 0xbc4028858d022a 0x22540a280cf06b6 0x171408c828503f2 0x6c02384930826)) (q (w 0x8403580690116 0x1c00480930516 0x44421840078002 0x253403182cd0196) (w 0xa2c0eb80130022 0x2c00dc001000e 0xb8c01481988043 0x3439785590ba2))))) (q (q (q (q (w 0x1dc2014c1d9000e 0x202401080291182 0x2e2e6800b0012 0xb340e682f70085) (w 0xa3416a802b0cbe 0x1aec2e8818504f2 0x1cbc4db84d51082 0x202401a87590ee2)) (q (w 0x1c14580110066 0x86000800b03b2 0x363ac800d0ea5 0x2024006840d00f9) (w 0x62400581d90042 0xcd4001400b8012 0xa3c33b864b0d66 0x23e42e683c5009e))) (q (q (w 0x108417182e1004a 0x103400082b10ba2 0x2e00581888007 0x1bc40b686fd13c9) (w 0x17442a682d5031a 0xabc000828b0b9a 0x6fa006c00b000e 0x444a6820f0dfa)) (q (w 0xe3a009c28b0026 0x223c0c281db0d76 0x1cfc3b8872f12fa 0x2c00388090062) (w 0xc00c87588017 0x2c2e685d10462 0x62400685291012 0x6c00940038292)))) (q (q (q (w 0x21ec000400b8002 0x253400740038006 0x22bc3e480a709d2 0x36000800703da) (w 0x7a001c0030311 0x2e00580030012 0x24c0248085102d 0x2392009c0030016)) (q (w 0x660018049010a 0x125400dc29f00f5 0x1e404481810932 0x1ac158809903b6) (w 0x1c02f850703b2 0x2c009805100d2 0xbc2010c0030002 0xa0c09e828500ca))) (q (q (w 0x1ac20980d9005e 0x96001800700be 0x9dc02a819510d9 0x1ac00082b10302) (w 0x1c001805f03b6 0x5419e81288053 0x1e8c014849108a6 0x1ff42b7857306b6)) (q (w 0xfc15781c5108e 0x11c04c802100f2 0x1440098019004a 0x22c03480070002) (w 0x132a009c0030016 0x24c0038099010e 0x4c001800b001a 0x56001801f001b))))))) (q (q (q (w 0x114c19582d5001d 0x1ccc2ff8a0305ee 0x7b427484cb0922 0x22cc02385c904fa) (w 0x3400a858d0132 0x4145800b0026 0x2e001800700be 0x360ec80970085)) (q (w 0x24ac136866d0d4d 0xfc00282dd02de 0x10ec32c8671001a 0x28414f82950572) (w 0x1fcc47b806b0326 0x15c003805f0132 0x1600180490016 0x362f688130665))) (q (q (w 0x2534174808f024d 0x14400682f70fd2 0x5c47b8011000a 0x15c00380490132) (w 0x429480030016 0x23dc00e801a8003 0x1a4013885d0132 0x2c02b80070002)) (q (w 0x20ba000c0030092 0x26447c80450046 0x103403481190116 0x15c00080090126) (w 0x1c001805f0016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h90 h100 h105 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h60 : occ 60
  · have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
    have u28 := (R u60 (R u32 (R u27 Z1382 27) 32) 60)
    have u124 := (R u60 Z3052 60)
    have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
    have u211 := (R u212 Z3335 212)
    have u213 := (R u214 Z3337 214)
    have u140 := (R Z3437 u213 213)
    have u142 := (R Z3452 u207 207)
    have u145 := (R Z3477 u205 205)
    have u148 := (R Z3512 u211 211)
    have u150 := (R Z3528 u207 207)
    have u155 := (R Z3572 u205 205)
    have u157 := (R Z3589 u205 205)
    have u160 := (R Z3616 u210 210)
    have u161 := (R Z3621 u205 205)
    have u170 := (R Z3708 u207 207)
    have u171 := (R Z3716 u205 205)
    have u173 := (R Z3733 u205 205)
    have u176 := (R Z3760 u210 210)
    have u178 := (R Z3776 u207 207)
    have u179 := (R Z3784 u205 205)
    have u181 := (R Z3801 u205 205)
    have u185 := (R Z3833 u205 205)
    have good : Claims4 f yy_s2422393 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1025 u5 5),Z2011,(R u120 Z3292 120)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 (R u27 Z1229 27) 57),Z2365,Z3754⟩,⟨Z569,(R u32 (R u27 Z1540 27) 32),Z2594,Z3981⟩,⟨(R u48 Z752 48),(R u100 Z1833 100),(R Z2830 u56 56),(R u48 Z752 48)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1063 6),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3375⟩,⟨(R u1 Z383 1),(R u27 Z1334 27),(R u48 Z2390 48),Z3898⟩,⟨Z622,(R Z1584 u96 96),(R u120 (R u100 Z2679 100) 120),Z4014⟩,⟨(R u65 Z832 65),Z1869,Z2850,(R u65 Z832 65)⟩⟩,⟨⟨Z141,(R u70 Z1100 70),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424⟩,⟨Z451,(R (R Z1454 u61 61) u157 157),(R Z2430 u112 112),Z3927⟩,⟨(R u70 Z668 70),(R u65 Z1676 65),Z2745,Z4079⟩,⟨(R u27 Z903 27),(R u6 Z1918 6),(R u57 Z2927 57),(R u27 Z903 27)⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1148 71),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3598⟩,⟨Z504,(R u32 Z1496 32),(R u57 Z2503 57),Z3952⟩,⟨(R u7 Z706 7),(R Z1768 u36 36),(R u120 Z2782 120),Z4130⟩,⟨Z963,(R u7 Z1971 7),(R (R Z3206 u122 122) u125 125),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1035,(R u120 (R u100 Z2049 100) 120),Z3319⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1235 57),(R Z2377 u112 112),Z3811⟩,⟨Z577,(R u27 Z1545 27),(R (R Z2617 u52 52) u179 179),Z3993⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1838 100),(R u120 Z2835 120),(R (R Z790 u96 96) u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1071 6),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3382⟩,⟨(R u65 Z402 65),(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z2395,Z3903⟩,⟨(R Z631 u69 69),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2700,Z4023⟩,⟨Z845,Z1881,(R u120 Z2890 120),Z845⟩⟩,⟨⟨Z188,Z1110,Z2214,Z3445⟩,⟨(R u90 Z463 90),Z1468,(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z3935⟩,⟨(R u70 Z677 70),(R Z1687 u105 105),(R Z2751 u125 125),Z4085⟩,⟨Z911,(R u70 Z1938 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z911⟩⟩,⟨⟨(R u7 Z287 7),(R u71 Z1155 71),Z2304,Z3633⟩,⟨(R Z524 u91 91),(R u90 Z1513 90),(R u121 Z2528 121),Z3960⟩,⟨(R u71 Z721 71),(R u100 Z1777 100),(R u120 Z2793 120),Z4138⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u7 Z1977 7),Z3231,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1043,(R u57 Z2074 57),Z3327⟩,⟨(R u71 (R u70 Z344 70) 71),(R u121 Z1260 121),Z2382,Z3823⟩,⟨(R Z601 u5 5),Z1550,Z2627,Z3998⟩,⟨(R u1 Z798 1),(R u100 Z1847 100),(R u120 Z2839 120),(R u1 Z798 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u6 Z1077 6),(R Z2165 u105 105),Z3388⟩,⟨(R Z417 u105 105),Z1428,Z2419,Z3911⟩,⟨(R u6 Z641 6),Z1640,(R (R Z2722 u61 61) u181 181),Z4034⟩,⟨(R Z866 u26 26),Z1892,(R u120 Z2902 120),(R Z866 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1120 7),(R Z2221 u123 123),Z3495⟩,⟨(R u27 Z477 27),(R Z1479 u125 125),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z3940⟩,⟨(R u7 Z688 7),(R u50 Z1710 50),(R u50 Z2759 50),Z4114⟩,⟨Z931,(R u70 Z1949 70),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z931⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1168 32),(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z532,(R u90 Z1525 90),(R Z2537 u114 114),Z3968⟩,⟨(R u71 Z729 71),Z1784,Z2817,Z4157⟩,⟨Z988,(R u71 Z1993 71),Z3245,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1053 u69 69),(R u57 Z2081 57),Z3353⟩,⟨(R u1 Z373 1),(R (R u90 Z1318 90) u122 122),(R u48 Z2386 48),Z3866⟩,⟨Z613,Z1576,Z2643,Z4006⟩,⟨(R u65 Z821 65),(R u100 Z1851 100),Z2844,(R u65 Z821 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1091 70),(R Z2169 u122 122),Z3415⟩,⟨Z434,(R Z1449 u157 157),Z2424,Z3919⟩,⟨(R (R Z656 u46 46) u142 142),(R u1 Z1650 1),Z2732,Z4042⟩,⟨(R Z894 u114 114),Z1905,(R u120 Z2909 120),(R Z894 u114 114)⟩⟩,⟨⟨(R u70 Z275 70),(R u7 Z1130 7),(R u100 Z2258 100),Z3545⟩,⟨(R u27 Z484 27),(R u32 Z1484 32),(R u57 (R u50 Z2496 50) 57),Z3944⟩,⟨(R u7 Z697 7),(R Z1744 u114 114),(R u50 Z2770 50),Z4122⟩,⟨Z951,(R u7 Z1962 7),Z3199,Z951⟩⟩,⟨⟨(R u71 Z310 71),(R u120 Z1196 120),Z2360,Z3689⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u32 (R u27 Z1535 27) 32),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3976⟩,⟨Z739,(R u100 Z1826 100),Z2821,Z739⟩,⟨Z1003,(R u71 Z2002 71),(R (R Z3259 u123 123) u125 125),Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1027 u5 5),(R u48 Z2013 48),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨Z315,(R u57 (R u27 Z1231 27) 57),Z2372,Z3756⟩,⟨Z574,(R u32 (R u27 Z1541 27) 32),Z2610,Z3982⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1834 100),(R Z2831 u56 56),(R u48 (R u32 Z755 32) 48)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1065 6),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3376⟩,⟨(R u1 Z385 1),(R u27 Z1336 27),(R u48 Z2392 48),Z3900⟩,⟨Z625,(R (R Z1585 u91 91) u96 96),(R u120 Z2680 120),Z4018⟩,⟨(R u65 Z834 65),(R Z1875 u5 5),Z2858,(R u65 Z834 65)⟩⟩,⟨⟨(R Z163 u36 36),(R u70 Z1102 70),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3425⟩,⟨(R u90 Z453 90),Z1456,(R Z2431 u112 112),Z3928⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),(R Z2747 u125 125),Z4080⟩,⟨Z905,(R u6 Z1921 6),(R u57 Z2928 57),Z905⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1150 71),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3601⟩,⟨Z507,(R u32 Z1497 32),(R u57 Z2505 57),Z3957⟩,⟨(R u71 Z714 71),(R Z1769 u36 36),(R u120 Z2783 120),Z4131⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u7 Z1973 7),(R (R Z3207 u122 122) u125 125),(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1037,(R u57 Z2067 57),Z3320⟩,⟨(R u7 (R u6 Z319 6) 7),(R u121 (R u90 Z1249 90) 121),(R Z2378 u112 112),Z3817⟩,⟨Z579,(R u27 Z1546 27),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3994⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1839 100),(R u120 Z2836 120),(R (R Z791 u96 96) u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1073 6),Z2156,Z3384⟩,⟨(R u65 Z405 65),(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2396,Z3904⟩,⟨Z633,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2706,Z4027⟩,⟨(R u50 Z849 50),Z1886,(R u120 Z2893 120),(R u50 Z849 50)⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),Z3446⟩,⟨(R u90 Z466 90),(R Z1476 u125 125),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z3936⟩,⟨(R u70 Z679 70),Z1693,(R Z2752 u125 125),Z4088⟩,⟨(R u27 Z913 27),(R u70 Z1940 70),Z3158,(R u27 Z913 27)⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1156 71),Z2306,Z3642⟩,⟨(R Z525 u91 91),(R u90 Z1514 90),(R u121 Z2529 121),Z3961⟩,⟨(R u71 Z723 71),(R u100 Z1778 100),(R u120 Z2794 120),Z4139⟩,⟨Z979,(R u7 Z1978 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z979⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1045,(R u57 Z2076 57),Z3328⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 Z1261 121),(R u48 Z2383 48),Z3824⟩,⟨(R Z602 u5 5),(R u27 Z1552 27),Z2632,Z4003⟩,⟨(R u1 Z800 1),(R u100 Z1848 100),(R u120 Z2840 120),(R u1 Z800 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1079 u150 150),(R (R Z2166 u105 105) u122 122),Z3390⟩,⟨Z421,Z1434,Z2420,Z3912⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),(R (R Z2725 u61 61) u181 181),Z4037⟩,⟨(R u90 Z873 90),Z1895,(R u120 Z2903 120),(R u90 Z873 90)⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1126 7),(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨Z478,(R Z1480 u125 125),Z2488,Z3941⟩,⟨(R u7 Z691 7),(R Z1715 u36 36),(R u50 Z2760 50),Z4117⟩,⟨Z937,(R u70 Z1951 70),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),Z937⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1174 32),(R Z2326 u125 125),Z3661⟩,⟨(R (R Z549 u44 44) u140 140),(R u90 Z1526 90),(R u50 Z2547 50),Z3969⟩,⟨(R u71 Z730 71),Z1786,Z2818,Z4160⟩,⟨Z992,(R u71 Z1997 71),Z3247,Z992⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1056 u69 69),(R u57 Z2083 57),Z3359⟩,⟨(R u1 Z376 1),(R (R u90 Z1319 90) u122 122),(R u48 Z2387 48),Z3868⟩,⟨Z616,(R (R Z1581 u91 91) u96 96),(R Z2644 u123 123),Z4011⟩,⟨(R u65 Z824 65),Z1852,Z2846,(R u65 Z824 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1093 70),Z2170,Z3417⟩,⟨(R Z442 u26 26),(R (R Z1450 u61 61) u157 157),Z2425,Z3920⟩,⟨(R u70 Z661 70),(R Z1661 u161 161),Z2733,Z4043⟩,⟨Z898,(R u6 Z1909 6),(R u120 Z2910 120),Z898⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1139 71),(R u100 Z2264 100),Z3546⟩,⟨(R u27 Z490 27),(R u32 Z1485 32),(R u57 (R u50 Z2497 50) 57),Z3945⟩,⟨(R u7 Z701 7),Z1746,(R u50 Z2771 50),Z4123⟩,⟨Z952,(R u7 Z1965 7),Z3200,Z952⟩⟩,⟨⟨(R u71 Z311 71),(R u120 Z1202 120),Z2361,Z3690⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u32 Z1537 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3977⟩,⟨(R u32 Z745 32),(R u100 Z1827 100),Z2823,(R u32 Z745 32)⟩,⟨Z1004,(R u71 Z2003 71),(R (R Z3260 u123 123) u125 125),Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1032,(R (R Z2034 u36 36) u56 56),Z3317⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 (R u27 Z1232 27) 57),Z2374,Z3757⟩,⟨Z575,(R u32 Z1543 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3987⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1836 100),(R u120 Z2833 120),(R u48 (R u32 Z758 32) 48)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1067 6),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3378⟩,⟨(R u65 Z396 65),(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2393,Z3901⟩,⟨(R Z627 u69 69),(R u32 Z1590 32),(R u100 Z2683 100),Z4021⟩,⟨(R u65 Z835 65),(R Z1876 u5 5),(R u120 Z2886 120),(R u65 Z835 65)⟩⟩,⟨⟨(R Z164 u36 36),(R u70 Z1103 70),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3441⟩,⟨(R u90 Z457 90),Z1457,(R Z2432 u112 112),Z3929⟩,⟨(R u70 Z674 70),(R u65 Z1682 65),(R Z2748 u125 125),Z4081⟩,⟨(R u27 Z907 27),(R u6 Z1924 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u27 Z907 27)⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1152 71),(R (R (R Z2300 u46 46) u61 61) u173 173),Z3602⟩,⟨Z513,(R Z1506 u26 26),(R u57 Z2506 57),Z3958⟩,⟨(R u71 Z717 71),(R u100 Z1774 100),Z2787,Z4134⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u7 Z1974 7),(R (R Z3209 u122 122) u125 125),(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1039,(R u57 Z2070 57),Z3321⟩,⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u90 Z1251 90) 121),(R Z2379 u112 112),Z3818⟩,⟨Z580,(R u27 Z1547 27),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3995⟩,⟨Z792,(R u100 Z1841 100),(R u120 Z2837 120),Z792⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u6 Z1074 6),Z2161,Z3385⟩,⟨(R u65 Z408 65),(R u90 Z1415 90),Z2398,Z3905⟩,⟨(R u6 Z635 6),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2713,Z4030⟩,⟨(R u50 Z852 50),Z1889,(R u120 Z2894 120),(R u50 Z852 50)⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1116 7),(R (R Z2219 u105 105) u123 123),Z3488⟩,⟨Z469,(R Z1477 u125 125),(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z3937⟩,⟨Z682,Z1698,Z2753,Z4089⟩,⟨(R u27 Z916 27),(R u70 Z1941 70),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u27 Z916 27)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1158,Z2311,Z3644⟩,⟨(R Z526 u91 91),Z1516,(R u121 Z2531 121),Z3962⟩,⟨(R u71 Z726 71),(R u100 Z1780 100),(R Z2804 u114 114),Z4153⟩,⟨Z981,(R u71 Z1988 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z981⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1048,(R u57 Z2078 57),Z3351⟩,⟨Z368,(R u90 Z1296 90),(R u48 Z2384 48),Z3825⟩,⟨Z610,(R u27 Z1553 27),(R Z2641 u123 123),Z4004⟩,⟨(R u1 Z804 1),(R u100 Z1849 100),(R u120 Z2841 120),(R u1 Z804 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1086 70),(R (R Z2167 u105 105) u122 122),Z3412⟩,⟨Z425,Z1442,Z2421,Z3917⟩,⟨(R u6 Z647 6),(R u1 Z1647 1),(R (R Z2726 u61 61) u181 181),Z4038⟩,⟨(R u90 Z876 90),(R Z1900 u69 69),(R u120 Z2907 120),(R u90 Z876 90)⟩⟩,⟨⟨(R u70 Z273 70),(R u7 Z1127 7),(R u100 Z2251 100),Z3522⟩,⟨(R u27 Z480 27),Z1481,(R u57 (R u50 Z2490 50) 57),Z3942⟩,⟨(R u7 Z694 7),(R u100 Z1721 100),Z2761,Z4118⟩,⟨(R Z945 u91 91),Z1952,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z945 u91 91)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1186 u56 56),(R (R Z2327 u105 105) u125 125),Z3663⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z1531 u96 96),(R u50 Z2560 50),Z3970⟩,⟨(R u71 Z732 71),Z1789,Z2819,Z4161⟩,⟨Z998,(R u71 Z1999 71),Z3257,Z998⟩⟩⟩,⟨⟨⟨Z35,Z1057,Z2117,Z3372⟩,⟨(R u1 Z379 1),(R (R u90 Z1320 90) u122 122),(R u48 Z2388 48),Z3896⟩,⟨Z618,(R (R Z1582 u91 91) u96 96),(R Z2645 u123 123),Z4012⟩,⟨(R u65 Z828 65),Z1860,Z2847,(R u65 Z828 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1095 70),Z2185,Z3420⟩,⟨(R Z446 u26 26),(R (R Z1451 u61 61) u157 157),Z2427,Z3921⟩,⟨(R u70 Z664 70),(R u65 Z1670 65),Z2736,Z4046⟩,⟨(R u27 Z900 27),(R u6 Z1912 6),(R u120 Z2911 120),(R u27 Z900 27)⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1142 71),(R (R Z2272 u112 112) u124 124),Z3547⟩,⟨(R u27 Z493 27),Z1490,(R u57 Z2499 57),Z3946⟩,⟨(R u7 Z703 7),Z1760,(R Z2777 u56 56),Z4126⟩,⟨Z954,(R u7 Z1967 7),Z3204,Z954⟩⟩,⟨⟨(R u71 Z312 71),(R Z1210 u96 96),Z2362,Z3691⟩,⟨Z561,(R u32 Z1538 32),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3978⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1828 100),Z2824,(R u48 (R u32 Z749 32) 48)⟩,⟨Z1013,(R u71 Z2004 71),(R Z3261 u125 125),Z1013⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1034,(R u120 (R u100 Z2043 100) 120),Z3318⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1234 57),(R Z2376 u112 112),Z3810⟩,⟨Z576,(R u32 Z1544 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3988⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1837 100),(R u120 Z2834 120),(R (R Z789 u96 96) u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1069 6),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3380⟩,⟨(R u65 Z399 65),(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2394,Z3902⟩,⟨(R Z628 u69 69),(R u32 Z1601 32),(R u120 (R u100 Z2692 100) 120),Z4022⟩,⟨(R u65 Z837 65),Z1880,(R u120 Z2887 120),(R u65 Z837 65)⟩⟩,⟨⟨(R u100 Z187 100),Z1105,Z2203,Z3443⟩,⟨(R u90 Z459 90),Z1466,(R Z2433 u112 112),Z3930⟩,⟨(R u70 Z676 70),(R u65 Z1685 65),(R Z2750 u125 125),Z4084⟩,⟨(R u27 Z909 27),(R u70 Z1935 70),(R u121 Z2943 121),(R u27 Z909 27)⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1153 71),(R (R (R Z2301 u46 46) u61 61) u173 173),Z3613⟩,⟨(R Z521 u91 91),(R u90 Z1512 90),(R u121 Z2525 121),Z3959⟩,⟨(R u71 Z720 71),(R u100 Z1775 100),Z2788,Z4135⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u7 Z1976 7),Z3211,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,(R u57 Z2072 57),Z3323⟩,⟨(R u71 (R u70 Z343 70) 71),(R u121 (R u90 Z1252 90) 121),(R Z2381 u112 112),Z3821⟩,⟨Z590,Z1549,Z2623,Z3996⟩,⟨(R u1 Z795 1),(R u100 Z1846 100),(R u120 Z2838 120),(R u1 Z795 1)⟩⟩,⟨⟨Z88,(R u6 Z1076 6),(R (R Z2164 u105 105) u122 122),Z3386⟩,⟨(R u65 Z411 65),(R (R (R Z1426 u91 91) u96 96) u124 124),Z2408,Z3906⟩,⟨(R u6 Z638 6),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R (R Z2721 u61 61) u181 181),Z4031⟩,⟨(R u50 Z858 50),Z1890,(R u120 Z2896 120),(R u50 Z858 50)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1118 7),(R (R Z2220 u105 105) u123 123),Z3491⟩,⟨Z474,(R Z1478 u125 125),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3938⟩,⟨Z686,(R u50 Z1701 50),(R u50 Z2758 50),Z4113⟩,⟨Z928,(R u70 Z1944 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u71 Z301 71),Z1163,(R (R Z2323 u105 105) u125 125),Z3645⟩,⟨Z527,Z1517,(R u121 Z2532 121),Z3967⟩,⟨(R u71 Z727 71),Z1783,Z2806,Z4156⟩,⟨Z986,(R u71 Z1991 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1051 u69 69),(R u57 Z2080 57),Z3352⟩,⟨(R u1 Z370 1),(R (R u90 Z1317 90) u122 122),(R u48 Z2385 48),Z3854⟩,⟨Z612,Z1575,(R Z2642 u123 123),Z4005⟩,⟨(R Z814 u145 145),(R u100 Z1850 100),Z2843,(R Z814 u145 145)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1089 70),(R (R Z2168 u105 105) u122 122),Z3413⟩,⟨Z428,Z1445,Z2422,Z3918⟩,⟨(R u6 Z650 6),(R u1 Z1649 1),Z2729,Z4039⟩,⟨(R u90 Z882 90),(R Z1901 u69 69),(R u120 Z2908 120),(R u90 Z882 90)⟩⟩,⟨⟨(R u70 Z274 70),(R u7 Z1129 7),Z2253,Z3524⟩,⟨Z481,(R u32 Z1483 32),(R u57 (R u50 Z2493 50) 57),Z3943⟩,⟨(R u7 Z695 7),(R u100 Z1730 100),Z2762,Z4121⟩,⟨Z947,Z1958,Z3198,Z947⟩⟩,⟨⟨(R u71 Z309 71),(R u120 Z1193 120),(R (R Z2328 u105 105) u125 125),Z3670⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1534,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3975⟩,⟨Z735,Z1798,Z2820,Z4167⟩,⟨Z1000,(R u71 Z2000 71),(R (R Z3258 u123 123) u125 125),Z1000⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1060 6),Z2126,Z3373⟩,⟨(R u1 Z382 1),(R (R u90 Z1321 90) u122 122),(R u48 Z2389 48),Z3897⟩,⟨Z619,(R (R Z1583 u91 91) u96 96),(R Z2646 u123 123),Z4013⟩,⟨(R u65 Z830 65),Z1866,Z2849,(R u65 Z830 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1097 70),Z2188,Z3422⟩,⟨(R u90 Z450 90),(R (R Z1453 u61 61) u157 157),(R Z2429 u112 112),Z3922⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),Z2738,Z4047⟩,⟨Z902,(R u6 Z1915 6),(R u57 Z2926 57),Z902⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1144 71),Z2276,Z3550⟩,⟨Z496,Z1491,(R u57 Z2502 57),Z3951⟩,⟨(R u7 Z704 7),Z1763,(R u120 Z2781 120),Z4127⟩,⟨Z957,(R u7 Z1968 7),(R (R Z3205 u122 122) u125 125),Z957⟩⟩,⟨⟨(R u71 Z313 71),Z1216,Z2363,Z3696⟩,⟨Z566,(R u32 (R u27 Z1539 27) 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3980⟩,⟨(R u32 Z751 32),(R u100 Z1830 100),(R Z2829 u56 56),(R u32 Z751 32)⟩,⟨Z1022,Z2005,(R (R Z3263 u123 123) u125 125),Z1022⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    exact refute (finish_target 6 217 checked1 yy_prog2 yy_ready2)
  · have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),Z2117,Z3317⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R u27 Z1346 27) u59 59),(R Z2381 u112 112),Z3616⟩,⟨Z596,(R (R Z1583 u91 91) u96 96),(R Z2646 u123 123),Z3866⟩,⟨(R u65 Z824 65),(R Z1874 u5 5),Z2846,Z3977⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),Z1105,(R (R Z2193 u44 44) u59 59),Z3373⟩,⟨(R u65 Z396 65),(R Z1450 u61 61),Z2399,Z3696⟩,⟨(R u6 Z638 6),(R u65 Z1670 65),(R Z2722 u61 61),Z3896⟩,⟨(R u27 Z900 27),(R u6 Z1915 6),(R u120 Z2909 120),Z4006⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1156 71),Z2259,Z3433⟩,⟨(R u90 Z459 90),(R u32 Z1483 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3756⟩,⟨(R u7 Z691 7),Z1746,(R u50 Z2759 50),Z3927⟩,⟨(R Z977 u52 52),(R u7 Z1965 7),(R (R Z3102 u122 122) u123 123),Z4031⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 (R u90 Z1251 90) 121),(R (R Z2323 u105 105) u125 125),Z3545⟩,⟨(R Z526 u91 91),(R u32 Z1536 32),(R u50 Z2551 50),Z3792⟩,⟨(R u71 Z732 71),(R u100 Z1833 100),Z2820,Z3946⟩,⟨(R Z1028 u5 5),(R u71 Z2004 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),(R (R Z2142 u46 46) u58 58),Z3321⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 (R u27 Z1380 27) 32),(R u48 Z2385 48),Z3642⟩,⟨Z609,(R u32 Z1599 32),(R u100 Z2681 100),Z3875⟩,⟨(R u65 Z834 65),Z1884,Z2858,Z3981⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1126 7),Z2201,Z3382⟩,⟨(R u65 Z408 65),Z1456,Z2422,Z3712⟩,⟨(R u6 Z650 6),(R u65 Z1682 65),Z2733,Z3902⟩,⟨(R u27 Z907 27),(R u70 Z1935 70),(R u57 Z2927 57),Z4012⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1174 32),(R u100 Z2269 100),Z3443⟩,⟨Z474,(R u32 Z1496 32),(R u57 (R u50 Z2493 50) 57),Z3762⟩,⟨(R u7 Z700 7),(R Z1769 u36 36),(R u120 Z2781 120),(R Z3933 u60 60)⟩,⟨Z1000,(R u7 Z1973 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4039⟩⟩,⟨⟨(R u7 Z295 7),(R u90 Z1296 90),(R (R Z2328 u105 105) u125 125),Z3574⟩,⟨(R Z551 u44 44),(R u32 (R u27 Z1541 27) 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3806⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1839 100),(R Z2829 u56 56),Z3959⟩,⟨Z1037,(R u120 Z2040 120),(R (R Z3237 u59 59) u61 61),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),Z2161,Z3331⟩,⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1415 90),(R u48 Z2389 48),Z3661⟩,⟨Z616,(R (R u32 Z1610 32) u64 64),(R u120 Z2691 120),Z3879⟩,⟨(R u50 Z849 50),Z1892,(R u120 Z2896 120),Z3994⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1142 71),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z425,Z1468,(R Z2429 u112 112),Z3719⟩,⟨(R u70 Z668 70),Z1698,Z2745,Z3911⟩,⟨Z931,(R u70 Z1944 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4018⟩⟩,⟨⟨(R u70 Z272 70),(R Z1210 u96 96),(R (R Z2297 u46 46) u61 61),Z3481⟩,⟨(R u27 Z493 27),(R u90 Z1514 90),(R u57 Z2505 57),Z3776⟩,⟨(R u71 Z717 71),(R u100 Z1780 100),Z2788,Z3937⟩,⟨Z1004,(R u7 Z1978 7),Z3199,Z4046⟩⟩,⟨⟨(R u71 Z302 71),(R (R u90 Z1317 90) u122 122),Z2363,Z3579⟩,⟨Z575,Z1549,(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1848 100),(R u120 Z2836 120),Z3967⟩,⟨Z1045,(R u57 Z2070 57),(R (R Z3259 u123 123) u125 125),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4166 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R (R Z2168 u105 105) u122 122),Z3339⟩,⟨(R u1 Z373 1),(R (R Z1426 u91 91) u96 96),Z2394,Z3689⟩,⟨Z625,Z1640,Z2703,Z3883⟩,⟨(R u90 Z876 90),(R Z1902 u69 69),(R u120 Z2905 120),Z3998⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1150 71),Z2252,Z3417⟩,⟨(R u90 Z450 90),(R Z1478 u125 125),(R Z2433 u112 112),Z3733⟩,⟨(R u70 Z677 70),(R Z1715 u36 36),(R Z2751 u125 125),Z3919⟩,⟨Z951,(R u70 Z1951 70),Z3098,Z4026⟩⟩,⟨⟨(R u70 Z276 70),(R u57 (R u27 Z1232 27) 57),Z2304,Z3517⟩,⟨Z507,(R u90 Z1526 90),(R u121 Z2531 121),Z3784⟩,⟨(R u71 Z726 71),(R u100 Z1826 100),Z2806,Z3942⟩,⟨Z1019,(R u71 Z1999 71),(R (R Z3206 u122 122) u125 125),Z4081⟩⟩,⟨⟨(R u71 Z310 71),(R (R u90 Z1321 90) u122 122),(R Z2376 u112 112),Z3596⟩,⟨Z579,Z1575,(R Z2641 u123 123),Z3840⟩,⟨(R u1 Z804 1),Z1852,(R u120 Z2840 120),(R Z3973 u60 60)⟩,⟨(R Z1056 u69 69),(R u57 Z2078 57),(R u120 Z3292 120),(R Z4129 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4137 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3318⟩,⟨Z315,(R (R u27 Z1347 27) u59 59),Z2382,Z3619⟩,⟨Z599,(R Z1584 u96 96),(R u120 Z2678 120),Z3868⟩,⟨(R u65 Z828 65),(R Z1875 u5 5),Z2847,Z3978⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1110,(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨(R u65 Z399 65),(R Z1451 u61 61),Z2419,Z3707⟩,⟨(R u6 Z641 6),(R u65 Z1673 65),(R Z2725 u61 61),Z3898⟩,⟨Z902,(R u6 Z1918 6),(R u120 Z2910 120),(R Z4009 u60 60)⟩⟩,⟨⟨(R u100 Z187 100),Z1158,(R u100 Z2263 100),Z3434⟩,⟨(R u90 Z463 90),(R u32 Z1484 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3758⟩,⟨(R u7 Z694 7),Z1760,(R u50 Z2760 50),Z3928⟩,⟨Z989,(R u7 Z1967 7),(R Z3103 u123 123),Z4034⟩⟩,⟨⟨(R u7 Z285 7),(R u121 (R u90 Z1252 90) 121),(R (R Z2325 u105 105) u125 125),Z3546⟩,⟨Z527,(R u32 Z1538 32),(R u50 Z2560 50),Z3801⟩,⟨Z735,(R u100 Z1836 100),Z2821,Z3951⟩,⟨Z1032,Z2005,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4155 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1079,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3323⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 (R u27 Z1381 27) 32),(R u48 Z2386 48),Z3644⟩,⟨Z610,(R u32 Z1601 32),Z2682,Z3876⟩,⟨(R u65 Z835 65),Z1886,(R u120 Z2886 120),Z3982⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1129 7),Z2214,Z3384⟩,⟨(R u65 Z411 65),Z1457,Z2424,Z3713⟩,⟨(R u70 Z661 70),(R u65 Z1685 65),Z2738,Z3903⟩,⟨(R u27 Z913 27),(R u70 Z1938 70),(R u57 Z2928 57),Z4013⟩⟩,⟨⟨(R u6 Z257 6),(R Z1186 u56 56),Z2276,Z3445⟩,⟨(R u27 Z480 27),(R u32 Z1497 32),(R u57 (R u50 Z2496 50) 57),Z3763⟩,⟨(R u7 Z704 7),(R u100 Z1774 100),(R u120 Z2782 120),(R Z3934 u60 60)⟩,⟨Z1001,(R u7 Z1974 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4042⟩⟩,⟨⟨(R u7 Z296 7),(R u90 Z1307 90),Z2360,Z3575⟩,⟨Z562,(R u32 Z1543 32),(R (R u50 Z2566 50) u58 58),Z3823⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1841 100),(R u120 Z2833 120),Z3960⟩,⟨Z1039,(R u120 (R u100 Z2043 100) 120),Z3247,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R (R Z2164 u105 105) u122 122),Z3333⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1416 90),(R u48 Z2390 48),Z3663⟩,⟨Z618,(R (R u32 Z1611 32) u64 64),(R u120 (R u100 Z2692 100) 120),Z3880⟩,⟨(R u50 Z858 50),Z1895,(R u120 Z2899 120),Z3995⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1144 71),(R Z2221 u123 123),Z3390⟩,⟨Z434,Z1471,(R Z2430 u112 112),Z3721⟩,⟨(R u70 Z670 70),(R u50 Z1699 50),(R Z2747 u125 125),Z3912⟩,⟨Z937,(R u70 Z1946 70),Z3095,Z4021⟩⟩,⟨⟨(R u70 Z273 70),Z1216,(R (R Z2299 u46 46) u61 61),Z3483⟩,⟨Z496,Z1516,(R u121 Z2525 121),Z3778⟩,⟨(R u71 Z720 71),Z1784,(R u120 Z2793 120),Z3938⟩,⟨Z1006,(R u71 Z1988 71),Z3200,Z4047⟩⟩,⟨⟨(R u71 Z303 71),(R (R u90 Z1318 90) u122 122),Z2365,Z3589⟩,⟨Z576,Z1550,(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1849 100),(R u120 Z2837 120),Z3968⟩,⟨Z1048,(R u57 Z2072 57),(R (R Z3260 u123 123) u125 125),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),(R Z2169 u122 122),Z3341⟩,⟨(R u1 Z376 1),Z1428,Z2395,Z3690⟩,⟨(R Z627 u69 69),(R u1 Z1644 1),Z2704,Z3884⟩,⟨(R u90 Z882 90),Z1905,(R u120 Z2906 120),Z4003⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1152 71),Z2253,Z3420⟩,⟨Z451,(R Z1479 u125 125),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3735⟩,⟨(R u70 Z679 70),(R u100 Z1721 100),(R Z2752 u125 125),Z3920⟩,⟨Z952,Z1952,(R (R Z3099 u122 122) u123 123),Z4027⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1234 57),Z2306,Z3519⟩,⟨Z513,(R Z1531 u96 96),(R u121 Z2532 121),Z3786⟩,⟨(R u71 Z727 71),(R u100 Z1828 100),Z2817,Z3943⟩,⟨Z1022,(R u71 Z2000 71),(R (R Z3207 u122 122) u125 125),Z4084⟩⟩,⟨⟨(R u71 Z311 71),(R u27 Z1325 27),(R Z2377 u112 112),Z3613⟩,⟨Z580,Z1576,(R Z2642 u123 123),Z3841⟩,⟨(R u1 Z809 1),Z1860,(R u120 Z2841 120),(R Z3974 u60 60)⟩,⟨Z1057,(R u57 Z2080 57),(R u120 Z3295 120),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4138,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3319⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R u27 Z1348 27) u59 59),(R u48 Z2383 48),Z3620⟩,⟨(R Z601 u5 5),(R (R Z1585 u91 91) u96 96),(R u120 (R u100 Z2679 100) 120),Z3873⟩,⟨(R u65 Z830 65),Z1880,Z2849,Z3979⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1120 7),(R (R Z2195 u44 44) u59 59),Z3376⟩,⟨(R u65 Z402 65),(R Z1452 u61 61),Z2420,Z3708⟩,⟨(R u6 Z644 6),(R u65 Z1676 65),(R Z2726 u61 61),Z3900⟩,⟨(R u27 Z903 27),(R u6 Z1921 6),(R u120 Z2911 120),(R Z4010 u60 60)⟩⟩,⟨⟨Z188,Z1163,(R u100 Z2264 100),Z3439⟩,⟨(R u90 Z466 90),(R u32 Z1485 32),Z2488,Z3759⟩,⟨(R u7 Z695 7),Z1763,(R u50 Z2770 50),Z3929⟩,⟨Z994,(R u7 Z1968 7),Z3158,Z4037⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1260 121),(R Z2326 u125 125),Z3550⟩,⟨Z528,(R u32 (R u27 Z1539 27) 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3803⟩,⟨Z739,(R u100 Z1837 100),Z2823,Z3952⟩,⟨Z1034,Z2011,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),Z2154,Z3327⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1383 27),(R u48 Z2387 48),Z3645⟩,⟨Z612,(R u32 Z1608 32),(R u100 Z2683 100),Z3877⟩,⟨(R u65 Z837 65),Z1889,(R u120 Z2890 120),Z3987⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1130 7),(R (R Z2217 u105 105) u123 123),Z3385⟩,⟨(R Z417 u105 105),Z1462,Z2425,Z3716⟩,⟨(R u70 Z664 70),(R Z1687 u105 105),Z2739,Z3904⟩,⟨(R u27 Z916 27),(R u70 Z1940 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4014⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z1193 120),Z2287,Z3446⟩,⟨(R u27 Z484 27),(R u90 Z1512 90),(R u57 (R u50 Z2497 50) 57),Z3764⟩,⟨Z709,(R u100 Z1775 100),(R u120 Z2783 120),Z3935⟩,⟨Z1002,(R u7 Z1976 7),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4043⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u90 Z1309 90),Z2361,Z3577⟩,⟨Z563,(R u32 Z1544 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3824⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1846 100),(R u120 Z2834 120),Z3961⟩,⟨Z1041,(R u120 (R u100 Z2049 100) 120),Z3257,(R Z4120 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R (R Z2166 u105 105) u122 122),Z3335⟩,⟨Z368,(R u90 Z1417 90),(R u48 Z2392 48),Z3665⟩,⟨Z619,(R (R u32 Z1612 32) u64 64),(R u100 Z2693 100),Z3881⟩,⟨(R Z866 u26 26),(R Z1900 u69 69),(R u120 Z2902 120),Z3996⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1146 71),(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨(R Z442 u26 26),(R Z1476 u125 125),(R Z2431 u112 112),Z3722⟩,⟨(R u70 Z674 70),(R u50 Z1701 50),(R Z2748 u125 125),Z3917⟩,⟨(R Z945 u91 91),(R u70 Z1949 70),Z3096,Z4022⟩⟩,⟨⟨(R u70 Z274 70),(R u57 (R u27 Z1229 27) 57),(R (R Z2300 u46 46) u61 61),Z3488⟩,⟨Z501,Z1517,(R u121 Z2528 121),Z3780⟩,⟨(R u71 Z721 71),Z1786,(R u120 Z2794 120),Z3940⟩,⟨Z1008,(R u71 Z1993 71),Z3204,Z4079⟩⟩,⟨⟨(R u71 Z308 71),(R (R u90 Z1319 90) u122 122),Z2372,Z3591⟩,⟨Z577,(R u27 Z1552 27),(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨Z792,(R u100 Z1850 100),(R u120 Z2838 120),Z3969⟩,⟨(R Z1051 u69 69),(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125),Z4126⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1102 70),Z2170,Z3352⟩,⟨(R u1 Z379 1),Z1434,Z2396,Z3691⟩,⟨(R Z628 u69 69),(R u1 Z1647 1),Z2710,Z3885⟩,⟨(R Z894 u114 114),(R u6 Z1909 6),(R u120 Z2907 120),Z4004⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1153 71),(R u100 Z2257 100),Z3425⟩,⟨(R u90 Z453 90),(R Z1480 u125 125),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3737⟩,⟨Z682,(R u100 Z1730 100),Z2753,Z3921⟩,⟨(R Z973 u52 52),Z1958,(R (R Z3100 u122 122) u123 123),(R Z4029 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1235 57),Z2311,Z3521⟩,⟨(R Z521 u91 91),Z1534,(R Z2537 u114 114),Z3787⟩,⟨(R u71 Z729 71),(R u100 Z1829 100),Z2818,Z3944⟩,⟨(R Z1025 u5 5),(R u71 Z2002 71),(R (R Z3209 u122 122) u125 125),Z4085⟩⟩,⟨⟨(R u71 Z312 71),(R (R u27 Z1344 27) u59 59),(R Z2378 u112 112),Z3614⟩,⟨Z583,(R (R Z1581 u91 91) u96 96),(R Z2644 u123 123),Z3854⟩,⟨Z814,Z1866,Z2843,Z3975⟩,⟨(R u6 Z1060 6),(R u57 Z2081 57),(R u120 Z3301 120),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R (R Z2141 u44 44) u58 58),Z3320⟩,⟨(R u7 (R u6 Z317 6) 7),Z1375,(R u48 Z2384 48),Z3635⟩,⟨(R Z602 u5 5),(R u32 Z1590 32),(R u120 Z2680 120),Z3874⟩,⟨(R u65 Z832 65),Z1881,Z2850,Z3980⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1122 7),(R Z2196 u59 59),Z3380⟩,⟨(R u65 Z405 65),(R Z1454 u61 61),Z2421,Z3710⟩,⟨(R u6 Z647 6),(R u65 Z1679 65),Z2729,Z3901⟩,⟨Z905,(R u6 Z1924 6),(R u57 Z2926 57),Z4011⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1168 32),Z2265,Z3441⟩,⟨Z469,Z1491,(R u57 (R u50 Z2490 50) 57),Z3760⟩,⟨(R u7 Z697 7),(R Z1768 u36 36),(R u50 Z2771 50),Z3930⟩,⟨Z999,(R u7 Z1971 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4038⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1261 121),(R (R Z2327 u105 105) u125 125),Z3572⟩,⟨(R Z550 u44 44),(R u32 (R u27 Z1540 27) 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3805⟩,⟨(R u48 Z746 48),(R u100 Z1838 100),Z2824,Z3958⟩,⟨Z1035,(R (R Z2034 u36 36) u56 56),(R (R Z3236 u59 59) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),Z2156,Z3328⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1392 32),(R u48 Z2388 48),Z3651⟩,⟨Z613,(R (R u32 Z1609 32) u64 64),(R u120 (R u100 Z2690 100) 120),Z3878⟩,⟨Z845,Z1890,(R u120 Z2893 120),Z3988⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1139 71),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨Z421,Z1466,Z2427,Z3718⟩,⟨(R u70 Z667 70),Z1693,Z2742,Z3906⟩,⟨Z928,(R u70 Z1941 70),(R u121 Z2943 121),Z4015⟩⟩,⟨⟨(R u70 Z271 70),(R u120 Z1202 120),Z2294,Z3460⟩,⟨(R u27 Z490 27),(R u90 Z1513 90),(R u57 Z2499 57),Z3775⟩,⟨(R u71 Z714 71),(R u100 Z1777 100),Z2787,Z3936⟩,⟨Z1003,(R u7 Z1977 7),Z3198,(R Z4045 u60 60)⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1312 90),Z2362,Z3578⟩,⟨Z574,(R u27 Z1547 27),Z2594,Z3830⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1847 100),(R u120 Z2835 120),Z3962⟩,⟨Z1043,(R u57 Z2067 57),(R (R Z3258 u123 123) u125 125),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4165 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R (R Z2167 u105 105) u122 122),Z3337⟩,⟨(R u1 Z370 1),Z1421,Z2393,Z3670⟩,⟨Z622,(R (R u32 Z1613 32) u64 64),Z2700,Z3882⟩,⟨(R u90 Z873 90),(R Z1901 u69 69),(R u120 Z2903 120),Z3997⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1148 71),(R u100 Z2251 100),Z3415⟩,⟨(R Z446 u26 26),(R Z1477 u125 125),(R Z2432 u112 112),Z3724⟩,⟨(R u70 Z676 70),(R u50 Z1710 50),(R Z2750 u125 125),Z3918⟩,⟨(R Z950 u91 91),(R u70 Z1950 70),Z3097,Z4023⟩⟩,⟨⟨(R u70 Z275 70),(R u57 (R u27 Z1231 27) 57),(R (R Z2301 u46 46) u61 61),Z3510⟩,⟨Z504,(R u90 Z1525 90),(R u121 Z2529 121),Z3782⟩,⟨(R u71 Z723 71),Z1798,(R Z2804 u114 114),Z3941⟩,⟨Z1013,(R u71 Z1997 71),(R (R Z3205 u122 122) u125 125),Z4080⟩⟩,⟨⟨(R u71 Z309 71),(R (R u90 Z1320 90) u122 122),Z2374,Z3593⟩,⟨Z578,(R u27 Z1553 27),(R Z2620 u59 59),Z3839⟩,⟨(R u1 Z798 1),(R u100 Z1851 100),(R u120 Z2839 120),Z3970⟩,⟨(R Z1053 u69 69),(R u57 Z2076 57),Z3291,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1103 70),(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨(R u1 Z382 1),Z1449,Z2398,Z3692⟩,⟨Z633,(R u1 Z1653 1),(R Z2721 u61 61),Z3886⟩,⟨Z898,(R u6 Z1912 6),(R u120 Z2908 120),Z4005⟩⟩,⟨⟨Z141,(R u71 Z1155 71),(R u100 Z2258 100),Z3432⟩,⟨(R u90 Z457 90),Z1481,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3739⟩,⟨Z686,(R Z1744 u114 114),(R u50 Z2758 50),Z3922⟩,⟨(R Z976 u52 52),(R u7 Z1962 7),(R (R Z3101 u122 122) u123 123),Z4030⟩⟩,⟨⟨(R u70 Z279 70),(R u121 (R u90 Z1249 90) 121),Z2317,Z3531⟩,⟨(R Z525 u91 91),(R u32 (R u27 Z1535 27) 32),(R u50 Z2547 50),Z3789⟩,⟨(R u71 Z730 71),(R u100 Z1830 100),Z2819,Z3945⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z3211,(R Z4087 u60 60)⟩⟩,⟨⟨(R u71 Z313 71),(R (R u27 Z1345 27) u59 59),(R Z2379 u112 112),Z3615⟩,⟨Z590,(R (R Z1582 u91 91) u96 96),(R Z2645 u123 123),Z3861⟩,⟨(R u65 Z821 65),Z1869,Z2844,Z3976⟩,⟨(R u6 Z1063 6),(R u57 Z2083 57),(R (R Z3313 u96 96) u112 112),Z4134⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
