import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136350717116456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218155) (lf 6241755205) (lf 136905574121656)) (node (node (lf 1695919) (lf 138554572243056) (lf 1695919) (lf 1695919)) (lf 9002857885867424759956) (lf 991319) (lf 3391797)) (node (lf 102815008792731) (lf 68723570860061) (lf 1053968771877191842) (lf 3441009)) (node (lf 3557105701) (lf 6644392003) (lf 1080994218401956012) (lf 12885426183))) (node (node (node (lf 1122437) (lf 117660227125306) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 7449731143) (lf 17114718399)) (node (lf 10403111059) (lf 8120639541) (lf 990912328639266970) (lf 3277119)) (node (lf 12684861595) (lf 139100906021037) (lf 136905372803303) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 112163408068740) (lf 132507192058063) (lf 2080775))) (node (node (node (lf 6198790635083801870468) (lf 17047224384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 132505178579145) (lf 3227913)) (node (lf 47830433718291) (lf 106115288703145) (lf 1794263) (lf 3244369)) (node (lf 1319071) (lf 4362592287) (lf 13355938164705535475786) (lf 11274616837)) (node (lf 8560118009301034123428) (lf 7896134315035445444742) (lf 1657386792662171696) (lf 14630469649))) (node (node (node (lf 1679517) (lf 126458467762266) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 14698569875) (lf 3277083)) (node (lf 101715094462613) (lf 11584834534455804051482) (lf 14832771233) (lf 3457381)) (node (lf 12953329817) (lf 11806208975238779568176) (lf 7315742765) (lf 16107044869)) (node (lf 129205167055019) (lf 1663051) (lf 2007267) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 14832738507) (lf 208915598770236)) (node (node (lf 401425) (lf 17047715964) (lf 401425) (lf 401425)) (lf 3825524759) (lf 8120885273) (lf 3522869)) (node (lf 837756402579759250) (lf 68723839311917) (lf 195719646969892) (lf 3359091)) (node (lf 99517413531813) (lf 15235326147) (lf 62129856929895) (lf 14362402902))) (node (node (node (lf 73735) (lf 131953878499386) (lf 73735) (lf 73735)) (lf 16040452267) (lf 16040730831) (lf 3195139)) (node (lf 7748434236364146507923) (lf 3825541145) (lf 68725718605901) (lf 3440961)) (node (lf 14832378013) (lf 139101174472885) (lf 136904835915945) (lf 3391869)) (node (lf 127005338427555) (lf 56630151012419) (lf 140203773485287) (lf 11274616849))) (node (node (node (lf 368657) (lf 128656283091016) (lf 368657) (lf 368657)) (lf 132504104607917) (lf 1728595) (lf 3260685)) (node (lf 5838725143) (lf 136901614280873) (lf 1761487) (lf 3408215)) (node (lf 1302679) (lf 106115691405471) (lf 129207851638955) (lf 12482723845)) (node (lf 8560118009301034107016) (lf 40136939708425) (lf 1657386792527724592) (lf 16107044881))) (node (node (node (lf 385041) (lf 138553095848026) (lf 385041) (lf 385041)) (lf 12550824099) (lf 679957) (lf 3309861)) (node (lf 6789122479188201341064) (lf 855787295844221098) (lf 876643) (lf 3408231)) (node (lf 3422855203) (lf 106115557171377) (lf 8389501005) (lf 16912523388)) (node (lf 1417261) (lf 58829979607107) (lf 1859763) (lf 136349643374616)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 15906513101) (lf 139104664527069)) (node (lf 1450129) (lf 1396149973103820838) (lf 8120770585) (lf 3473719)) (node (lf 2214830107) (lf 95509714830349899919622172) (lf 1612349146651181094) (lf 3506547)) (node (lf 810742502202318980) (lf 1613893) (lf 62129856897071) (lf 15704342535))) (node (node (node (lf 1122439) (lf 109964048269376) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 16040714439) (lf 3326211)) (node (lf 3556941843) (lf 35737953542169) (lf 14832853197) (lf 3457347)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 132506789159081) (lf 3539325)) (node (lf 26940786663461) (lf 98531217785703672605851654) (lf 140203773485231) (lf 12482723857))) (node (node (node (lf 630829) (lf 17047289928) (lf 630829) (lf 630829)) (lf 1466419) (lf 679955) (lf 3211535)) (node (lf 711652314142883974) (lf 136902151184537) (lf 2089119) (lf 3391835)) (node (lf 35736342732825) (lf 140200551866543) (lf 1062978719843958954) (lf 13422862408)) (node (lf 10994520702001000833058) (lf 114912455614601) (lf 8892402629997261095088) (lf 2080785))) (node (node (node (lf 1302673) (lf 136354877866086) (lf 1302673) (lf 1302673)) (lf 11363464596172608782372) (lf 761925) (lf 3424553)) (node (lf 828750302635278472) (lf 855786745484361882) (lf 6913024067) (lf 3359083)) (node (lf 11476983971) (lf 7121298999747529801888) (lf 132507057873101) (lf 1187975)) (node (lf 3288703013) (lf 129206375243971) (lf 16712114357) (lf 102265856147496)))) (node (node (node (node (lf 73733) (lf 138550545711156) (lf 73733) (lf 73733)) (lf 7449468967) (lf 8707854109071898132676) (lf 139104597409980)) (node (lf 1812127763) (lf 1515577) (lf 1558296054712647706) (lf 3391803)) (node (lf 4093878293) (lf 139101174472891) (lf 1071984270166999206) (lf 3408249)) (node (lf 56628003282983) (lf 5167980613) (lf 140203907735787) (lf 16643981319))) (node (node (node (lf 1122313) (lf 128655746220096) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 114912858317001) (lf 3514795)) (node (lf 99516339658901) (lf 35737953443865) (lf 139103053766813) (lf 3342663)) (node (lf 4228112407) (lf 1564735) (lf 1117024664621220008) (lf 139269)) (node (lf 10920724719606218145800) (lf 127007486189767) (lf 9372026984762097385646) (lf 13422362641))) (node (node (node (lf 1679505) (lf 131955757547606) (lf 1679505) (lf 1679505)) (lf 3557187603) (lf 14698602707) (lf 3490067)) (node (lf 2214797335) (lf 1531963) (lf 1144034166482518174) (lf 3514795)) (node (lf 12953329823) (lf 1144019321196232862) (lf 68727060930667) (lf 15435874309)) (node (lf 102815948431523) (lf 936859236700815496) (lf 811091) (lf 102264782405656))) (node (node (node (lf 1433735) (lf 136355146301546) (lf 1433735) (lf 1433735)) (lf 11363464596172608667668) (lf 1761367) (lf 3244331)) (node (lf 50031738724379) (lf 68723839311931) (lf 15504007363) (lf 3342701)) (node (lf 2751766563) (lf 869299194036617376) (lf 139104396091597) (lf 12080021511)) (node (lf 90673421238059478307651620) (lf 981897982156300482) (lf 136905641238713) (lf 119858042454056))))) (node (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 7315628109) (lf 16712007864)) (node (node (lf 927837191354318982) (lf 17047617648) (lf 927837191354318982) (lf 927837191354318982)) (lf 9002839869819446395028) (lf 712729) (lf 3424565)) (node (lf 120409073885339) (lf 35738221977645) (lf 7315677221) (lf 3457393)) (node (lf 3557138469) (lf 97322144410151951708749891) (lf 1135037413930401964) (lf 12886007872))) (node (node (node (lf 1220741) (lf 119859250413626) (lf 1220741) (lf 1220741)) (lf 16040468655) (lf 14027448523) (lf 17114710206)) (node (lf 12013723795) (lf 4362543145) (lf 1810525) (lf 3350935)) (node (lf 14832345243) (lf 139100906021021) (lf 132506789404873) (lf 3187075)) (node (lf 96218610196643) (lf 112163609419908) (lf 132507192058031) (lf 2080903))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 16174948557) (lf 3178765)) (node (lf 5838675991) (lf 106115288703129) (lf 1794255) (lf 3391829)) (node (lf 12819095707) (lf 4228341791) (lf 13355938164705535475754) (lf 11275378728)) (node (lf 8560081976655523119240) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 15435874321))) (node (node (node (lf 1679533) (lf 128657491050586) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 981902380672499858) (lf 3178785)) (node (lf 101715094462601) (lf 11584825526706189451290) (lf 14765654176) (lf 3506533)) (node (lf 7084274890716363292816) (lf 11806208975238779568160) (lf 8389533805) (lf 16107217008)) (node (lf 129205167022243) (lf 50033081294923) (lf 2007251) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 109963242962996) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 15906480331) (lf 208915598639164)) (node (lf 663569) (lf 4228276263) (lf 991305) (lf 3359031)) (node (lf 981871590655615122) (lf 68723839311901) (lf 195720318058532) (lf 3391859)) (node (lf 774711505958748292) (lf 13624729795) (lf 62129856929871) (lf 14630838362))) (node (node (node (lf 188423) (lf 136351925076026) (lf 188423) (lf 188423)) (lf 12819226791) (lf 13893198023) (lf 3219847)) (node (lf 1220629) (lf 8120639529) (lf 68725718605853) (lf 3473729)) (node (lf 12684861589) (lf 139101174472877) (lf 128108608430249) (lf 3416479)) (node (lf 783718705347707014) (lf 56630687883331) (lf 131407411994831) (lf 11275477032))) (node (node (node (lf 630801) (lf 131954818023496) (lf 630801) (lf 630801)) (lf 132504104607913) (lf 712787) (lf 3293453)) (node (lf 87421443301523) (lf 136901614280857) (lf 2089175) (lf 3424599)) (node (lf 1564831) (lf 140200686117051) (lf 1071986469458690250) (lf 12483338298)) (node (lf 1400875) (lf 5436416069) (lf 132507057856721) (lf 16643981329))) (node (node (node (lf 647185) (lf 17047437402) (lf 647185) (lf 647185)) (lf 12550824083) (lf 6241804357) (lf 3211559)) (node (lf 720660063086346376) (lf 855787295844221082) (lf 811075) (lf 3424615)) (node (lf 6644129827) (lf 106115557171361) (lf 8389500973) (lf 2080773)) (node (lf 3288703019) (lf 12175328513094859710530) (lf 1728691) (lf 138548666662936)))) (node (node (node (node (lf 1597603) (lf 128654940913716) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 14832738501) (lf 139104664527037)) (node (lf 1712273) (lf 1396149973103820822) (lf 1794139) (lf 3506487)) (node (lf 1946378261) (lf 106115557187765) (lf 1612345298024710182) (lf 3539315)) (node (lf 1368103) (lf 4899512387) (lf 61030076833871) (lf 15704580202))) (node (node (node (lf 1237127) (lf 117660629778496) (lf 1237127) (lf 1237127)) (lf 35737416622121) (lf 1958095) (lf 3416479)) (node (lf 3556974613) (lf 66524816023605) (lf 16980353243) (lf 3211591)) (node (lf 2214846487) (lf 7084401006900703232156) (lf 136904835670185) (lf 3383707)) (node (lf 10920724719606218145828) (lf 118210990497987) (lf 140203773452495) (lf 12483436602))) (node (node (node (lf 9887797121271134814212) (lf 119861129461846) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 434227) (lf 6107619411) (lf 3260687)) (node (lf 963857191877664902) (lf 136901614182553) (lf 17114554583) (lf 3440987)) (node (lf 10625473221738958618640) (lf 140200551866527) (lf 1071985919098699946) (lf 14362001413)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 1085498367919390896) (lf 2080913))) (node (node (node (lf 1433745) (lf 138553901154406) (lf 1433745) (lf 1433745)) (lf 11363464596172608782356) (lf 761877) (lf 3457321)) (node (lf 828750302635262088) (lf 1548349) (lf 7181459523) (lf 3391851)) (node (lf 15235113123) (lf 869299194305118384) (lf 132507057873069) (lf 10201653272)) (node (lf 4094042157) (lf 129207314784459) (lf 16980549813) (lf 105564391079976)))) (node (node (node (node (lf 172037) (lf 17047126068) (lf 172037) (lf 172037)) (lf 7449600047) (lf 5436465223) (lf 139104597278908)) (node (lf 82814444134824463330082835) (lf 4362543157) (lf 14832853147) (lf 3440955)) (node (lf 6241361941) (lf 103916399665325) (lf 1044962122311188646) (lf 3424633)) (node (lf 6912548903) (lf 598085) (lf 132507192090831) (lf 16644104312))) (node (node (node (lf 40134926082057) (lf 131954281152576) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 132505178595529) (lf 3547567)) (node (lf 702645114753925252) (lf 66524816023593) (lf 16980353229) (lf 3490121)) (node (lf 10805829787) (lf 4362592315) (lf 1925227) (lf 1089553)) (node (lf 10920724719606218129416) (lf 127008023060679) (lf 1974385) (lf 13422960712))) (node (node (node (lf 1286277) (lf 136353804124246) (lf 1286277) (lf 1286277)) (lf 483379) (lf 14430134467) (lf 3424537)) (node (lf 2214797333) (lf 34638710399019) (lf 1810641) (lf 3375461)) (node (lf 106113677893785) (lf 1581121) (lf 62129722712109) (lf 15436128358)) (node (lf 129205167038635) (lf 1044945627757707400) (lf 811059) (lf 105563317338136))) (node (node (node (lf 1695879) (lf 138554169589866) (lf 1695879) (lf 1695879)) (lf 103916265447603) (lf 1540278906820018198) (lf 3309867)) (node (lf 50031738740763) (lf 33539064504349) (lf 15504007331) (lf 3285391)) (node (lf 3557072931) (lf 869298094524989600) (lf 139104396091565) (lf 12080701492)) (node (lf 11879686315) (lf 1053962173398221003) (lf 16712106216) (lf 126455112319016))))) (node (node (node (node (node (lf 1335429) (lf 17047027752) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 14027432139) (lf 2072701)) (node (node (lf 139273) (lf 138555109113976) (lf 139273) (lf 139273)) (lf 9002857884217955877012) (lf 8120885321) (lf 3473717)) (node (lf 120409073901723) (lf 35738221977629) (lf 195720318304324) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 13356277955) (lf 1135039063399170220) (lf 13422878792))) (node (node (node (lf 1351813) (lf 126456320278586) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 14027448519) (lf 3162371)) (node (lf 12013756563) (lf 4362543129) (lf 8389369947) (lf 3375425)) (node (lf 10805813397) (lf 106115557138605) (lf 132506789404841) (lf 3219847)) (node (lf 127004935774371) (lf 1630279) (lf 140203907735759) (lf 10200743953))) (node (node (node (lf 7379454313395251101828) (lf 119860189937736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 16174948553) (lf 3195149)) (node (lf 2080563219) (lf 136902151184565) (lf 2089179) (lf 3424597)) (node (lf 1302683) (lf 11732417495893935505438) (lf 131407546245323) (lf 12080021509)) (node (lf 8560118005452542083208) (lf 1646665) (lf 13577312605488510795824) (lf 15436226662))) (node (node (node (lf 918828892453732484) (lf 131956025983066) (lf 918828892453732484) (lf 918828892453732484)) (lf 12148170915) (lf 761939) (lf 3277089)) (node (lf 101715094446217) (lf 103916399648923) (lf 1859683) (lf 3539301)) (node (lf 2617548835) (lf 11806208975238511067168) (lf 7584194637) (lf 16643981317)) (node (lf 837765199746654370) (lf 58829979623499) (lf 2007219) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 14027432133) (lf 1711436585126035516)) (node (lf 1187977) (lf 3422871575) (lf 598041) (lf 3408183)) (node (lf 981886983952621714) (lf 68723570810925) (lf 1892455) (lf 3424627)) (node (lf 810740302977712260) (lf 15235375299) (lf 62129856929839) (lf 15435874311))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 16040452263) (lf 1695947) (lf 3227907)) (node (lf 29138736029715) (lf 8120639513) (lf 8389369933) (lf 3522881)) (node (lf 14832345237) (lf 139101174472861) (lf 136905372803273) (lf 3441021)) (node (lf 1035923583015338118) (lf 56630687948871) (lf 131407411994799) (lf 12080021521))) (node (node (node (lf 368645) (lf 136352864600136) (lf 368645) (lf 368645)) (lf 7084346957107568115856) (lf 745555) (lf 3326221)) (node (lf 118207768879251) (lf 106115288604825) (lf 1761439) (lf 3490135)) (node (lf 1318945) (lf 140200686117039) (lf 1071986469458690218) (lf 12885991488)) (node (lf 58827831877675) (lf 12101424440460528091144) (lf 1085498367919587536) (lf 16644186232))) (node (node (node (lf 385055) (lf 128658296356966) (lf 385055) (lf 385055)) (lf 1482805) (lf 6241804309) (lf 3375401)) (node (lf 828750302635278484) (lf 855787295844155546) (lf 811043) (lf 3457383)) (node (lf 11208532131) (lf 106115557105825) (lf 110016824881924623630434348) (lf 2080901)) (node (lf 3020251173) (lf 129206509478091) (lf 134155586912434) (lf 17046896664)))) (node (node (node (node (lf 873787397950718084) (lf 131953475846196) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 15906480325) (lf 139104127525053)) (node (lf 1204243) (lf 1396146674166186006) (lf 51133398278171) (lf 3522871)) (node (lf 4093911069) (lf 106115557187757) (lf 128108608643271) (lf 3252619)) (node (lf 2751782947) (lf 5167947843) (lf 61030076833839) (lf 16107044871))) (node (node (node (lf 1368199) (lf 119859653066816) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 1712209) (lf 3449251)) (node (lf 3557007381) (lf 31339638497305) (lf 14832853149) (lf 3227975)) (node (lf 2080595991) (lf 9298023808194401632412) (lf 1080992019110232232) (lf 1089543)) (node (lf 10920688686960707141640) (lf 127007083520195) (lf 140203773452463) (lf 12885426193))) (node (node (node (lf 1286289) (lf 126458199326806) (lf 1286289) (lf 1286289)) (lf 3959857203) (lf 6107586627) (lf 3293455)) (node (lf 963857191810515078) (lf 864792845361676440) (lf 17114521807) (lf 3490139)) (node (lf 106113677910169) (lf 864796144299262110) (lf 1941613) (lf 14362386518)) (node (lf 102816082665643) (lf 128107132035209) (lf 1085498367650955440) (lf 92369177608216))) (node (node (node (lf 1695889) (lf 17047535718) (lf 1695889) (lf 1695889)) (lf 11363446580124630417428) (lf 565269) (lf 3522857)) (node (lf 1269787) (lf 35738222026805) (lf 7181459491) (lf 3441003)) (node (lf 8338730055520019054755) (lf 869299194305118368) (lf 139104127639757) (lf 11274616839)) (node (lf 7315234853) (lf 129207314800843) (lf 2039929) (lf 109962437656616)))) (node (node (node (node (lf 303109) (lf 105565599039546) (lf 303109) (lf 303109)) (lf 11879702699) (lf 5302214727) (lf 139104060407996)) (node (lf 10134659219) (lf 3825639465) (lf 14698569883) (lf 3522875)) (node (lf 10805813403) (lf 103916399665309) (lf 1071984270166769830) (lf 3449251)) (node (lf 6912532515) (lf 630853) (lf 132507192090799) (lf 16912449543))) (node (node (node (lf 79791760533807327459983364) (lf 136352327729216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783085) (lf 16174948559) (lf 3383707)) (node (lf 810733704834072708) (lf 66524816023577) (lf 16980353181) (lf 3342667)) (node (lf 10805829783) (lf 35738356244511) (lf 61030211084331) (lf 1187973)) (node (lf 101716705222793) (lf 127008023044291) (lf 62129856946225) (lf 14362001425))) (node (node (node (lf 1417349) (lf 138552827412566) (lf 1417349) (lf 1417349)) (lf 417827) (lf 14430134419) (lf 3162395)) (node (lf 84626873552489231146975240) (lf 94902964506261946789871642) (lf 1810593) (lf 3391845)) (node (lf 10805813401) (lf 35738356260913) (lf 8389501035) (lf 15704342533)) (node (lf 102816082649251) (lf 1044949476249747592) (lf 679987) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 17047568490) (lf 1433759) (lf 1433759)) (lf 6936804533563976614036) (lf 118211594469526) (lf 3457325)) (node (lf 50031738707987) (lf 68723570860085) (lf 15772442819) (lf 3375473)) (node (lf 29140078370853) (lf 4765294659) (lf 1135039063399416012) (lf 12482723847)) (node (lf 11611234469) (lf 7315497035) (lf 136905574121656) (lf 128654135607336))))) (node (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 13758980293) (lf 208915598770268)) (node (node (lf 270353) (lf 17047683192) (lf 270353) (lf 270353)) (lf 9002857885867424645268) (lf 5839069209) (lf 3506485)) (node (lf 120409073868947) (lf 68723839311925) (lf 195720318304292) (lf 3539313)) (node (lf 99517145063587) (lf 13624713411) (lf 1957999) (lf 14362001415))) (node (node (node (lf 1613957) (lf 128655343566906) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 1712335) (lf 3187075)) (node (lf 14161240211) (lf 8120705081) (lf 6241869853) (lf 3408193)) (node (lf 12684894365) (lf 106115557138589) (lf 136904835915977) (lf 3375485)) (node (lf 127005338443943) (lf 56630687899719) (lf 140203907735727) (lf 10201735192))) (node (node (node (lf 237585) (lf 126457259802696) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 8855378520966094717072) (lf 3244301)) (node (lf 5838659603) (lf 101716973658265) (lf 1794207) (lf 3490133)) (node (lf 12819095703) (lf 106115691405487) (lf 130307900137643) (lf 12080685108)) (node (lf 8560118009301034123400) (lf 44535120453701) (lf 1657386792661942320) (lf 15704342545))) (node (node (node (lf 253969) (lf 136354072559706) (lf 253969) (lf 253969)) (lf 12148170899) (lf 680005) (lf 3227941)) (node (lf 101715631349897) (lf 103916399583387) (lf 843875) (lf 3359079)) (node (lf 2885984291) (lf 11806208974138999439392) (lf 7584194605) (lf 16644087928)) (node (lf 1053937981860438178) (lf 58829979639883) (lf 1859795) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 119858847760436) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 14832771277) (lf 1711436585126035516)) (node (lf 1319057) (lf 4228177943) (lf 991257) (lf 3424567)) (node (lf 1286173) (lf 68723570810909) (lf 1612349146651181126) (lf 3473779)) (node (lf 810742502000967812) (lf 8338874188302428700867) (lf 62129856897103) (lf 15436144742))) (node (node (node (lf 581639) (lf 17047175226) (lf 581639) (lf 581639)) (lf 16040583343) (lf 1695943) (lf 3293443)) (node (lf 1946329107) (lf 35737953542185) (lf 8389369885) (lf 3547567)) (node (lf 14832607389) (lf 139100905971885) (lf 136905372803241) (lf 3473789)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 140203773485263) (lf 12080783412))) (node (node (node (lf 368669) (lf 138551887888456) (lf 368669) (lf 368669)) (lf 8855234388183685070992) (lf 680003) (lf 3162383)) (node (lf 118208171548823) (lf 136902151184553) (lf 2089167) (lf 3359067)) (node (lf 35736342749209) (lf 140200686117023) (lf 1071986469458493610) (lf 13422362629)) (node (lf 58827831861283) (lf 110514274869385) (lf 1085498367919587504) (lf 16912449553))) (node (node (node (lf 9961593105864873607174) (lf 131956831289446) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538930286629) (lf 5570600981) (lf 3408169)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 7181492323) (lf 3539303)) (node (lf 11476967587) (lf 106115288670369) (lf 139104396091627) (lf 139271)) (node (lf 7315234859) (lf 120410282221763) (lf 16980582645) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 4228243499) (lf 15906611405) (lf 139104597410012)) (node (lf 1812111379) (lf 1396149973103722518) (lf 1558296054712647754) (lf 3359035)) (node (lf 6241394717) (lf 106115557187741) (lf 1071984270166999238) (lf 3375481)) (node (lf 3154452519) (lf 565315) (lf 132507192090855) (lf 16107233392))) (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 12396576851988690042896) (lf 3482023)) (node (lf 99516071190675) (lf 66524279119913) (lf 139103053766861) (lf 3293511)) (node (lf 4228112411) (lf 9298023808193998979228) (lf 1117020816129196200) (lf 1106053)) (node (lf 10920724715757726105608) (lf 118211393167559) (lf 9372026984762365821102) (lf 12886089792))) (node (node (node (lf 1417361) (lf 128657222615126) (lf 1417361) (lf 1417361)) (lf 3557187619) (lf 6107586579) (lf 3424531)) (node (lf 1253401) (lf 1116998273120665752) (lf 17114521759) (lf 3318163)) (node (lf 10805829785) (lf 1144019871287591070) (lf 7584194667) (lf 14630821978)) (node (lf 129204361732267) (lf 1044949476249747652) (lf 1085497268139327664) (lf 98966247473176))) (node (node (node (lf 1302663) (lf 131957099724906) (lf 1302663) (lf 1302663)) (lf 11363464594523139899412) (lf 1531274456344330260) (lf 3162411)) (node (lf 50029859676187) (lf 35738222026797) (lf 15772475619) (lf 3457387)) (node (lf 1351717) (lf 869299194305052832) (lf 139104127639725) (lf 11275395112)) (node (lf 7315365933) (lf 129207314768067) (lf 25233924152) (lf 117659019165736)))) (node (node (node (node (lf 565253) (lf 109963645616186) (lf 565253) (lf 565253)) (lf 11879702695) (lf 7449731147) (lf 1139544861982818492)) (node (lf 10403094675) (lf 3825639449) (lf 14698504347) (lf 3178813)) (node (lf 10537361557) (lf 139100906021045) (lf 1071983720075411622) (lf 3473785)) (node (lf 6912598055) (lf 112713432342723) (lf 140203907735783) (lf 16912539772))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 14027432137) (lf 3211529)) (node (lf 1237015) (lf 66524279021593) (lf 1135028616763637916) (lf 3178833)) (node (lf 12819112095) (lf 4362592303) (lf 59930565173291) (lf 10201636888)) (node (lf 6789194545579406164104) (lf 127008023109831) (lf 1657386792662171728) (lf 14362484822))) (node (node (node (lf 1417373) (lf 17047404630) (lf 1417373) (lf 1417373)) (lf 417811) (lf 14698569923) (lf 3244315)) (node (lf 88520954929301) (lf 11584834534455804051498) (lf 1712289) (lf 3424613)) (node (lf 12953329821) (lf 96716463925156082222497824) (lf 7315742797) (lf 15704563818)) (node (lf 129204361715875) (lf 1044949476249731208) (lf 203416228479026) (lf 117657945423896))) (node (node (node (lf 1695903) (lf 136355548954736) (lf 1695903) (lf 1695903)) (lf 9002857885867424759972) (lf 712777) (lf 3375413)) (node (lf 10404368998033204142098) (lf 68723570860077) (lf 15772442787) (lf 3408241)) (node (lf 3020234789) (lf 5033746499) (lf 1135039063399415980) (lf 12483354682)) (node (lf 12684992683) (lf 5436448837) (lf 16712106168) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e15082a71011 0x1c5a446c1a50a35 0x177c2fb87090e66 0x224631a872c911f) (w 0x194403748938c0e 0x18a43928650912b 0x67c44bc00100de 0xc1c3044899833a)) (q (w 0xbaa44ec5631137 0x19244fc2630626 0x1a2a2bac5770aea 0x228e38b88a18e66) (w 0x1c8c32148a58522 0x4453c0530c4a 0x189631280009153 0x1912455c5890a21))) (q (q (w 0x1944322c0530c56 0x22b611581748ca3 0x154c106840b00c9 0xc8c2ba48af8a9a) (w 0x22ce25b80649163 0x229e0008183114d 0x18ac05886290001 0x22de27b85ec916b)) (q (w 0x22e6319868104e5 0xa4a45dc19b0521 0x18dc37048bd8186 0xbaa460c505117f) (w 0x1c1437648c38692 0x1c62462c6910ddb 0x232636e88c78e56 0xba2465c40b0c2d)))) (q (q (q (w 0x102c25048cd8bca 0x23461178082919f 0x17b2378c7330de1 0x165c2a948d38be2) (w 0x694294851a91ab 0x13a42ab854291af 0x236e0f1855291b3 0x2468c43111a1)) (q (w 0x18ae315862909d6 0x177a465c4091195 0x139c28348dd889a 0x23861cd850891bf) (w 0x19fc471c7330dcd 0xa740cd82750a26 0xbf413848e584a6 0x164c28748e784aa))) (q (q (w 0x11f2474c3ad09de 0xeec293851b0bce 0x17cc194861891d7 0x231e463868091db) (w 0x146a35ac7150d69 0xb142fe48ef8776 0x1aee31c86ba91e3 0x23ce00e801b04e9)) (q (w 0xb7c34bc63d0d2d 0x23de382871e91eb 0x1c0247cc4e70a11 0x1c5a47dc71b0e3a) (w 0x22fc34248fd91c6 0x139c13a850911ff 0x17c416486009203 0x1b0e39586c29207))))) (q (q (q (q (w 0x192363c6390d8d 0x18ec34449058656 0x241e125837a8d13 0x1ba247bc8f70ce5) (w 0xd2c44f49098c66 0x242e450867e913f 0x188a486c72b0e51 0xb3c2fe490f8b3e)) (q (w 0x1ccc38449118a52 0x19ca489c5df0cfe 0xbe430549158c6e 0x24661258378922f) (w 0x240a48dc56311bd 0x1c6c2fb491d8a66 0x1c74354491f8c6a 0x1c8c32e49218e36))) (q (q (w 0x248e31a871a8cbb 0x1a92492c6db11f1 0x17ea352c68b0e66 0x15ec03249278a5a) (w 0x24ae39586dc9253 0x17fa496c72b0d01 0xc42497c5f1058a 0x24b435343118d3e)) (q (w 0x24c62f885fe8d3f 0x20a499c5210bf5 0xeec28b49358456 0x24e6495866e926f) (w 0x143a49dc4e70a25 0x2244341493d89ce 0x25062bc8928927f 0x23e24a1c5790bad)))) (q (q (q (w 0x182a4a2c01f003a 0x1c743384947927e 0x19d631d86748ce3 0x1d624a4c10705e1) (w 0x17a42a64945928a 0x253617e82e09297 0x253e131831304fd 0x1822483c2c1120d)) (q (w 0x254e17c89518ac6 0x255627783a70a1d 0x194e32986fb0d41 0x24c2350c5211289) (w 0x8ec0dd49318596 0xb2c2f8860092af 0x1b2e38e86ca92b3 0x19ba4adc7330db5))) (q (q (w 0x149c4a2495d8e56 0x257e16585fc928b 0x147a4b0c7190bed 0x168428b49638326) (w 0x259e0d181c492cb 0x25a62eb82230b99 0x24a609484171251 0x19cc31b871f0bed)) (q (w 0x1a064ae86808ce7 0x3c24aec3b90a2d 0x17524b5c2cd02c2 0x22ca4b6c5a50876) (w 0x186419588b38972 0xcb430d496f8c2e 0x15ec2bc88b300ca 0x168c2ea496f92de)))))) (q (q (q (q (q (w 0x25ce20983a092e3 0x145c28d85a30355 0x25924bac013077a 0x232c1fc4965877e) (w 0x168c0d4851892ef 0x2416196890492f3 0x13a4438859710f1 0x101c1d0497b89ce)) (q (w 0xf944544387870e 0x125c07c80fd07d2 0x101e0e681cf0932 0x25f628288930dbd) (w 0x182a4bfc0b304e5 0x15743034981860e 0x189631386249307 0x1c6a313c39b0a09))) (q (q (w 0x190c029471b9126 0x224e17a83628c87 0x18a2328c65100dd 0x155c28246298e4a) (w 0x96c2ef472589d2 0x261e2ae8608930b 0x13a42af839d0a09 0x262e0cd85129313)) (q (w 0x30c4c6c33b0525 0x26461cc8504931f 0xa4a448c8910dbd 0x22444c3499384b6) (w 0x141a4cac505130f 0x141a4cbc6350dbe 0x18ec35649998db6 0x140628085ec8c77)))) (q (q (q (w 0x141a356c4e90a0d 0x1b7638c86330dba 0x18de31b86e10a0d 0x1702370c4b30c35) (w 0x12043e6499b8476 0x267e24187a6933b 0x3524d0c47f0f75 0x268e0388771013a)) (q (w 0x3ca4d2c4810f7d 0x26943e680d30596 0x23403887711346 0x16a40f340d3811e) (w 0x1f4c3d9862305e2 0x66c19c833b0f8a 0x1cc02b82950526 0x1eec1d083d880af))) (q (q (w 0x1b3423d847f074a 0x1edc02b86930c72 0xa6416982d10f56 0x27405080a301e6) (w 0x354129800f0022 0x1c43b880590e7a 0x112c049808f011a 0x267c3d780bf0f7e)) (q (w 0x1efc4ce80d30f7e 0x1c611d81b880af 0xf62039c2cb133d 0x11fc3dd85270786) (w 0x1dc402c873d0742 0x1efc049808d00ea 0xe841ef89a080eb 0x24c04680590e7a))))) (q (q (q (q (w 0x3ac05e801100ea 0x1cf403984830f4e 0x1efc047808d00aa 0x3c44cf405580ae) (w 0x23402b808f00aa 0x1563df899d0f7e 0x15e31e87090bbd 0xbd4170405984a6)) (q (w 0x139c0ce851080e7 0x9d423a850880eb 0x9c447f88e08147 0x1c7437540d38302) (w 0x18f638e868e8c73 0x1444347c9090e15 0x1b6a349c19b0bbe 0x66c28846cd80b2))) (q (q (w 0x1dc605982748dd7 0x15602a84cb0fa5 0x237a345c95b0d15 0x161c31147ab8302) (w 0xce431147b38672 0x1eee12982708f6f 0x143a3dfc4ff11b5 0x9c23e2c58909de)) (q (w 0x247c39647cd8302 0x17da46dc60b0fa7 0x98c17549098e36 0x1bf639986fc923f) (w 0x604398868904e1 0x139c4c5495b8c16 0x17dc2b1871a933b 0x18cc3948606933f)))) (q (q (q (w 0x1ca617e860a8c67 0x1f324d0c5630c1d 0x9c231ac6350d06 0x15643034947928e) (w 0x26962ab86ac9347 0x1c0a4d3c3a71279 0x26a635587038e0a 0x189e27385630c4d)) (q (w 0x1a52052c0a50211 0x161c49e46958d5e 0x196e38e865a9357 0x1bfa36fc71d0dbd) (w 0x1b12319c5bf0c66 0x8ec2e446c58e3a 0x26be0bb88de935b 0x9c24d8c25504e1))) (q (q (w 0x230438749b391fe 0x193e391864e9183 0xe9c2ef868f0a1d 0x26d649c81b68d1f) (w 0x26de27384e910d9 0x26ce0c089b30f55 0x230446e49b9853a 0x169c2ea48c18736)) (q (w 0xd4431148dd8482 0xd449a49bb8b4e 0x1ccc3848984926b 0x261614c85fe8e13) (w 0x17ea385c70b0bbd 0xcec14849bd8bde 0x270615189bf84b6 0x270e41382f91071))))))) (q (q (q (q (q (q (w 0x271603080630665 0x271e25d84bd00c9 0x16024e4c22903cd 0x15fa4e5c06100be) (w 0x22ba2bec57d00c6 0x15fe17882e90242 0x1704304890d0dfd 0x273e2738510939b)) (q (w 0x180a4e8c4450ba9 0x1bf437349d38a66 0x1bf62b189cc8dcf 0x17b24b5c03f12d5) (w 0x98c17449d588b2 0x1bc329834493af 0x253a1a2c58f0b22 0xc6430c46538be2))) (q (q (w 0x252e4a582e893b3 0x2742314c6290001 0x180a4e8c24b0a62 0x10442ea49db8a5e) (w 0x156430449dd8b9e 0x14c36b864a93bf 0x278608d82728c97 0x86e10d82190521)) (q (w 0x1ba4f1c20103cd 0x17cc30c464f8c9e 0x279e0ed82e893cb 0x27a62b8857300c9) (w 0x24a630c89290c35 0xdd24f5c14505d5 0x1cac379411d823a 0x1a0e38e86828de7)))) (q (q (q (w 0x3ca4f6c5470941 0xeec1eb49ef807e 0x1bde38286f693e3 0x17524ecc5ef13b1) (w 0xdea4f9c433084e 0x15bc30c49f582b6 0x276e16789da93ef 0x241e1898161120d)) (q (w 0x147a4fcc16109c5 0x10e41ec49fb877e 0xe1e01383868873 0x62a0c6c0250319) (w 0x940c7418b804a 0xe8e01383a2831f 0x6b21d0c0270741 0x940c841ad806a))) (q (q (w 0x35601980d48323 0x3420d5c0350355 0xdc46840d18066 0x10e018804291a3) (w 0x58a020c0310081 0x2441264163811e 0x246048824e849b 0x2ea05ec0230179)) (q (w 0x24c22340bb8046 0x11601880448127 0xf0a127c0370781 0x9c4b943c1806e) (w 0x111e16286528787 0x235a00cc0190079 0x22c21b403d89f6 0xec601783b0886f))))) (q (q (q (q (w 0x6821d7c02f075d 0x740c241a1805a 0x54e0438152830b 0x25e2329c4f711a9) (w 0xb4c4e948d589f6 0x25562c4895491af 0x2262047c08f1251 0x344ba4899805a)) (q (w 0x25ce27488c09253 0x2316c62d0001 0x18c4000462f8c5e 0x18c632480528003) (w 0x14a323c64700a5 0x195403740538c9a 0x192632c809a80df 0x7e204dc6570135))) (q (q (w 0x1ac41c141f98cfa 0x193638785de8707 0x177a32ac70d0bbd 0x1c4c2ef46578e22) (w 0x7e638281f88bbf 0x1b521c1c7050705 0x1b6432446598db2 0x19f6357869c8c93)) (q (w 0x1a6234ec7330d9d 0x1cac36846998e56 0x1ac6395870a8d5f 0x195204dc71d0135) (w 0x1c8c33b46558e3a 0x190638a86408cef 0x18b2333c7150ccd 0x1bec318462d8e2a)))) (q (q (q (w 0x1ade36b86b68c63 0x1ba317c6d70c5d 0x1a8c000406f8dae 0x14e35180528003) (w 0x52019c0330029 0xc400a407b80f6 0xd601a80148063 0x5201bc0370029)) (q (w 0x1e400a407780ee 0x1a8e3c5801480f3 0x52367c77f0029 0x1e3c00a46d18eee) (w 0x1b5e3b980148dab 0x5236cc77b0029 0x1e4c00a46fb8f0a 0x1c2e3d180148e0b))) (q (q (w 0x52386c79b0029 0x1e0c00a470f8f3e 0x1c4e3c480148e23 0x20a00ac7970029) (w 0x2c04140098012 0x3600680828017 0x62041c7370105 0x10a00cc0850052)) (q (w 0x8402040298042 0x10e01080448083 0x20a018c0210061 0x1d5c35140458e7a) (w 0x1a8e3a586ce8107 0x1b52367c7430da1 0x1cfc36b46d18eb6 0x1b5e3a386d88dab)))))) (q (q (q (q (q (w 0x1c1236cc7510df5 0x1db438546fb8ebe 0x1c2e3b3870c8e0b 0x1c42386c7690e1d) (w 0x1d54389470f8e9a 0x563b180148e23 0x237a389c4f91251 0x1a941b0471582fe)) (q (w 0xcec151819b0522 0x8042a946a584b6 0xa8c1b0471d8a96 0xabc3e647238676) (w 0x149c300472b84aa 0x1cde0c088e68e67 0x1c762a5871d0b09 0x1cf601b80350a3d))) (q (q (w 0x1d2e0128023050d 0x15323abc93f0c11 0x234021476983f6 0xa1c132818a8087) (w 0x13e428b408d8502 0x1dde0a480d48ee7 0x1dee01280230505 0x1dfe402899d10e9)) (q (w 0x1e0e2b1855d10ed 0x14123c2c4e90a09 0x15023c4c9b70aba 0x157443e478b8b12) (w 0x1e4e21783c08f1f 0x1e5e01b803308f9 0x15323cdc9e90a95 0x147a3cfc1e313d2)))) (q (q (q (w 0x51408547a38352 0xab415587d48f9b 0x25d60f1857e9253 0x25e619d82f906c1) (w 0xa424cec1d70a9d 0xbd439549fd84b6 0xaac15087ee8e57 0x2806273885493ff)) (q (w 0x1c64501c4e70d61 0xec400086b8940b 0x17fa1d8c02f083a 0xcb42ba46b985a2) (w 0x2252503c6170c36 0x15840fc441f883e 0x1bc4203854283f3 0x8ec35246f18d3a))) (q (q (w 0x15d448286188d4b 0x282e29385fa9413 0x7e2506c0fd1151 0x5fc17b8237039a) (w 0xbde29085fc83f3 0xb7a2fec2b70bed 0x283e34d86d3080e 0x115c22a80fb112d)) (q (w 0x5f60be82709423 0x1942509c4550d61 0x1be250ac7c30f1a 0x18b2029c56d00a6) (w 0x1144312456d88ae 0x242c39546f9889e 0x176423785089217 0x165c28b446f84ea))))) (q (q (q (q (w 0x28662ba8618942f 0x281c25b84b91411 0x286e0c0850a9413 0x287600680090069) (w 0x9ca50fc14106ed 0x95417d8a21816a 0x289634f82729447 0x13ce22784f30ca9)) (q (w 0x142a513c4e910ad 0x8640d94a298736 0x13a443c4215842a 0x21404481ba9457) (w 0x28b61dd847c8377 0x21024ccc0571331 0x112c42f4a2f8676 0x28ce2f786b89463))) (q (q (w 0x18a251ac17103c9 0x18aa51bc44f08a2 0x148c49b462b89da 0x28ee27380d29473) (w 0x19fa51ec6ed0c99 0x14fc0e948f591ea 0x2906005870a947f 0x3fa521c00b0d9d)) (q (w 0x1b5a04cc1350132 0x1ebc004800d0016 0x66c45285f6826b 0x22962b586088f5f) (w 0xb7a522c56b0e29 0xbfe17f860903de 0x2782523c1cb0a99 0x6da17dc25505f6)))) (q (q (q (w 0x51425049e18302 0x29262738654828b 0x2542525c527126d 0x24fc139495185fa) (w 0x28fe0b58a3e927f 0x27f2526c4e710e9 0x155430f4a4f8336 0x294e245884e94a3)) (q (w 0x1ac252ac48b1061 0xcac4e34a5789de 0x212a52cca071432 0x11fc4264a5b8916) (w 0x297e0c081ba94bb 0x171a530c39b0e49 0x1932531c08b0112 0x132450e4a65917e))) (q (q (w 0x12f452c4a67899a 0x6044d24a07940e 0x296617989b0934b 0x2692534c6df1349) (w 0x213a535c685117e 0x8341994a6d88fe 0xac6158897e94df 0x125a4bfc67d0e61)) (q (w 0x22d2538c7270d3a 0x172227ac4f309ea 0x158c3ff48b58ac6 0x29d624087f694e7) (w 0x7b60b381ed03a5 0xdd2463c8c704e5 0x113424c4a7782c2 0x29ee22184e294f3)))))))) (q (q (q (q (q (q (q (w 0x29f6271836b0bfd 0x29fe248848710b5 0x3ca540c5970a31 0x340194a8382c2) (w 0x13bc4554a858016 0x2b412c82729157 0x253e161894e950f 0x2a2627682570d61)) (q (w 0x285a452c30d1149 0x5ec4534a1789ee 0x13b412b8654914f 0x2a2e532850484af) (w 0x9c2546c14102c5 0x1a0c28385db8bb6 0x5441b34a8f8dbe 0x29944d24a918616))) (q (q (w 0x24ac37f4a6589d2 0x278a54ac99b1527 0x278e48f82ef044e 0x16fc54bc8fb0bed) (w 0x1a9617c86a49533 0xa5414881390689 0xc1c47188a10a22 0x1eac4d9819b0db6)) (q (w 0xbc21a2c25309ce 0x1a3254dc2eb03fe 0x1ac434648b99172 0x1cb436f8504953b) (w 0x2a8622284e2953f 0xf72551c3850781 0x5742714aa5888a 0xcec54e8292954f)))) (q (q (q (w 0xcbc19880649553 0xeac1d688969557 0x2abe29683de955b 0x2ac6030805f0b05) (w 0x183a356c1830d59 0x17fa559c56b0612 0x15c3934ab58bca 0x2ae62b18014956f)) (q (w 0x2aee1ce83971151 0xcd43a54abd816a 0x17402d82630596 0x28ec3a843358bca) (w 0x14bc29686d10d9e 0x1c00280030a42 0x28ee29986008e97 0x147c55fc527049d))) (q (q (w 0x29943674ac18a32 0xc2908529002a 0x1d52561c007000a 0x1e4c1ec4ac588fe) (w 0x9c010800709b6 0xc56286d91416 0x2b162f28007000a 0xd82563c4830da9)) (q (w 0x60411d8a8f0d52 0x1d441cd8a1a9593 0x1d6c3428a0b117e 0x1b3c0c089b304e2) (w 0x1b5c241873f05a6 0x14001829904f6 0x15543aa8251000e 0x2b1430d82f30c2e))))) (q (q (q (q (w 0x9ee2f285ff0bca 0x1d52562c2991569 0x8ec3914acb8906 0xcd41658a828e47) (w 0x8c0108acb0e7e 0x18d4354433584f6 0x94411d83670c6b 0xc1c16986cf158a)) (q (w 0x9ec38682d10e9a 0xc00383350dae 0x3aa566cab5000a 0x2b34567c14d0eee) (w 0xc1c2fd874b002a 0x8455a82d10e9a 0x1c3412885e50046 0xcd436b8ac504f6))) (q (q (w 0x9ee0028003000e 0x9ca19ac72d0c11 0x9ec56346d78eae 0x1c00280030eaa) (w 0x1d5e2f285fa84f7 0x2ad625284c10105 0x6ca562c2990c01 0xb4c2ff4ac78476)) (q (w 0x9ec265876c959b 0x24060c0890084f7 0x2b4627584ed0c49 0x6aa569c48d0ea1) (w 0x2b5628b851b0b46 0x17da3aac4810ea9 0x2b5e0c086dd8dba 0xdea56cc44507bd)))) (q (q (q (w 0x11a413a4adb82c2 0x1b6c37280570d12 0xadc0c084e90a0e 0x2b7e23586b095bb) (w 0x1cfa570c5f70e15 0x8c01080d901d6 0x153206cc14d017e 0x123c3854ae383c2)) (q (w 0x8c421a85c895cb 0x8d410d85c095cf 0x1c4426980828437 0x1c2c265875489a7) (w 0x1c002800304f6 0x2ba6267804484f7 0x1c2a13dc27b0ed9 0x4541b04aeb8902))) (q (q (w 0x3641b1411586ca 0x1624277869281b3 0x8c414c81be8d27 0x1c5c3a185c10bee) (w 0x195402b86930e02 0x155c2778021004a 0x2bbe18982e895db 0x96c12986a30e8e)) (q (w 0x9ec00380050006 0x8c41e385c295e3 0x71429981bf0ea2 0x1c0437482cf0a1e) (w 0x19543588a8b0e86 0x13bc01080250d26 0x10cc02243c78aae 0x2bc41a586a28e87)))))) (q (q (q (q (q (w 0x1c002800304b6 0x2bc618c82e88ea3 0x112c2694af38696 0x1c0028003089a) (w 0x2bb41e3876689a7 0xc00286d1002a 0x134c3a88587000e 0x16d411685b10ebe)) (q (w 0x13443a185a70452 0x134e27286b0878f 0x1d0e1a6834f15d1 0x188a3a8c6950529) (w 0xa644cf43c7878e 0x9ec011802504fa 0xf1e3a183c68ebf 0x1d0e346892d0e6d))) (q (q (w 0x2b621e3c3c70ed9 0x181a56cc0270042 0x10062b48a1b0802 0x180a576c1ab0a3d) (w 0x14cc5694af58a5a 0x2bde2ff85fb05aa 0x35c1e3826d0bde 0x1d8c2968ad895f3)) (q (w 0xc24686d91342 0x1a0c3968007000a 0x94c14d80b304e6 0x1c57c870d060e) (w 0xf1c3a68003000a 0x35c1e38af69343 0x186c3864ad984da 0x1400182f3060e)))) (q (q (q (w 0x2ad43864af7800e 0xc4d08ad90bde 0x26865658007000a 0x1f34022822905e1) (w 0xc4d08ae4808b 0x18024d0c007000a 0x4f406a4ab58a52 0x8400180ef01e6)) (q (w 0xcec449413d8046 0xc1451048938536 0xd040648292860b 0x2baa510c2530536) (w 0x2b2e00380050006 0x17ec56188b70df5 0x9ec00380050006 0xc1c31a4ac38bde))) (q (q (w 0x18d456783628c6b 0x94c14d80230042 0x11e409e82d30d9e 0x1400189a10e7e) (w 0x1d341838acb000e 0x13143e64635878e 0xce419d86a305d6 0x16c00380050006)) (q (w 0x18d41e3874d04f6 0x14001870d066e 0xf1c02e805b000e 0x11202ec76d04da) (w 0x1a8c26784d1098a 0xc19c833b0c46 0x9ec02d8007000a 0x14d2022c3c70e9a))))) (q (q (q (q (w 0x1e4c57b83d90e96 0x3ac56184dd09be 0x84262877708c6 0x1d3414d80270046) (w 0x17bc2fd844b078e 0x4f4169876d00ba 0x2b2c003800308f2 0x8612989a10e7e)) (q (w 0x1401084cb0e21 0xd5a010c003000e 0x843b64027845e 0x94c14d8aa88043) (w 0x176181817c80b7 0x8ec3ad89330ec5 0xbcc36783610336 0x17c414182850592))) (q (q (w 0x1c0028003004a 0xf1c3a6827b0046 0x36209ec0210e8e 0x8c012828505e6) (w 0x1d1c1e3874d04f6 0x1c420bec2930042 0x12043ad86d9145a 0x113435884e70916)) (q (w 0x118e00380050006 0x118c04184c10ea9 0xa4c05f85f70e32 0xc00280070bc6) (w 0x4f43b3417d82fa 0x182a0bec29102fa 0x23ac5694463894a 0x66c061875b0e22)))) (q (q (q (w 0xb2416586cf0daa 0xc01285f10506 0x9ec0118007000a 0xa4c05f80210e8e) (w 0x248c57082910326 0x14001817d0d52 0x36c23b417d800e 0x14140bc8403146e)) (q (w 0x2254322839d11f2 0x5c28985110842 0x1b44273873b0e6a 0x5443b1813d1266) (w 0x8cc11d8237029e 0x1b3c36a836306c2 0xa1416482cb05e6 0x17dc3b385f10506))) (q (q (w 0x1b0c37686a90e42 0x1a4431e86951256 0xc012817d0d1a 0x9ec0118007000a) (w 0x843a383c70e9a 0x1dec2f88766802f 0x1d3413d8299054e 0x36e0108747078e)) (q (w 0x1143b64017802e 0xa5a00bc017008b 0xa1409e82f301b2 0x17dc3b385f1008a) (w 0x1cc431e89230c76 0x9ec01180250e5a 0x843a383c70e9a 0xd4c574404581b6))))))) (q (q (q (q (q (q (w 0x1bec4dd85990c46 0x1c2c3af855d0ec6 0x181c17982850be2 0x8c01280450c16) (w 0x1a8c010874704f6 0x1c002801704b6 0xc7c14240458006 0x8c01285f301b3)) (q (w 0x1314041402384f6 0x8c3868045094a 0x1d1c00b825b0d46 0xc00280070042) (w 0x114435840038eda 0x2434353400584be 0xd8400bc609000f 0x8ec18389cc8043))) (q (q (w 0x96219854a8047 0x1422022c43d0b99 0x26ca041c39309d6 0x6ca06dc2f504aa) (w 0x182209ec23702fe 0x188a0a7c56b0612 0x16b457141518b52 0x5e4454417d89ee)) (q (w 0x14420bfc17f0467 0x8ca0ccc199042a 0x229a10ac8df0e2a 0x281a119c39d072e) (w 0x13dc28f42378006 0xa14164818a84f7 0x48c08543098502 0xd1614e8344878f)))) (q (q (q (w 0x1146097812305d9 0x15d231ac0031161 0xc45745758006 0x19600180648df7) (w 0x25ba385c0031165 0xc48247158006 0x1cee00189408e6b 0x15fa39fc00313d1)) (q (w 0xc4e3457f8006 0x23e001808e8e8f 0xda39ec0030e79 0xc3cb40378006) (w 0xd600180348e97 0xca03dc00300f5 0xc03b40338006 0x1d36001879a80ef))) (q (q (w 0x25d203cc00300f1 0xc3cf47558006 0x1d7e0018a1c8eb7 0x28623b1c0031411) (w 0xc54247678006 0x1dde0018a668edb 0x1942001c0031555 0x293c410477b8472)) (q (w 0x30c3f1479390aa 0x1e4c14882930336 0x1e5e2c488128f27 0x1e6e129829b0521) (w 0x2c00680090da9 0x161c4b146d58f4e 0x17dc46487248f3f 0x7c00e850a8f4f))))) (q (q (q (q (w 0xa1c2f2827c8a17 0xa1e12585d684fb 0x16d43e6c34d0c45 0x22be2b48990914f) (w 0x1422458c1a70a31 0x22ce36f86830bb6 0x23262ba83310c35 0x186c30b83230e75)) (q (w 0x1cec190861891d7 0x241647584bd0e8e 0x1922b6c4550ad9 0x1ac24a0c417025e) (w 0xb2c020496f8a06 0x14a448149758592 0x82c456857e9207 0x192456c4ff0a8a))) (q (q (w 0x154218dc31b063a 0x4405d499183c6 0x271e2ab85409343 0x15d24e6c31f13ad) (w 0x92c2e749d7865a 0xf7455183de93d3 0x3c404e80d4940f 0x1a3445e40f381e6)) (q (w 0x41c2504a098d62 0x287625286069433 0x141a4bec56312f9 0x41c1774a4f8aba) (w 0xc7c2f98a5094cf 0x2a1617c860894a3 0x255e01d82b912ad 0x1dea551c45f0bd9)))) (q (q (q (w 0xa9c14b477b846a 0x2b0e257860a9557 0x98c2f64acb8616 0x2b4e1298272959f) (w 0x185a08bc11706c5 0x5b40c74ad98ade 0x190a0c7c1c9038e 0xaec2fb4ae18ace)) (q (w 0x2ba61c283a095cb 0x2bae1dd8523142d 0x141a57bc5ef0c2d 0xa5257cc4ed02ca) (w 0x14cc1ef4afb84a6 0x2bfe1a5862295fb 0x264a1a2c5630689 0x3c05e49938676))) (q (q (w 0x2c0e0f1854c9603 0x26c2582c16f0315 0xa740c08a1b11fe 0x2a140038722960f) (w 0x1d443774b0985f2 0x1d4617e86088ddf 0x9ca391c2f90e45 0x1eea585c0b3053e)) (q (w 0x2c3618387bb8536 0x186a587c25b0529 0x2c3af4b118632 0x24d602a89348ebf) (w 0x24006800b0e79 0x25764ae8b1380aa 0x2c004800d0e1d 0x343684b1580aa)))))) (q (q (q (q (q (w 0x1b4602a800b0012 0x28fa51ac2251469 0x16a413d4a3f83de 0x264627f8990962f) (w 0x23c23d1c4fb0f45 0xdfc1d848f18be2 0x176157805c8763 0x271a06dc2af01b5)) (q (w 0x1d6450a49c789d2 0x2b5e15b8ad6942b 0x2ab2184c5f10611 0x741194aad805e) (w 0x5fe00e817e8467 0x1ab2564c2af1591 0x14ec3c446ad8ac2 0x3d607a82f08f13))) (q (q (w 0x8b43afc0550ebd 0x2c6e01f81c69633 0x71a58ec03f0391 0x10341d04b1f8442) (w 0xf04590c3db07ba 0x34004870c9647 0x1faa592c0550016 0x1eac40188d70906)) (q (w 0x25cc326884f117e 0x16c4440887b0aae 0x21a41298b250b4e 0x188c26784d1098a) (w 0x21cc27385f11032 0x17bc265885d0896 0x200c46b8a6c964f 0x30c34487eb0e56)))) (q (q (q (w 0x20b4129805b0bbe 0x2c941a68351107e 0x17c440c84cf0296 0x132c42e844b09ce) (w 0x22e445e405b8bde 0x21cc02d8b269173 0x16c4311405b8bde 0x17840f0857e94db)) (q (w 0x1f12593c0550bca 0xf4420c47c5947a 0x1e5c40843cf879e 0x139c28243d1902a) (w 0x1e5e0c087ba8833 0x1db602a80090ed9 0x20ea51ec5631051 0x1df41a24b298ac6))) (q (q (w 0x20a43f888250f62 0x2cb655b86069657 0x201a4c6c29b1319 0x14b41eb4b2f84b6) (w 0x13442d381349663 0x3d44034b338866 0x1c9c34e86f10932 0x12942b188131346)) (q (w 0x203c40a82290b62 0x13143108b33026a 0x2044273881b09a2 0x1eb43a287790bca) (w 0x17c422585ef1032 0x4d207ac4330b0e 0x206c21984d10b6a 0x154a07ac5f101ea))))) (q (q (q (q (w 0x13a424b881307c2 0x1cb439386550d3a 0x201c404891704b6 0xd44113834d094a) (w 0x13143118135101e 0x3d440d84cf09a2 0x112c2f788190bc2 0x22b403c40f58be2)) (q (w 0xfcc081810700ca 0x24d23a2c05507ee 0x146428b8779885e 0x2032456c14b0bc2) (w 0x206c2f884cb01ea 0x6940e240f58be2 0x2cce29088ac9347 0x137c0af873f0ba5))) (q (q (w 0x7ec1264b3580aa 0x2ce60658076966f 0x27ba59dc44d101d 0x12044064b3d85a6) (w 0x2d0624787d6967f 0xdda5a1c24906f5 0x14c42eb44dd89ba 0x2d1e3e98a84968b)) (q (w 0x2c6a5a4c2ad0fad 0x40c1774b1b8a62 0x14ac4774b4b8bca 0x10ac1c583f891df) (w 0x15446486168857 0x13fc11381e49193 0x1a8a5a6c54b0a9e 0x1540058009001a)))) (q (q (q (w 0x46432783108d47 0x108409c81f306ba 0x6640d9827104ea 0x273c2898291052a) (w 0x238c45086750d12 0x60428486db0dca 0x46614e819b09ce 0x290a09cc14b13d5)) (q (w 0x15320ccc055001a 0x2320f9c0550aea 0x2a12046c0b90586 0x15418d4007800e) (w 0x1540068a408623 0xd7610582848637 0x108602a80030c32 0x223a471c4e9149d))) (q (q (w 0x14724f5c2550566 0x24006800b006e 0x9c23afc0550ebe 0x7de0c188df03ee) (w 0xbbc1748143078d 0x18d602a8634878f 0x1bea2bac0550ae9 0x15403246fb80aa)) (q (w 0x234602a88d080cb 0x102014c0550051 0x154385404180aa 0x1c5602a87148e17) (w 0x1cea39ac0550e69 0x15439f473b80aa 0x15fe02a857e8e7f 0x323a3c0550e8d))))))))) (q (q (q (q (q (q (q (q (w 0x154004400d80aa 0x2e02a800a8013 0x1d523a6c0550e99 0x1543ad475580aa) (w 0x1d8e02a87628eb7 0x1dda3b3c0550ecd 0x154001477780aa 0x8de02a82368007)) (q (w 0x2412475c05511d5 0x1544ba490580aa 0x250602a894092eb 0x19202ac05513ad) (w 0x192191c3230642 0x188a18ac317062a 0x13bc44749d78b6a 0x77e0ef800a9483))) (q (q (w 0x290642a8a4110ad 0x290e39584e71225 0x185c527c5790005 0x23fc39b4b4f8c36) (w 0x17bc2f64b51934a 0x2a3654684e296a7 0x2d5615682a70fb5 0x9c24f3c32113cd)) (q (w 0xbba34fc3610d3e 0x186410083c7014e 0x2d5e19085e30bd6 0xc96193832500c9) (w 0x7925acc0b90501 0x5ce2a7854b02e6 0xdd4122812900c9 0x79a5adc2cf06e6)))) (q (q (q (w 0x87413480910ade 0x194091845105d6 0x42a228c417040e 0xba409d826b0966) (w 0x4a4032820105da 0x4a620b845106ee 0x4ee166816101d9 0x1674228c2410ba1)) (q (w 0x2d7e0c5827c96bb 0x1db25b0c7030b91 0x93a2d9c5b30b6a 0x80c0484425884a) (w 0x13ec27c80328407 0x24005871096c7 0x49c0b14711801a 0x199e333864696cb))) (q (q (w 0x17542e682070499 0x16842d1876c96cf 0x16b42d5876c96d3 0x24006870496d7) (w 0x2dbe11085d296db 0x138a5b8c7350c39 0x122c3ee40938126 0xef401b4b73891e)) (q (w 0x2dde11f81be96eb 0x188a5bcc2fd13bd 0x25fc1704b7b8b4e 0x26942ab8a9492ff) (w 0x283607c8a0c952b 0x8942a94b7d85c2 0x2e060c4827c96ff 0x2272130c26100ad))))) (q (q (q (q (w 0x268a3e9c2b30fa6 0xc945ac49a3830e 0x98c06c4b5980ca 0x15ec4f240d98be6) (w 0x13bc3e2457b865e 0x2db60058b6c8f8b 0x217a5c1c4cd0992 0x2e1e2408b858982)) (q (w 0x23f64e788fd0bed 0x2e260c082af036d 0x2e2e43984a510c1 0x155c5c6c4e91515) (w 0x2e461158356971f 0x215a5c9c8990521 0x2ea5cac8590e4a 0x2e5e13f8285058e))) (q (q (w 0x206a5ccc4fb0bd9 0x1e844028875068a 0x94c08c4b9b8fa2 0x21cc40188190233) (w 0x20823cec79d0f9e 0x13bc2884b9d8896 0x3c409280bc973f 0xbf458340bd81de)) (q (w 0x1c96392887a960f 0x22024a6c2551299 0x2e1c44347258e4a 0x8bc113854c970f) (w 0x201457288409743 0x216c24187e89747 0x21ec2ab8880974b 0x7740ba4ba78f06)))) (q (q (q (w 0x2eae0b080f29753 0x213442d84870fd1 0x2ebe24387ea975b 0x94c14e83071365) (w 0x201443a88410f1e 0x10341d14bb19036 0x122c42443d387a6 0x2ed6240885c9767)) (q (w 0x1e25dbc7830c11 0x221a5dcc45f08c2 0x210a5ddc85f0902 0x20f25dec4810916) (w 0x22aa5dfc88b0536 0x130c5b64bc18336 0x2bb62948aec9787 0x20c2564c3071591))) (q (q (w 0x206a5e2c833090a 0x2041aa4bc78542 0x1ce12a80729793 0x2f2e43e85591105) (w 0x21445e6c47f10bd 0x205c12a82e0979f 0x2de440d4bd19056 0x2c4a5bcc87d1106)) (q (w 0x2de44444bd38b6e 0x118450c4b79905e 0x8bc4ce8b4c9433 0x2d3615385f6933b) (w 0x215a5cdcb9b1105 0x2041ac4bd58902 0x2dbe1178b6e97af 0x2f6617e82f91011)))))) (q (q (q (q (q (w 0x1f7a5edc25b0d25 0x2f5a5eec48f0902 0x4bc1424bd780fe 0x12d40324bdf825a) (w 0x1ebe15587ae896b 0x1d2a0c6c2690319 0x17b62f6826b04d2 0x2f861138221041d)) (q (w 0x270a0c6c2630319 0x4224e1c60b1306 0x90c2e941098012 0x2f960c0881897c7) (w 0x1f725f3c9290bed 0x2a825f4c7df090a 0x2f745d24beb82c2 0x3c25eec161174b))) (q (q (w 0x94c5974bed8586 0x2e1e2628b86965f 0x2a825f7c2fd05c5 0x16643114bf182b2) (w 0x2fd6150827297e7 0x2fde2a582290aa1 0x17da04ec09d0065 0x1e8c39e48c7918e)) (q (w 0x96c3584bf99626 0x2ff619d883a97f7 0x472333c6670309 0xc1c40e411d8242) (w 0xb8410b81d297ff 0x121c3f342e385c6 0x29609080a49803 0x48640d82b31081)))) (q (q (q (w 0x83a0bac1df02e9 0xfd4012420f847a 0x21045e58a84804b 0x20ba601c82f1112) (w 0x2840194c05945e 0x301e24088328143 0x210a604c5590b81 0x29fe5f48a7f0912)) (q (w 0x2fa65ec8bff100d 0x27025ffc9811039 0x120441049c18336 0x9fc16580ba9817) (w 0x8ec37e4c0d850a 0x304619d8836981f 0x2042584c5631611 0x304e3fd88370e56))) (q (q (w 0x201a583c563160d 0x300442c4b2b9656 0x2fdc2dc4c019096 0x16e64c8807b0a96) (w 0x3056423848510a9 0xbc25d4cba90015 0x261c3c44c17893a 0x261e2ae88388f13)) (q (w 0x277a60cc1e305e1 0x1dc5e94c1b860e 0x200a60ec07900f6 0x94c3494be597ca) (w 0x206a60fc883100a 0x1f443d088050232 0x308e0d4800a9843 0x2ea613484fb1752))))) (q (q (q (q (w 0x1fb2612c10505e1 0x1e244424c27891e 0x169c5f1478990f2 0x30661348c1897c7) (w 0xb9e25082e70aa1 0x154642b84830fc9 0x5140128bf70019 0x10cc2e9402588be)) (q (w 0xaac3f94c29884e 0x7541074c2b854e 0x26562748994841f 0x2f3a616c4e910f5) (w 0x30be26284c10a5a 0x1f7a618c2531365 0x1f72619c843091a 0x30de23f8c358906))) (q (q (w 0x90c1bb4c399866 0xc5410780649877 0xba410e8372841f 0x98c18982c5187b) (w 0x130c263800c987f 0x310e21985b69883 0x1fd442389c11061 0x2a7c3074c45903e)) (q (w 0x2a7e46289c08c1f 0x21f4420882f1782 0x3032623c875100a 0x2e7a624c31104c6) (w 0x1fdc42a88570336 0x20f418388169897 0xcda3c4c789189b 0xd1c61d4c4f8412)))) (q (q (q (w 0xfd42cd854a98a3 0x31562ce8b2698a7 0x12c425a4c579742 0x2b8e2ce8ae2896b) (w 0x2d6218dc0090635 0x9ac5334b598586 0x3166190870a94cf 0x1fc22d2c5a50ba5)) (q (w 0x95416f4c5b8556 0x13c42874c5d85fa 0x3186240885898bf 0xaf615d82bd0fa9) (w 0x1872631c2530d61 0xaac2fb4c658632 0x31a64918ae498cf 0x31ae1ce85690a09))) (q (q (w 0x2b0a582c1fd1609 0xb42894ac3861e 0x45c305402f805e 0x18ec38c890d0616) (w 0x66c0dc41178e42 0x31b624787ea8617 0x66220dc41b0a1d 0x2241b241998012)) (q (w 0x22440a74c6f810e 0x9a43aa414f948a 0xfcc4c8475589fe 0x29161668ada9323) (w 0x2322638c55d1765 0x6240df48c98be6 0x3c05d4c738582 0x24b423786b098eb))))))) (q (q (q (q (q (q (w 0xd1c1bb446f9256 0xfcc5b84c77862a 0xcb40844c798ade 0x12840a282e717ee) (w 0x15bc6298c790c3a 0x42638a85e30bc2 0x2cd20a2c1d505d1 0x15a0eac2430b3a)) (q (w 0x89c17542e784aa 0x287e0a58a1e8e2b 0x23fe28488ff0f75 0x217a59ac48b10a1) (w 0x12444284bf78902 0x1be413086248923 0x314e2f08c5684c3 0x2dda62bc48f0fcd))) (q (q (w 0x122442a41a38346 0x5744f744898fc6 0x2d2a5bbc2c70172 0x27b62f1810313da) (w 0x2d2e11281710359 0x141263cc1db14cd 0x186a63dc8df0466 0x15d425c863513da)) (q (w 0x31ee2738c7a93db 0x8ca63ec13302a5 0x3340194c7f8162 0x13f41fb80249903) (w 0x320e5ec8608804b 0xa36289828d00ad 0x1f32642c2b70e6d 0xbf44dc47cd8b4e)))) (q (q (q (w 0x126c54d49b984b6 0x2704462898a990f 0x2172645c3a71913 0x9141b84c8d8906) (w 0xb040c3827c991f 0x240058ab89923 0x158c17c883a9573 0x324e303860b147a)) (q (w 0x4fe09f814701e1 0x2f223c5c4ef0f15 0x22f43f24bc980fe 0x27043fe4c9590ae) (w 0x1ffa64bc86d1072 0x21bc64cc83b1382 0x8d42c886fc9937 0x2a1419d897e846b))) (q (q (w 0xc6a4bfc25b05f2 0xb8264ec34d069e 0x2d463f4c9f8d36 0x30c154829498ff) (w 0x328e14e88169943 0x213c4018c8b107d 0x440684c8b905a 0x208423f881e81a3)) (q (w 0xad615a80d2994b 0x1baa653c47f10a9 0x1baa654c99b0dce 0xe6c4284a9f953e) (w 0x32b62c4887c9957 0x32be42f84830fd9 0x2392658c5631371 0x1612659c1810166))))) (q (q (q (q (w 0x32343f54cb5882e 0x32de11581ac991b 0x2f63b680090179 0x1c2c57b8a4f0c35) (w 0x266a527c5ef0af6 0x11fc42c4cb98aae 0x1d8e2f787629977 0x326265ec5571025)) (q (w 0x21bc40a883b1216 0x32ca485c7ff1052 0xb4c3004c9989ce 0x27c08f80ba9967) (w 0x96c54e89c08177 0x330624187da997f 0xad43fb4cc39066 0x331e24187e2998b))) (q (q (w 0x220a664cc3710a9 0x17c42fd4ccb8ac6 0x96c152898e999b 0x333e1698602931f) (w 0x257a668c2d10c05 0xb9c393495f81ea 0x2cc14f88b899a7 0x9cc173867e9173)) (q (w 0x335e2f7860099ab 0x28c412d8a9d131d 0x217c41787ed1082 0x336e4db86b099b3) (w 0x16562ca819f173d 0xd9a5cfc58f1129 0x2c7266ec0870112 0x8344a04b1d859a)))) (q (q (q (w 0x29617280a49283 0x29fa172c4cb1705 0x9b45df4a7f8bea 0x1d6e27f875a9707) (w 0x2fba598c4451661 0x9146394bbf84aa 0x2636129898c97df 0x2ae261fc347187d)) (q (w 0x98c4f14ab9801a 0x23602f808c93c7 0x1d12210c0630841 0x185409445478a8e) (w 0x18562f88c0c8253 0x8523a2c3471879 0x31c5c942158a16 0x10aa5c9c2930192))) (q (q (w 0x89c2a98ba10816 0x52c49a851f1626 0x131427b84cf0c46 0x1d1c5a74c0d8b52) (w 0x2322bdc5f30af6 0x17cc210408d864e 0x4a609489d8864f 0x237a210c2531171)) (q (w 0x250a45cc5670306 0x1bdc32649438882 0xdbe1b785d6969f 0x1b6261ec52f0b9d) (w 0x1b66004800d0016 0x2bd2639c46d04e5 0xd345364cdf85a2 0x1a8e41386a314db)))))) (q (q (q (q (q (w 0x25a261ec2411879 0x332c4b4c52d088a 0x320c5b6855510a2 0x222402b872708fe) (w 0x3386225825504da 0xac642082b10fd9 0x217a671c2991365 0xdbc57a4ce199c2)) (q (w 0x155442884451542 0x1c9c39487510946 0x954225847f00ae 0x155467187f686df) (w 0x2bd64b489db15ea 0x2bd442189db1989 0x9541b787110fbe 0xad4421436f85fa))) (q (q (w 0x14b461b87df0fee 0xbf412a836f0a5e 0xdbe02180f2856b 0x5841688cdf0a5e) (w 0x1045034af599a2 0x276e22289db186f 0xad66708af50569 0x15c3938ccb0ea1)) (q (w 0x131415a82551462 0x131444484c70986 0x2bd623f8850856b 0xccc0938aa1179d) (w 0x186c1368af7041a 0xac2662c5ef0966 0x2012158c255167a 0xac44208ce19382)))) (q (q (q (w 0x15c2ef867f0d2a 0x33140498a3104aa 0x271419981270256 0x186c10682f304da) (w 0x24e2598af70bde 0x24c39a841114f9 0x17bc2598af70c36 0x20bc26284c3056a)) (q (w 0x14bc6674093898a 0x13140498874824f 0xac62628a4c8127 0x24a15ac2cf13a5) (w 0x322c42e40938562 0x274e5e087f28563 0x7240e2821f0359 0x2936262881a838b))) (q (q (w 0x1ac4297868d19c1 0x210466c825b12b2 0x182253ec4c50896 0xbe42b1825b156e) (w 0x29f444188411112 0x217c273844b098a 0x235c66c4a7d898a 0x26dc4418bcf188e)) (q (w 0x29f452784b31192 0x131443a8a4d098a 0x29f6262882e949f 0x15546294a4f949e) (w 0x21d44028bb11366 0x210414d8253060e 0x33161298b2c9917 0x1862551c4fd1545))))) (q (q (q (q (w 0x12dc25c83230e76 0x16c459344b991d6 0x14cc65948eb86a2 0x185c62c86189967) (w 0x333e129865498b3 0x317a66cc10305e1 0x2a6c0f34c5f8756 0x2f04373899a9537)) (q (w 0x21f44028bcb195a 0x1b9e42088891106 0x233a5e5c4410bad 0xc42467c585196a) (w 0x1b9c43a4cb587e6 0x338612f862c8dcf 0x182a5adcb5b0251 0x27b462c493f927e))) (q (q (w 0xe8e20a83a293db 0xcda467c20d119d 0x8240c84337841a 0x316665e88148413) (w 0x201443e8cad1529 0x2a5643a88411106 0x32f614d82a30fdd 0x338e1ed83891641)) (q (w 0x20a2672c46904e5 0x15744094c9b9936 0x213c1cd879c99cf 0x33a6066847c8f3b) (w 0x32d42a7474b8e96 0x1734111824c996b 0x322c5b64ceb8bae 0x1c5638a82ee9917)))) (q (q (q (w 0x322c4444ced8206 0x17bc0948b109917 0x1e443e386508253 0x8b42a946518eba) (w 0x18402f858499df 0x94c14d893e99e3 0x2c2e1298b0a99e7 0x307e43e8c1f1035)) (q (w 0x212267ac67f0f75 0x14d42fd4cf788fe 0x210a67dcacd19f3 0xb445d54c35986a) (w 0x33fe11e8c7699fb 0x24c527892f1499 0x293e11085d4949b 0xba40e18103189d))) (q (q (w 0x2041148b1905e2 0xcdc0a24d0180fa 0x1b5424686d8828b 0x31261058c489a07) (w 0x40c0838b050c29 0x247e131891f05d2 0x2522627ccd9189d 0x2e6c444494984d6)) (q (w 0x201465e8c3099b3 0x155443a88411036 0x186c30b88d705e6 0x3362618cbcf0966) (w 0xb645e78c3111ae 0x9a403c4c31995e 0x1082533c71514ce 0x210440d87ed060e)))))))) (q (q (q (q (q (q (q (w 0x2f3a682cc8d10be 0xd5a683cc31123a 0x150a684cba1098e 0x942dc4d0b89de) (w 0x9438245b99432 0x961f98a191322 0x161c3aa8aa30e09 0x210440284e71952)) (q (w 0x942aa88751106 0x1b9c25883f31432 0x98c48f831f0622 0x1c52012cd071862) (w 0x2db40138227196a 0x1c1408384c3098e 0x98c68484ff09fa 0x1c1427e85529323))) (q (q (w 0x9c1ab87bf044e 0x12c41f984c71432 0x17c63c8c488f7f 0x26443df83110b0a) (w 0xc7c30d499193da 0x944c886e70966 0x1752012cc311a0e 0x14b40de8b6d0b3a)) (q (w 0x9c52783568dcf 0x2ac419b82e89323 0x2db42ea85d70452 0x920dec52d037a) (w 0x3362012cbcf124e 0x9415a812905b2 0x33b40324a4f979e 0x10fc26f831519fe)))) (q (q (q (w 0xad46688c369547 0xd241a38bc29863 0xbba527c025149e 0xa0458281610176) (w 0xb1461f820306f6 0x293c13184470626 0xa060128bcf056a 0x337c29684c313b5)) (q (w 0x29345e780250502 0x151c38a40258982 0xa062c2820d0e3a 0x126c24f83370b71) (w 0x111e17482f10206 0x1efc68480270501 0x17942f081e1088e 0x17bc2618b6d0be2))) (q (q (w 0x235c6574281898e 0x3d45e78281152a 0xce46824281804a 0x27740a28582888f) (w 0x5161208d010b9e 0x31522a3cbb10f39 0x2ac461e4447888e 0x17bc2f28d01028a)) (q (w 0x516120852f0be2 0x70c61e820b0b05 0x26445c880270886 0x2db41208447028a) (w 0x17bc29781270052 0x130c14080250be2 0x3d42f78c8b098e 0x130c14080250be2))))) (q (q (q (q (w 0x1b9c0de4029898e 0x12d20a2c52d1322 0xb540738aa1190e 0x180c5038991028a) (w 0x131c014852d088a 0x17bc2f282810986 0x32ba014c0250be2 0xc5425884e302c2)) (q (w 0x2a8c61885f90e8a 0x130c2638bcf16da 0x130401285e50052 0xa426080928053) (w 0x17fa012c02501ea 0x131401240298596 0x93c01a851a804b 0x1464218851a8127))) (q (q (w 0x93c01e8092828b 0x2c6428b403d8a52 0x5c461240938a36 0x1d7a0dec51f17f2) (w 0x14640d48171184a 0x1d542d6800a8387 0x10c624687ec8503 0x17bc588444790a2)) (q (w 0x17bc48881288963 0x12d613188d28253 0x146a25cc5ef0971 0x2d4a01ac035006e) (w 0x16da2c2c46104d6 0x234428c45b9845e 0xd22fcc093126a 0xbba373c45f08c2)))) (q (q (q (w 0x12dc385832303b2 0x269442b41d984d2 0xbcc48f471d8fee 0x8c11d81350dfa) (w 0x33f468146fd8ac6 0x10c37e870f0f3b 0x1dc3678bb908b2 0x2102367c45f08c2)) (q (w 0x16e417446fd961a 0x9a40b6816f0a32 0x76c2b9854c82db 0x1c3e3ab82e88b73) (w 0x33441ee82b50081 0x1efe1cd8c348eaf 0x23460218cfd088d 0x234e11282290a31))) (q (q (w 0x21f4488ca6110a1 0x247e39686df1106 0x87e111821f0a31 0x22245db82f30e1d) (w 0x252401b83b5123e 0x17e40498bd311a6 0x1c3e01284c3098e 0x131c62080090069)) (q (w 0x25241fb803693b7 0x29362d681e10aa6 0x24c2fc89db0e1e 0x1c3e01284c3098e) (w 0x1822527ca9b05e1 0x210254ac889123e 0x222448f8ba71136 0x12d454dc81b123f)))))) (q (q (q (q (q (w 0x2a8e012870f0a4e 0x542c38ab90045 0x4d45898b250332 0x131c6208009162a) (w 0xfdc4678a668047 0x16b40f08553093e 0x2a8c011817d82fa 0x1c3c29484b50986)) (q (w 0x313c0b64023804a 0x2c5d481dd02fa 0x70a0b6c2690bf2 0x4140a58c190b6e) (w 0x5b6134816d00fa 0x3d4005817d123d 0x9a45cc816d0a4e 0x9426184b50046))) (q (q (w 0x52c60c8a9a8e1f 0x5b4293870f020a 0x130c01284b50046 0x161c1ab86ce8047) (w 0x1dc00a85290a4e 0x2ee4373873d0e1a 0x118422f84c3004a 0x93c3d1416d8046)) (q (w 0xbc42fc822f0a4e 0x2b020eec00b03ba 0xbc460c81710b6e 0x5b40ee807d0296) (w 0x17ac22f8459093a 0x8e26180250046 0xc8c05283ef0941 0x30742f784b30dc2)))) (q (q (q (w 0x27b4012858516a6 0x29601184c70bde 0x29422f89ed1839 0x9401185850bde) (w 0x70c55f81bc814b 0x1f40a58c190b6e 0x2e644ea849d03ba 0x1614052801304d2)) (q (w 0x9426180230bde 0x10bc21985168047 0x17ec19b88cc814b 0x234c10f85cf1562) (w 0x2942fc800d0b46 0x234c4a4416d8a42 0x17e40b680350012 0x1b9c25a80a50972))) (q (q (w 0x9401184c70a42 0x17e4526875e806b 0xd42cb8a17098e 0x940118521014a) (w 0x2354263800a806b 0x8c29080a5006a 0x33446574023804a 0x25240498b750046)) (q (w 0x2942fc8bd311a6 0x130401e4035804a 0x82416781c7079e 0x126c24f83150afa) (w 0x2ea40d482f105d2 0x12d401a801304d2 0x252410f80930046 0x2942fc8bd311a6))))) (q (q (q (q (w 0x17ac60b4035804a 0x2f4c2fc88d3006a 0x234201ac025014a 0x130401a85270a52) (w 0x29201ac023004a 0x310c0ec842f15da 0x12c41a3849b17a6 0x8c01280350252)) (q (w 0x130c52689da806b 0x130c2fc80930502 0x5f4021879c807b 0x130c01e85290a4e) (w 0xd401287630982 0xc43ce41298046 0xf40ee85271772 0x117c2f580250986))) (q (q (w 0x4a424e845908c2 0xd62638023006a 0x25c44ee84df18ed 0x276a01ec5a30486) (w 0x8c052803d0016 0x8e01280350a42 0x1f403b826b149d 0x8e2638022806b)) (q (w 0xf601185e10bf5 0x4a627d84f90e09 0x12cc19188cb1431 0x5b45d38a9482db) (w 0x8c27b85e105e6 0x41c0048715004a 0x149c01185e90252 0x4a62618025007a)))) (q (q (q (w 0x9409485210079 0x4140a58034807b 0x13e427d84f7007a 0x2982011c0250046) (w 0x131401140359526 0x4a61a889d6807b 0x154a0b6c2cb0e65 0xe6c5c6417d8b5a)) (q (w 0x6a65ce881f104e 0x262a0dec5ad1161 0x66c15480c30dde 0x14cc2fd41c3874e) (w 0x776609882483b3 0x1fca104c2b110e5 0x1f6c41988310386 0x24d458f4281906e))) (q (q (w 0x2122158cbc906aa 0xc1c6794337890e 0xfbe0d3851c879f 0x221224dca6b0e55) (w 0x29ba24ec8790aba 0x6240e4449f9396 0xa845a44247848e 0x17942f081748963)) (q (w 0x2e0c44588168973 0x161649e887289bf 0x20b21aec94106b9 0x29cc40145b792fa) (w 0x1b9e01f8a068d9f 0x1bbe3d68a5f0f51 0x185a382c7891109 0xfba24fc61b093e))))))) (q (q (q (q (q (q (w 0x5fc47143ef8a56 0x14a40de470d872e 0x298440f470f89ee 0x1d7e1cd884c8e7b) (w 0x273a39ec73d104d 0x156c2e04763833e 0x1adc33442398472 0x19a662f88988ab7)) (q (w 0x79a35bc2c704fd 0x5c40d541e783fa 0x1d8e2c8876283fb 0xb7612a82f505b9) (w 0x306a30acbdf0c29 0x2f6440347898e5a 0x1fcc15f87da8f3b 0x1f645858806857f))) (q (q (w 0x262438687849117 0x72c685470d8ab2 0x22c612d8c0a9133 0x2336103820d06ed) (w 0x15ce2b987690b9d 0x33ca152c2a50fd1 0x26f44448307094a 0x2cc167884110d6)) (q (w 0xb2440d82d30fda 0xbd42108b848ed3 0x206c16987ed105e 0x8c60288410592) (w 0x180c210c2cf0ed2 0x221c01487ec8ed3 0x17cc428848b091a 0x234625d8002919f)))) (q (q (q (w 0x23562f9861915ee 0x138a48fc44d10d5 0x35249ec6170822 0x2e0403249498022) (w 0x56c20689cf864a 0xfc4f783dd07b6 0x24d41b849d5859a 0x20403e823f038e)) (q (w 0x276c0d681c693b7 0x69c11f81c693b7 0xc946478064838f 0xf741ed840d13bb) (w 0x1dc4f783b50172 0x268c065814702aa 0x32e29582cd007e 0x10a4671893701a9))) (q (q (w 0xee44ea83dd016e 0x14ac0e380cb0eda 0x276a065c2cd007e 0xe7c1928065048a) (w 0xedc59041c7813a 0x61c4b3800b01aa 0xecc06a440d8026 0x103404e81c707b6)) (q (w 0xfc05b80b901be 0x27ba0e3c0cb059a 0x71e16681c702c2 0x7140c4843f00c9) (w 0x2e403f80cf140e 0x5544f7803f0196 0x2c8a0e2c1c7059a 0x1fc06781c50026))))) (q (q (q (q (w 0x716065803f038e 0x99419485f3172d 0x112c42941c7830e 0x5245d543db889a) (w 0x1db2214c2cd007e 0x27560c381a30992 0x2e44ee839f013a 0x33c166803f13de)) (q (w 0xf6204ec1610852 0x68c3b683b7084e 0x27724edc033030e 0x37e16680b901be) (w 0x37c4f7815b139d 0xecc1ec843f059a 0xb3401f809d13b6 0x27621480cf019a))) (q (q (w 0x24d45f7843f16b1 0x17a41c483d9084e 0xecc067803f0bc2 0x108c1fd40df8852) (w 0xe261e9838f080a 0xb3405c815b13dd 0x2fbc5f081ac82b7 0xe7c19280650312)) (q (w 0x116c06f838907b2 0x2e1c01f80130766 0x10a406581c50a66 0x2754019438982b6) (w 0xb3401f857d0712 0x10a406780cd0a62 0x1db21c4c09d038a 0xd621e9c34d09aa)))) (q (q (q (w 0xcc0c381a3129e 0x33416685e308b6 0xe7c21c41a3819e 0x76c0f180650066) (w 0xedc189826305de 0xe3a21cc76d06b2 0xe7c1f883b301be 0x2fbc0c380650066)) (q (w 0x10e411f822b037e 0xb3401f83d30346 0x14cc5c3815b0216 0x10a406780cd038a) (w 0x19204ec09d0712 0x6b41ec8bef073e 0x291206fc081084e 0xfc06f876d047e))) (q (q (w 0xcc1d98329019e 0x56c04e80cd038e 0xce4b580cb0852 0x1d1a04eca3519dd) (w 0x32e30c86170642 0x6c433340df8bde 0x237c2e08af903e2 0x68e1be83ae82b7)) (q (w 0x2a3a0d8c6831615 0x20ba0dfc1810ac6 0xc1c17a8889120a 0x20140938430838b) (w 0x1b7c27388e10302 0x6042ed88e0838f 0x10c40938805055e 0x2222115c6830dbe)))))) (q (q (q (q (q (w 0x8ac18381c50bde 0x186c2bb8746838b 0x298443e80df0457 0x20bc2f781c51106) (w 0xbcc18382f51112 0xc8624588870dbe 0x2b3442087971009 0x1da21bec5ef0d72)) (q (w 0x21d450d88050a52 0x32ac44186270ac6 0x14846684389878a 0x7140e3884110ea) (w 0x21020e2c48d0fda 0x17bc1be86b90642 0x71e24687ed0d06 0x7140e383891111))) (q (q (w 0x159457041c58dbe 0x7142458886838f 0xbd45128892838b 0x87c4b8432184a6) (w 0xf4e51789fc8713 0x218a213c4a5107d 0x2222214c8690aba 0x50c01344398f1e)) (q (w 0xf6a2bbc2ef05d2 0x176e51885c1898a 0x2b523b6c5211999 0x21aa3c7c4f9070a) (w 0x17c417b4797807a 0x273e2b18ac89127 0x224630388911435 0x27563e084c50fa1)))) (q (q (q (w 0x15061f385930a81 0x28b451c80cf16d1 0x1e00389788b27 0x25e6049814908f9) (w 0x17842f189db814a 0xeec2938a0b13bb 0x334206803693db 0x103601f82c7019e)) (q (w 0x1dcc28d822d0eed 0xeec5908ce30026 0x4be09784be845b 0x76e02f81db03e5) (w 0xc6c24082e50e21 0xc6e2968aa483e7 0xdc23f8b210db1 0x2417287110062))) (q (q (w 0x19ba28dc00b001a 0x66c27381b308de 0x146c29386d10302 0x4d40cc82530476) (w 0xb4416582d3162a 0x5424186d50532 0x1c4423f86d90636 0xc401b81f305ca)) (q (w 0x560058009001a 0x1b5400a89310179 0xc417287110906 0x7cc005800d0012) (w 0x2e12a8a428013 0x2b454386490d0d 0x95422980fd0182 0x5631a822a801b))))) (q (q (q (q (w 0xc6222853107b9 0x186200ac0150195 0x279201bc61711a2 0x135c00440ad865e) (w 0x4d653680bd89aa 0x220ccc03f15f9 0x1de03d807900ee 0x1854096816f0611)) (q (w 0x98c1e3820100ca 0x27942f7861b082e 0x4b41844079863e 0x27c193407b80be) (w 0x1ec3b3806513c6 0x186c20b8263001e 0x1ee18f89e50bde 0x1e603d803d00f1))) (q (q (w 0x188a03dc08106ad 0xfe2096cbc90866 0x15342a784bb09fa 0x10f41fc422b8c2e) (w 0x153c37d85d3071a 0xc9e246881e8613 0xcbe41a872b0ff1 0xe3630d84bd0ecd)) (q (w 0x221b3c5bd06cd 0x134453683c7899e 0x16f616689188a37 0xae015802d15f5) (w 0x1032016ca711439 0x1134596440d8766 0xc601f80308c2b 0x24231ac25b1041)))) (q (q (q (w 0x111446e41fb83f6 0x1b4627b874c8d0f 0x209441b898f0fc5 0x1f9460687e28dab) (w 0x283236cc4e909ce 0x5ac1c083fd03de 0xb8416f84970c1a 0x5ae34d86d30e5a)) (q (w 0x220f7c4f71501 0x219a1c0c5a30b42 0xd241bb43fd894a 0x110c2e645a1862a) (w 0x101436845a38ae2 0x165c03085710ba2 0x1c4630388888da3 0x1da2a2c5450a2d))) (q (q (w 0x213222fc46108be 0x1fb2230c7e9091a 0x2dcc230474d855a 0x1941228a4488c3) (w 0x3b60a380ec8ee7 0x220a3c3490011 0x24662d587778b5a 0x3ca4f7c34905d1)) (q (w 0x10ac2a240f38292 0x24a2a2c4f70816 0x24f40014093814a 0x136c1ec40039282) (w 0x132c44340a58786 0x24f62658ba489b7 0x309a503c5571531 0x136e5d284db127a)))))))))) (q (q (q (q (q (q (w 0x276a49eca7f1759 0x224edc4f9077a 0x284a50cc34f069a 0xc545ad44f189e2) (w 0xd4c1a880089427 0x18b6544862c944b 0x10aa517c9cb0c31 0xb4c55a4a318812)) (q (w 0xba40a183569473 0x159c0ad414385de 0x14cc4de415b9172 0x22e60a5800886af) (w 0x117622e845b00ed 0x15342a9840b07f1 0x179c22d84590817 0x27ee2d589fa9487))) (q (q (w 0x293612d8a9d13f9 0x1912527c26305dd 0x1ea1cac629072a 0x106c2df407b80fe) (w 0x1674004407f8b1e 0x9ac03b441b8b36 0x1676268800884d7 0xdd41bd82210121)) (q (w 0x1676267859c8123 0xf62533c7470c2d 0x99c03b4a6b8072 0x1d5422e426584ca) (w 0xe344a088d484cf 0xcc45174a6f9192 0x1d1c1958b428663 0x29c62ae87fc945f)))) (q (q (q (w 0xde2046c08d0e75 0x1c02539c243069a 0x10cc4bc4997932e 0x7724bcc5270776) (w 0x77659786831492 0x292641782551035 0x167253fc14b0c45 0x2a403b4a8196f6)) (q (w 0x2a1e61789bc8153 0x1fd4418800b108d 0x2152549c80b103e 0x203441987f70016) (w 0x2c43a4a959042 0x206c4178841100a 0x14b423f8a929533 0x148454383db152a))) (q (q (w 0x17bc48289bd0a5e 0xf261e488f8950f 0x66c4c581811712 0x2454346892b09ce) (w 0x201454dc6910dda 0x2a8e26589bd0a5e 0x60414e83c9036d 0x139c3f9819b1316)) (q (w 0x1bb448a868d1256 0x132c4288aa30d22 0x26f4297852d150e 0xf2654384cb1036) (w 0x20244e08905100d 0x17bc4de852f0fde 0x27046558c209547 0x132c2968605100a))))) (q (q (q (q (w 0xf244de852f150e 0xf4c1cd8118954b 0x1ed43f9819b053a 0xf245518aa50f02) (w 0x2a1c26588510c0a 0x21d44de852f0a5a 0x26f42908a870996 0x7fc10283088793)) (q (w 0xc2620d85d2840b 0x1fe43f081c310c1 0x17742ec8453108a 0x1e0624687e287a7) (w 0x29321e4c57b0791 0x1f342ce4a878676 0x12ec39a4aa38792 0x111c51983c8954b))) (q (q (w 0xf264de852d1546 0x20320e1c1c31019 0x2ae63eb8aa3890e 0x290a0d2c1a511dd) (w 0x1f720efc45d03be 0x1fba3f0c7e11182 0x1e7640a879d181e 0x111a117c22f0011)) (q (w 0x178c55a48c18996 0x22462b1889091df 0x2ad646085e30d71 0x227418381bf0e59) (w 0x1ec52141bf855e 0x2b062658882957f 0x178c49984cb10e9 0x21040df88889593)))) (q (q (q (w 0xe6c4484ad58996 0x2b545604891894a 0x132c4024ac99592 0x206a564cac915ab) (w 0x2ad45648ae18996 0x20bc5ab87469593 0x178c17982f50c36 0x13a400a887c95db)) (q (w 0x2bb434f88ff180a 0x94c2f18cab0302 0x17fc14c84590476 0x132c4208ae10bc6) (w 0x132c44184cb100a 0x2b3455a8ac90792 0x230222cc8c10bc6 0x16ec22c850d19f6))) (q (q (w 0x27042a3469f8bc6 0x14344db86b10d1a 0x132426681de8a8f 0x112426582530a8e) (w 0x2ad4266841a956b 0x132c22482530a8e 0x24922a3c4cb1036 0xe6c273818100ae)) (q (w 0x151c418880904a6 0x2b0426588050892 0x33e2224c4590d3e 0x14342f184490792) (w 0x23042f18acd08b2 0x112646085e30d72 0x11663f786931025 0x220c45d87b30a21)))))) (q (q (q (q (q (w 0x66c277868d0dd2 0x21dc65e825314ae 0xf2441d88150ffe 0x151e6598cfa8a23) (w 0x27641a584171425 0x13ec03b469f9622 0x299440247b389f2 0x230643e881b1106)) (q (w 0x249626284c1195d 0x96c4ecccab171d 0x21f4441882f0bb6 0x27664ec88829427) (w 0x17fc49882d1093d 0x131401185ef124a 0x1da2011c4b30792 0x24960128529098a))) (q (q (w 0x147249bc979126d 0x52c2fc49798702 0x1ecc28a8ce88bf3 0x3360668b628a2b) (w 0x1ece2938a2d126e 0x24de183825312b5 0xdba4adc34b06e9 0x584293852909a2)) (q (w 0x1cb21b7c2d119a2 0x20ec44d8ab5999e 0x2e9c40a84e906de 0x114c606893110ee) (w 0x21943028ac110b2 0x6044cc4ac9898a 0xa440a4ae184a6 0x303443b84e915c2)))) (q (q (q (w 0x2164262886508a6 0x22042f78a390ffe 0x33d2576cac11592 0x2bee129818100ae) (w 0x2bec57ec9311029 0xbcc606887709d2 0x114c57685550c32 0x1ffc42c84c510ca)) (q (w 0x22042f78a391076 0x22045198ac11592 0x28e64418a339592 0xabc02e86810279) (w 0x237c00c89b480bb 0x1d8432380530c82 0x29ac5c440538f92 0x2bdc48a83a5081e))) (q (q (w 0x15d434288e50646 0x43c18280b50ece 0xf1429d839d00a6 0x60427382af0bde) (w 0xb6408c83911102 0x66c02e87c90f2a 0x1134288405384a6 0x242c01e886500a6)) (q (w 0x9b451c886f01ae 0x17bc65987ff1076 0x2192029cafd1102 0x3d42ff405d804a) (w 0x96455e82788233 0x251c34182571166 0x113423184a50e5a 0x6040a7802510ca))))) (w 0x24c440a8307055e 0x21bc3e487950ec2 0x1ffc029883b1472 0xa7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,9335151509910924468384),(2,27985199123),(3,4612172442925231702064),(4,13825851550),(5,3800398610091699773481),(6,225331383500390860229234073619),(10,139104597401787),(11,176480005750844),(12,145140366901257),(16,37782916652445147639250992),(17,139104932937947),(18,16711991515),(19,1144045709878091934),(20,136905573703833),(21,170428060835847),(22,4612172457770786373706),(23,196819494387719),(24,1085478024403820697),(25,905329640121639065),(26,202867479502921),(27,139104597409973),(30,16711901371),(32,11275534473),(33,13423149193),(34,1085498367919587535),(41,75264487613495136203513968),(42,1139541013624791229),(43,227055728476210),(44,227055728476213),(45,1148554810620690556),(46,1121528264046542938),(50,13691617436),(55,14942214005766452543494),(56,89464679908407982143356936),(57,11584848046354197815322),(58,196819964190755),(59,13020446866),(60,139104932552885),(61,139651869835455),(63,111234383782268798545707087),(65,195717969240100),(70,626471413245797014233324781721),(71,1139544862318100641),(72,72542670466868098928804000),(73,1044962122311188638),(76,1270064574820999191),(77,127242468005662085500534803),(78,71032730740510171787002023),(80,106663500800151),(81,107605761581434954997710884),(82,995406031856615560),(84,63475763668198435427893396),(86,139104060088493),(93,10403119253),(94,17114521774),(101,139104597409979),(102,1040456322921996439),(104,107212988154007),(105,29621376075439943899824169),(106,117658348609682),(108,1139513522209980564),(109,3984960626420970070057),(111,139104932954299),(118,7047484986460086673556),(121,7896035213850323378312),(122,16712114228),(132,9335137998014611415233),(138,11806208975238511067165),(139,13909408017268712341533),(140,16711614516),(142,869299194036461723),(144,1144019870548959289),(147,136905372278937),(148,140203236221103),(150,140201625649338),(151,1135028616763637949),(154,140203504885953),(156,103366643826847),(157,869287647083937940),(159,860288694569083016),(161,76773873942032803291316394),(162,1044962122311262374),(163,927847638929727662),(168,140203505017022),(169,1297054836638056472),(173,500954797045618510128357145979593173368836),(177,864779649745649816),(181,38365811911278215035338545744538098112483345612804),(182,9187577554023518478489),(185,71939794188730202393526444),(186,581900130373797246123438792862),(190,8671010170415783207082),(191,188186834760201105790816354310),(194,10773132750418941878306),(197,94569275629730),(198,102816351060133),(199,70124486750212318741995656),(200,98967590600869),(204,9187415407943923081369),(208,10847144907794660253730),(209,12027664488512367419461),(210,8523413693780588830883),(212,70730056554741541712117810),(213,95668787273890),(214,126455515504802),(216,231451224612889),(221,1333096278779002897),(222,8671014676765800259753),(223,563012080190791721),(225,4340881344729055953330187236876313),(226,231464243896373),(227,14315182367881767813124),(234,1085496715765997729),(236,136905573867689),(237,9335124487216131694765),(238,127247928881507022149058642),(239,8781708643209840279710),(243,1053937981793280162),(246,1342130966160039973),(247,1085496718383702182),(249,136353267695774),(251,107605761603952953134563373),(252,15680214383551335211049),(253,1080961229026320552),(254,95668988608679),(257,1080961229026295973),(258,4888650045274046722056785977778332),(260,5111736737223203133566699900469346),(263,71334150498142738969821340),(266,59152836567704570843141095777907113990),(269,911217564834510601242796245039),(271,1044962122311016623),(277,626471413135112069283667624106),(278,1044962121573015688),(279,131405465510046),(281,20855925909872747059740678),(282,4612194981814492168239),(283,139104597401793),(284,13577312605488443564077),(291,72846340749793457857699976),(294,864788446912544936),(295,963883583378350274),(299,231452701007907),(304,1022656044101540738214270124036),(306,13020602547),(307,8781708643209840148667),(309,106665178718370),(317,1071985919434211494),(318,846777897163456660),(320,4665484107630073627409594683228210),(323,8892393620597372362921),(326,124834799207891881519792151),(338,1116976278525190201),(344,574462213715251956607731613832),(346,136902688121001),(350,756688308402659385),(351,7084306412612870471737),(366,94903075195733588503248922),(369,6369414459848786694579663816376346),(370,1761454),(371,1860040527677186101),(379,1121530463808970936),(381,11363613216609780801565),(383,114859537981652103437107245),(386,11363487114170745634845),(388,8892393622246639665310),(389,10920936393187220856840),(392,112162871140533),(394,112163139592379),(397,1121528811856904328),(400,2398342472750139179028),(402,112163139592373),(403,109963645501465),(407,93095331755526077289029685),(408,9335151511563211808925),(410,230905831325756),(411,1053952271081725977),(418,309519165776039699101331357702),(427,139104932667561),(430,73753219748578353382531220),(435,792315781392715601670683688992),(439,9408961000907042463897),(446,93096660195863496095137845),(448,132507192058014),(449,128451984265228652957433923),(451,1663173),(452,8892375605650315149487),(454,139104597401788),(458,7971157823259966379557825250639876),(464,13691822274),(465,15906439365),(471,12027664488512367419458),(472,30830375736082308503060484),(480,1035945575865442498),(481,14832672962),(483,17114185886),(484,16980582641),(487,563000535318700052),(488,8855491124149307170868),(489,69521278309069609562202195),(493,14631485523),(503,8781690621113876734121),(510,1117012562744901725),(512,14021128846211247677481),(515,57491281263333675548262985215131041796),(517,71939757254718455763452074),(518,574469165407708167345565540503),(524,195720318345284),(525,132507192090782),(527,118478825837213285475287046),(528,1144051210120536233),(530,963885232645791938),(531,1135012665455501376),(532,1135035763588440154),(533,119860459299015),(536,17046896713),(539,1513254010252525640),(540,139654890078317),(547,17047290008),(548,1121514518876848308),(552,72846562344937562890952873),(556,579410346246055599120306307122),(558,14430134434),(559,14698569890),(560,16644636824),(561,208915598630972),(567,15385025941027131113508),(580,1035945572240924774),(584,139651399491609),(589,4169446081556575068201),(590,1135043461243666541),(591,626471413208890030131168886964),(600,98966248038457),(602,1121520566123585717),(604,74055377348943474150629534),(617,229263408775218),(621,2031768),(622,995401633273184432),(623,136352328220729),(632,1878057675569782834),(633,231454378844210),(634,8539867496350649926114057868328964),(640,73753109108662251763941538),(645,23891640325),(650,8597223194671573516441),(653,17114685633),(672,109411771653785653128945743),(674,8744815164409612288203),(675,9187577558973266862233),(680,128657222991978),(685,2679077),(694,14647124667723489001476),(697,8892402629447505428653),(698,139104127639708),(699,76775607953990680858476714),(701,16980517045),(702,138554573168874),(703,71939757254703061325463722),(706,13209003790334295916614),(713,72846304045475188969119897),(714,196819762864175),(718,2089134),(720,7527140879617729233055),(721,1085498367852478669),(722,9408924974858400030896),(729,1148549312122437783),(731,76169189333477698096889914),(732,8892402629447102455981),(734,8892199942721033732249),(736,17114513491),(749,1753171),(751,237501088940082),(758,9003029039697641357499),(764,1044962122311254207),(766,206716306628649),(775,4612172461069388251196),(778,4612172461069388439602),(786,14351864145614343290884),(787,1603350194404778057),(788,14499438098204019703812),(789,1769969080590188548),(790,1032561981677167196013498253316),(791,14942159955973048942596),(792,14794631044877875544068),(793,4612194985665668808784),(794,117660227125299),(795,233653469462564),(796,3449191),(797,3547457),(798,3449143),(800,3252489),(801,14315015698961427202052),(802,14499483139698522718212),(803,14610163604140780027908),(804,129660319644891343849947155),(805,14942204997467551956996),(806,233103042428978),(807,14351918195407746891782),(808,579387977797812130688010534940),(809,1085496718316355754),(810,231453774987314),(811,235302065684530),(812,3514715),(813,3449113),(814,3186971),(819,1541591888941272553707278082113540),(820,59485184131473332103424687336996339716),(824,3449129),(825,19932323896),(826,3547433),(827,3186987),(830,3547451),(833,3449141),(835,9408924972658906751145),(836,3547445),(837,2924855),(839,33249260510082084213694514),(841,4169446102448839475241),(842,3547447),(843,3383611),(844,3416379),(846,3383643),(847,9408979025203169861819),(848,1603418372716699653),(849,77076621928287971490742330),(850,4612194981814492160041),(854,195720250826797),(855,3416411),(856,229254751731762),(858,3252551),(859,73751411787513494880157849),(860,136905573802137),(861,3514697),(865,3416405),(866,3449173),(867,3514709),(869,3449175),(870,196269402898485),(871,1135039058767880232),(872,8892389116999288594608),(874,93700237387201060671373399),(875,37782916629923850497703956),(876,140197933899800),(878,544994935116857380),(879,3449189),(880,139104597270716),(883,574473699359187614264108327065),(885,1612349146651181097),(886,3481959),(887,1333164457022914577),(888,4605253625684767295239061072528333671166427140),(889,3416427),(891,3481963),(892,1751945887061426180),(893,8781708649255677542556),(894,11364338369271941210148),(897,3481969),(898,623996741834759925533552607300),(900,227055728476219),(901,139103053766828),(902,7220847338065918208001973361442822),(903,1121525515335098537),(904,1711507513289834588),(905,8892375605649576845480),(906,846779546229661850),(909,207266331328604),(910,107603031985791179437031477),(913,11806479219254303875113),(914,13135216819544397938756),(916,1711436584052023349),(917,1387144423317872681),(921,1121530463137636536),(922,139101912703165),(923,11363757331797856657449),(925,139104396091548),(926,13135135732757651398714),(927,132507057873052),(929,11474437796240113967145),(930,7121289991998519263407),(931,16980353196),(933,7933045816481526595737),(934,139648178266169),(936,1711436585125765173),(938,1071985916682657955),(939,9187523498183606452417),(941,8892402629444485013660),(943,136352864600133),(945,196820165517359),(947,1139544861915447452),(948,139654688735401),(950,136905372786869),(952,11363446580124630417433),(953,7527140880167015252121),(955,1076489519061647518),(956,109414226124958),(957,18776927656597554358921924727409786884),(959,1612428320011780166),(960,126454038577225),(961,131957099831405),(962,195720318378052),(964,15495828033999032819765),(965,13355951675504417628234),(967,72846340961471437913522338),(969,6288116494234483329109414275072041),(971,139654688366682),(973,1396151622773940262),(974,4868253730073178684393157892251700),(975,1040455772024987687),(977,1071983718196175011),(979,544997684500004920),(981,1603340847884443689),(983,544992183921819689),(985,9187518998432873783449),(987,17114710079),(989,1387144423384981540),(991,117661167190085),(994,4169446102448839639090),(998,140203907358895),(1001,563016481458626613),(1008,65893836551233297407426584),(1093,11364032117902022246458),(1094,8560329705973257412771),(1095,544989436484976690),(1096,4612194975217959215145),(1097,1121528813870055605),(1098,14462598659850004201478),(1099,1582191371073917402547305542893572),(1100,13356212885382383886439),(1101,1711436585125814325),(1102,1711436585461358645),(1103,1148524020402397338),(1104,3383607),(1105,3088695),(1106,208915598319661),(1107,140203236270255),(1108,1541626551262151142884897198227460),(1109,1612350796187099174),(1110,1103512766160625855),(1111,1603350193397932105),(1112,117660227412019),(1114,1657393389933035568),(1115,1099007517198532786),(1116,13825990830),(1117,11437445230550160130089),(1118,11437373172956122202137),(1119,3481957),(1120,76775645036625613304774706),(1121,7121289991998116454554),(1122,2941239),(1123,4464382312605236477972),(1124,139103993299125),(1125,139104597156043),(1126,1067459227310989472),(1127,139654956908725),(1128,139103053521077),(1129,1044962122311000235),(1130,139104932954293),(1131,136902687924377),(1132,1630365194897940522),(1133,563016480049299512),(1134,9408924972659376513193),(1135,195720318345252),(1136,195719647010852),(1137,195721459228708),(1139,11363757331797856657444),(1140,1612347497383649359),(1141,1148552610925994159),(1142,139104060186805),(1143,1121523314969739433),(1144,136904768495797),(1145,1387139475112869893),(1146,11400367093718708535338),(1147,3088681),(1148,195719982514212),(1149,3088753),(1150,544996034964029478),(1151,3615868118959888179236),(1152,31132348864501445294366740),(1153,136904701288617),(1154,139104597450939),(1155,8892199941072571670681),(1156,563016481123303480),(1157,72544035543945051993604208),(1158,3416445),(1159,140203907670206),(1160,1603421118743322731),(1161,169881123831858),(1162,3481897),(1163,1711436584052072507),(1164,131407411994782),(1165,1603350194404778020),(1166,136902688022697),(1167,17047437395),(1168,3088705),(1169,3449209),(1170,16711901353),(1171,136905574195401),(1172,92369178271801),(1173,3416421),(1174,3416373),(1175,16711688373),(1176,16711590041),(1177,136905574195431),(1178,113262516822174),(1179,4612100385330992422953),(1180,2924841),(1181,196819494158374),(1182,136353804779672),(1183,37782326334113491792052244),(1184,15906611389),(1185,9335137996364337193136),(1186,1603418372179566597),(1188,117660831694999),(1189,71939794188723605458084010),(1190,11585118262331840045082),(1191,9002880405514828939417),(1192,1711436585461309493),(1193,1711436585461358651),(1194,13208377722364716834889),(1195,89464679944441726964629529),(1196,136904768397465),(1197,9408708775686597705888),(1198,71939646596776409353797790),(1199,1121523862712033332),(1200,27918278712),(1201,1071983720075411495),(1202,8892375605650315206863),(1203,70124486727690471777525896),(1204,1121528814205739183),(1205,905329639316201622),(1206,9408924972659309617328),(1207,1878060973500547109),(1208,8892375605649106927791),(1209,486447589735604274),(1210,136901614280841),(1211,9335151499466705035458),(1212,8892375605648435757214),(1213,1117025214779031651),(1214,563012082405703748),(1215,563009331411771418),(1216,1711436584052072501),(1217,208915598762076),(1218,16712106041),(1219,1053947874310463552),(1220,23891632205),(1221,1612345298024710185),(1222,1396151622572613654),(1223,1396163717603221529),(1224,76775681921121956243431582),(1225,1396151622572638230),(1226,563009334230417468),(1227,202867143884836),(1228,486442641329111076),(1229,13577312605488510672937),(1230,8707921659766834151599),(1231,563016481458847800),(1232,107212853936277),(1233,70126220762172394527023240),(1234,1603343596931948585),(1235,1612349146651091017),(1236,3023169),(1237,196828621234246),(1238,13577312604387119996969),(1239,195724143591527),(1240,11363464597822077575204),(1241,32644797429120939409686569),(1243,15705358435),(1244,4612172463815952605225),(1245,140203907309743),(1246,16980582632),(1247,1396151622572638246),(1248,1396172513696243753),(1249,14020579443897663463516),(1250,923343489412317364),(1251,1630365194897940554),(1252,1076488965346123938),(1253,131957302050973),(1254,1139515171880214698),(1255,4612194960923569856553),(1256,1085498365570457769),(1257,108205945161900482590728256),(1258,737297),(1259,140203236245679),(1260,9372026963313365237810),(1261,1044962121573089475),(1262,1103509467558502598),(1263,1711436585461702716),(1264,10920724722354997215240),(1265,71637488735172821102379162),(1266,139104060145845),(1267,9335110951675620638893),(1268,8892402629997260972201),(1269,4464553463685533098037),(1270,136904701567177),(1271,7121289991998116544671),(1272,8560329699926614810820),(1273,132506722099376),(1274,7121289990348714778777),(1275,1139544862318485692),(1276,120960239280281),(1277,8671010170416655884454),(1278,1396149973305196582),(1279,98967321780281),(1280,126458199302230),(1281,229255087276082),(1282,207264854720562),(1283,4464621033075925188664),(1284,29621892683356498305630233),(1285,136905574113481),(1286,15121510078609214046209153087049875460),(1287,4683302147832440875226235008871917653831237636),(1288,15121652085187000624538223610226065412),(1289,9372026982012244525242),(1290,569483248557709473859642834972),(1291,1085496718383702214),(1292,140201558548671),(1293,1603340845535633449),(1294,208915598770267),(1295,106115489988767),(1296,1396163717603172383),(1297,1387141124581662749),(1298,140201558532283),(1299,128657222557782),(1300,195720318099492),(1301,136355146301539),(1302,1040449725517078678),(1303,9335137990316217794720),(1304,121510666264775),(1305,9408961005855985311856),(1306,102266125508775),(1307,1769960285570908164),(1308,1121528264113987696),(1309,1121530461124231337),(1310,1080966173539803194),(1311,1342132618984276011),(1312,579425459515937256217439043634),(1313,8781708643209840279722),(1314,869298093988061337),(1315,1071986469458690091),(1316,139650460450867),(1317,9187550532427432255689),(1318,3615931167705336840230),(1319,846779546430947482),(1320,1139531664554631277),(1321,138551887888505),(1322,109964048670784),(1323,1878059875398467634),(1324,11364045562174008369188),(1325,131954818097264),(1326,136352864600151),(1327,1333096279584350225),(1328,195720653922377),(1329,202317723713553),(1330,4169446090902021226537),(1331,139104597409964),(1332,1896077572711030825),(1334,140203504705711),(1335,1139547611298881717),(1336,1053934680170930216),(1337,9408924951217289158816),(1338,117659019452456),(1339,869299194305118361),(1340,190221686366234),(1341,132505916776608),(1342,14698364986),(1343,17114710175),(1344,17114734782),(1345,869295893421129864),(1346,1711436585125814331),(1347,3615931169354604281894),(1348,229253677752355),(1349,486442641329258546),(1350,990906280116977816),(1351,15532644931812305838116),(1352,96718677547953526690521113),(1353,569512871446643150714812645448),(1354,569517102687011801916924149842),(1355,24764162104),(1356,76775275912596254105075794),(1357,11474338724745497190441),(1358,170980635459634),(1359,4058747620858152837161),(1360,132505916743840),(1361,963869281203159065),(1362,139103053553853),(1363,120960238985369),(1364,29621708139352918277373974),(1365,11437526296993122795542),(1366,2089303612203088261587729672962052),(1367,9187564030580252770440),(1368,138554371817629),(1369,1711436584052072493),(1370,209463542431797),(1371,209463542431794),(1372,963869286504931380),(1373,170849024859902946555495235588),(1375,628945479714178354659387236522),(1376,16107888752),(1377,208915598319645),(1378,136905574121529),(1379,89464679908407982143356964),(1381,208915598417949),(1382,136905573605529),(1383,1099002567986733237),(1384,1751954682080706564),(1385,1387141674337476628),(1386,14429782056),(1387,544994935116832809),(1388,1139544862318485724),(1389,869298094524989593),(1390,4464598513424896770089),(1391,1878054926924947506),(1392,486442641329135657),(1393,8892393622247847714991),(1394,206716306726953),(1395,1657439573716639852),(1396,13691838661),(1397,1085496718316462281),(1399,7121298999197572677802),(1400,9334921800491271078058),(1401,9408978994413018955946),(1402,17047289943),(1404,195720317820963),(1405,3615931169354671366185),(1407,140203706032315),(1408,98966986522773),(1409,8781713157805590405283),(1410,11476992165),(1411,4612194962572635971625),(1412,563012080190840873),(1413,169328817643545),(1415,1396148323836280854),(1419,1148547113099509926),(1421,72845197051658138817970329),(1422,70125113998057619821199513),(1427,9039976582034362949807),(1428,1080969472074686528),(1429,72544035516920154888839226),(1430,4612172461069388365874),(1431,12483723315),(1432,1121528811856904388),(1433,9187582063123187425471),(1434,17047289977),(1435,864788446912536744),(1436,873787398823288983),(1437,119858847703092),(1438,9187383865151929393300),(1439,117659824758836),(1440,98966248038452),(1442,8892393607402762928297),(1443,4612231013360290193464),(1445,15436439719),(1446,25233924161),(1447,199567937781810),(1448,37783101309035419548426281),(1450,105563317805113),(1454,72846488553457668425375913),(1455,56826302738952798155849876),(1456,1914091971287842864),(1458,864795043109781656),(1459,72846562326909969168187560),(1461,1076489519061254295),(1463,1085497266528575663),(1464,1139540462862434497),(1467,905323042246467737),(1468,114857324944418279247003828),(1470,28682984419982309845688739230674320646646179872772),(1471,8781708649256549998759),(1475,2031835),(1477,1135033564565127261),(1481,51509674140279809521464314950339133444),(1482,13135162773048992120900),(1485,76775645018611214795644986),(1486,117660227100730),(1487,970579147049783329211019296774),(1488,1062978719843868847),(1489,1693493110754312313),(1490,16644751512),(1491,138554573144173),(1492,8523323606392395554974),(1495,1134990677303287881),(1497,128656283213930),(1498,138552827412601),(1499,1711499815500619836),(1501,17047683286),(1502,14362935417),(1503,11585118260682169860122),(1504,1612350796187099177),(1506,963880284305956928),(1507,139650057314361),(1508,113812339941562),(1509,8892393620597171101872),(1510,17047404617),(1511,17047404744),(1512,777501304935034428973220593690),(1514,128657222738026),(1515,139651869827258),(1517,4169446102448839548969),(1518,136353804722337),(1520,8707723493685574607012),(1521,9408924974858399916207),(1522,1135006073419169829),(1523,206719461556345),(1524,864793395117137981),(1525,1085488469965807769),(1526,7121258451955640090760),(1528,1085488469965807775),(1529,140203907702974),(1530,11363739317948901638164),(1531,17047404665),(1533,229254751731771),(1534,1080969471201894459),(1535,114855037250852332407046197),(1536,1080981571736109168),(1537,114857324944418279247052986),(1538,139650863153215),(1539,117660630065216),(1540,13577366650333441122352),(1541,117660227412026),(1542,17114685671),(1544,1035933474257100859),(1545,93095774477390448622878779),(1546,1035945575462150246),(1548,1058450378587398298),(1549,14020088508102268690485),(1551,76775645036625613304946770),(1553,1040444774828761246),(1555,17046896761),(1556,132506990534832),(1557,105564391546937),(1558,138554169589859),(1561,117661167190102),(1562,117661167190088),(1564,14362935448),(1565,8892199942722308923552),(1570,93700237423233158507462728),(1571,76775423657688928559104113),(1573,108207494967681380520935510),(1574,9150449850652828827709),(1576,8892199941622730186912),(1577,9039990093386020774063),(1579,131951596871792),(1580,1080992565509857332),(1581,837761897788293177),(1582,11585118262331840045098),(1584,131955757621360),(1585,229254751731765),(1586,1139540462862344379),(1587,25233924137),(1588,231455318351913),(1589,195721459155021),(1590,138548666663033),(1591,1441187619047669777),(1592,1053952272357073005),(1593,93090719578555914608091186),(1594,89620667891861),(1595,7527140879617729355936),(1597,881445952768588336074682662918),(1598,1297054836503805975),(1599,2545889393294543290374),(1600,968380583385440407),(1601,14020390286112150356027),(1602,11363757365882918445097),(1604,3800470670434919473193),(1606,138552827641980),(1608,7121289988698977624212),(1609,14020606465495427686492),(1610,767593554413274295213503217714),(1611,93700385132293735796523067),(1612,463909248083238937),(1613,93700606493222621519609968),(1614,9408956483562110443640),(1615,15495544278082228994074),(1616,11437373166358045704217),(1617,1116991671687913513),(1618,117661167468602),(1619,126458199326793),(1620,34156213174254881468850217),(1621,17047289925),(1622,1144042955796766823),(1623,17047404696),(1624,4612194981814089457705),(1625,1121530461124108441),(1627,126456656355490),(1628,13577312605488443564073),(1629,131955757547593),(1630,98967321321529),(1631,3800470677031989239849),(1632,105563317526592),(1633,117660630319168),(1634,4612172461069388365877),(1635,126454038577239),(1636,1035945575462404198),(1637,139654083879021),(1639,231453774987317),(1640,136904768495769),(1641,1715925339601330229),(1642,242661032893111665791353634836),(1643,139104932921528),(1645,1878129702909657138),(1646,1441187618913452049),(1647,1121528811856863385),(1648,14647012060140618694660),(1650,11363568181163262910514),(1651,1053941277240696884),(1653,72846488539933674329964712),(1656,138554573168797),(1659,128656283091031),(1661,9187577558973267116185),(1662,9187442425141090525320),(1669,13355938164705535516714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24da09ec3e3092d 0x235c029414f8546 0x14c497881480a7 0x66c14e89e084f3) (w 0xc8c15a87fe8647 0x2b0c32386410032 0x19bc39685690ad6 0x12943588655165a)) (q (w 0x17bc44084e7089a 0x94c1e287c90ec2 0x21bc06b82790d72 0x28e402e80531472) (w 0x212c5608cba80a7 0x884101405380a6 0x181c235850480bb 0x16ac4ae42038bb2))) (q (q (w 0x9a413542798012 0xdec02e837484d3 0x188c2d8859c80bb 0x1fdc352883284d7) (w 0xf8e42e88551042 0x2162207c23b000d 0x14c3f343e387c6 0x135c26a81de88d7)) (q (w 0x109c41a41df88fa 0x135e25287f889ab 0x42a06ac00f01a9 0x44086400f801e) (w 0x46008810a821b 0x1da04ac09500ed 0x29c03b409f813e 0x41e0838076814f)))) (q (q (q (w 0x276a03bc0b700ed 0x13bc2a040b788b6 0x4e009878e8217 0x32a2190c29b0641) (w 0x139c03f451189ce 0xd6e1ad83e280ff 0x2daa0adc05102b5 0x5ec1ca41498292)) (q (w 0xe5631585070a0a 0x13e428e84450849 0x16742fc893511ba 0x243c0968a7f0996) (w 0x1a8a096c5250b3e 0x177423743e3899e 0x2c413a44258bb2 0x1204415446f84b2))) (q (q (w 0x150626588208a3b 0x10cc50f822f06ed 0x27442eb873b02be 0x8be12584450a62) (w 0x247402085270459 0x2e8453f8354845b 0x15bc56c8bf30bc2 0x75c1aa45d78b32)) (q (w 0x17842a68a8114fe 0x175c3a385990ade 0x75c102838c83af 0x175c25e87470976) (w 0x75e262856f0b32 0x299c0ff84cf0455 0xf8a0ffc38d098a 0x6a2102c53b09a2))))) (q (q (q (q (w 0x1a4c26587f103b2 0x20a44138557104a 0x8ae2628823089a 0x8ac2658a0b0351) (w 0xd5624188208353 0x155c1368b2f0351 0x6a61e48829104e 0x8ac26584830c69)) (q (w 0xa43ec83271416 0x6a61e481a9100e 0x2082115c53111b9 0x6a4193c4cb0a3a) (w 0x6a42f783268353 0x5ec2128a888353 0x1b7c313881e864f 0x20b4414889d0e5a))) (q (q (w 0x235c44543e3904a 0x1fc434183e3084b 0xc1c44e81bf0e5a 0xf8e1368829105a) (w 0x175e40f847f0a81 0x2bec40388d11191 0x207429982f30fe2 0x6a410285fb071a)) (q (w 0x14443f8420589ce 0x207441385890aae 0x113410288248bb3 0x8162eb80251046) (w 0x4543c9825f02fd 0xa419c88df0996 0x9ac36f863d0c76 0x1cc4403839d072e)))) (q (q (q (w 0x25f42ec823b0e5a 0x28f464983e30fe2 0x17ec49385331052 0x139c3d8877d0532) (w 0x20b425285d7104a 0x20740128823040a 0x249c59541158bfe 0x20b408a892f056a)) (q (w 0x150208ac5d7040a 0x1cb45ff42058906 0x94c414865519be 0x1f6446b87f1068a) (w 0x3d402d84a5040a 0x1ec43be85d7022a 0x208c226882509ce 0x20b208ac82f004a))) (q (q (w 0x29f44114205937a 0xf8e4de882d094a 0x20ba2a0c4cb105d 0x299441385d7981a) (w 0x1fc42a08b9d165e 0xf8c29085291052 0x32921f1c115100e 0x13041aa45d98a82)) (q (w 0x1f6441684a51046 0x1764293816d137a 0xf8e08a83e30be2 0x123440f89ed06a9) (w 0x148430182d10fb2 0xf8c1e745f9822a 0x201c05983c9105a 0x4542fc881d0eda)))))) (q (q (q (q (q (w 0x53c09387f08c57 0x20741e4882d07c6 0x53e2fc862b0fb2 0x4540a7876d100d) (w 0x1ecc2eb873c829f 0x53c414811511de 0x109440f45d785a6 0x1a0c2eb882108fe)) (q (w 0x6fc39687f10dbe 0x334440e8be9113a 0x814136814f1052 0x8144af8806840b) (w 0x1f642a08354840b 0x13a42db4205840a 0xf8c60688270352 0x207c1cd814f1052))) (q (q (w 0x20bc08a82050a4e 0xe241c0895c822b 0x1472102c5e1088a 0x1f621aac821022a) (w 0xab462d88070066 0xf8e08a882b0542 0x2072212c3bb13b9 0x45441582a707c6)) (q (w 0x1476183846287c7 0x223a2a0c1610b79 0x184c11745b784a6 0x27a22dec445050e) (w 0x15cc51a45d78a4a 0x17e62cb85e103de 0x188c2a5842d1431 0x1672216c5e10b32)))) (q (q (q (w 0x15743f2462b97c6 0x1a064988ce68c83 0x215a351c55d1091 0x223422e46a58aba) (w 0x334049473d8bce 0x33639e847d019e 0x173a39ec73d08f9 0x1141c080090486)) (q (w 0x10ec1ee40458702 0x10ee246864087bb 0x15743c185231765 0x1df63c18555008a) (w 0x1df430284d10871 0x1e3e2cf84388efb 0x270a3cac9bb0b39 0x17dc38c890d094a))) (q (q (w 0x13142148795054e 0x10e43c189870c0a 0x16723bec77d0c0a 0x173c49985e1043e) (w 0x1df424e85210aaa 0x181421c87830c0a 0x87e30287830f1e 0x1df612989131615)) (q (w 0x173a2d2c43d0b49 0x2f8c2d384450a6e 0x111431584388a6f 0x1e0c2aa860518e2) (w 0x92c2228b448f1f 0x53c66987288f67 0x1e0c67384390f2a 0x10a422684a5136e))))) (q (q (q (q (w 0x1e3c24e821f004a 0x1e3c24e892f0c0a 0x104c546414f8c0a 0x29c2209c0610886) (w 0x1e0c47f8181024e 0x261c183821f136e 0x10ec340839b029e 0x1a064dd80bc8877)) (q (w 0x143a0bfc17f036d 0x12720dbc5130432 0x866302843b0916 0x55c0c3896703e5) (w 0x103407780f100ee 0x3be1d983b7007e 0x12040c3c4cb0d49 0x61a0f9c6050872))) (q (q (w 0x61e30284390906 0x1134538830715f5 0x249c214812701ea 0x53c4c389b7098a) (w 0x61c320821f0f06 0x7cc24e82190d46 0x61e30284390c0a 0x16720f9c3b108f5)) (q (w 0x103c40441298252 0x167210cc815069a 0x66c54343b193ae 0xa7415487d6876f) (w 0x3c0538500881b 0x96c45e40a78022 0xd341a783c68853 0xcde2748336869f)))) (q (q (q (w 0x218a1e3cba715c2 0x10e6434886516a2 0x13a467e81bf1071 0x2b8423586d9185a) (w 0x10c5d38453078e 0x4a408a8439035e 0x215a1e3c4c5181a 0x10ee42e885916a2)) (q (w 0x228441c836f1929 0x1cdc43b867f139e 0x114c5708c2d09d2 0x13144998ba70872) (w 0x11e40948115181a 0x148429383c68907 0xce424184d1115a 0x299467b43c788f2))) (q (q (w 0x229c16a8a330bb6 0xf2450585ff0b3a 0x6bc60683c70bde 0x202a1e3c4790c46) (w 0x24cc5058c5912e6 0xf1c07a8813101e 0x20221e3cc0d098a 0x32f4206829d06de)) (q (w 0xdbe0d78479078e 0x46614c829d0231 0x20ca1e3c4cb1019 0x29fc24d8009114e) (w 0x132c42b8859099e 0x4a408a8c0d1266 0x132c599843a881b 0x4641e3840d0bde))))))) (q (q (q (q (q (q (w 0x454606862306de 0x25cc3fc41198252 0x14a45d387f50ffa 0x188c45685210a4e) (w 0xdbe60684c50bde 0x1cc3ea82d10fe5 0x10362ef867d1412 0x283420683390761)) (q (w 0xe6428386ad02f6 0x15c54586db0726 0x45426587f708a6 0x282c3fa85ff0252) (w 0x1fe43ba87a90e82 0x24cc3ff8557098a 0x17ec29487fd09d2 0x14a43f78299181a))) (q (q (w 0x4641b785fb0bfe 0x1e7208cc129165e 0x16721b7c80907a2 0x2cbc1ccc62306a2) (w 0x1ffc005886e87a3 0x22743f9440d9076 0x1c9c28387ab17ca 0x1fea241c0570db6)) (q (w 0x120c436887316a2 0x10e43fc449b881a 0x126e24d84530873 0x26dc24d836f1031) (w 0x114c22c436f974e 0x126e408880f102a 0x42c00683430cd1 0xbf450485891156)))) (q (q (q (w 0x1fec3ea87ff0ffa 0x141c377818117ca 0x19b437a86ed003e 0x19543268a8b0db6) (w 0x2e9c4db845300ae 0xdbc35c849b0872 0x17fc14c8115098a 0x360ec85fb0a5a)) (q (w 0x1fda1a1c4cb0875 0x2cec22c436f8996 0xdbc1a18811102a 0xe6408a84c5001a) (w 0x17fc14c83d10232 0xd0e0ec85fb0a5a 0x20643f785630431 0xdbe22983b68433))) (q (q (w 0x21cc42e883f09ca 0x15542b1854d10d2 0x146c1cc8115098a 0x9ac2ce82270996) (w 0x21cc06d883e8873 0x6fc4d9883681b7 0x45421c80db05fa 0x120a06dc51b0732)) (q (w 0x1fdc36784e708a6 0x86406d87fb0ff2 0x132c2ce82d500a6 0x13141a1826b0a36) (w 0xf4408c8399022a 0x17ec29685ff0532 0x1a2c63d40db83b2 0x1fbc3d487750526))))) (q (q (q (q (w 0xedc40442198ff6 0x2b8440843439366 0x154c27282190686 0x252406a8977012a) (w 0xf5407585db017e 0x43c0ae812b09c6 0xbcc2aa85751282 0x454262838d03fe)) (q (w 0xa642fd83d10732 0x46426582270672 0x133c004834d05aa 0x76406d862314fe) (w 0xbd450740d58bfe 0x304c64b802b13a6 0x126c4a286ef065e 0x19b433f86950dd2))) (q (q (w 0x336c54a86550db6 0x128c2ed80570bbe 0x242c06a89b7093e 0xce400484cb069a) (w 0x36c31184cf14fe 0x454262852d03b2 0x17ec1e881190732 0xe0a06ac5ff0532)) (q (w 0x28343228393083e 0xcec510807301f2 0x6dc0bd81830fe6 0xbc19788e70e6e) (w 0x1a3c35088af0dde 0x1bb4346867f074e 0x2a4c34d88bf122a 0x195432686b100ae)))) (q (q (q (w 0xf241048115152a 0x2702017c4e70a6a 0x21143fc88351536 0x13141cc8115089a) (w 0x1cc265802e80e7 0xf4408c8399098a 0x3542ff82990bf6 0x1f6c2438832805f)) (q (w 0x1df43ef40739062 0x36e17a84e708fe 0x36c4218a090fb9 0x1cc2ff82990676) (w 0x132c1ed811509ce 0x1314017852f0a8e 0x17ec1e881190732 0x132c551402f81aa))) (q (q (w 0x202c08c8cfb0fae 0xe9c1e340db81aa 0x36c29787ef1912 0x454017880b1012) (w 0x139c06a85fb0732 0x1f5c0e187ee805f 0x262c3ea40db9016 0x213a087c3a7090e)) (q (w 0x19fc08787f50e6e 0xf4c32680570dda 0x53c4dc410f89ce 0x36c08787f710ba) (w 0xf241a7826b0996 0xbc35c82cf0a6a 0xe6408a84c509ce 0xa642fd83d10232)))))) (q (q (q (q (q (w 0x1e02017c0d50bfe 0xbc06a88470d72 0x128c55340db8232 0x15340b585cb0e7e) (w 0x13944db8c5d0396 0xf2457d869b10e6 0x14d416a87fb03ba 0x3542ff85fb07a2)) (q (w 0x30443e187590f1a 0x204406d883705ea 0x21842298399022a 0x36e2628119005e) (w 0x14bc2a384870fc5 0x35442385fb01b6 0x215206ac119005e 0x46401780d50996))) (q (q (w 0x3566538846805f 0x30d444e812700a5 0x1f7a06dcc451062 0x22743be846b024e) (w 0x36c23f8833152a 0x1954358872d0d1a 0xbf42ed80d509ce 0x1a1c23540d5822a)) (q (w 0x235c661889d1616 0x61a06dc2fd0a66 0x18341f08555133a 0x36c19784a5092e) (w 0x15c369872d0cfe 0x45417e85db0caa 0x77206dc34d098a 0x21540b58cc711ae)))) (q (q (q (w 0x1d643e188611716 0x35406d84e70f1a 0xbf419c859d069a 0x132c02d86230bb6) (w 0xf4401785ef01ea 0xe6408a84c50232 0x8ec21487d4805f 0x18f431d8c9b06c2)) (q (w 0x35617c872d0e62 0x21bc22984e7076d 0x3544a988650ffe 0x293206ac60506b6) (w 0x20cc0cd845309ce 0x3543f98835106e 0x20e42298bda81ab 0xcec3f988351066))) (q (q (w 0xce46088bfd04d6 0x356262811501aa 0x1a443768bc10aa1 0x36e08a825b0f26) (w 0x1fdc087c4531411 0x36c08cc7f90faa 0x36e08a825b098a 0x32340a7c5f114dd)) (q (w 0xa6406a833901b6 0x249c29380290996 0x17c42fd85ff0592 0x36e2738399125e) (w 0x2194235810f10b1 0x132c26284e701b6 0x17c42ff8299124e 0xe6408a825b0672))))) (q (q (q (q (w 0x1a340a78cda81b7 0x215436a887308a6 0x131412d80db10c2 0x132c14c80d5022a) (w 0xb2449385270052 0x24bc2f885fb0bfe 0x36e3118399005e 0x115c01d80f902fd)) (q (w 0x1f7c45782e108aa 0x214c42187bd0f0e 0xf4c4958699122a 0x1e4c1db868d0d22) (w 0x139c286825b0336 0x82408c82f90676 0x14d414083c90676 0x45412d850d09ce))) (q (q (w 0x96c19b8a088077 0x1a9c391410f8676 0x1b643ea846b0d62 0x216208cc25b021e) (w 0x1fe20b5c7f7081e 0x4642298865081e 0x303408a821f02d6 0xa6401d8cc90eda)) (q (w 0x17ec2ff82c9098a 0x36c49785f10052 0x213a08cc399005e 0x1b643f0416b975e) (w 0x5ac46a8555021e 0xec6648c0d04b6 0x17fc16484c50532 0x45406d892f0bf6)))) (q (q (q (w 0xa408c85c10732 0x36c619802f0be2 0x1cc01785f10052 0xbc2f88029125e) (w 0x2a7a017c4cb01b6 0x20fc439880309ce 0x1fdc5a883448077 0x215c42c885510ba)) (q (w 0x29a039c7bd0f0e 0x29e17482f1062e 0x1bb4393860d0b09 0xe942ed864d00ae) (w 0xdac27183d90946 0xbb421f839f05e6 0x31da06dc011041e 0x63406d806102be))) (q (q (w 0x26dc053825104d2 0x1cc40640618082 0x15f40308b2f001a 0x13442c384c5174e) (w 0x8a411185a70c42 0x1ae415a892f0b62 0x16742da85ff0532 0x1922006c4cb005e)) (q (w 0x1fe43ea80fd0182 0x141c63f81810466 0x193445f86571516 0x18641958a6680c3) (w 0x288c01580610aaa 0x19fc3778c4b0936 0x15c48a86ed0d1a 0x454597864d0d62)))))))) (q (q (q (q (q (q (q (w 0xa64006869f0b82 0x161c26285ff0d72 0x16d44db85a70996 0x24bc017859d0b62) (w 0xba408a400d856a 0x135a015c2f305fa 0x333c396860d15c2 0x16c2ed8ba70056)) (q (w 0x342f285ef01ea 0x188426584c5056a 0x16d44db82290b4e 0x36017859d0b62) (w 0x2e9c0158ab50c11 0x17bc07a805b0bb6 0x169c31084cb0bca 0x16c42da89b70452))) (q (q (w 0x333a030c02f0b3a 0x16742d885b5136e 0x452039c72d005e 0x2e9c065861914b2) (w 0x1a0c36f85070aaa 0x1fe42298072814f 0x1cb405381810fee 0x26dc2d384cb098a)) (q (w 0xbc2ce85b10b6a 0x1842ff829903b2 0x1fe42298cce80e7 0x131405381810fee) (w 0x16d44db85a70996 0x764017859d0b62 0x29e03085ff0532 0x45424f84a3080d)))) (q (q (q (w 0x3dc06386488183 0x192c317806f016a 0x5ec0c181d10cf6 0x195c31b825308a6) (w 0x30416c82530c9a 0x200c1f383e907ca 0x306c4e388d90aae 0x1fe43fe87ff08a6)) (q (w 0x1fdc3a087a90eea 0x132c2c384c50fe6 0x16d44db85a70422 0x34017859d0b62) (w 0x1cc136806103b2 0x1ce05386f50da6 0x29e2aa80cb174d 0x16d44db85a715c2))) (q (q (w 0x184017859d0b62 0x1a3464b40c180e6 0x103412a86b114ca 0x26dc2d380c1022a) (w 0xbc2ce85b10b6a 0x1cc03081d9001a 0x1ce26584c507b6 0x20543f78c590a21)) (q (w 0x169c2c388091022 0x1840ec800d0b62 0xbc2ce85b500e6 0x2961e080a48183) (w 0x2d94008843f09c6 0xba41788311063a 0x304014897504c6 0x133c26884cb098a))))) (q (q (q (q (w 0x167411485b50c42 0x1842ff800d005e 0x1b541d287c48183 0x312c64d8c97071e) (w 0x2a2c376868d0722 0x17ac128864d0d62 0x2944d0835d0bd2 0x186c3a384bb07f6)) (q (w 0xcc42aa81630006 0x3542e0803b11aa 0x161c262802912ea 0x169c26784d10996) (w 0x16742d885b5136e 0xa640ec800d005e 0x30408a80610bfe 0x1fbc1b7880c8007))) (q (q (w 0xc40788091022 0xa6403980c1022a 0x3403085ff03b2 0x16742d885b5136e) (w 0xe265802f098a 0x22fc61a8a610aa1 0xb645978c010c9a 0x94c545400d936e)) (q (w 0x3408a87bf014e 0xc67d89b70996 0x3455c880a801b 0x16c42d38cfb0b82) (w 0xc265802f0b3a 0x132c2ed8cce801b 0x26dc0c3802b066a 0x167431085b10452)))) (q (q (q (w 0x342f280f500b6 0x16d42ce400d805e 0x36017800d0053 0xbc29a85a70b39) (w 0x17fc16485fb0006 0xbc014800d0be2 0x362c88b9e8007 0x2012014c5631905)) (q (w 0x210440d802b837e 0xbe001888900a6 0xba01dc1c50e59 0x226a017c6b9159a) (w 0x2df4435405b8076 0x34c25984ed09d6 0x45460282f50c2e 0x15542b3856501be))) (q (q (w 0x1f443b587a11082 0xfea030c00304a6 0xef420b838f0992 0x32c1d185ed0c36) (w 0xbcc417838d0dc2 0x1b94344837d0e56 0x71434d80611452 0x214440d88050302)) (q (w 0x112435c80031082 0x14542ff8299159a 0x11242fd802f19f6 0x2c24402402f80a6) (w 0x25f2029c8891082 0x32ac43584e7094a 0x1d52030c88910ea 0x12d422e81e3157e)))))) (q (q (q (q (q (w 0x1334004407389ee 0x1cc052c5ad0b56 0x24c401740738006 0x14e0298882805f) (w 0x222440d8b071105 0x21040158882814f 0x2cdc2e8402b9112 0x17c40b640c191a6)) (q (w 0x356453859c81a7 0x34206dc2fd1615 0x34622d847d099a 0x14a06fc5ef0029) (w 0x32ac08a80a7125e 0x24944028023007a 0x32b443a8527098a 0x21d2029c4c51106))) (q (q (w 0x149c2c480a78006 0x43e001887c81fb 0xc44140fd81fa 0x32b207ec0fd0233) (w 0x29e08c80a70006 0x26b20b1ccad10e9 0x1b7c38185050796 0x5ae274872d0e5e)) (q (w 0x21420bfc4a51305 0x21ac0bf800302d6 0x14a40878ba7100a 0x220c053800301fa) (w 0xc44488410006 0x2694497881a821f 0x2b8440d416b9106 0x1fb41688a8282ff)))) (q (q (q (w 0x129423b848d0156 0x1b8c363891f1956 0x2014435885102d6 0x43c07e85290086) (w 0x22220b5c003014e 0x204a0b5c16b0006 0x1ff4424892f1122 0x5ac43d886310ee)) (q (w 0x29c29480fd021e 0x1e40bf405380a6 0x13a444185571426 0x3f6011891f10fa) (w 0x17bc07e802f088d 0x149c294880500a6 0x14e001888302c6 0xefc61140fd937a))) (q (q (w 0x179c22e85170a32 0x17ec01580f4821f 0x14c07e842102d7 0x7143c440fd8006) (w 0x21f442088511112 0x18042f780f50006 0x3f408c85871496 0x18020bfc053014e)) (q (w 0x14c07e817f0bc2 0x5fe029860281fb 0xb444f68003088d 0x3f605380fd02fe) (w 0x217a0bfc2531181 0x8c444418d9942 0x94c4ec4023898a 0x14c4de8888836f))))) (q (q (q (q (w 0x12943cb41c38006 0x176c4ec41d99806 0x77415a88c083bb 0x23c42ed881b04a6) (w 0x3f4001887d00a6 0x176c27a865483bb 0x288444a876b0f42 0xa6c39686d70c7a)) (q (w 0x1e8460d830704a6 0xc42f85590fa2 0x5b454887ec83ff 0x25423f88510e1a) (w 0x1f443d084fb09f2 0x7fc40d80f510be 0x3f443e858d0b16 0x8ec39686df014e))) (q (q (w 0x18ec0ee88410546 0xc0e181190e62 0x10d401c83de812b 0x21442e480710722) (w 0xc23f84e912fa 0x1c0c39686710ab2 0x14640c9823b0e5e 0xf443584a5012a)) (q (w 0x217c1518723022a 0x21f40e181dd1082 0x161c0298119014e 0x1cc431d800301fa) (w 0xe448188048073 0x77442081ff1036 0x21f42c6858b0386 0xc08c80a701fa)))) (q (q (q (w 0xe40ec87108073 0x70c302855903ba 0xe608c800310fa 0xf4601892f16f1) (w 0x181430384a510d6 0x14e43e88830ab2 0x17fc40d82cf02fd 0x233a038c5ef125e)) (q (w 0x14cc6234095878a 0x1e404a88510a4e 0x14cc60f887480f3 0x220c03880790a4e) (w 0x220c03c881b036e 0x247c4de807110fa 0x8e02980231112 0x21f44418a3b1221))) (q (q (w 0x17c4011872d0dbe 0x266c42040538592 0x20142ab892f1106 0x21f4441803900a6) (w 0x14e011872f0e06 0x3312038c1c51035 0x2224441855909d2 0x1304435891f094a)) (q (w 0x21f444480531036 0x21f42748cce80f3 0x14c40d80790bb6 0x201203cc0230e5a) (w 0xec0114095934a 0x25201dc0531036 0x1e401d885106ae 0x1cb436f80531036))))))) (q (q (q (q (q (q (w 0x8e441887d0046 0xf7c1c284130741 0x111429680410636 0x18c20b8cea8077) (w 0x136409c8a9880a7 0x27425c407987b6 0x2a400489911832 0x2ac403c83b3099a)) (q (w 0x17c0918ceb0322 0x94215812f097e 0x3944ac83c90006 0x1784598842f01c6) (w 0x14c49385e50bc6 0xec55780e709c6 0x25629684450c06 0x12fc02f8ab119d5))) (q (q (w 0x2d9c0048597098e 0x178402980950712 0x39c271842f124e 0x11141e48b31155e) (w 0x14e01d852d0c06 0x1e4040843316cd 0xc6c09780e308fa 0xf0c0098385004a)) (q (w 0xf2400185e30bca 0x180c01d8959088a 0x4e49380530a5a 0x2a840738ae90635) (w 0xec29686030026 0x1054675401380a6 0x1114029801300c6 0xc0b580138a5a)))) (q (q (q (w 0x247c54c403b937a 0x4543a1818c80a7 0xa740cd826d1492 0x220c4b482e480bf) (w 0x17c4dc8cb10aaa 0x14a02fc115100a 0x17bc0128023046e 0x9b402f88890792)) (q (w 0x37c011405f8a1a 0x9b45cd40798792 0xe9464c40819112 0xb6403c80810636) (w 0x104402850d00be 0xf0c5f8405f8fda 0x10410283b507be 0x111466f89330eae))) (q (q (w 0x32ba009c5270026 0x10640d80d3045a 0xac66889ed195d 0x1040098527137a) (w 0x334402f881a8083 0x10443a803b11e2 0x222465880808077 0x220c0208875100a)) (q (w 0x1e62f7823680bf 0xec296802300be 0x94136805280bf 0x17c015802301be) (w 0xae020803b0a5a 0x1b7c31d8a910429 0x1cc41ce839704be 0x1c444be8b2d0e5a))))) (q (q (q (q (w 0x1e84435891f094a 0x22242b184e70fa2 0x1fb401282a30476 0x21d444188411262) (w 0x8c0a78041100a 0xec296802b1036 0xae015881b125e 0x1cb4038892f00e5)) (q (w 0xf443584a50c0e 0x21442b185bb0046 0xac01e80608077 0xec5e6403d8c0a) (w 0xee0158851007a 0x1d4201ec02b088d 0x17c407a80710e5a 0xac428803d005e))) (q (q (w 0xec5e781150b76 0xb7201dc02b0ac6 0x31f40f4811103a6 0x4ac331867b0666) (w 0x53407586250c5e 0x65c1af80bf018e 0x301442f898d032a 0x255c0d987ed005e)) (q (w 0x228434b86a70106 0x19fc49688bf122a 0x604157872b0d0a 0x2104179881b0476) (w 0x8dc1c6814f022a 0xec44485ef01be 0x2014021876b0f42 0x8c29d802b10a2)))) (q (q (q (w 0xac5e7402f8b76 0x214449884308077 0x1b3447c403d8056 0x2014655818109ce) (w 0x9448f88750056 0xb9201ec03d1036 0x168c26083f916fe 0x13a443e859703de)) (q (w 0x1bf2020c965016e 0x1b94344844719a2 0x60401d804111c2 0x148449985e101ea) (w 0xac4288805007a 0xbc44183c91112 0xbe060854c8057 0xee1d7841d092d))) (q (q (w 0x201201ec8fb0b91 0xbe446d40418556 0x1314492802a80a7 0xde44a08b6e80bf) (w 0x186121816115b6 0x1dbc39c84eb0c59 0x2efa038c2550d62 0x197c33c80ff147e)) (q (w 0x19c023869900e2 0x1ac4486875100d2 0x140c13b407184aa 0x24b435880710162) (w 0xbf4252890d0ea2 0x11b45fa407184aa 0x24b417e825500e2 0x334419087b480e3)))))) (q (q (q (q (q (w 0x1e940c087a90a52 0xbf412a827701b6 0x28e2039c025010e 0x14a40938cd10052) (w 0x1ea414e87368053 0x24b4486826d0052 0x9403980b30f4a 0x12943e080710f96)) (q (w 0xa64868729125a 0x1f42038c90d12a1 0x14ec0c340738006 0x25603680fe8103) (w 0x21aa04ec52f0ed1 0x243417e800308c6 0x1edc16f405f80be 0x2efa053c54f0396))) (q (q (w 0x2a624a856d02ce 0x29ca060c2a110f1 0x24f2069c59d03aa 0x90c2228537059a) (w 0x132c2ce80d317c6 0x112069c05f01aa 0x2a466d852509a2 0x12a425581830c8e)) (q (w 0x321430688e70ffa 0x218c3c8875d0182 0x9540698879030e 0x1a64496890d05fa) (w 0x116262805f0052 0xcec2728a4718b9 0x2a634c82550d62 0x225a060c34f0c45)))) (q (q (q (w 0x31ca069c7990eca 0x24b412a83fd0566 0xbf430584c500be 0x131430284d5121a) (w 0x36e48682fd0c16 0x167c41c8a57106d 0x14fc41c40df8b32 0x155419c8c5d1742)) (q (w 0x1ac42ce862309ca 0x24343a880db01be 0x2a206fc2550d32 0x24343a885550b32) (w 0x1d440c380df01b6 0x29cc2ce40a9921a 0x2a4040804481b7 0x11648687510aaa))) (q (q (w 0x24340228a6d176d 0x1145db408185fa 0x22054c2fd121a 0x2a406084d10b5e) (w 0x16a406040818102 0x1d442b1887e8153 0x37e486804500be 0x38e3a882b31651)) (q (w 0xb845df821703d9 0x2192072c2fd04aa 0x7b462e40e788c6 0x25ba036c06d067a) (w 0x25c03680ff092a 0x135407389df01ca 0x18c432586610cf6 0x239c13982fb03ea))))) (q (q (q (q (w 0x100c06f80e311e6 0x11404087510c16 0xbf43028255098a 0xa434c892d121a) (w 0x253404a8a3e808b 0x1ac407f813718ba 0x1a6412a846d0162 0x2b0c17e860b0ea2)) (q (w 0x19ec17184a5121a 0x2a24318864b0cc2 0xa434c8255114a 0x46c3a884030036) (w 0x9dc48682fd0c16 0x61c29d892d05fa 0x11b412a890d0ea2 0xbf413b890d0c16))) (q (q (w 0x31ca036c92d04aa 0x1d4428186b1125a 0x1b448682fd0c16 0x2f1c17d408184aa) (w 0x243417e826d0c16 0x11402f8887125a 0x13c445788a8812b 0x21ac428887509ce)) (q (w 0x24ac5c385310a4a 0x1fb206fc7a1003a 0xce42a080e38166 0x1c4441869905c2) (w 0xbf412a8273008a 0x2c7407140e5925a 0x221c248824b0a62 0x24b417e827302ee)))) (q (q (q (w 0x11403680711106 0x24d2071c25500be 0x15044f981c101da 0x38c3f68161059a) (w 0xa40c1817b01be 0x25c055824b012a 0x24b412a827301ca 0x5dc02f80711106)) (q (w 0x2f1c02282fd00da 0x11402f888704da 0x1b4090808080db 0x11402f888704da) (w 0x1b4642880480db 0x24b402f8045110e 0x17e04e802a808b 0x214401582d30861))) (q (q (w 0x2224366862680db 0x1b42ff85ef01ea 0x139c48f805f1106 0x964288875004a) (w 0x240c420805b1035 0x94294885119a2 0x22242b184310056 0x17c441405b90a2)) (q (w 0x942948cd700b6 0x9429484210056 0x247440d40258056 0x2cf202dc02b004a) (w 0x9e40ab83cf0156 0x14cc25280230e1e 0x6c43f68cb30bc2 0x249443584630e5a))))))))) (q (q (q (q (q (q (q (q (w 0x222402d830700be 0xac15a884106ae 0x2b9c0e44023804a 0x246c1c881770332) (w 0x158c01188750832 0x1b7c44185330842 0x1fb401f872f0e06 0x21ac231872d0362)) (q (w 0x16c183805f124a 0xad442083571112 0x2eec011c0250056 0xae1638c26804b) (w 0x15241f9831505dd 0x13f427f81070bd2 0x16c571800880b7 0x1384184405b87ea))) (q (q (w 0xd9c3da405f82b2 0x1b604382f30652 0x22dc266817508b9 0x13dc24087bd13f6) (w 0x22404281b90326 0x11f2038c1bb02ee 0x1ef41de851f0292 0x1c42f582650902)) (q (w 0x64c0d786ef09ee 0x245404480850372 0x8a038c5f70e3e 0x2563e580818006) (w 0x25e4c2807180e2 0x1c404b82ab0f95 0x170c1d2879e80e3 0x19d437f83cd036a)))) (q (q (q (w 0x1b8c372892b0d76 0x1f3c2b1839b1436 0x17bc0c087c90f72 0x22c07a85210a4e) (w 0x297a04bc089010a 0x1f2c04ec2b70ce6 0x38e24587b881bf 0x1c427b80970f96)) (q (w 0x1c044918c6681cb 0x148c3e485630b92 0x22404587cf01ca 0x13dc03880970f96) (w 0x17cc04e87ac81cb 0x1c404b87cb01ca 0x230c2fc407189ee 0x27dc30e81230bca))) (q (q (w 0x934004873500ca 0x15cc10e8423080a 0x15342a585cf0b9a 0x25e27b85970ade) (w 0x6e404ec19303dd 0x25a072c71f122a 0x2792073c071035e 0x298c377855500da)) (q (w 0x1c0c48a863b0b92 0xaac2fb871f0e42 0x1f240d780890116 0x1c2c518406d81ce) (w 0x76c30f85170a96 0x1ec417985550b0e 0x1cac66e85c914c6 0x19c449686ab0e02))))) (q (q (q (q (w 0x1eb4377866f122a 0x13dc0d780890116 0x1ed42f780e70f92 0x1c403687cb00f2) (w 0x2b1403687cb029e 0x1c403687cb0bde 0x17dc47b81ba80db 0x39e03881ee80f3)) (q (w 0x60404480850369 0x1cfc081854481db 0x1ec417786530a9a 0x64c076866f0052) (w 0x1b43e784f701ce 0x39e03885970f5a 0x3b43d880450cdd 0x194c1c5819304d2))) (q (q (w 0x1b43e78a1703de 0xabc1af40fd80e2 0x1bec19c83170f6a 0xa435587b10afe) (w 0x224043866f122a 0x274076402985e6 0x13dc07e80e70052 0x1eb403687cf00e2)) (q (w 0x118c3e040298b2e 0x7bc46981fc813b 0xa403884f7035e 0x39e01e85f68053) (w 0x1c04338829d14bd 0x1f242b185c90f5a 0x1f3c044808b0052 0x394572402980da)))) (q (q (q (w 0x1f2c15d808500e2 0x39604487b500e6 0x1c0c07288b50f91 0x2240458ae50e3e) (w 0x1f2c3da806d0f9e 0x1334049406d80e6 0x13dc24087bd0776 0x23c43e580e30f96)) (q (w 0xa6038802900da 0x1294036c1871211 0xa426087c100e3 0x1ed2049c4810f7a) (w 0xa2c3d88365129e 0x1f0422686b104b6 0x1ef404480870982 0x18ec0dc84db0902))) (q (q (w 0x1c6438f8721122a 0x1f3c2f984e90bee 0x194404480850126 0x1a402380670052) (w 0x17d4024806b0096 0xd42e340938556 0x224c3dc87c90072 0x22404582cb0e66)) (q (w 0x1a402380670ca2 0x17c4024806b0096 0xd601480930f96 0x22c072c5570b89) (w 0x19442dd80390112 0x12c034804700ce 0x1f22076c04900d6 0xa3c0dc40fd8eda)))))) (q (q (q (q (q (w 0x1ed415c80dd18de 0x196c0448085010e 0x1c1c31d87010ce2 0xa43b687c901da) (w 0x2ac01a87a5125e 0x1f2201ac0930f96 0x1aac381876d01da 0xb1417987b519ba)) (q (w 0xd414182850532 0xa404987cb0be2 0xabc00b8cdc806b 0x12343dc4017860e) (w 0x148466880130f4a 0x24e53487008027 0x1f2401c80dd8b8a 0x6bc044808b0026))) (q (q (w 0x19442ae80170f6a 0x1a402380670052 0x1eb4024806b0096 0x24c0764013806a) (w 0x1a402380670ca2 0x1eb4024806b0096 0xf243e48029006a 0x372009c0130f9e)) (q (w 0xa432880890116 0x12c034804700ce 0x269200bc04900d6 0x24e3e48a5f1272) (w 0xd43d6801301bd 0x155c4cb85c28027 0x2b1429087c90072 0x4c0bb80890116)))) (q (q (q (w 0x19c014865109d2 0x1ac0258069008e 0xe407240358092 0x238c3e783c90f92) (w 0x19bc338892b0e02 0x1944044808b0376 0x12c034804700ce 0xd406ec04900d6)) (q (w 0xd6014801302ee 0xd407a829d01b9 0xd600981770052 0x4c0bb82ab00f1) (w 0x5a009c0350f96 0xbdc3e480390aae 0x11c03380290ca2 0x124035804b00d2))) (q (q (w 0xaac3e582990bca 0x24bc3e540178026 0x1eb415187b50556 0xef40684017802e) (w 0x1c0431e898f0f7a 0x98c3d887a504ca 0x1ed42ab85c30026 0x22c2dd8039125e)) (q (w 0x19c01486510112 0x1ac0258069008e 0xd626d80fd0092 0xcec1b28c690d51) (w 0x2362f2808c80f3 0x155404680e70f91 0x224045832913ca 0x13a456f8504811b))))) (q (q (q (q (w 0x1c64495855d00da 0x11c03386510bee 0x124035804b00d2 0xa4009801704a2) (w 0x1b404687ce80db 0xd40098017035e 0x1b403c87b480db 0x1ec400b8089010e)) (q (w 0xd92036c01304c6 0x21c19d8a631352 0x24bc3da40798112 0x224c3e4803900f2) (w 0xd403687cb0596 0x4c01482630f62 0x17944994035802e 0xa432880930026))) (q (q (w 0x12c034804700ce 0x1eb400b804900d6 0xd43d680df006a 0x5e1838cdc8027) (w 0x17dc38f89150615 0x4c50a8089010a 0x12403580470096 0x1cc3e5806700d2)) (q (w 0x4e03987cb0556 0x1e92014ca9714c5 0xcc3d24035891e 0x1ea415082ad0f5a) (w 0x1ed201cc0e30026 0xf201cc039054e 0x22404585f70ac6 0xe42fb403d8072)))) (q (q (q (w 0x1ce1668a7680db 0x1e65a6892118dd 0x1e2042c2cd1635 0x15e439a40798072) (w 0xdda046c7b3045e 0x92c047896d1432 0x17243e4408f8a62 0x1b438f8703011e)) (q (w 0x22c3e886190aaa 0x23e00987a90112 0x16243e880a70f8d 0x172453185550b0e) (w 0x1c6438f86990e06 0xe4044808b0bee 0x1cec5e5409384b6 0x24c3e485310496))) (q (q (w 0xcb400987a91196 0x23e04782f30e6a 0x4c3d485310b79 0x161c06087d08127) (w 0x1c0c04987c90b8e 0x22c04785f70e3e 0x1f42047c0390112 0x15543c789e90b32)) (q (w 0xb040e0817711be 0x1c6449580450f5a 0x1b400987a90496 0x1f3c01e87c90a62) (w 0xf600987a9011e 0xd4022c24b0109 0x1f4201ac0130f52 0x1c0c2e3858715fe))))))) (q (q (q (q (q (q (w 0xd43e485f70e3e 0x224045803d0f62 0x161c1cc40358072 0x1ec43e887030b8e) (w 0x1e42fb833b0e3e 0x1f2401c80890116 0x23742ce403d8f6a 0x216298844500db)) (q (w 0x1f4401e80130f52 0x14ac0364035806a 0xd43e187d1088a 0x2d8201ec0130f52) (w 0x17dc328871f0aae 0x22c024851909ee 0x1a4033804b008e 0x14ac01c808900d6))) (q (q (w 0x4c3d480350f86 0xa601c8028806b 0xf43e480350b0e 0x1f443ca87b0806b) (w 0xd601a80e2807b 0x1ec2036c43d0011 0xd944fe87b50696 0x22404386230672)) (q (w 0x1f4401a81930072 0x1c5c45080290b0e 0xe42fb87210c76 0x17542d0806c8053) (w 0x69c2dc806502be 0x1b442cb84f7006a 0x4c3d485250496 0x1f4419c890e80db)))) (q (q (q (w 0xe403687b113fa 0x1f42036c0350326 0x26fc01e40878f2a 0xd40c9806d0f6a) (w 0xe42fb87171142 0x1f3a01ec0290f92 0x98c2b787ad002e 0xbcc19c82e91296)) (q (w 0x26fc66e80790f62 0x1c8431d87171142 0x2d2c01487c90bee 0xf450a88fd0b0e) (w 0x11c01c80350326 0x12c033806900d6 0x80c35840178092 0xba44a582510aaa))) (q (q (w 0x17dc38c890d1256 0x23f42c384e71696 0xd40c9803d142a 0x1a403580470072) (w 0x1b6024804b00ce 0x15c42a7805b0139 0x243403682f3062a 0xa43e485f70e32)) (q (w 0x1f400b87b51696 0x23f42c38755035a 0xd40c9803d142a 0x1a403580470072) (w 0x16e024804b00ce 0x1f3a036c31913ed 0x6b4593806d00b6 0x161c01487c90eaa))))) (q (q (q (q (w 0x64c01e8a1511fa 0x1ac0238039006a 0x124025806700d2 0x324202dc0170f6a) (w 0xc5c3d68a4f023e 0x32dc148875b04a6 0x4c3d4805b0672 0x1f242fb87171142)) (q (w 0x23f42c38b4b0052 0xd40c9803d142a 0x1a403580470072 0x1ed4024804b00ce) (w 0x1edc3e84013802e 0x161c00987b113fa 0x64c01e8a1511fa 0x17dc38b88a1006a))) (q (q (w 0x19c034806b008e 0x4e01c80490096 0x96c358844d13a9 0x11c32884e90f62) (w 0x12c033806900d6 0x1f2400980870092 0xe42fb87190052 0xf244334013812a)) (q (w 0x27a404b401790ca 0x21e4014c5230ade 0x25ec27384e910e2 0x12dc08440358792) (w 0x19fc14e82708073 0x20ac12a82f300ae 0xe400b844d0632 0xd41e485bb0e6a)))) (q (q (q (w 0x232c0b940358302 0x15bc216859917c6 0xe619587350632 0xa1a014c5970051) (w 0x110401a88010a62 0xd639a856f0792 0xe61e48039110d 0xe601c84430e69)) (q (w 0x12ec25e87731001 0x1b6c23085090302 0x21c41cd84e700ae 0x5c2268253109a) (w 0x187447688170b76 0x12cc1e4856f0072 0x5e2b780390c3a 0x1fa458080cf01d1))) (q (q (w 0x123412781e50012 0x147c121836906da 0xfc41f684050ba6 0x1cd4195832d146a) (w 0x153442688ed0632 0x152c2eb80430792 0xa42cb856f09ee 0x5c411281aa8053)) (q (w 0x1534215851f0073 0xa430e84090bae 0x13dc2b785970a96 0x15bc014861d0966) (w 0xddc0a5841a8053 0x92402f84450ba6 0xa400b80350c3a 0x15bc1e488ed102e)))))) (q (q (q (q (q (w 0x5c01a861d0e8e 0xf242b788ed102e 0x1f40a140178052 0x25c4110890e8053) (w 0x97467040358a46 0x1e6400187a0807b 0x132c3c340038902 0x332001c7a10006)) (q (w 0xb92023c52b0776 0x1fda024c44500c2 0x12e019848115aa 0x16e2aa83e10a9d) (w 0x1861bd82070121 0x19e0b0857b0c32 0x36a034c43f13f1 0xaac025406b82c2))) (q (q (w 0xcc16180668097 0x267a033c3290be6 0x1e6441806d894a 0x256a043c86b1112) (w 0x2f842ce40898626 0x24402e806106ea 0x128c3058bb480bb 0xc94486843f13f2)) (q (w 0x17dc02e871905e6 0xcc161816100d6 0x1ae10e81fa80bb 0x44007807716bd) (w 0x4741b981550492 0xc4c44f834b0112 0x2fda044c4c50586 0x176033804b00ba)))) (q (q (q (w 0xca404880610159 0x11f427d8c808117 0x23e2c983bb0e26 0x1260b080491541) (w 0xb0c024804b010d 0x12602e84c100ce 0x1dda025c05d0996 0x99c567405d93f6)) (q (w 0x21e29883d680cf 0x2002048c25b1055 0x21c4415883d197e 0x25610f89088127) (w 0x25e0018013080d 0x191204ec0130c85 0x4c32540a78026 0x3360098630815b))) (q (q (w 0x1be001801300dd 0x34600980030c9d 0x36e00180131129 0x284206ec0030c49) (w 0x283a06fc0030026 0x18a2071c0130006 0xc00040e58006 0x39e001862e8003)) (q (w 0x28da074c0030df1 0x4c55640ed8006 0xc00986f081eb 0x3fe0018ad081fb) (w 0x42600180131419 0x446009800318f5 0x466009800318fd 0x1dea08dc00304c1))))) (q (q (q (q (w 0x2e4a08ec0030026 0x4c333411f8026 0xc0098aba8247 0x4ae00981c6824f) (w 0xe52097c01302b5 0x3209bc0130006 0x34a006c0030026 0xc01e40138026)) (q (w 0xf606e809c8007 0x34e4ff8ca31001 0x21d209cc09100ad 0x181a0a1c88711fa) (w 0xa844094149830e 0x52c3bc414d90f2 0x56e2bc861c829f 0x3ae0ab8b3901d5))) (q (q (w 0x55e46488d10ecd 0x1d1c2658bdd1199 0x57e30d8619069e 0x820b5c26315dd) (w 0x22a010c5630476 0xf72045c2c302c2 0x1e9c441416d8772 0xa9c41d417190fa)) (q (w 0x2c405a803c82eb 0x5fe07f8508807b 0x260208dc11b0d7d 0x1324004418d956e) (w 0x6561258a448323 0x2aaa0cbc2cd13e9 0xaec0cd85f71146 0x69e25680a68333)))) (q (q (q (w 0x6b60cf833f0521 0x295a0d8c2bd057d 0x72c02d41b3889a 0x1cb416f84970c1a) (w 0x195c32a867d0cb2 0x1954071405b8bbe 0x6d60f0800881c7 0x214c040848110cd)) (q (w 0xa420dbc86b0996 0x36a0dccaf904ba 0x9bc30441bb8682 0x33433241c18a0e) (w 0x70e2b480a6819b 0x1b720a3c347028d 0x2dc208cc8c70232 0x33463e41c594f6))) (q (q (w 0x141c3a38a50819b 0x2f20bbc1770312 0x13fc58140bd8f9a 0x8e0118886838f) (w 0x327a08ac1151055 0x3ee12a80fb0caa 0x254a0b7c16f03cd 0x6da0e9c4e7156e)) (q (w 0x96c55441d9898a 0x786252890883bb 0x216a0f2c0810e09 0x280a0f3c08114ba) (w 0x20f20f4c719165e 0x7be0408b55054a 0x1ba449d828908f5 0xe9c27386b10d92)))))))) (q (q (q (q (q (w 0x24442d884d08a6 0x7ee04084c5036e 0x7ee0fd82a71789 0x25820fec635111d) (w 0x7f4242881f17f6 0x3320fec4e70bb6 0x33617c836305fe 0x19dc06e81ed0105)) (q (w 0x54c0f5835e8107 0x3e40418663013a 0x1a6c45782df05c2 0x32406386a70db6) (w 0x15c32a819f033a 0x139c52681dd0d62 0x20ac442845305f2 0x24442d884d107a))) (q (q (w 0x35c0fd81fd0eca 0x20426281b71872 0x1b9a041c4cb0a76 0x200c3f580d78a62) (w 0x14c27383b71412 0x96c222850d054e 0x30ac45d87f280a7 0x1ac43468cc101ae)) (q (w 0x143412d805309ce 0x1cfc5b74053888a 0x1114271815d0b3a 0x24ac4d7827c81f3) (w 0x15542fb871903d2 0x4941158b6f05ae 0x2a340a08b650b3a 0x6dc229844509c6)))) (q (q (q (w 0x3e404081ef098a 0x114c02981258946 0x20c26584c5036e 0xce42678a2503ae) (w 0x8ac2ce40538a36 0x14c31a87af0fee 0x75c04184450996 0x146c19c84cf144a)) (q (w 0x75c092808280a7 0x146c02984cb1042 0x49619c84cf144a 0xeac3f8828d0331) (w 0x2742e680dd0a62 0x181c55985550ad2 0x1bb412e825f024a 0x1c7c38b890d0d62))) (q (q (w 0x139c5a681170e32 0x208440e8453054e 0x6dc0298749105a 0x20c22284cb098a) (w 0xce42678a2503ae 0x1fa2029c5990a36 0x24c346898f01ae 0x20ac22984e70d62)) (q (w 0x14c048885b107a 0x28940eb8083088a 0x13140db850d099e 0x20419c851b0996) (w 0x5f41c5840a80a7 0x167449a8227162e 0x20e26284f70296 0x122460a84a301f1))))) (q (q (q (q (w 0x154c2aa83e1005a 0x114c43888731742 0x14c2cc84cb10aa 0x20411384c5036e) (w 0x12ac25480cc805b 0x2824353867d0e4e 0x177c02b805b03ba 0xce401684e509a6)) (q (w 0x2154229825b0eb2 0xbe426281b70996 0x21c4153882510e6 0x166428d8bc90106) (w 0x20dc2ce808100a6 0x146c2cc8bc90106 0x75a016c79500a6 0x188a029c51b0f2a))) (q (q (w 0xb62cc8053005a 0x21c2029c0810a71 0x2043f4405b8102 0x24e04088168107) (w 0x2132066c08110b5 0x20444240dd8102 0x45e040887e81f3 0x20f2092c08110f1)) (q (w 0x2043b241418102 0x54e04088008297 0x2f420aec0811749 0x204626417d8102) (w 0x7a60408c9c83af 0x1d7a0f5c0810939 0x20423041fb8102 0x7fe04084da83fb)))) (w 0x77c08101dd 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,218257487716356),(2,27985199123),(3,4612172442925231702064),(4,13825851550),(5,3800398610091699773481),(6,1765473183786131486),(7,981874339568910491),(8,981891931754954907),(9,614054530138126393590352691218),(10,139104597401787),(11,1139543212648046712),(12,145140366901257),(16,37783101119885884734767145),(17,2080888),(18,2080982),(19,1144045709878091934),(20,76773873942032803291283615),(21,1144016022325764217),(22,17114734827),(23,40047821170884991263719642327080763560),(24,1085478024403820697),(25,905329640121639065),(26,9408924972109620912303),(27,139104597409973),(28,11476992167),(29,7018520887577743580537522093613122),(30,22972025781610655768551428),(32,139649252007993),(33,13423149193),(34,8892235973167320187033),(35,1040449724912836761),(36,9371851319084573728889),(37,905329640121507961),(41,131957033337000),(42,1139541013624791229),(43,227055728476210),(44,227055728476213),(45,15436021862),(46,72241988732144509844242590),(47,72846488553451620104798369),(48,72544293802866783334760608),(50,13691617436),(51,604186678928520290956194832565),(52,990904631453819033),(53,131953275003048),(54,563016481458839608),(55,222656339492894),(56,1053911040402350136),(57,869299194304995481),(58,196819964190755),(59,873797844385079445),(60,9372026922082618794040),(61,139651869835455),(63,13578415989046484197455),(64,249),(65,10201530392),(66,140203907424425),(67,8892267502764704694441),(68,77077913200373682459181209),(69,9335133471322622197913),(70,1139543210366345385),(71,596757225156455092429419511961),(72,136351925076019),(73,12080578612),(74,8634116626737590403128),(75,856686849345768623773202079748),(76,1270064574820999191),(77,127242468005662085500534803),(78,1747438439814627332),(79,106663500800149),(80,106663500800151),(81,107605761581434954997710884),(82,131407411994839),(83,1769956437951479812),(84,140203505017025),(86,1823999633479925764),(91,127558852731075),(93,10403119253),(94,140203907539137),(96,17114710209),(101,139104597409979),(102,14362280022),(104,213860246470686),(105,136351522816057),(106,17114652865),(107,596756620066324459212292563097),(108,1139513522209980564),(109,215509513912350),(110,13422755912),(111,225330175238654026754770034692),(113,17780412347572880980241453911611162628),(114,1769950939722170372),(115,1823994135250616324),(116,213860581916676),(117,7158066371160383324296),(118,216059605172228),(119,574469165407708168995638419609),(121,7896035213850323378312),(122,255041944849009797557095907332),(124,16912449656),(125,242663753787876050948525039647),(126,68623626614880074489698724039321149444),(127,213861655527428),(131,986394983572717723),(132,225328059175747842285173432324),(133,13355929156956256428111),(134,981891933634019483),(135,8781695141207319666846),(136,13134568225869362593810),(138,12483231802),(139,16107110512),(140,299614134120064241323773173810),(141,124834024422105193851928580),(142,279798025736176287515788148740),(143,6287802019077125185725624383586308),(144,1144019870548959289),(145,188182603630526434778720468996),(146,15704457322),(147,2545848859249099292676),(148,17114652859),(149,1747458785141817348),(150,9408924972108547047593),(151,7464808181607999058473310184767492),(154,140203504885953),(155,973128469260990032959909281796),(156,15238127599854312767570),(157,869287647083937940),(158,12765561280206010441805),(159,860288694569083016),(160,12885884992),(161,9372063008603259732006),(162,1044962122311262374),(163,113262651236539),(164,208922913775708),(165,983045),(166,1117021362528796729),(167,13356228775),(168,140203505017022),(169,11275272232),(171,1139544861915390108),(173,1139543211641512124),(174,1753240),(175,9408979024653414047932),(177,1144042963648520303),(181,869299194237984938),(182,8892375605649040023688),(183,128654538793125),(184,9372026982006002319416),(185,71939794188730202393526444),(186,1080969471806275641),(187,107603732840475941045313634),(190,94907539839257717953232922),(191,14353170208199186464772),(194,10773132750418941878306),(195,15704498285),(197,94569275629730),(198,37782547839171858839019570),(199,70124486750212318741995656),(200,14429831326),(202,1085473625686220953),(203,7121289985950198505625),(204,4464575972337619640342),(208,10847144907794660253730),(209,12027664488512367419461),(210,8523413693780588830883),(211,14499703843019372593156),(212,1148557008905388090),(213,95668787273890),(214,11437445232199427571759),(216,864783497633407033),(217,1878059875398541362),(218,1058459174680486046),(219,1785946),(220,13135477955743474712611),(221,1765453939245309998),(222,8671014676765800259753),(223,563012080190791721),(224,114861087508179586424184885),(225,14499703851815465615364),(226,9335137998564367016096),(227,1071986469458370723),(233,37783101291033666026692658),(234,1085496715765997729),(235,864790092891226173),(236,2089050),(237,9335124487216131694765),(238,3615931169354604281878),(239,9408911463510231793814),(240,563016481123295288),(242,76170960747881613568704580),(243,14362935416),(244,1148531167630712952),(245,138554169557101),(246,1342130966160039973),(247,12886147129),(249,56826565841011078619315151099922628612),(251,107605761603952953134563373),(252,15680214383551335211049),(253,13422755909),(254,1638552),(255,152),(269,911217564834510601242796245039),(282,4612194981814492168239),(283,139104597401793),(284,13577312605488443564077),(291,72846340749793457857699976),(299,231452701007907),(308,13020651699),(317,1071985919434211494),(318,846777897163456660),(344,574462213715251956607731613832),(370,1761454),(371,1860040527677186101),(386,11363487114170745634845),(401,1333122118107602952),(403,229251932921891),(408,9335151511563211808925),(426,14362820666),(430,73753219748578353382531220),(448,132507192058014),(451,1663173),(464,13691822274),(472,17114652862),(481,14832672962),(497,110513401315385),(503,8781690621113876734121),(512,14021128846211247677481),(524,195720318345284),(525,132507192090782),(530,1103509467558502601),(531,1135012665455501376),(539,1513254010252525640),(552,72846562344937562890952873),(558,14430134434),(559,14698569890),(561,208915598630972),(567,1387139475112755219),(600,98966248038457),(622,995401633273184432),(623,136352328220729),(633,231454378844210),(645,23891640325),(653,17114685633),(654,1711436583984963637),(672,1085473625820438681),(685,2679077),(698,139104127639708),(699,76775607953990680858476714),(701,16980517045),(702,138554573168874),(714,196819762864175),(718,2089134),(722,1148550411970011312),(729,1148549312122437783),(731,544989436484976693),(748,13423296570),(749,1753171),(751,237501088940082),(766,206716306628649),(775,4612172461069388251196),(778,4612172461069388439602),(789,1148550411970019521),(793,4612194985665668808784),(796,3449191),(797,3547457),(798,3449143),(806,233103042428978),(810,231453774987314),(811,235302065684530),(812,3514715),(814,3186971),(827,3186987),(830,3547451),(832,140203907539131),(833,3449141),(836,3547445),(839,33249260510082084213694514),(841,4169446102448839475241),(843,3383611),(846,3383643),(854,195720250826797),(855,3416411),(856,229254751731762),(858,3252551),(859,73751411787513494880157849),(865,3416405),(866,3449173),(869,3449175),(878,544994935116857380),(879,3449189),(885,1612349146651181097),(886,3481959),(889,3416427),(891,3481963),(897,3481969),(900,227055728476219),(906,846779546229661850),(909,207266331328604),(910,107603031985791179437031477),(914,13135216819544397938756),(922,139101912703165),(925,139104396091548),(926,8560329699925943459990),(927,132507057873052),(930,7121289991998519263407),(931,16980353196),(933,7933045816481526595737),(934,139648178266169),(941,8892402629444485013660),(945,196820165517359),(952,11363446580124630417433),(959,1612428320011780166),(962,195720318378052),(965,13355951675504417628234),(970,17114734779),(973,1396151622773940262),(977,1071983718196175011),(981,1603340847884443689),(985,1085497266058829993),(989,1387144423384981540),(994,4169446102448839639090),(1001,563016481458626613),(1095,544989436484976690),(1100,13356212885382383886439),(1103,1148524020402397338),(1104,3383607),(1106,208915598319661),(1112,117660227412019),(1116,13825990830),(1119,3481957),(1122,2941239),(1124,139103993299125),(1132,1630365194897940522),(1135,195720318345252),(1136,195719647010852),(1137,195721459228708),(1140,1612347497383649359),(1141,1148552610925994159),(1146,11400367093718708535338),(1148,195719982514212),(1152,31132348864501445294366740),(1154,139104597450939),(1155,8892199941072571670681),(1156,563016481123303480),(1158,3416445),(1162,3481897),(1163,1711436584052072507),(1164,131407411994782),(1169,3449209),(1172,92369178271801),(1173,3416421),(1174,3416373),(1183,37782326334113491792052244),(1184,15906611389),(1185,9335137996364337193136),(1193,1711436585461358651),(1194,13208377722364716834889),(1200,27918278712),(1201,1071983720075411495),(1205,905329639316201622),(1209,486447589735604274),(1212,8892375605648435757214),(1214,563012082405703748),(1215,563009331411771418),(1216,1711436584052072501),(1220,23891632205),(1225,1396151622572638230),(1226,563009334230417468),(1228,486442641329111076),(1231,563016481458847800),(1233,70126220762172394527023240),(1235,1612349146651091017),(1237,196828621234246),(1238,13577312604387119996969),(1240,11363464597822077575204),(1243,15705358435),(1247,1396151622572638246),(1250,923343489412317364),(1251,1630365194897940554),(1252,1076488965346123938),(1253,131957302050973),(1254,1139515171880214698),(1256,1085498365570457769),(1265,71637488735172821102379162),(1267,9335110951675620638893),(1269,4464553463685533098037),(1271,7121289991998116544671),(1272,8560329699926614810820),(1276,120960239280281),(1279,98967321780281),(1280,126458199302230),(1281,229255087276082),(1282,207264854720562),(1283,4464621033075925188664),(1292,140201558548671),(1294,208915598770267),(1295,106115489988767),(1296,1396163717603172383),(1298,140201558532283),(1299,128657222557782),(1301,136355146301539),(1302,1040449725517078678),(1303,9335137990316217794720),(1312,579425459515937256217439043634),(1313,8781708643209840279722),(1314,869298093988061337),(1316,139650460450867),(1318,3615931167705336840230),(1319,846779546430947482),(1321,138551887888505),(1322,109964048670784),(1323,1878059875398467634),(1325,131954818097264),(1328,195720653922377),(1338,117659019452456),(1340,190221686366234),(1341,132505916776608),(1344,17114734782),(1346,1711436585125814331),(1349,486442641329258546),(1351,15532644931812305838116),(1358,170980635459634),(1362,139103053553853),(1371,209463542431794),(1377,208915598319645),(1379,89464679908407982143356964),(1381,208915598417949),(1383,1099002567986733237),(1385,1387141674337476628),(1387,544994935116832809),(1390,4464598513424896770089),(1392,486442641329135657),(1397,1085496718316462281),(1400,9334921800491271078058),(1401,9408978994413018955946),(1402,17047289943),(1405,3615931169354671366185),(1410,11476992165),(1412,563012080190840873),(1415,1396148323836280854),(1419,1148547113099509926),(1431,12483723315),(1434,17047289977),(1439,117659824758836),(1440,98966248038452),(1443,4612231013360290193464),(1447,199567937781810),(1454,72846488553457668425375913),(1463,1085497266528575663),(1464,1139540462862434497),(1467,905323042246467737),(1482,13135162773048992120900),(1488,1062978719843868847),(1489,1693493110754312313),(1492,8523323606392395554974),(1497,128656283213930),(1498,138552827412601),(1502,14362935417),(1507,139650057314361),(1514,128657222738026),(1515,139651869827258),(1523,206719461556345),(1525,1085488469965807769),(1526,7121258451955640090760),(1531,17047404665),(1538,139650863153215),(1539,117660630065216),(1540,13577366650333441122352),(1541,117660227412026),(1542,17114685671),(1555,17046896761),(1556,132506990534832),(1557,105564391546937),(1558,138554169589859),(1565,8892199942722308923552),(1576,8892199941622730186912),(1577,9039990093386020774063),(1579,131951596871792),(1584,131955757621360),(1585,229254751731765),(1586,1139540462862344379),(1589,195721459155021),(1590,138548666663033),(1594,89620667891861),(1608,7121289988698977624212),(1609,14020606465495427686492),(1628,13577312605488443564073),(1631,3800470677031989239849),(1637,139654083879021),(1642,242661032893111665791353634836),(1650,11363568181163262910514),(1656,138554573168797),(1669,13355938164705535516714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4a101c0811455 0x20404840138102 0x4e604081388123 0x50a0afc08102bd) (w 0x20406941438102 0x81604084de81a7 0x54a040c0810299 0x484011414d93fe)) (q (w 0x81e5d981248243 0x3e2104cbc70045 0x301c0a0420f976a 0x85662b81168423) (w 0x45a0d2c4fb0349 0x13dc0de417582ea 0x17627b805c837b 0x5b20abc5f302ad))) (q (q (w 0x2e8c011416d8a46 0x7600e8122842f 0xa200fc01f024d 0x6c01e402993de) (w 0xf62f983308037 0x4da047c047011d 0xb1c07741238a16 0x136026812e81df)) (q (w 0x6da093c45f036d 0xfdc0db412f87e6 0x86625981b6826f 0x6da10ec4c1036d) (w 0x131c0db421f8986 0x41608281b68443 0x6da081c103036d 0x12840db4107820e)))) (q (q (q (w 0x436249810c836f 0x3a008c4930021 0x177424b400f8926 0x136027804c8447) (w 0x54a027c25519a9 0x118a112c2a70546 0x24a113c44d156e 0x8ae265880d0902)) (q (w 0x1672116c4a50e35 0x76200ac01511d6 0x16cc4b1422f889a 0x8ce05f80cf052a) (w 0x45a121c1bd0b39 0x45a126c1250ab2 0xda127c1250aae 0x81456940378be6))) (q (q (w 0x148c04742618126 0x1f40b78028811f 0x293c38a816e8053 0x44007807682df) (w 0x7ac2bd824e84cb 0xbd41018afa84cf 0x54c22681150282 0x9be2778cbe84d7)) (q (w 0x9ae133826b0125 0x9ae135812d0045 0x27428783a901a1 0x7d429e855f0036) (w 0x67c0ce87bb05be 0x1ba433f80b50d36 0x3ec0278655149a 0x16c27781b30272))))) (q (q (q (q (w 0x4940a5844d04d6 0xbd4102833b0122 0x4540a082670126 0x77404c817c81f7) (w 0x13cc227865d0d36 0x52c05a801b013a 0x45404982f50676 0x112c10e80cc8133)) (q (w 0x24c08a804f02fb 0x73c47a87ba833b 0x15840ce809902f6 0x49407d82030abe) (w 0xbd4102833b0122 0x4540a082670126 0x11143154099849e 0x33402d89a701ba))) (q (q (w 0x14f401180bd01aa 0x3ee32686ed0aaa 0x9242d281e909b9 0xbcc011861d0e8e) (w 0x19f42aa80fb05be 0x2a0401140fb8bbe 0x113407d417b8672 0x76401140fb82f6)) (q (w 0x49410180fb02f7 0x2641278091022a 0x3ee14f80828133 0x8a04cc09903d5) (w 0x26604c824f0f2a 0x712008c011013d 0x11fc066409f945e 0x9b415b814c833b)))) (q (q (q (w 0x67e3a384e2829b 0x22e2078c0f301e1 0x1cec2218bd716de 0x71639a832d0632) (w 0x29120eec32d032d 0x67a0f4c245041a 0x67e0f485810822 0xfc0b080f312d5)) (q (w 0x8ac40d40f3808e 0x7020f5c2a103d3 0x15f20e0c92b121a 0x3c20cfc161033e) (w 0x1540cb823f05ca 0x4a02ac1610aea 0x24a009c0c9018e 0x722064c4b101f6))) (q (q (w 0xfc298818f0416 0x92c0ee873a81f7 0x65e10c861c831f 0x291430e82450e8d) (w 0x77650e821c8393 0x132c02d89550199 0x80c0e086e901aa 0x81406e80930102)) (q (w 0x3e408b85630412 0x824102851b03d6 0x3342c3868e8103 0x16c27384cb0182) (w 0x374049825301aa 0x764102844d03d6 0x10fc39a41c18412 0x7260e48aa513f2)))))) (q (q (q (q (q (w 0xfc0b084cb01e1 0x81414c81c10046 0x3260f580c901a6 0x152a069c1c50a81) (w 0x41a078c13709fa 0x3c608180f10eb6 0x24a083c4a50c29 0x2b840a9413784a6)) (q (w 0x6ee19f81ba8383 0x7161128c2b0281 0x7ae42082bb1009 0x106a086c10d0261) (w 0x4bc0db80f1020a 0x1d8c46281ac81e3 0x4be1d289aa820b 0x4c663a80bb13c5))) (q (q (w 0x4ac21b811d0b91 0x1ec0f18a42823b 0x17cc567806708ba 0x11740f1857680cf) (w 0x98c18f8acf00ce 0x8a033c4f70be6 0x1afc08e407b966a 0x32e2f980ca823b)) (q (w 0x27c4007852b0315 0x19421f8415043a 0x98c0b7820b0052 0xa606589cb063e) (w 0x13245168ba908b9 0x9fc09880e1099a 0x32c4e5802901b2 0xa618f82630be6)))) (q (q (q (w 0x68c21b86b50d81 0x8a401382f080cb 0x1cf41f782690142 0x14ac26682e5016e) (w 0x68a013c3bb034a 0x143c03f81850ab6 0x1c0c376804d1972 0x1c6438f81651256)) (q (w 0x17dc36e81710286 0x21f427485570046 0x13643a888302c6 0xf141368029054e) (w 0x8c012847900f6 0x1fc03240299082 0x58c43a85bf0a1e 0xe7401387030dda))) (q (q (w 0x17dc0b888050e3e 0xa440d812115ae 0x21f4441855709d2 0xf1401284790046) (w 0xfbc172402980f6 0x28608d843680cb 0x26b2032c3bb00c9 0x1c5c38181790142)) (q (w 0x1b741cb839d0e3e 0x155c3b581710bee 0x7ac441887d09d2 0x58c2c58065100a) (w 0x21f442083c50b0e 0x14ac40240659106 0x10d438189f11972 0x17dc50383910e3e))))) (q (q (q (q (w 0x11e41e28171009a 0x9b4153888310fa 0x4640b8404d9082 0x292440d812105ea) (w 0x155c2748065009a 0x210443e8883105e 0x1ec01480250046 0x13610f80088053)) (q (w 0x29c095839d0831 0x472032c0db01a2 0x146068806500a2 0x64c28f84cd00b9) (w 0x206c4028181158e 0xeec27b8067004e 0x17dc38f89151106 0x9e03d8029004a))) (q (q (w 0xe5c24c811308ed 0x3402880e5094e 0x1c6435786c31256 0x163c226871f0e06) (w 0x5dc015827e801b 0xc7c2f987191256 0x66409983648057 0xd0401588050476)) (q (w 0x94c12e881b001a 0x1c64358800504a2 0x11343b587210c76 0x1c7c376876309ce) (w 0x21d410e83c50bee 0x1ec0128883004e 0xc7c0bb86b6800b 0x123c40d87ed0be6)))) (q (q (q (w 0x1134358825104a6 0x201438c892b09ce 0x1c7c37680050dd6 0x139c012821d0bee) (w 0x9ea002c02710ea 0x113410e400d8776 0x1c64015c6b1004f 0x36052800c80a3)) (q (w 0x3443a84e70055 0x1c6412d89bf0326 0x942fb87171142 0x14417807b0052) (w 0x8c42082a71082 0x362918424800b 0x2142012c44d0b6d 0x24145fb848b001a))) (q (q (w 0x250c1d0400d800a 0xc412083df0766 0xc8c4028531007e 0x1fb431f82e50032) (w 0xc14222848f014e 0x19fc42881f71312 0x15c245866f0db6 0x87443a844d14ae)) (q (w 0x206c2748253001a 0x3243b5884110fa 0x365fb80050af6 0x25e200cc9c502b5) (w 0x214429183bb099a 0x13a452681930916 0x21f4417844d054e 0x2fdc002821d1082))))))) (q (q (q (q (q (q (w 0x62014c00d180a 0x3bc1ef83a10786 0x1fb4018803f0766 0x214424784450a62) (w 0x6640280050916 0x20bc43a844d04de 0xa410e884110fa 0x2cd2006cbf7001a)) (q (w 0x140068bf715d6 0x241462982e48053 0x2c00c402b8ade 0x206c226802b105e) (w 0xa410e884110ea 0x145fb800d0af6 0x2e4b980dc800b 0x132002c0050045))) (q (q (w 0x1cec30981030e2a 0x29e2006c9050442 0xe5c00f8109094e 0x24b467286b08033) (w 0x1b6c33f80a28053 0xd4c00780108057 0x8041ae89cd149e 0xc7c131861b0e8e)) (q (w 0x4601b85f303b2 0xde0ab84bd1191 0xb1c01f813f0561 0x289c447404d8a56) (w 0x440d4825b0902 0x176c2bd82a7007a 0x1202ec0050422 0xdc02e80678996)))) (q (q (q (w 0x4402683b080bb 0x1401b857b007a 0x660638018809b 0x6203dc1290009) (w 0x6e40fc8a8b1312 0x1340e281531326 0x37436d86590d1a 0x15c32b864d0d62)) (q (w 0x52c03380cd08fe 0x4941018099089a 0x2440ff800503b2 0x50403d81150676) (w 0xf4008401980ba 0x25a008c0050af6 0x162420c88d908e2 0x2640a5857b022e))) (q (q (w 0x16c09c86db022a 0x193437b86570cb2 0x80c09280110122 0x76402e844d0032) (w 0x2e52008c037000a 0x1b6c23a87f7025a 0xbd402b804f15f6 0x8ac1028211144e)) (q (w 0x7642268c0d0352 0x140948b2f0902 0x6600284cb0022 0x176c12984811481) (w 0xf62678004806f 0x141158205006d 0x1426580190022 0x208450089ea806f))))) (q (q (q (q (w 0x132c10885db0902 0x8ac00c8037002a 0x1eea00cc0050022 0x38a01bc1830606) (w 0x11340a5804f08e6 0xce408a82f504a6 0x8ac0ec83b10252 0x440648141000a)) (q (w 0xf422280d6809b 0x5745108065022e 0x14008822b019a 0x132c02d81410296) (w 0xc1401b810b02a6 0x19fc37b81ad0f56 0x193434680dd0db6 0x16c0d9897300ae))) (q (q (w 0x2640928203009a 0x3240ec844d0282 0x44115801904a6 0x19dc0954037800a) (w 0xc1405881ed0222 0x1a6c13989b105be 0xcec17a86db0cfe 0x41427380570caa)) (q (w 0x5408b805b022a 0xdc29d802d181a 0x4411580c904a6 0x6422681410296) (w 0x77a002c00503b2 0x16a427b83bb0466 0x16c12981b28023 0x665a78542802b)))) (q (q (q (w 0x187417581010ae9 0xde00283190692 0x280a01ec19f0391 0x13640a886f04a6) (w 0x212a01bc0370369 0x17610a848b008e 0x145de803d02b9 0x2bc43a38036807b)) (q (w 0x8dc2f2814713ce 0x15c0154037800a 0x19626480368057 0xfc0e48055033d) (w 0x2b7202ac005059a 0x94c441887d0aae 0x2014002804b1036 0x1fb4245885100aa))) (q (q (w 0x4343a54067891e 0x28b448c87a301c2 0x2b8427388750776 0x15542ba8061089a) (w 0x1a439a8b71043a 0x1f40b08065100a 0x1411b85e305ca 0x8f45d0837680c3)) (q (w 0x18455287470c22 0x19c11b85e105ca 0x12c40d816100aa 0x123c3f6848b10a2) (w 0x186240885f000a 0xf2032c51b0009 0xf603080650996 0x1c72033c4cb00c1)))))) (q (q (q (q (q (w 0x94c02b86db0902 0xf411580670bb6 0x18406a8065136e 0x132c6304069800a) (w 0x572030c06100d2 0x18401e80670116 0x132c011403d800a 0x8a033c03d00c3)) (q (w 0x142f9832902be 0x1404681fc80d3 0x1f605e800480f7 0x27a03dc07b00cd) (w 0x140b0818f059a 0x574033c06700f6 0x374033819c80f7 0x15603d8055007a))) (q (q (w 0x142f9832902bd 0x4542f28af280f7 0x9cc17982db02be 0x1d408f86ad0036) (w 0x22fc34481cb073a 0x1a3437483ad0756 0x19342ef80191516 0x52c00280150f8a)) (q (w 0x45c02d858909ce 0x94c06481d908a6 0x5601e807b0126 0x6e00280d30329) (w 0x1418c800d032d 0x2bd2006c9050bca 0x154002808d03b2 0x146c00d8c2680f7)))) (q (q (q (w 0x49200bc005002e 0x2cbc5de80990016 0x1ec00b8af50f2a 0x154002808d00ce) (w 0x2c5de80cc8017 0x19c002808d0af6 0x13a4015400b80aa 0x2c0a6844d0302)) (q (w 0x1f45ea401784a6 0x5e0f4801710fa 0x5c402807d14e9 0x2fac5de40178016) (w 0x864002821d02ba 0x2fac0414017802e 0x19fc470877101ba 0x60412a82e70db6))) (q (q (w 0x26400581c08037 0x6a015c093089a 0x2c0a9800502fa 0x32400681150432) (w 0x5c04982030056 0xdb461480088017 0x2dc453d815903aa 0x362b780050c3a)) (q (w 0xddc5d08a1f06b1 0x2a943a3824900be 0x166c0ed400d801a 0x15bc63280370e8e) (w 0x5e00282370bc2 0x17842b7851b0019 0x2c0028237002e 0x35400a80cc8017))))) (q (q (q (q (w 0x264092802300c2 0x16005803d000a 0xf400280650045 0x15ec01e40058016) (w 0x1a4002400b800a 0x2e63680058016 0x87412984e9020d 0x61c24787e5001b)) (q (w 0x565a0815d0016 0x57400a8aeb03f9 0x132c0ae40158046 0x43a00ac015002f) (w 0x1334291808f0702 0x122c406880b0037 0x32015c0150902 0x6c4278207030e))) (q (q (w 0x54015848b17ee 0x6f4172400d800a 0x7c0bf40378a4a 0x2b0c200846f013a) (w 0x24344968327114a 0x6042fe87191256 0x213c3a787f5003f 0x122c5fb801b006e)) (q (w 0x54006802b0192 0xd42ce400d800a 0x294a015c445002b 0x132c5de4035800a) (w 0x36006802b006f 0xbf4307403d8046 0x264101811503f6 0xb43ca802b094a)))) (q (q (q (w 0x3e4049803d03b2 0x83a006c005001a 0x53c2a0403d800a 0x8140a68031008a) (w 0x1560028888808b 0x2b0c04e80e918c5 0x24341938c6b114a 0x1dac2fb87191256)) (q (w 0x11402fc87509ce 0x3440d8c2700aa 0x940ec4061966a 0x196265803c804b) (w 0x114484406780c2 0xb40c3822b02ba 0x19c0ec84a50996 0x11d4027404580c2))) (q (q (w 0x2cbc2ec8a8b05fa 0x61c5de86810192 0x11341158045006a 0x18401689b703b2) (w 0x129410e4045801a 0x12bc05a893e809f 0xb3407d4061861e 0x11409b40678496)) (q (w 0x15540138a8a80d3 0x24fa03dc4e70f66 0x54c03d81d7009e 0x57404180b31202) (w 0x3402d809301f2 0x1ee0028069008a 0x240436d846900ad 0x1f6273818111f2)))))))) (q (q (q (q (q (q (q (w 0x3c2033c0670f65 0x161c0b981c7024e 0x18c20a850f16ba 0xa41e183a10dd2) (w 0xe1c1c2822703ca 0x19c1ef83a503ae 0x54c298803f0062 0x24c07c807b00fa)) (q (w 0x34022805b09ce 0x18e0028069088a 0x54c4e8812f010d 0x260413a81410302) (w 0x15c37487270cfe 0x119c23a84710d62 0x24c07c80630722 0x114006805b09ce))) (q (q (w 0x18e0028069088a 0x19e23984690319 0x24fc33f846500ad 0x5040eb806704e6) (w 0x19e002809301f2 0x1a609d80bf0525 0x9cc33f802700ad 0xa434680690156)) (q (w 0x15040ca833905e6 0x24c129807d02a6 0x33402d81fd09ce 0x19a013c0dd08fe) (w 0x18c0fd802704a6 0x3402d84e70126 0x2cfa006c0c9008a 0x20544cf84a5043a)))) (q (q (q (w 0x3240028819001a 0x1fdc16680f2804f 0x83c0ae8753003e 0xa600284811036) (w 0x1d8402e801f0ffd 0x87402a84a5133e 0x32440d800d0052 0x296c2b181dc803f)) (q (w 0x1c644868bbd006a 0x204006801f0bee 0x7e002801f001a 0x206c064805f00a9) (w 0x30b4012401f803e 0x35400f4025800a 0x9409a8bb48053 0x13438c4025800a))) (q (q (w 0x12944cf844d0bee 0x7c115802503b2 0x7e064800d0052 0x20ec42c851d0439) (w 0x109c10e40258902 0x943e9899f0422 0x8142fb8719121a 0x9c02a8025800a)) (q (w 0x192013c00d003e 0x34013822b004a 0x60c547401f803e 0x2c423b4025861a) (w 0xa600f8022804f 0x29c091839d004d 0xe5c0724027834e 0x2d4030847704b2))))) (q (q (q (q (w 0x9e0768027095e 0x6ea022c20300b1 0x3fc3cd809d027a 0x2d405881070342) (w 0x6fc13082530436 0x114054814103ae 0x52c12b80270cd6 0x1b1436f844d0a1a)) (q (w 0x1cbc381863d0d06 0x1cb401287270d3a 0xa40ec84a50c0e 0x24c00681170ac6) (w 0x324002801f01f2 0x3e41298106804b 0x139c2b18093000a 0x1407c81d900b6))) (q (q (w 0x7c0128023022e 0x148c017400d801a 0x7e2cb84f7088a 0x70a012c52b0485) (w 0x1441640278ad6 0xbe00285828053 0x20fa022c00510e5 0x1407c404d800a)) (q (w 0x166002872480af 0x33c202ec0051859 0x286461d4005800a 0x18ac4a084cf0b3a) (w 0x17e0b0844517d6 0x342c2ca807503a1 0x32030c5890ab2 0x1442fb406384da)))) (q (q (q (w 0x21d441784e704b6 0x5845f6405197ee 0xc043064065801a 0x113445886b080cf) (w 0xb44db81d90996 0x32034c96100a2 0x12940a440758096 0x1c6448681d9026a)) (q (w 0x14403a815d0bee 0x7640368a5a80f7 0x1b603d806900a2 0x1c6448684a51925) (w 0x764036807b8bee 0x2812034c06900a2 0x76412d85f7089a 0x14403480450052))) (q (q (w 0x3402581fe808b 0xe0422880088097 0x1cb449182168013 0x2403b80ea80a3) (w 0xc44d1816d076a 0x111429182c7007e 0x2602281ff001a 0x2439f8b7703fd)) (q (w 0x10540174069801a 0xb1c01f824707be 0x1a40ff800d088a 0x2602285230012) (w 0x1744118800706a9 0x11410882210702 0x6c0c381e1030e 0x2400f84450a46)))))) (q (q (q (q (q (w 0x1e0ff80450096 0x84460580511509 0x114003801b0aaa 0x302a003c04b0012) (w 0x7fa004c211168e 0x1142228015000e 0x2200ac883000f 0x12c03d40098096)) (q (w 0x1e410e401b800e 0x52003c009000e 0x762003c0070ac6 0x2cd2003c0070036) (w 0x2cd2004c00703b2 0x2200ac02d000e 0x11400a80a900f2 0x129448b8a54802b))) (q (q (w 0x17dc38c890d0bb2 0x260048015000e 0x24022804f0129 0x19a003c007177a) (w 0x1c02a40098956 0x174117888e802b 0xa400a825b005a 0x119c358401b800e)) (q (w 0x7fc008805d00b2 0x11400a825b1256 0x1c5c45087190052 0xf4003801b0bee) (w 0x1e0038035000e 0x3ba008c2a70099 0x5600680310a62 0x84200dc2a714a9)))) (q (q (q (w 0xcc59a4029854e 0x34003874d005f 0xbe017800c8063 0xc60188041000d) (w 0x210201ac2ab0fe9 0x1c018803f854e 0x3401980370063 0x122c01a403383fe)) (q (w 0x24a4019800700ea 0xc2019c033000e 0x139c3844035810a 0xdc1538836806f) (w 0xa4023844d07c6 0x5d42b18a1d0e4e 0x4401881d9006a 0x1c00d80070066))) (q (q (w 0xcc0038c2b0066 0x241c003c031002e 0x2240244011801a 0x5e00680070022) (w 0x19462880cf0321 0x1c1898bbd02c2 0x4400b8043001a 0xbc1a580728023)) (q (w 0x5e00680070626 0x6e00680491669 0xdc405c815504c9 0x5ac582806b04fa) (w 0xc4c0ec889f0696 0x5c00d800d0586 0x217a008c0070022 0x5659a8481002a))))) (q (q (q (q (w 0x5e2aa801f030d 0x6e240821d10bd 0xec358837f0445 0x21d43bf86b309ce) (w 0x24245658017004e 0x120448686af0dda 0x1c6438f844d094a 0x30ac3b582171082)) (q (w 0x5400883c50036 0x1a00ac055166a 0x3200ac0150f2a 0x62400640178582) (w 0x7e189800c8037 0x32013c2630019 0x3244006402984fa 0x76031801c805f))) (q (q (w 0x32018ca4f0019 0x5ac0064033913e 0xd601f8908801b 0xde26580151995) (w 0x132c00884a50069 0x318201ac21d006e 0x562b18035002a 0xde01a81d917ed)) (q (w 0x4441982a703c1 0x120400a8037006a 0x5626580550023 0x4600a80110079) (w 0x27240604015984e 0xbc014801b0a36 0xcc1a580bb001a 0x1c008801f002e)))) (q (q (q (w 0x8540f7899e800f 0x76401684a50022 0x78200dc015000e 0x1c00d818703de) (w 0x1e008801503b2 0x6e116801117cd 0x44016892900e1 0xa600a81d9000e)) (q (w 0x78400885630429 0x1c008851b0362 0xa6014801503b2 0x540ec81870035) (w 0x4400580070052 0x52a005c057000f 0x1c0114011800e 0x2c3a00dc0bd002b))) (q (q (w 0x1c08a8091153a 0x30c0cd82a90f2a 0x17c042808302a6 0x6c066845303ce) (w 0xb409284ef03b2 0xa6003805b002a 0x182422681390e4d 0x494277809903b2)) (q (w 0x45417c805b005a 0xa40a080150d02 0x2a017c00b000e 0xd0414b40338c0e) (w 0x9741cb801301ea 0x1654474851304be 0x18f431c86550f0a 0x66c019872d0dbe))))))) (q (q (q (q (q (w 0x13bc04c8153038a 0x114c0a0805b024a 0x1c00881d9094a 0xb40f380850016) (w 0x5401780cd0052 0x1c0bd4029800e 0x3740158022805f 0x6c066802908fe)) (q (w 0xbe44ca401b800e 0x49404c811503f6 0x5401687950056 0x1c00d81410052) (w 0x1c08b401b8016 0x146c00a40298036 0xb626580148057 0x243c583e50039))) (q (q (w 0x1c9c37a81cf039a 0x4e432a80191332 0x13bc12681150122 0x16c01581250b12) (w 0x76401680cd08a6 0x1c0058029002a 0x1d142ce40098036 0x5c0048027003e)) (q (w 0x2262004c015035e 0x1ba41a5800d0de6 0x13bc34986eb0122 0x3601480070b12) (w 0x114c006800902a5 0x540ec802d019a 0x16c0158125049a 0x2600580070036)))) (q (q (q (w 0x1fc16f816701bd 0x18e4381869711be 0x1cbc39382350dbe 0xcec4bf81d30e5a) (w 0x454048895305f2 0x158c004814100b6 0xa4008802303b2 0x125a006c0070016)) (q (w 0x5e00584a5089a 0xfac2c4823900c1 0x19ec35e807f002e 0x18e438186f70d3a) (w 0x1cbc39380e70002 0x9741cb839d0e5a 0x41c4be860704be 0x76400682d9094a))) (q (q (w 0x16c011856309ce 0x2c01480090282 0x1434000c011000e 0xa42b1800a8013) (w 0x40128014801b 0x11fc26580cc8033 0x1c00a801901ba 0x2a458481408033)) (q (w 0x45400a801902a6 0x400580070052 0x40a88014803b 0xc4002800e803f) (w 0x13dc01c81ab0a9a 0xd4c1a885a903b2 0x740e2802105e6 0x640a9801f0672))))) (q (q (q (w 0x6c00a80a90282 0x2c0148001000e 0x5141dc8052800b 0x7c5128005162e) (w 0x6427b8015003a 0x492000c0010036 0x5a002c001000e 0x33412f801303e6)) (q (w 0x162c0838169005a 0x1a74365844d0b1a 0x1b7c4718a610e4e 0x25f41cb81490e5a) (w 0x440048203094a 0x2c0008007005e 0x260028029001a 0x1c9c22680fd0229))) (q (q (w 0x12940a480090406 0x340028011000e 0x3e000800b005e 0x31407b80af0135) (w 0xc03780ad01ce 0xb640e8867b0cf2 0x7c4007816707ce 0x302446c89c70426)) (q (w 0x1b7c38186f711c6 0x1cb439783ff072e 0x12940a4863312fa 0xbc0048203089a) (w 0x1400080070022 0x6800b0052 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h42 h44 h50 h52 h58 h59 h61 h63 h64 h91 h106 h111 h112 h114 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1093 70),(R u6 Z1923 6),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u71 Z313 71),Z4163,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1318,(R u44 (R u42 Z2226 42) 44),Z3564⟩,⟨Z609,Z1491,(R Z2537 u114 114),Z3828⟩,⟨(R u50 Z860 50),(R u1 Z1659 1),(R Z2802 u114 114),Z3953⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4080,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1144 71),(R u7 Z1977 7),(R u111 Z3257 111)⟩,⟨(R u65 Z405 65),(R u27 Z1379 27),(R Z2327 u125 125),Z3610⟩,⟨(R u70 Z667 70),Z1516,Z2678,Z3864⟩,⟨Z921,(R (R Z1744 u106 106) u114 114),Z2838,(R Z3977 u63 63)⟩⟩,⟨⟨⟨Z188,(R Z4101 u63 63),Z188,Z188⟩,Z1196,Z2049,Z3353⟩,⟨Z478,Z1412,(R u112 (R u111 Z2409 111) 112),Z3691⟩,⟨(R u111 (R u71 Z721 71) 111),(R u27 Z1540 27),(R Z2721 u61 61),Z3905⟩,⟨Z999,Z1794,(R (R Z2881 u52 52) u64 64),Z3997⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4134,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),(R u121 Z2109 121),Z3446⟩,⟨Z556,(R Z1451 u61 61),(R u112 Z2476 112),Z3780⟩,⟨(R u112 Z784 112),(R Z1609 u64 64),(R u50 Z2760 50),Z3931⟩,⟨Z1045,Z1852,(R u121 Z2932 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4167 u63 63),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u27 Z1330 27),(R u44 Z2233 44),Z3570⟩,⟨(R Z627 u69 69),Z1496,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3833⟩,⟨Z882,(R u65 Z1676 65),Z2807,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z3319⟩,⟨Z417,(R u27 Z1383 27),Z2337,Z3616⟩,⟨(R u70 Z674 70),Z1520,Z2682,Z3874⟩,⟨Z937,Z1758,Z2843,Z3981⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4108,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1204,Z2064,Z3376⟩,⟨(R u27 Z493 27),Z1416,(R u112 (R u111 Z2413 111) 112),Z3718⟩,⟨(R u111 (R u71 Z730 71) 111),Z1563,Z2745,Z3911⟩,⟨Z1003,Z1803,(R (R Z2885 u52 52) u64 64),Z4007⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4138,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1260 121),(R u44 (R u42 Z2121 42) 44),Z3495⟩,⟨Z574,(R Z1476 u125 125),(R u57 (R u50 Z2493 50) 57),Z3786⟩,⟨(R u1 Z800 1),Z1624,(R u50 Z2770 50),Z3936⟩,⟨Z1057,Z1869,(R u121 Z2943 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R u70 Z1947 70),Z3201⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u27 Z1344 27) u59 59),(R u44 Z2243 44),Z3577⟩,⟨(R u6 Z635 6),Z1505,(R (R Z2616 u52 52) u59 59),Z3840⟩,⟨(R Z897 u114 114),Z1693,Z2813,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,(R u71 Z2003 71),Z3327⟩,⟨(R u42 Z431 42),Z1387,(R u112 Z2357 112),Z3627⟩,⟨Z682,Z1526,Z2692,Z3879⟩,⟨Z952,Z1769,Z2847,Z3987⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4112 u63 63),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1216,(R u57 (R u42 Z2074 42) 57),Z3384⟩,⟨(R Z521 u91 91),Z1420,(R u112 (R u111 Z2418 111) 112),Z3735⟩,⟨Z751,Z1575,(R Z2751 u125 125),Z3916⟩,⟨(R Z1025 u5 5),Z1832,Z2908,(R Z4013 u63 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4155,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1291 u58 58),(R u44 (R u42 Z2128 42) 44),Z3510⟩,⟨(R Z578 u108 108),(R Z1480 u125 125),(R u57 Z2502 57),Z3801⟩,⟨(R u65 Z830 65),Z1634,Z2782,Z3942⟩,⟨(R u6 Z1069 6),Z1884,(R u121 Z2976 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4061,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1129 7),Z1952,(R (R Z3206 u125 125) u128 128)⟩,⟨(R u1 Z379 1),Z1375,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨(R u6 Z650 6),Z1511,(R Z2642 u123 123),Z3859⟩,⟨Z905,(R u50 Z1705 50),Z2834,Z3973⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,Z1178,Z2038,Z3337⟩,⟨Z459,Z1392,Z2365,Z3651⟩,⟨(R u7 Z703 7),Z1534,(R Z2699 u114 114),Z3899⟩,⟨(R Z976 u52 52),Z1778,Z2857,Z3991⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4128,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1226 57),(R u121 Z2102 121),Z3408⟩,⟨(R u44 Z534 44),Z1428,(R u111 Z2434 111),Z3763⟩,⟨(R u112 Z775 112),(R Z1586 u91 91),Z2755,Z3927⟩,⟨Z1035,(R Z1847 u108 108),(R u57 Z2926 57),Z4018⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4159,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1295 u58 58),Z2170,Z3521⟩,⟨Z590,Z1485,(R u121 Z2528 121),Z3817⟩,⟨(R u50 Z849 50),(R Z1638 u128 128),Z2793,Z3947⟩,⟨Z1079,(R Z1900 u69 69),Z3093,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1095 70),(R u6 Z1925 6),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4164 u63 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1319,(R u44 (R u42 Z2227 42) 44),Z3566⟩,⟨Z616,Z1492,(R u50 Z2548 50),Z3829⟩,⟨(R u50 Z863 50),Z1661,(R Z2804 u114 114),Z3954⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4081,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1146 71),(R u71 Z1988 71),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z408 65),(R u27 Z1380 27),Z2329,Z3613⟩,⟨(R u70 Z668 70),Z1517,Z2679,Z3866⟩,⟨Z925,(R (R Z1745 u106 106) u114 114),Z2839,(R Z3978 u63 63)⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,Z1198,(R u112 Z2051 112),Z3372⟩,⟨(R u27 Z484 27),Z1413,(R u112 (R u111 Z2410 111) 112),Z3708⟩,⟨(R u71 Z726 71),(R u27 Z1546 27),(R Z2722 u61 61),Z3906⟩,⟨Z1000,Z1798,(R Z2882 u52 52),Z4003⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4135,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),(R Z2112 u106 106),Z3469⟩,⟨Z561,(R Z1453 u61 61),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3782⟩,⟨Z786,(R Z1610 u64 64),(R u50 Z2764 50),Z3932⟩,⟨Z1048,Z1854,(R u121 Z2933 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1333 27),(R u44 (R u42 Z2237 42) 44),Z3572⟩,⟨(R Z628 u69 69),Z1497,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3835⟩,⟨(R Z894 u114 114),(R u65 Z1679 65),Z2809,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z3320⟩,⟨Z421,(R u27 Z1384 27),Z2339,Z3617⟩,⟨(R u70 Z676 70),Z1522,Z2683,Z3875⟩,⟨(R Z945 u91 91),Z1760,Z2844,Z3982⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4109,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1207,(R u57 (R u42 Z2067 42) 57),Z3378⟩,⟨Z501,Z1417,(R u112 (R u111 Z2414 111) 112),Z3719⟩,⟨(R u111 (R u71 Z732 71) 111),Z1564,(R Z2747 u125 125),Z3912⟩,⟨Z1004,(R u44 Z1810 44),Z2897,Z4009⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4139 u63 63),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1261 121),(R u42 Z2122 42),Z3500⟩,⟨(R Z575 u108 108),(R Z1477 u125 125),(R u57 (R u50 Z2496 50) 57),Z3787⟩,⟨(R u1 Z811 1),Z1625,(R u50 Z2771 50),(R Z3937 u63 63)⟩,⟨(R u6 Z1060 6),(R Z1875 u5 5),(R u121 Z2944 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),(R u70 Z1949 70),Z3202⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u27 Z1345 27) u59 59),Z2276,Z3578⟩,⟨(R u6 Z638 6),Z1508,(R (R Z2618 u52 52) u59 59),Z3841⟩,⟨Z898,(R u50 Z1696 50),Z2818,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1168,(R u111 (R u71 Z2004 71) 111),Z3331⟩,⟨(R u42 Z437 42),Z1388,(R u112 Z2358 112),Z3644⟩,⟨(R u7 Z691 7),Z1528,Z2693,Z3881⟩,⟨(R Z973 u52 52),Z1774,Z2849,Z3988⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4123,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2076 57),Z3386⟩,⟨(R Z525 u91 91),Z1421,(R u111 Z2420 111),Z3737⟩,⟨(R Z761 u48 48),Z1576,(R Z2752 u125 125),Z3919⟩,⟨(R Z1027 u5 5),Z1837,(R Z2909 u128 128),(R Z4014 u63 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4156,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1292 u58 58),(R u44 (R u42 Z2130 42) 44),Z3512⟩,⟨(R Z579 u108 108),Z1481,(R u57 Z2505 57),Z3803⟩,⟨(R u65 Z837 65),(R Z1635 u128 128),Z2783,Z3944⟩,⟨(R u6 Z1071 6),Z1886,(R u121 Z2979 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4062 u63 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),(R u7 Z1965 7),(R (R Z3207 u125 125) u128 128)⟩,⟨Z391,(R u27 Z1376 27),(R u111 Z2306 111),Z3593⟩,⟨(R u6 Z651 6),Z1512,(R Z2644 u123 123),Z3860⟩,⟨(R u27 Z907 27),(R u50 (R u42 Z1707 42) 50),Z2835,Z3974⟩⟩,⟨⟨⟨Z161,Z4098,Z161,Z161⟩,Z1181,Z2043,Z3339⟩,⟨(R Z469 u106 106),Z1393,(R u112 Z2369 112),Z3658⟩,⟨(R u71 Z714 71),(R u27 Z1535 27),Z2700,Z3901⟩,⟨(R Z977 u52 52),Z1780,Z2859,Z3992⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4129,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 (R u27 Z1229 27) 57),(R u121 Z2104 121),Z3434⟩,⟨(R u44 Z540 44),Z1430,(R u112 (R u111 Z2463 111) 112),Z3775⟩,⟨Z777,Z1587,Z2757,Z3928⟩,⟨Z1039,(R Z1849 u108 108),(R u57 Z2927 57),Z4019⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4160,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1296,(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨Z596,Z1487,(R u121 Z2529 121),Z3823⟩,⟨(R u50 Z854 50),(R Z1639 u128 128),Z2794,Z3948⟩,⟨(R u70 Z1086 70),(R Z1902 u69 69),(R (R (R Z3099 u108 108) u123 123) u128 128),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4047 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1097 70),(R u70 Z1935 70),Z3158⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4165,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1320,(R u44 Z2231 44),Z3568⟩,⟨Z622,Z1493,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3830⟩,⟨Z866,(R u65 Z1670 65),(R Z2805 u114 114),Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4084,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z3317⟩,⟨(R u65 Z411 65),(R u27 Z1381 27),(R u42 Z2335 42),Z3614⟩,⟨(R u70 Z670 70),Z1518,Z2680,Z3868⟩,⟨Z928,Z1746,Z2840,Z3979⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,Z1200,(R u112 Z2054 112),Z3373⟩,⟨(R u27 Z486 27),Z1414,(R u112 (R u111 Z2411 111) 112),Z3710⟩,⟨(R u111 (R u71 Z727 71) 111),(R Z1558 u63 63),Z2729,Z3907⟩,⟨Z1001,Z1799,(R Z2883 u64 64),Z4004⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4136,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1251 121),(R u44 (R u42 Z2118 42) 44),Z3472⟩,⟨Z567,Z1460,Z2488,Z3783⟩,⟨(R u1 Z795 1),(R Z1612 u64 64),(R u50 Z2765 50),Z3933⟩,⟨(R Z1051 u69 69),Z1860,(R u121 Z2934 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4053,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1103 70),(R u70 Z1944 70),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1336 27),(R u44 (R u42 Z2238 42) 44),Z3574⟩,⟨(R Z632 u69 69),Z1499,Z2594,Z3837⟩,⟨(R Z895 u114 114),(R u65 Z1685 65),Z2810,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R u111 (R u71 Z1999 71) 111),Z3321⟩,⟨Z424,(R u27 Z1385 27),(R u42 Z2346 42),Z3619⟩,⟨(R u70 Z677 70),Z1523,Z2690,Z3876⟩,⟨(R Z950 u91 91),Z1763,Z2845,Z3983⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4110,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1210,(R u57 (R u42 Z2070 42) 57),Z3380⟩,⟨Z504,Z1418,(R u112 (R u111 Z2415 111) 112),Z3722⟩,⟨Z739,Z1569,(R Z2748 u125 125),Z3914⟩,⟨Z1013,(R Z1822 u52 52),(R Z2906 u128 128),Z4010⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4153,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,(R u42 Z2124 42),Z3508⟩,⟨(R Z576 u108 108),(R Z1478 u125 125),(R u57 (R u50 Z2497 50) 57),Z3789⟩,⟨(R u65 Z821 65),Z1627,Z2777,(R Z3938 u63 63)⟩,⟨(R u6 Z1063 6),Z1881,(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4031 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1120 7),(R u70 Z1950 70),Z3204⟩,⟨Z368,(R (R u27 Z1346 27) u59 59),Z2283,Z3579⟩,⟨(R u6 Z647 6),Z1509,Z2623,Z3854⟩,⟨(R u27 Z900 27),(R u50 Z1699 50),Z2819,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1172,Z2011,Z3333⟩,⟨(R u42 Z440 42),Z1389,(R u112 Z2359 112),Z3645⟩,⟨(R u7 Z697 7),Z1531,(R Z2696 u114 114),Z3897⟩,⟨(R Z974 u52 52),Z1775,Z2850,Z3989⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4126,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1223 57),(R u57 Z2081 57),Z3388⟩,⟨(R Z526 u91 91),(R Z1422 u91 91),(R u111 Z2425 111),Z3739⟩,⟨Z771,(R Z1581 u91 91),Z2753,Z3920⟩,⟨Z1032,Z1844,(R Z2910 u128 128),Z4015⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4157 u63 63),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1293 u58 58),(R u44 (R u42 Z2132 42) 44),Z3515⟩,⟨Z580,Z1482,(R u57 Z2506 57),Z3805⟩,⟨Z840,(R Z1636 u128 128),Z2787,Z3945⟩,⟨(R u6 Z1076 6),Z1892,Z3052,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4077,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1139 71),(R u7 Z1971 7),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u65 Z396 65),(R u27 Z1377 27),(R u111 Z2315 111),Z3596⟩,⟨(R u70 Z661 70),Z1513,(R Z2645 u123 123),Z3861⟩,⟨(R u27 Z913 27),(R u50 (R u42 Z1710 42) 50),Z2836,Z3975⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,Z1191,(R u112 Z2045 112),Z3341⟩,⟨(R Z472 u106 106),Z1394,(R u112 Z2371 112),Z3670⟩,⟨(R u71 Z717 71),Z1537,Z2704,Z3902⟩,⟨Z994,Z1786,Z2863,Z3995⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4130,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2106 121),Z3441⟩,⟨Z548,Z1449,(R u112 (R u111 Z2465 111) 112),Z3776⟩,⟨(R u112 Z778 112),Z1589,(R u50 Z2758 50),Z3929⟩,⟨Z1041,(R Z1850 u108 108),(R u57 Z2928 57),Z4020⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4161 u63 63),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1316,(R (R Z2220 u108 108) u123 123),Z3531⟩,⟨Z599,Z1488,(R u121 Z2531 121),Z3826⟩,⟨Z856,(R u1 Z1644 1),(R Z2800 u114 114),Z3951⟩,⟨(R u70 Z1089 70),(R u6 Z1915 6),(R (R Z3100 u123 123) u128 128),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4166 u63 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1321,(R u44 Z2232 44),Z3569⟩,⟨Z625,Z1494,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3832⟩,⟨Z873,(R u65 Z1673 65),Z2806,Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4085,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),(R u111 (R u71 Z1993 71) 111),Z3318⟩,⟨(R u65 Z412 65),(R u27 Z1382 27),(R u42 Z2336 42),Z3615⟩,⟨(R u70 Z673 70),Z1519,Z2681,Z3873⟩,⟨Z931,Z1754,Z2841,Z3980⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4107,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,Z2060,Z3375⟩,⟨(R u27 Z490 27),Z1415,(R u112 (R u111 Z2412 111) 112),Z3713⟩,⟨(R u71 Z729 71),Z1562,Z2736,Z3908⟩,⟨Z1002,Z1800,(R (R Z2884 u52 52) u64 64),Z4005⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4137,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1252 121),(R u44 (R u42 Z2119 42) 44),Z3491⟩,⟨Z570,Z1462,(R u57 (R u50 Z2490 50) 57),Z3784⟩,⟨(R u1 Z798 1),(R Z1613 u64 64),(R u50 Z2766 50),Z3934⟩,⟨(R Z1053 u69 69),Z1866,(R u121 Z2942 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,(R u70 Z1946 70),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1339 27),(R u44 (R u42 Z2239 42) 44),Z3575⟩,⟨Z633,Z1500,(R (R Z2615 u52 52) u59 59),Z3839⟩,⟨(R Z896 u114 114),Z1687,Z2812,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4089 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u111 (R u71 Z2002 71) 111),Z3325⟩,⟨(R u42 Z428 42),Z1386,(R u42 Z2348 42),Z3620⟩,⟨(R u70 Z679 70),Z1525,Z2691,Z3877⟩,⟨Z951,Z1768,Z2846,Z3984⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4111,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1212,(R u57 (R u42 Z2072 42) 57),Z3382⟩,⟨Z507,Z1419,(R u112 (R u111 Z2416 111) 112),Z3733⟩,⟨Z745,Z1570,(R Z2750 u125 125),Z3915⟩,⟨Z1022,Z1829,(R Z2907 u128 128),Z4011⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4154,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1280,(R u42 Z2126 42),Z3509⟩,⟨(R Z577 u108 108),(R Z1479 u125 125),(R u57 Z2499 57),Z3792⟩,⟨(R u65 Z824 65),Z1630,Z2781,Z3939⟩,⟨(R u6 Z1067 6),Z1883,(R u121 Z2973 121),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u7 Z1124 7),(R u70 Z1951 70),(R (R Z3205 u125 125) u128 128)⟩,⟨(R u1 Z373 1),(R (R u27 Z1347 27) u59 59),(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨(R u6 Z648 6),Z1510,(R Z2641 u123 123),Z3858⟩,⟨(R u27 Z903 27),(R u50 (R u42 Z1701 42) 50),Z2833,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1174,(R Z2033 u48 48),Z3335⟩,⟨Z450,Z1390,Z2363,Z3649⟩,⟨(R u7 Z700 7),Z1533,(R Z2697 u114 114),Z3898⟩,⟨(R Z975 u52 52),Z1777,Z2856,Z3990⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4127,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1225 57),(R u57 Z2083 57),Z3405⟩,⟨Z527,(R Z1426 u91 91),(R u111 Z2427 111),Z3756⟩,⟨(R u112 Z772 112),(R Z1585 u91 91),(R u50 Z2754 50),Z3922⟩,⟨Z1034,(R Z1846 u108 108),(R Z2911 u128 128),Z4016⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4158,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1294 u58 58),(R (R u42 Z2142 42) u58 58),Z3517⟩,⟨Z584,Z1483,(R u121 Z2525 121),Z3806⟩,⟨Z845,(R Z1637 u128 128),Z2788,Z3946⟩,⟨(R u6 Z1077 6),Z1895,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),(R u7 Z1974 7),(R Z3209 u125 125)⟩,⟨(R u65 Z399 65),(R u27 Z1378 27),(R u111 Z2317 111),Z3598⟩,⟨(R u70 Z664 70),Z1514,(R Z2646 u123 123),Z3862⟩,⟨(R u27 Z916 27),Z1720,Z2837,Z3976⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,Z1194,(R u112 Z2048 112),Z3352⟩,⟨Z474,Z1395,(R Z2380 u106 106),Z3689⟩,⟨(R u71 Z720 71),(R u27 Z1539 27),Z2707,Z3904⟩,⟨Z998,Z1789,(R (R Z2880 u52 52) u64 64),Z3996⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4131 u63 63),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2107 121),Z3445⟩,⟨Z554,(R Z1450 u61 61),(R u112 (R u111 Z2470 111) 112),Z3778⟩,⟨(R u112 Z781 112),Z1608,(R u50 Z2759 50),Z3930⟩,⟨Z1043,(R Z1851 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4022⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4162,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1317,(R u44 (R u42 Z2225 42) 44),Z3563⟩,⟨(R Z602 u5 5),Z1490,(R u121 Z2532 121),Z3827⟩,⟨(R u50 Z858 50),(R u1 Z1653 1),(R Z2801 u114 114),Z3952⟩,⟨(R u70 Z1091 70),(R u6 Z1918 6),(R (R (R Z3101 u108 108) u123 123) u128 128),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
