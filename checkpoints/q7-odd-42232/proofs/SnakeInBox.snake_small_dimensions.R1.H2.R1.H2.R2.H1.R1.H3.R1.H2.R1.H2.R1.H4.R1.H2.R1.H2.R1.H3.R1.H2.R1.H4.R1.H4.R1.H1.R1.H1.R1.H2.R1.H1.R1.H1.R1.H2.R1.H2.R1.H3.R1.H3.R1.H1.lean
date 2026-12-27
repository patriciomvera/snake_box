import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (lf 548869) (lf 10994736874783114616866) (lf 62127843434569) (lf 3227925)) (node (lf 1302673) (lf 1499191) (lf 68725718605853) (lf 10201636888)) (node (lf 252215324504653832) (lf 8523341883) (lf 59380809351242) (lf 12482723857)) (node (lf 2214846489) (lf 127008023044291) (lf 132507057856721) (lf 126456051843126))) (node (node (lf 73733) (lf 7315234859) (lf 5839151171) (lf 3309863)) (node (lf 1319057) (lf 3825655833) (lf 69825364451407) (lf 15436128358)) (node (lf 10404224882845128286226) (lf 140200551833775) (lf 68726792478797) (lf 16643981329)) (node (lf 93469629776035) (lf 128107668971721) (lf 8389492796) (lf 117661166649416))) (node (node (lf 1630343) (lf 4228243499) (lf 51682885648406) (lf 3309887)) (node (lf 1946361877) (lf 33539064487979) (lf 811043) (lf 1474567)) (node (lf 6241394717) (lf 5033746499) (lf 139104396091565) (lf 136349643374616)) (node (lf 88858040197222780681601030) (lf 129207314784459) (lf 141304359002353) (lf 15034171482))) (node (node (lf 1286289) (lf 7583703081) (lf 1794139) (lf 3211615)) (node (lf 87421443301523) (lf 8389107771) (lf 56631426072614) (lf 16107044871)) (node (lf 6375612447) (lf 918844288368394372) (lf 17114685615) (lf 12483723322)) (node (lf 252224121671548936) (lf 14027432133) (lf 3350935) (lf 138553901154406)))) (node (node (node (lf 9518817198302440767492) (lf 129204227498147) (lf 123709085573321) (lf 3195163)) (node (lf 1433735) (lf 279253966913945638) (lf 123709890977997) (lf 1474693)) (node (lf 119309428007063) (lf 8523341871) (lf 486447590205374506) (lf 14362001425)) (node (lf 123705863938201) (lf 1646665) (lf 679987) (lf 138550679928886))) (node (node (lf 1122437) (lf 4094009381) (lf 6241804357) (lf 3244331)) (node (lf 1812111379) (lf 8120639529) (lf 12913148743045081579550) (lf 16107217008)) (node (lf 120407060603027) (lf 1144019320927797406) (lf 7584194605) (lf 17046683665)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 17249050845) (lf 128656283091016))) (node (node (lf 79791760605864921497911300) (lf 1450159) (lf 118761685827734) (lf 3162443)) (node (lf 99516339658901) (lf 279256166205571098) (lf 7181459491) (lf 12483354682)) (node (lf 3394471143134332141588) (lf 13356277955) (lf 17114734827) (lf 100066832859176)) (node (lf 127004935774371) (lf 1053955576194228418) (lf 141303956250849) (lf 136354072559706))) (node (node (lf 1679493) (lf 132503030833321) (lf 414381199000682522) (lf 3178861)) (node (lf 118208171548823) (lf 8389107741) (lf 127558852591782) (lf 16912449543)) (node (lf 4228112407) (lf 56629748359235) (lf 1144046262184165550) (lf 1835188)) (node (lf 128105521160357) (lf 1695823) (lf 3178765) (lf 138554169589866)))) (node (node (node (lf 1204359) (lf 129205167055019) (lf 132506252353741) (lf 3277089)) (node (lf 1695919) (lf 105015777091735) (lf 139103053766813) (lf 13422862408)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 129758144315562) (lf 1835025)) (node (lf 2617548835) (lf 43985364631560) (lf 2072757) (lf 119859250413626))) (node (node (lf 1105927) (lf 12684992683) (lf 6174687300) (lf 3309873)) (node (lf 3422773267) (lf 101717107974297) (lf 1153045214430691536) (lf 16912523388)) (node (lf 120409073868947) (lf 4094042145) (lf 8389500973) (lf 100065759117336)) (node (lf 99517413531813) (lf 50033081278531) (lf 1153060608667254972) (lf 119861129461846))) (node (node (lf 237585) (lf 12819226791) (lf 136904298930391) (lf 3342667)) (node (lf 47830433718291) (lf 105015911211163) (lf 7315431461) (lf 14362402902)) (node (lf 12684894365) (lf 1613893) (lf 16175128783) (lf 15033761832)) (node (lf 127005875298467) (lf 5436448837) (lf 3162371) (lf 15705309290))) (node (node (lf 918828892453732484) (lf 3691405347) (lf 14765744282) (lf 3187075)) (node (lf 118209782145171) (lf 139100906021037) (lf 128108608430249) (lf 10200743953)) (node (lf 10805829787) (lf 56630687883331) (lf 7584186416) (lf 16644472952)) (node (lf 8560118005452542083208) (lf 6375989323) (lf 3293453) (lf 139654083887216)))) (node (node (node (lf 1597587) (lf 1417261) (lf 745555) (lf 3309861)) (node (lf 270353) (lf 101167352037526) (lf 1135030266232406172) (lf 14630821978)) (node (lf 32437539397651) (lf 105015911309471) (lf 62129722712109) (lf 15704342545)) (node (lf 2886000675) (lf 128107668906183) (lf 1153058409375531192) (lf 131953878499386))) (node (node (lf 581639) (lf 3288719403) (lf 6174572564) (lf 3277107)) (node (lf 84672462880915) (lf 1116994424628641944) (lf 1153045214162190496) (lf 1105937)) (node (lf 1946378261) (lf 34088618950688) (lf 132507057873069) (lf 15033630744)) (node (lf 56628003282983) (lf 12175328513094859710530) (lf 8523595838) (lf 131955757547606))) (node (node (lf 368669) (lf 3288719401) (lf 123709622395033) (lf 3342673)) (node (lf 47830836371475) (lf 104466155389082) (lf 7248314404) (lf 15435874311)) (node (lf 1302559) (lf 5167980613) (lf 17114685671) (lf 136350717116456)) (node (lf 26940786663461) (lf 7315628109) (lf 3227907) (lf 17047486590))) (node (node (lf 385055) (lf 11289668611578869858322) (lf 1810525) (lf 1106053)) (node (lf 7896026205551422750854) (lf 1564735) (lf 1117024664621465768) (lf 1474577)) (node (lf 12819095703) (lf 118210990497987) (lf 17248952553) (lf 109963377180726)) (node (lf 58827831877675) (lf 13893198023) (lf 3244303) (lf 58827831877675))))) (node (node (node (node (lf 286739) (lf 102816082665643) (lf 12396576851988690042896) (lf 3277077)) (node (lf 1433745) (lf 34638307680295) (lf 8389369933) (lf 11274616837)) (node (lf 252219172996694024) (lf 4228309039) (lf 59380809351210) (lf 12483436602)) (node (lf 2214830105) (lf 127008023109831) (lf 9445818463007429755056) (lf 128655075131446))) (node (node (lf 172037) (lf 3288703013) (lf 5839151123) (lf 3326247)) (node (lf 1450129) (lf 8120639543) (lf 69825364451359) (lf 15704342533)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 68726792478765) (lf 16644186232)) (node (lf 1351717) (lf 7969930299079227113608) (lf 8389361724) (lf 119860189937736))) (node (node (lf 1122313) (lf 4228243495) (lf 47834259308566) (lf 3350935)) (node (lf 10182728842672787832836) (lf 2287666513556575436826) (lf 7181492323) (lf 1474695)) (node (lf 4093878293) (lf 5570617411) (lf 1135039063399416012) (lf 138548666662936)) (node (lf 88859811084653856798556166) (lf 120410416439491) (lf 141304359002337) (lf 126458467762266))) (node (node (lf 1679505) (lf 91882494582086001678942224) (lf 52233044189259) (lf 3277151)) (node (lf 100615582834835) (lf 68723570860077) (lf 6912786470) (lf 16107233392)) (node (lf 2080595991) (lf 112163408068740) (lf 17114652879) (lf 13423247432)) (node (lf 252227970163589128) (lf 14832738501) (lf 3178761) (lf 139653412798566)))) (node (node (node (lf 1204357) (lf 129205167038635) (lf 132506252353743) (lf 3244315)) (node (lf 1695879) (lf 279253966913945622) (lf 139103322218715) (lf 12214902838)) (node (lf 6789122479188201341064) (lf 8523341855) (lf 58830449360938) (lf 14362484822)) (node (lf 725166411895472272) (lf 44535120453701) (lf 6577340466) (lf 139650191573046))) (node (node (lf 1220741) (lf 7315234853) (lf 6241804309) (lf 3260715)) (node (lf 3422724115) (lf 8120639513) (lf 12913288357382577569822) (lf 16643981317)) (node (lf 120409073885339) (lf 4228358193) (lf 68727060930637) (lf 17046839422)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 141304224522429) (lf 136352864600136))) (node (node (lf 110512261243017) (lf 11745452199) (lf 118761685827734) (lf 3195211)) (node (lf 810733704834072708) (lf 270248416591036442) (lf 7315677253) (lf 13422362631)) (node (lf 10805813403) (lf 13624713411) (lf 16175161551) (lf 102265856147496)) (node (lf 100617059377319) (lf 5167996997) (lf 1157564759124410608) (lf 138553095848026))) (node (node (lf 1417373) (lf 797232803100295312) (lf 423388398255423514) (lf 3342701)) (node (lf 118209782161559) (lf 11658900734477227884572) (lf 132506789404873) (lf 16912539772)) (node (lf 6375596055) (lf 56630151028807) (lf 1144042963649282222) (lf 15436513382)) (node (lf 101716705222793) (lf 5436465223) (lf 3195149) (lf 139653681234026)))) (node (node (node (lf 1335431) (lf 129205167022243) (lf 132506252353737) (lf 3178789)) (node (lf 927837191354318982) (lf 105015642742935) (lf 139103322218701) (lf 14362001413)) (node (lf 7969822190145161560200) (lf 69823216672815) (lf 1941613) (lf 1835153)) (node (lf 2885984291) (lf 43985364615176) (lf 16913465524) (lf 15033909306))) (node (node (lf 73735) (lf 11879686309) (lf 6174687252) (lf 3162419)) (node (lf 3025491222364862709779) (lf 136901614297269) (lf 1013430876934635680) (lf 17046683653)) (node (lf 837756402579759250) (lf 34088887451696) (lf 110016824881924623630434348) (lf 102264782405656)) (node (lf 1368103) (lf 58829979639883) (lf 2089087) (lf 15034138710))) (node (node (lf 368657) (lf 1433767) (lf 123709622509721) (lf 3178833)) (node (lf 47830836387863) (lf 104466222637226) (lf 7248560196) (lf 14630838362)) (node (lf 14832378013) (lf 4899512387) (lf 16175128751) (lf 126455112319016)) (node (lf 127005875364007) (lf 6241787981) (lf 3187075) (lf 16107962480))) (node (node (lf 253969) (lf 3691405331) (lf 120960977551514) (lf 3219847)) (node (lf 118209782210711) (lf 139100906021021) (lf 136905372803273) (lf 10201735192)) (node (lf 12819112095) (lf 56630687948871) (lf 62129655382064) (lf 16912908412)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 3326221) (lf 138555109113976)))) (node (node (node (lf 1597603) (lf 3288703019) (lf 680003) (lf 3162407)) (node (lf 401425) (lf 104465886920854) (lf 52232909938767) (lf 1835013)) (node (lf 50031738724379) (lf 140200551866551) (lf 8389501035) (lf 15704662122)) (node (lf 3422871587) (lf 128107132035269) (lf 2072701) (lf 136351925076026))) (node (node (lf 1122439) (lf 3288719399) (lf 1761367) (lf 3309875)) (node (lf 1220629) (lf 1116994424494424216) (lf 843875) (lf 1187975)) (node (lf 6241361947) (lf 32989107322912) (lf 139104127639757) (lf 126454038577176)) (node (lf 56628540153895) (lf 12175328519692063703115) (lf 8523595838) (lf 136353804124246))) (node (node (lf 630813) (lf 7583703087) (lf 1117015867454570648) (lf 3195229)) (node (lf 47832446984211) (lf 1548349) (lf 1892455) (lf 15436144742)) (node (lf 2214846491) (lf 5167980613) (lf 15772475599) (lf 138549740404776)) (node (lf 22542605918217) (lf 14027432139) (lf 3260675) (lf 128658296356966))) (node (node (lf 647199) (lf 12685090997) (lf 6241869901) (lf 1187845)) (node (lf 1253401) (lf 4228341815) (lf 1117020816129196200) (lf 1474705)) (node (lf 855771900802187414) (lf 127007083520195) (lf 16175145169) (lf 117659958689846)) (node (lf 58827831894059) (lf 1695947) (lf 3260687) (lf 58827831894059))))) (node (node (node (node (lf 548883) (lf 129204361732267) (lf 12396716465226540220432) (lf 3277079)) (node (lf 1695889) (lf 34638307680279) (lf 8389369885) (lf 11275378728)) (node (lf 252219172996677640) (lf 4228309023) (lf 486447590205374506) (lf 13422362641)) (node (lf 10625473221738958618640) (lf 8486430125394151096454) (lf 811091) (lf 131953610063926))) (node (node (lf 303109) (lf 4094042157) (lf 6107586627) (lf 3162411)) (node (lf 1712273) (lf 66524279136297) (lf 69825364418639) (lf 15704563818)) (node (lf 10404369013426366930962) (lf 860289795624386718) (lf 8389533805) (lf 16912449553)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 68726725247036) (lf 15034024008))) (node (node (lf 40134926082057) (lf 11879702695) (lf 14497276102) (lf 3162439)) (node (lf 99516071190675) (lf 279256166205636650) (lf 6913024067) (lf 12214919222)) (node (lf 6241361941) (lf 6644392003) (lf 1135039063399415980) (lf 139648178307096)) (node (lf 96218610196643) (lf 129207314800843) (lf 141304358904033) (lf 128657491050586))) (node (node (lf 1286277) (lf 97318524526761) (lf 423388948615282762) (lf 3318163)) (node (lf 118207768879251) (lf 68723570860061) (lf 56631426072614) (lf 16643981319)) (node (lf 4228112411) (lf 112163609419908) (lf 17114652847) (lf 14362771542)) (node (lf 252227970163572744) (lf 15906480325) (lf 3211529) (lf 131957099724906)))) (node (node (node (lf 1335429) (lf 102816082649251) (lf 123709085556937) (lf 3277083)) (node (lf 1433759) (lf 252231819058266134) (lf 123709890977949) (lf 12482723845)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 15906726091) (lf 14630469649)) (node (lf 1008894837821505680) (lf 43985364631620) (lf 2072825) (lf 109963645616186))) (node (node (lf 1351813) (lf 7315365933) (lf 5570600981) (lf 3309867)) (node (lf 1812127763) (lf 66524279021593) (lf 12913288357382309134366) (lf 16644087928)) (node (lf 120407194820755) (lf 4228325425) (lf 68727060930605) (lf 92369177608216)) (node (lf 99517145063587) (lf 1663051) (lf 16980484285) (lf 138551887888456))) (node (node (lf 6198790635083801870468) (lf 12819226795) (lf 14430027926) (lf 3244363)) (node (lf 1237015) (lf 105016045559963) (lf 7315677221) (lf 13422878792)) (node (lf 12684861595) (lf 13624729795) (lf 16175161519) (lf 117659019165736)) (node (lf 127005875314855) (lf 6241755211) (lf 1157564759124410592) (lf 139652607492186))) (node (node (lf 1679517) (lf 1080961229026328720) (lf 121510733373595) (lf 3285391)) (node (lf 100615985488019) (lf 103916399665325) (lf 132506789404841) (lf 17046683655)) (node (lf 6375858207) (lf 56630687899719) (lf 1974385) (lf 15704948842)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 3244301) (lf 136355548954736)))) (node (node (node (lf 1597575) (lf 837765199746654370) (lf 8855378520966094717072) (lf 3195173)) (node (lf 1187857) (lf 104465954168998) (lf 139103322218653) (lf 14362386518)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 7584194667) (lf 15435874321)) (node (lf 3422855203) (lf 128106595147973) (lf 2039929) (lf 126456320278586))) (node (node (lf 188423) (lf 12684992677) (lf 5503483924) (lf 3195187)) (node (lf 10134659219) (lf 101717107875993) (lf 1153045214430691488) (lf 17046741118)) (node (lf 981871590655615122) (lf 34088887451680) (lf 139104396091627) (lf 109961363914776)) (node (lf 30239321546787) (lf 58829979607107) (lf 1040478) (lf 126458199326806))) (node (node (lf 630801) (lf 1564847) (lf 119311441666201) (lf 3211601)) (node (lf 47832447000599) (lf 104466222637210) (lf 7248560164) (lf 1835015)) (node (lf 14832345237) (lf 5167947843) (lf 17114734799) (lf 128654135607336)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 3195139) (lf 16644833400))) (node (node (lf 385041) (lf 3959840803) (lf 120960977551514) (lf 1105925)) (node (lf 6715326495144419672198) (lf 1135011022429847708) (lf 132506789159081) (lf 11274616849)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 7583957040) (lf 17047126142)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 3162383) (lf 139654620758136)))) (node (node (node (lf 873787397950718084) (lf 3020251173) (lf 679955) (lf 3211559)) (node (lf 663569) (lf 1515577) (lf 69825364451415) (lf 1835141)) (node (lf 50031738740763) (lf 140200551866543) (lf 7315742797) (lf 16107044881)) (node (lf 11476967587) (lf 128107668906181) (lf 68726792364093) (lf 138550948364346))) (node (node (lf 1237127) (lf 4228259887) (lf 52232641470535) (lf 3277117)) (node (lf 1677893651) (lf 1531963) (lf 876643) (lf 10201653272)) (node (lf 2214830101) (lf 4765294659) (lf 139104127639725) (lf 128653061865496)) (node (lf 56628540137507) (lf 120410416455883) (lf 17249067199) (lf 138552827412566))) (node (node (lf 630829) (lf 62125695672361) (lf 1117012018962432152) (lf 3342685)) (node (lf 47832447049751) (lf 4094124077) (lf 6913015878) (lf 15704342535)) (node (lf 2214846487) (lf 598085) (lf 15772475567) (lf 139649252048936)) (node (lf 26940786663433) (lf 13758980293) (lf 3293443) (lf 131956831289446))) (node (node (lf 647215) (lf 12685058213) (lf 8389369947) (lf 1089553)) (node (lf 18143619768341) (lf 4228341807) (lf 1925227) (lf 12214255633)) (node (lf 1318945) (lf 118211393167559) (lf 16175145137) (lf 119858981978166)) (node (lf 58827831861283) (lf 1695943) (lf 3293455) (lf 58827831861283))))) (node (node (node (node (lf 548899) (lf 102815948431523) (lf 12396716465226405969936) (lf 3162395)) (node (lf 1302663) (lf 30239992635415) (lf 12839492372788972978204) (lf 1474565)) (node (lf 119307817394327) (lf 8523341879) (lf 59380809154602) (lf 13422960712)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 811059) (lf 136351656640566))) (node (node (lf 565253) (lf 7315267629) (lf 6107586579) (lf 3195179)) (node (lf 1543675923) (lf 66524279136281) (lf 69825364418591) (lf 16107044869)) (node (lf 120407194837147) (lf 1144019321196232862) (lf 7584194637) (lf 16912621692)) (node (lf 3020234789) (lf 8560262138234951729288) (lf 68726725247036) (lf 126457259802696))) (node (node (lf 79791760533807327459983364) (lf 12819243183) (lf 14497276054) (lf 3227975)) (node (lf 99516339626131) (lf 279256166205636634) (lf 6913024035) (lf 12482723847)) (node (lf 6241624093) (lf 3615931174303144902723) (lf 16175161575) (lf 12080971816)) (node (lf 100616656707747) (lf 129207314768067) (lf 141304224686305) (lf 131956025983066))) (node (node (lf 1417349) (lf 132503030849705) (lf 423388948615282714) (lf 3342687)) (node (lf 100615985504407) (lf 8389107757) (lf 15503777959) (lf 16644104312)) (node (lf 6375596059) (lf 1630279) (lf 1080992568866095278) (lf 14631207002)) (node (lf 128105521160359) (lf 8707854109071898132676) (lf 3227913) (lf 136355146301546)))) (node (node (node (lf 1597573) (lf 129204361715875) (lf 132505178579145) (lf 3211553)) (node (lf 1695903) (lf 279253966913847318) (lf 139103053766861) (lf 12483338298)) (node (lf 7969822186296669536392) (lf 69823216705583) (lf 15772246187) (lf 14630920282)) (node (lf 1335331) (lf 40136872591368) (lf 2039989) (lf 117660227125306))) (node (node (lf 1613957) (lf 11611234469) (lf 6241689621) (lf 3211569)) (node (lf 3422740499) (lf 101717107974313) (lf 141302345474265) (lf 16912449541)) (node (lf 120409073901723) (lf 4094107697) (lf 8389501005) (lf 12080840728)) (node (lf 99517413499043) (lf 58829979623499) (lf 16980353213) (lf 139651399532616))) (node (node (lf 7379454313395251101828) (lf 1433771) (lf 123709622509769) (lf 3293515)) (node (lf 30238247673875) (lf 103916399583387) (lf 6644342821) (lf 14362001415)) (node (lf 14832345243) (lf 111063963566275) (lf 17114734823) (lf 119858042454056)) (node (lf 127005338427555) (lf 7315497035) (lf 1157563659344281824) (lf 15436873830))) (node (node (lf 1679533) (lf 3959873587) (lf 14765744330) (lf 3252619)) (node (lf 118208171532435) (lf 103916399665309) (lf 136904835915977) (lf 17046757502)) (node (lf 3468267126628559306774) (lf 56630151012419) (lf 7584186448) (lf 16107602032)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 3260685) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 1053937981860438178) (lf 712787) (lf 3227941)) (node (lf 139273) (lf 104465954168982) (lf 1135028616763637916) (lf 14630469637)) (node (lf 17044376608787) (lf 105015911309487) (lf 68727060930667) (lf 15436226662)) (node (lf 6644080675) (lf 128107132035271) (lf 16711884985) (lf 128655343566906))) (node (node (lf 319495) (lf 8707709976289488486564) (lf 50583038361620) (lf 3227955)) (node (lf 10403111059) (lf 101716973658265) (lf 1153045214430625952) (lf 1187847)) (node (lf 1286173) (lf 34088887386144) (lf 132507057873101) (lf 117657945423896)) (node (lf 56627600613411) (lf 12175256455500821782594) (lf 1040446) (lf 128657222615126))) (node (node (lf 368645) (lf 1450033) (lf 136904298930377) (lf 3244369)) (node (lf 30238650327059) (lf 103366643761306) (lf 6577225764) (lf 1835143)) (node (lf 14832607389) (lf 565315) (lf 17114734767) (lf 131952670539816)) (node (lf 1384489) (lf 7315497029) (lf 3219847) (lf 16913268860))) (node (node (lf 647185) (lf 3959840787) (lf 14698496154) (lf 1089543)) (node (lf 7895918115861830975622) (lf 1135011022027194524) (lf 1117024664621465800) (lf 11275477032)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 62129655382064) (lf 102266795671606)) (node (lf 1400875) (lf 1712335) (lf 3211535) (lf 139654889193596)))) (node (node (node (lf 1089541) (lf 4094009387) (lf 6107619411) (lf 3227943)) (node (lf 1187977) (lf 3825655849) (lf 52232909938719) (lf 15435874309)) (node (lf 50031738707987) (lf 140200551866527) (lf 7315742765) (lf 16107315312)) (node (lf 11476983971) (lf 128106595131529) (lf 8389492828) (lf 139650460008506))) (node (node (lf 1368199) (lf 3154468903) (lf 51682885648454) (lf 3162431)) (node (lf 1946329107) (lf 34638710399027) (lf 811075) (lf 11275395112)) (node (lf 4093911069) (lf 5033730115) (lf 139104396091597) (lf 131951596797976)) (node (lf 56628540203047) (lf 120410282221763) (lf 17181958334) (lf 139652339056726))) (node (node (lf 9887797121271134814212) (lf 7583703085) (lf 1117015867454455960) (lf 3162463)) (node (lf 84022336846697872777953286) (lf 4094124061) (lf 6913015846) (lf 15704580202)) (node (lf 4228128799) (lf 630853) (lf 17114685647) (lf 12215287862)) (node (lf 26940786647049) (lf 14832738507) (lf 3326211) (lf 136354877866086))) (node (node (lf 9961593105864873607174) (lf 846777897163456660) (lf 6241869853) (lf 1187973)) (node (lf 252219172996694036) (lf 4228341791) (lf 59930565173323) (lf 12215001142)) (node (lf 2214846493) (lf 127008023060679) (lf 141303419347177) (lf 15033876534)) (node (lf 10994520702001000833058) (lf 1712209) (lf 3326223) (lf 10994520702001000833058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d223fcc2a30ebd 0x17dc03f47498552 0x175433985f68ff7 0x6fc3fec00900fe) (w 0xf0c1a747ff837a 0x200e1bf84449003 0x11ba402c30d0b6d 0x14ec0384807878a)) (q (w 0x19c4329453b8a7a 0x19c42f448098c92 0x202e004805f0ba2 0x22406c3c70a21) (w 0x175c2f545d18ba2 0x17de2fb85eb80be 0xa22407c48f00e1 0xd5c26948118376))) (q (q (w 0x205609884709027 0x205e06e80db0ffd 0x24a40cc4bd0a15 0x146c280481b84aa) (w 0x1454281481d897a 0xff440d481f897a 0x208611c81fe9037 0x175c2ea84bf0011)) (q (w 0x208e20c858a8baf 0x135a412c4bb09a9 0x19b4315482786ba 0x106421a462b8c1a) (w 0x126c1b9843e9053 0x19bc323482b883e 0x20b61b984dc8c8f 0x135a30fc66f0c3d)))) (q (q (q (w 0x9c012882f8976 0xdae1b584dc9063 0x20a2419c2af0531 0xa62414c0270046) (w 0xe042264835839a 0x20e617085a2906f 0x9c01184170869 0x20f629288249077)) (q (w 0x181a304c6730c11 0xdfc22546078ce2 0x21062a08070907f 0x24a421c36709b9) (w 0x734419484584a2 0x212618d82d4908f 0x1382425c4bb09bd 0x213e1b6884d8976))) (q (q (w 0x2102428c4bb09b9 0x20c434f453f8a7e 0x214e292859e9083 0x17fa42ac13108ed) (w 0x199c2f0c07f0bc2 0x197e338865e8bff 0x168242bc3ed0b69 0x216e17088598a4a)) (q (w 0x130c42ec36d09b9 0x218618385b890bf 0x1a4a431c1b30531 0xc1c2db48659076) (w 0x21a628d86a290cf 0x7c2435c37d0895 0x158c049486d838a 0x21be33d86750aca))))) (q (q (q (q (w 0x4ca407c491101d 0x11bc22680b70922 0xf8c1b1487188ee 0x21d60e681f290e7) (w 0x21de1a583dd06c5 0x134a324c6710c91 0x145c2cf487986ba 0x12f428d887890f7)) (q (w 0x8a4405487d8e36 0x162c26a85a5032a 0xd7c1ab80c1017a 0x12f428d84310866) (w 0x116438586f3082e 0x126443e8707089e 0x254031806108f2 0x1c6c39386b70cf6))) (q (q (w 0x21f628d859e8b4b 0x174243fc36d087d 0xeb440e45d18ba6 0x11f438785d388de) (w 0x1c6c393851b0b3e 0x17a402f45a58b4a 0x220628a88788bd3 0x16fa441c5c10b7d)) (q (w 0x164437d48858636 0x11322d2c5a5110f 0xf3c1db4889819a 0x402445c50b0a06) (w 0x88c199488d817a 0x17dc03f488f8452 0x175633985d48bef 0x134a448c0090c3a)))) (q (q (q (w 0x225625e88938a2a 0x202a44bc26f0b15 0x19ec04a80bd0182 0x146c2d048998d6e) (w 0x227620d88989137 0x12f428e835f09a5 0x106c20e880a913f 0x228e13b858a9143)) (q (w 0x134a452c2fb0515 0x9bc145435b86b6 0x22a61e48476914f 0x13a2455c4bd09a9) (w 0x105c2c548ad83a2 0x22c620b8432915f 0x10c2459c3670749 0xd7421848b5882e))) (q (q (w 0x22e61308570916f 0x220245dc0d50881 0x105c2204881897a 0x22fe2c78722917b) (w 0x21fa460c2db0b45 0x6f426f48c3882e 0x6ec26f48c58976 0x232628984d2918f)) (q (w 0x1372465c2d50e05 0x12ec38b48cd8986 0x1c6a468c4eb119f 0x153c2a487170986) (w 0x235629285a691a7 0x134a46bc4790b45 0xe8c38348d98a4a 0x6409888a891b7)))))) (q (q (q (q (q (w 0x1326264858a91bb 0x221c0308063092d 0x23861b6844291bf 0x1fa471c8530e3d) (w 0x205c14445f98bf2 0x15642d248e58516 0x22ae28a88aa91cf 0x16da474c36d10a1)) (q (w 0x106445b48eb8602 0x23be1c0844491db 0x232a478c49d0b69 0x1c6a465c2f90602) (w 0x162a479c51b0a8e 0x122c38948f58976 0xbe42db48f791be 0x23ee1ae838c91f3))) (q (q (w 0x1c9a47ec35d0871 0x11e447b88ff90a6 0x12ec29288789203 0x2416292856e9207) (w 0x22a600c80b71151 0x1112444c3671111 0x234c26e83670b4a 0x1c7c2a4854f0e2e)) (q (w 0x219c37f48d39202 0xd3a483c8d30e56 0x1374227836706ca 0x7424c84bb0972) (w 0x11b409882d30426 0xbe441c88cb0e06 0xb6c38b856b0b6e 0x11e42cf85a311e6)))) (q (q (q (w 0x19fc35d808500c6 0x294050808300c2 0x1c9c480871f11be 0x1c5a030c8d30e56) (w 0x10e2031c36710a2 0xd742978431113a 0xdfc00e8707031e 0x3ac37980630702)) (q (w 0x12bc223844501e2 0x168c116867f0d76 0x16542e684790b3e 0x1c9c4698061120e) (w 0x1bea030c70b11ee 0x18439180638b1e 0x15ae130833880c3 0x22da2e6c4790b3d))) (q (q (w 0xdb446d4723882e 0x2276052809f06ce 0x15da465c4791071 0xc6c14d48d384c2) (w 0x17ec336860491b7 0x1c7a06fc07f01be 0x11e42cf852511e6 0x1c5c302c8f70e4e)) (q (w 0x23ce1a583c891bf 0x1f6a2fac6710be9 0x16fa480c4bb097a 0xfc42249078646) (w 0x242617d8288908b 0x12ec43c490b84de 0x243e1708796921b 0x1c2488c3eb087d))))) (q (q (q (q (w 0xa52249c493092a 0x19c43224495839a 0x150c03785448c8b 0x151616d85a08a87) (w 0x207a489c3ff0745 0xd9c489491583ee 0x84c169491386a2 0x24660cf82d2922f)) (q (w 0x42a2a2c5250a89 0x844169491b8096 0x247e1b3844c923b 0x22490c47908dd) (w 0x145c2d045d58baa 0x24962c284d29247 0x249e24e841f087d 0x17c602f86650be1))) (q (q (w 0xb4a2fac5f500fd 0x14e403849298416 0x12c089492b8a6e 0x24be2278444925b) (w 0xbda498c04b0751 0x24ce0ab849900de 0x161c13881a909a9 0x21de0178876926b)) (q (w 0xd921eec3dd11e5 0xbc1b04365805e 0xd8e017836286c3 0x6320eac03f03a9) (w 0x28c136418d8142 0x3e601e80f884db 0x3d207bc03d01ed 0x10440d40f5807a)))) (q (q (q (w 0x208610d88209037 0x62a026c03b0099 0x28c135418b8142 0x32e01580ca84d7) (w 0x13a20ac0a50829 0x1041c2403b8076 0xe160208386809f 0x30a1c3c02f10e5)) (q (w 0x8402440c38046 0x101e04e84068093 0x11a202c09d0809 0x27420140478042) (w 0xdde01c83768807 0x7021bac03906e9 0xdc0e141c1806e 0x6a601281a88387))) (q (q (w 0x98a0c2c0990309 0xdc3ff42638136 0x205e01a88168fff 0x222ecc5d90011) (w 0x177400445db8bb6 0x262ef80088bbb 0x17a2efc5ef00bd 0x17cc02f45ed8bda)) (q (w 0x17be2fd807e80bf 0x9e203fc5fd00fd 0x18dc13c45f38c76 0x17f631982788bf7) (w 0x9e2319c63504f1 0x19c430d42798c72 0x189633886248c37 0x17f231ac6710c7d))))))) (q (q (q (q (q (q (w 0x19cc30a45fd8ce2 0x189e33986268c2b 0x196a31bc6730c95 0x19cc31946398ce6) (w 0x179e33785e68c67 0x185a300c66f0c01 0x19bc2ec46178cde 0x17ee33785fa8bb3)) (q (w 0x177a2edc66d0bb5 0x19b42f745df8cda 0x18ee332864e8bdf 0x1fa2eec6650bb9) (w 0x190c311407f8cca 0x2632180088c47 0x7202fc64300bd 0x22c00e403d807a))) (q (q (w 0x18fe33a801c8117 0x72018c0310039 0x10400e403f807e 0x21e043801c8083) (w 0x72044c0890039 0x1aec00e46438d72 0x193e369801c8c97 0x7232dc6c90039)) (q (w 0x1b6c00e46658d7e 0x19be35e801c8cdb 0x72338c6c30039 0x1b7c00e46738d9a) (w 0x1ae6377801c8ceb 0x7235dc6e70039 0x1bac00e46bd8dae 0x1b0e362801c8d7f)))) (q (q (q (w 0x72362c6d10039 0x44049401d8dc6 0x4e00980928023 0x24a00ac0150125) (w 0xcc02440938cf2 0x11e01980468093 0x11a024c0970091 0xa40264047812e)) (q (w 0xee014803a809b 0xc231fc01f0c7d 0x19f432140318cee 0x192e33f864a8c87) (w 0x193a049c67f0125 0x1a3c32d464f8d32 0x199634286648cb7 0x19ba336c6a10cd9))) (q (q (w 0x1a24338466f8d02 0x19ce34886728ce3 0x1ae233ac6a50ce9 0x1ab435d46798d6a) (w 0x1a6634e86bc8cff 0x1b0a358c6b10d7d 0x1a5436246b98d16 0x76354801c8d77)) (q (w 0x204235ec1a71049 0x1afe13782fb053e 0xea1a7c3c7069d 0x146c3f2403b813e) (w 0x12f426946c38a4a 0x134a364c6750d8b 0x1faa366c9010a36 0x146c3f546d18d8a))))) (q (q (q (q (w 0x16e2368c6d10da7 0x130c26f46d78602 0x93c12981a08db7 0x1b8e28d87828dbf) (w 0xa22373c89b0ce9 0xaa43a346eb84de 0x204630487fa8ddf 0x482439c35f0861)) (q (w 0x4c32748119022 0x1c3e38780150022 0x17a2479c2fb0f15 0x47c405493787b2) (w 0x24e60668296823f 0x17da49dc4bd0b15 0x162a49ec311061e 0x19242f4493f8986))) (q (q (w 0x250e13085749283 0xa5a4a2c1bb0db5 0x984199494781d6 0x6e40db87fc9293) (w 0x1096212858a9297 0x17da4a6c0eb088d 0x16e24a7c7150db2 0x17c33549518622)) (q (w 0x10742e8466b8a66 0x10b426b49538836 0x11ec439442d8b0a 0x12f428e850292ab) (w 0x255e02283928a3b 0xfa4acc04503c5 0x80201fc0150022 0x1362315c1230c56)))) (q (q (q (w 0xd54218495b86ba 0x45423843558836 0x25c04d81e492bb 0x25861ae843492bf) (w 0x1efa41fc455107d 0x10742ea4963882e 0x13042eb49658836 0x17a41aa85d48baf)) (q (w 0x259e06080bd06ab 0xe324b4c35d071d 0x25ae226835d06ce 0x1fea4b6c0c10209) (w 0x16d21aac5f506aa 0x59c163496f894a 0x25ce29885ea92e3 0x108e05384230881))) (q (q (w 0x19924bac0130cfd 0x4c33849778026 0x25e637d8011002a 0x25ee17185310b41) (w 0x1fea4bec5310d79 0xb12188c311061e 0x88617185a10442 0x130425f83d91015)) (q (w 0x26060dd86ea92ff 0xd824c1c6250401 0x10fa1b0c349072a 0x14b42b84985882e) (w 0x108421f425d84ba 0x261e20c84308843 0x262617e82ff0ff9 0x262e26381b709bd)))))) (q (q (q (q (q (w 0x16824c6c4551299 0xb8e171898f8a5a 0x200a4c8c2e50b45 0x17c32c4803889e) (w 0xd422149938806 0x29425c49958072 0xc3c2db49978142 0x29403084b6861f)) (q (w 0x26c2ba49998142 0xfcc47d499b813a 0x194c201499d90ae 0x12a62ff84a8933f) (w 0x15da2ffc25b0665 0x87410049a18a4a 0x106423342018326 0x269625085b49347))) (q (q (w 0x27404b83930e09 0x4c00a803c934f 0xa2c121828c9353 0x26b60b687fa9357) (w 0x5d407a49af87e6 0x26ce121884a9363 0x14942b7838b09a5 0x17ac4d749b58976)) (q (w 0xfcc1e88402936f 0x15bc2fa865309a6 0x5b425d85251336 0x26d401c85b71366) (w 0x26da4d9c5b507e6 0x26cc26e49b58072 0xf7c03849b38976 0x26de238847702ae)))) (q (q (q (w 0x1c4c00980110d31 0x26ee18d82d29373 0xba417383d31325 0x17d24dec5a10b3e) (w 0x26fe14589ab060a 0x8fe11f819903fd 0x8c616a823105b1 0x1ff24e0c3490709)) (q (w 0xeaa3fec37106e6 0xb9c2d349c389e6 0x5cc2df49c58a62 0x5dc19249c78316) (w 0x2726292801c864b 0x272e1af83571015 0x10d24e6c49d10c1 0x184c0d449cf8b0a))) (q (q (w 0x155404949d192a6 0x5f408549d38aae 0x162c26584308217 0x275e267843493ab) (w 0x135c29881a51141 0x120c242842909a6 0x161433e8677003e 0x27564ea859e9143)) (q (w 0xa224ecc3a50ce5 0xc4c2db49db860e 0x277617085a08627 0x15c24efc42f09a5) (w 0x115422349e184b6 0x51c0a188b093c7 0x50409e88b093cb 0x22d209ec9e5066a))))) (q (q (q (q (w 0x15d24f3c3d107a6 0x4fc19949e984b6 0x114348413f8672 0x27b628782d893d7) (w 0x11da4f7c12f08e1 0xeda4f6c12f13da 0x120c2cf49f1867e 0x18f24fac52f13e7)) (q (w 0x113c1d5463d8bbe 0x27de01780290826 0x167a4fcc0a90241 0x5ac2dc49fb87aa) (w 0x235e16d88d693fb 0x2c352851b0d91 0x26ba364c00f001a 0x25a434849ff8baa))) (q (q (w 0x111c226844f06ce 0x13644bf84d69403 0x19f433b801f116a 0x24c2af821692ff) (w 0x3741454a03849e 0xbe42df4a05860a 0x84418e82d8940f 0x282e12a83289413)) (q (w 0xb4a506c453088d 0xbe417d865b1406 0x19c007800d0016 0xfcc26e4a038d16) (w 0x284610882d8941f 0x70a509c5490b9d 0xc7416948919122 0x285e2c78688942b)))) (q (q (q (w 0x286620c847d0865 0x19bc06a84470d75 0x34005817d021a 0x3340158029001e) (w 0x7644e5897e9437 0x1a0415b8665036a 0x111c34a80d501b6 0xb6c17482e704fe)) (q (w 0xb450d83350672 0x19f433b802b003e 0x1a2c14580cd0512 0x3400785910d62) (w 0x168a4bfc6890016 0x163c3564a1b88fa 0x2876344868b0546 0x281c35a497f92fe))) (q (q (w 0x287e4bf868b060e 0x158432789ef0125 0x235423c847d0abe 0x27be007800d0016) (w 0x19d2510c32b0ae1 0x1494510889b13de 0x170c2e286b1003a 0x3417d865b143e)) (q (w 0xc1c35a800b001e 0x25fe34e868b12fe 0x19d250fc3570861 0x214c28d86a90a92) (w 0x2c007800d0b3e 0x19bc06a828e9447 0x1aa42e284b4944b 0x168419a852502fa)))))))) (q (q (q (q (q (q (q (w 0x1a242c886b1143a 0x289e005800d001e 0x16742f688130bb1 0x4bc5018a2705ce) (w 0x19f433b801f08e2 0x121413882730b0e 0x1a7423e864f0906 0x16443588a2308f2)) (q (w 0x1a2c4bf826f0cb6 0x2c006800f0d12 0x164435885451027 0x2c006800f0d12) (w 0x28a626f866c9407 0xa0c50186a90a9e 0x1a7440982db144e 0x1ac42c38a2308f2))) (q (q (w 0x1a24345897f0b22 0x204e005800d001e 0x1a2c40988670d69 0x164442c86b09027) (w 0x3c006800b0d12 0x3400586e692ff 0x1aa42a486e7801e 0x1ac418386b512fe)) (q (w 0x3c344868b0b22 0x281a4bfc00b001a 0x1a2c18386b50b8a 0x14945104a038d3a) (w 0x1ac44bf8a03003a 0x3400586890b22 0x273c43c497f801e 0x164434449cf86ba)))) (q (q (q (w 0x281e29289ce9407 0xb9c24180a71015 0x1684429828b05d2 0x21e42c384c1097e) (w 0x19f433b801f140e 0x1494345897f143a 0x340078a030d62 0xcc407f4a238016)) (q (w 0x26f42698577085e 0xfcc29288530b42 0x35414584430b0e 0x1a5433784171176) (w 0x288c339844f08b2 0x7c34e8a030d62 0x2c4098a1d0cfa 0x25fc345800f001a))) (q (q (w 0x13d445984429447 0x19bc15c841701aa 0x113c22c84130d2a 0x285c409802f0052) (w 0x9fc51186a90d16 0xb4005800d001e 0x176215cc6890056 0x130425f828b014e)) (q (w 0x1a444e788790b0e 0x120c34e85ed0572 0x25fc33e8677003e 0xb9c174868b143a) (w 0x1a2416d85910d62 0x167c005800d001e 0x3c34485910d62 0x1a72459c00b001a))))) (q (q (q (q (w 0x3c16d86730572 0xa2215cc00b001a 0x162421689530322 0xae41ae84390862) (w 0x22cc2ce852f0bd2 0x164435882e905ce 0x1a2433e8677003e 0x340058a1d12fe)) (q (w 0x1ac215cc68b001e 0x1a242d188b38b22 0xae4007800d0016 0xe3c1f58404942f) (w 0x7741ae8393144f 0x18bc511823b04c6 0xcd40a085eb0caa 0x25fc15c8333044e))) (q (q (w 0x285c1ec801f143a 0xfac2fa462f8cfa 0x77c12c8393071e 0x17641a984d70352) (w 0x5742c3827304e2 0x185c317828f0512 0x5041ec85ed0bd2 0x19dc00f8227142e)) (q (w 0xae419a83330cfa 0x77e50e897f0d16 0x1a241a9c5a11165 0x18be007800d0016) (w 0x7ba0efc2b903be 0x7be014802d09ea 0x162a317c2b90c5d 0x1aea50bc273083a)))) (q (q (q (w 0x25fc09e869d089e 0x340058813143a 0x115435d4a2b801e 0xa2c06780db0d02) (w 0x2c4098a1d04e6 0x25fc345800f001a 0x204c227869c819f 0x17d449b8354945b)) (q (w 0xa3c22183f3036a 0x7c06a81811176 0x1a2c50e867d0cee 0x1a721aac41712fe) (w 0x28ac1aa868108b2 0x18bc113866504b2 0x28b434a80cf0666 0xae419a81df0ce6))) (q (q (w 0x3c006800b1026 0x2892067ca1d12fe 0x7bc0fa81b3056e 0x28b434a80cf09ea) (w 0xccc12b81df0ce6 0x1a24014802d0572 0x1aa44bf868b143a 0x3c006800b1446)) (q (w 0x90c11d8332819f 0x7be0ea829a83bf 0x283215cc25103a9 0x15e42df435581d6) (w 0x9b6123826c8c5f 0x1a2e0af81610b71 0x204e1e289210b45 0x1ad22a2c5450d61)))))) (q (q (q (q (q (w 0x226c4d9867513de 0x9fc35882db05ea 0x2c01686890b22 0x194015800f001a) (w 0x7b2490c29d00ce 0x1a140e6849504da 0x19c014802d0552 0x110a49bc29d019e)) (q (w 0x24dc350497f882e 0x7c2490c56d1242 0xaa434284ed039a 0xa740678029005a) (w 0xa4c0858336926f 0x33c015802905f2 0xdb420589d88217 0x3ac07386950126))) (q (q (w 0x13841b3810b052e 0x7c412b82670366 0x34005802d03ea 0x33c0178029001e) (w 0x114c224410b8976 0xd9c1b686bb01d6 0x33c007800d0016 0x13d434884dd04af)) (q (w 0x1a0413f82db0216 0xaa415586890d0a 0x1aa414e802b005a 0x1aa449b866d0976) (w 0x3c006800b1242 0x163c338410b8d3a 0x2c007810b0d5a 0x105c470410b801a)))) (q (q (q (w 0xcde24e85b88527 0x33a205c30b0bed 0x6cc4254921910a 0xe3e1b4838e926f) (w 0x276629784830b4d 0x162c05581950bf9 0x13b451445fd8856 0x22844a986850322)) (q (w 0x14c42f485fd086a 0x133435485a3090a 0x2c1ae85a10a4a 0x19dc007800d003e) (w 0xaf406782810cfa 0x10d24f7c2db13b2 0x13d42fe86651142 0x134424286a90bd2))) (q (q (w 0x168c2928531099a 0x3400f800b0b42 0x33c140867d001e 0xaf44f7867313b2) (w 0x1ac4032806705ea 0x1a2413f82db0b22 0x34005802d0056 0x171449045fd801e)) (q (w 0x16d418489b49243 0x19b425d85b709ba 0x3400f800b09d6 0x1a824f7c67d001e) (w 0x1a4441384bb0a8e 0x1a7449086b513de 0x149429884850d52 0x27642fe85a10b46))))) (q (q (q (q (w 0xbd4358889b0cea 0x1a2413f859105b6 0x19c032802b005a 0x17f6007800d0016) (w 0x24a202c8570809 0x1a140ba81f10396 0x19bc0228471089a 0x19b41b682570d76)) (q (w 0xe4c1c683670a8e 0x204c32c86b5080a 0x1a74327805f1242 0x168c23c847d090a) (w 0xd744ec85a10a62 0x19f4014801f005a 0x3c006800b019e 0xe1212bc56d0bfa))) (q (q (w 0x27dc40983a50a8e 0x11f434e864f0826 0x17f401780290b46 0xb6c35882570ce6) (w 0x1b9c007800b001a 0x3c006800b0d62 0xfec1e4425785b6 0xe4e24e8440871b)) (q (w 0x19c212bca0304ad 0x2c016825704fe 0x95e015800f001a 0xb413f859105e9) (w 0x19c403380650056 0x95c006800b001e 0x9fc2c8854484af 0xb412b801d0d12)))) (q (q (q (w 0xac007800d0016 0xb620f83928057 0x75212bc13308e1 0x26cc00e42f584a6) (w 0x34c06887fc8727 0x17f6079829a8a8b 0x7ba342c4a30b71 0x33c006808d01e6)) (q (w 0xb5416d8a1a83df 0x3432785910d62 0x34338800b001e 0x136c0f78135001e) (w 0x168a373c00b00ca 0x204e17484818902 0xbe418d85b70d69 0x522373c0cf0dce))) (q (q (w 0x46c0a4c1830182 0x9dc2ec85ed08fe 0x10641af83570b16 0x248633e8677003e) (w 0x3c006800b06a5 0x2c17088b286a7 0xd4c4ecc00f001a 0x248433743538d12)) (q (w 0x3c006800b0562 0x1a3c06784bb0056 0x248413a88229243 0x248634784bb0d12) (w 0xcca1c7c045071d 0x7641d887fb05fe 0x19dc42683470372 0x13e21d8c4bb0cfa))))))) (q (q (q (q (q (q (w 0xd9c1d183a70826 0xe3c339844f0762 0x17ac2f4869d0ba2 0x10c406080bd07b2) (w 0x20bc0d28419086a 0x7c15982b10cde 0x19f433b802f0052 0x136c015810b019e)) (q (w 0x1b9c490868f06a6 0x3400586650c9e 0x14c4459438f801e 0x1a3c1a98689071e) (w 0x3c006800b0dce 0xd4c4ec868886a7 0x11121a9c6e70d1e 0xec625d838f9086))) (q (q (w 0x16fc09984af08e1 0x114500829101e6 0xec434e844f0d22 0x1a24158866f00ca) (w 0xac067866506a6 0x1ad4007800d0016 0x22e2347c68f11d6 0x170c35886918a4a)) (q (w 0x1a74007800d0016 0x7bc2df89d3003a 0x2c33284db0636 0x1a3c067800f001a) (w 0x16bc13d82f68dcf 0x93c1e482d308de 0x3c03480930a9a 0xaea032c06700ca)))) (q (q (q (w 0xb4c084859704f6 0xff410b8445089a 0x3403280910a96 0x19c2032c1ef00ce) (w 0x19e007800b001a 0x1aa426d829100c9 0x1a3c2c886b11366 0xd4c37386b500ce)) (q (w 0x34005802b019e 0x113c4f54065801e 0x199403284471402 0x33c34e83550cde) (w 0x196007800d0016 0x34c068894b09bd 0x19f433b801f0202 0x105c21a83570976))) (q (q (w 0x19dc00f854480cf 0x25cc41240698cfa 0xd7c0ed8183090e 0x22c421a806701fe) (w 0x1fec3fe8639017a 0x105c33e8677003e 0x24e0dc81b700d2 0x40608181dd0671)) (q (w 0x22f4049818102da 0x42c0dc81b700d2 0x2c33284bb105a 0x19434a800f001a) (w 0x12ec33784df10a2 0x1184007800d0016 0x24e158867080d3 0x2c01580cf00d2))))) (q (q (q (q (w 0x33a034c00f001a 0x34005802b0126 0x127c45e4109801e 0x286445941dd81a6) (w 0x19dc00f894b017a 0x199425d882d0cfa 0x774007800d0016 0xaec26f80650d2a)) (q (w 0x424337802b0b2a 0x2c41783570976 0x110a0f7c00f001a 0xacc33842f781a2) (w 0xac06781ef0d5a 0x7be007800b001a 0x3044b3847b0bd5 0x76c3fd85f500ce))) (q (q (w 0x19f433b801f0372 0x77426f81a5034e 0x42433781ef105a 0x2c33284bb0216) (w 0x19434a800f001a 0x3400580690c9e 0x33414d4065801e 0x1a6027844c80cf)) (q (w 0x2c03282af0ce1 0xac067800f001a 0x4260ba80f680cb 0x14c4085c2e70b41) (w 0x2c50186b103b7 0x1aa20f7c00f001a 0xd4e29282b38a8e 0x1ac444d86750b42)))) (q (q (q (w 0x1a84007800d0016 0xd4c350454580ca 0x289c4ab435380ca 0xd4c33a4597808a) (w 0x3400786b10a36 0xf4c40543538016 0x12fc4ab80bd0b3e 0x21e41ae89cf0982)) (q (w 0x199433e8677003e 0x33c17481ef055e 0x3400786b10056 0xd4c34485450016) (w 0x101e45c84068b5f 0x195420388d30565 0x19f400f84830bd6 0xabc33280650d42))) (q (q (w 0x33c35882e903de 0xd4c34485450056 0x3c005800d0b5e 0x3c2cf86b08567) (w 0x193e1a9800b001a 0xe9434a836705ed 0x1744275841313ee 0x135446981a50d52)) (q (w 0x195425e8357080e 0x17ac2f486a50d92 0x228424182b30d3a 0xd4c2d786730c9e) (w 0x7c358854505d2 0x19f433b802f0052 0xabc33280650d42 0x2c01580cf0d12)))))) (q (q (q (q (q (w 0x280c0f7800f001a 0x7c0498680803f 0x3c006800b0056 0x3cc14b400b819e) (w 0x3e0d2880a801b 0x58407f401f834e 0x137a014c0d30882 0x1af4007402b8372)) (q (w 0xfcc220400f904a 0x13ac1d2402f8886 0xeec1a340658826 0x33e41683710127) (w 0x90c141807f0be5 0x137426f83f30336 0x5b42c380ab057e 0x168c2da85b713aa))) (q (q (w 0x66c12189fe83df 0x16dc26e84df067a 0xace2c380ab0b6a 0x129c17bc30b0b75) (w 0x101e1f689ac86a7 0x1c229dc00b0a75 0x2c40740718016 0x14fe005853e8a8b)) (q (w 0x124a2d7c00b1255 0x2c02044938016 0x22e005808a8083 0x21a01ec00b0079) (w 0x2c04440878016 0xfe005803e8113 0x26da2ddc00b1351 0xcf4210400b8016)))) (q (q (q (w 0x17ce12f85f68843 0x193e50b82710bb1 0x1996013802509b1 0x19be3ce89090f11) (w 0x4c00880150d71 0x14bc1ad46778dfe 0x59409d881086b7 0x162a0b2c46b08ca)) (q (w 0xb942f4467d84ea 0x1a062cf85a30a56 0xbbe17682ef00e1 0xa5a344c2130a21) (w 0x140215cc2990572 0x23dc259468f8a2a 0x10ca34ac0a50142 0x25423c841703de))) (q (q (w 0x1a5439384b30d6e 0x7be38980a50142 0x29405084b30e25 0x9e20f7c1ef11be) (w 0x181425942798bb6 0x1a5638980a50142 0x167a23ac13108e9 0x4c4381469d88fa)) (q (w 0x1a9641c87028d43 0xb5a354c51b09a9 0x79c14b46ad8262 0x89c19941e78536) (w 0x1af61d6846e8d6b 0x15ba364c3c708dd 0x120c44c46e787da 0x167c25f84c105ce))))) (q (q (q (q (w 0x149450388790b42 0x221c39385c50e3e 0x120c11488989017 0x167c26c84bf0982) (w 0xd7443c89cf0b42 0x130444c8434901f 0x1a92408c585097e 0x192c2c581310856)) (q (w 0x255c0d4818f032a 0x17c432c8619080a 0x25433d80c100be 0x1a82215c8870e4e) (w 0x63c0c9864b0596 0x106c20e85ed0bb2 0x10d4242859d0b12 0x4541e3842b11fa))) (q (q (w 0x25433d847108de 0x146c38d85250d6e 0xd7429785311022 0x294259844f0e0e) (w 0x1c9c38580a100c2 0x11f44c34115910e 0x204441381150e1e 0x1cac407852f0a62)) (q (w 0x113c383835d1016 0x20c04080850966 0x221c39380a50142 0x1bcc4cc80610e16) (w 0x238a215c8f1022b 0x1c9c215872b0b8a 0x221c47f442b910e 0x1a2c185816e8c97)))) (q (q (q (w 0x16da0b7c0d3094e 0x25bc3fd86a18612 0x5bc405c6b7012a 0x177c2f5860d024a) (w 0x167c41c83d7045a 0x2f406084310b46 0x1c7c2e2872b0866 0x1c9c04a867b0c96)) (q (w 0x45420b86f3110e 0x13e41d241258856 0xdb414a8707055e 0x137c26e81b306ce) (w 0x29404f85590e2e 0x16942ac88ce82df 0x29425984170b16 0x454050812508f2))) (q (q (w 0xc244b987fa874b 0x19ec2d085b706a6 0x120c24286b7012a 0x4544438727024a) (w 0xc2418587fa8857 0x16962db86b7012a 0x10ac173864b8bd6 0x25433d83a50e56)) (q (w 0x1c9c0928483090a 0x211c37b43a5910e 0xdcc1f587171286 0x73427187168857) (w 0x250c37b88330366 0x1c7c215843f07da 0x3344b7872b0b8a 0x105c37d83a5005e))))))))) (q (q (q (q (q (q (q (q (w 0x129c22043a5822a 0x76c2f5480f81a6 0x120c24280950cf6 0x16944438727024a) (w 0x100c4f445a58e56 0x1adc04a86550ff6 0x2286173898e9023 0x40c0b6856b0091)) (q (w 0x204406981810882 0xe2445085eb0bca 0x171438f84b308ba 0x28404a867b0b4a) (w 0x11e420b843b014a 0x16540928483090a 0x45444387270de6 0xabc18d829681a7))) (q (q (w 0xcd417086fb0e06 0x1bdc42c832b0662 0xabc37d433184c2 0x10fa2b5c2f9052e) (w 0x1bec2b9842b07da 0x10ae01780cd0b3a 0x10d415d835102dd 0x15ac07e871b052e)) (q (w 0xccc19d851705f2 0x1c7c198842b0b42 0x25bc066872b0b8a 0xe942c380d3005e) (w 0x1bcc2ca8125082e 0x34e08a88870e4e 0x3f62f086670955 0xccc1818307060a)))) (q (q (q (w 0xcd20b7c6b7012a 0x219c2558181060a 0x5bc113805f0cce 0x1c9c2d080950cf6) (w 0x35401788bb110e 0x60408081c282df 0x17ac4da87fb051e 0x26fc13885f10c42)) (q (w 0x25435b867b0bd2 0xc0c2db84aa8203 0x193c1b8810100f2 0x17b433389bf0b0e) (w 0x5bc173805f0bd2 0x35445d8443005e 0x25433d80d30dfe 0x45420b86f30d6e))) (q (q (w 0x494241847d090a 0x1bcc15588870e4e 0x20c0428979117e 0x11e425b40798102) (w 0xba42f5880a8103 0x11e42cf85a30a56 0x19ec40788a1096e 0x1bcc05280a1012a)) (q (w 0x1c9c08a8079082e 0xacc2c54083910e 0x144c38b858311a2 0x10cc218859f0c0a) (w 0x29405180950cf6 0x221c39384790d6e 0x1174041871f082e 0x265c08a843b00c6))))) (q (q (q (q (w 0x29405084b700f2 0xc6c352406380f2 0x35437f80838b7e 0x226413889d4810b) (w 0x168c2cf83d7045a 0x214221833d0866 0x45420b86f30862 0x12dc23c80830dfe)) (q (w 0x18c39580a50142 0x18e443872700f2 0x1e605280a10101 0x20622c87230e0d) (w 0x1e44cc8063132e 0x2ec066810c80f3 0x27c44e88b10886 0x18425940838142))) (q (q (w 0x114c05280a100c3 0x18c04080858e16 0x1a5404187168103 0x105c45a83510102) (w 0x1c1a040c063010a 0x29425984591206 0x1c7c050808108f2 0x221c39380630b8a)) (q (w 0x239c259407980f2 0x2840408479014a 0x17ca03cc0790e2e 0x7bc030408184b6) (w 0x1e439580a50142 0x120c1ac843080c3 0x19ec0ed864a8107 0x221c393896f012a)))) (q (q (q (w 0x114c38580790e56 0x168a03cc06300c2 0x1e2042c2e9090a 0x1c1c20b80850106) (w 0x18422984590e16 0x186443872700c6 0x16e4031c1690881 0x2560a0833480f3)) (q (w 0x13a04fc2f90535 0x12ec46340a1869a 0x29629485e88147 0xea2069c22504c5) (w 0xae2080c9c31382 0x184389411581ee 0x496492843080c3 0x13520b4c4bb09a5))) (q (q (w 0x98a0b7c4c10322 0x7be19a833b047a 0xa52112c2fb114d 0x210c1d14227838e) (w 0x98e31e82ea847b 0xace07582b10531 0xfa15cc31b0529 0x184422403f8026)) (q (w 0x42605b810885d7 0x4c00880150cd9 0x2dc4d8433180c2 0x2861fc80a086b3) (w 0x101a1d1c039135d 0x12f434743a5813a 0x10ae34f894e880f 0x1ff22b5c0371295)))))) (q (q (q (q (q (w 0x9400f45738072 0x16562c3864e803f 0xfa2d2c4fd0d99 0x3cc223403f80c2) (w 0x17ce129803e8bcb 0xd8a302c1791035 0xe9e1d383a907c2 0x4c00a80110d61)) (q (w 0xdc4472463d80c2 0x193e2c787728c97 0x159a333c37d0889 0x72c14a467b84aa) (w 0x53c1f184988d1f 0x1a5643b847708de 0x16ea352c47d0f81 0x4ca2ddc0610022))) (q (q (w 0x14943cc46b7816e 0x1bce03584988d9b 0x11dc237814f0265 0x1bee1ef83c88def) (w 0x1bfe3b0826f0ebd 0xb4a381c9dd0ec1 0x83c12a86df046a 0xf1c4bc80710ce2)) (q (w 0x4ac09783c50782 0x1d9a107c0610262 0x1dcc23c847d08de 0x21f411ac58f0b1a) (w 0x16343b9881d075a 0x22043b147078b1e 0x1c4e1b388cc8e17 0x1d8238bc1c903e1)))) (q (q (q (w 0x2c4090471b91d6 0x1c7e4d9876e8163 0x15842a6876b0eea 0x83c38147238aba) (w 0x11f411a876708e2 0x1494383876d08f2 0x83e2c7858d0ee6 0x167a070c0e1010d)) (q (w 0x16343b98525041e 0x11441c7420f8b1e 0x1da42c7876b0976 0x23a43b542358b1e) (w 0x11462c782350eca 0x40403081eb0099 0x1c8c2a58979030e 0x12e40a985af0b06))) (q (q (w 0x115c20985990962 0x1724228876309e6 0x1db42c687730ed2 0x163c107876f0e0e) (w 0x2e2080c061046a 0x151c3b641eb82f2 0x83c3b781010e0e 0x105c44b41018b1e)) (q (w 0x11940b389f8841f 0x6644c1423588d2 0x4ec28b85e903be 0x1bac16382c507b2) (w 0x9bc41c89dd05c6 0x177430c413b85c2 0x17a44f085f488a3 0xba404a85a688af))))) (q (q (q (q (w 0xb9c12f83328b33 0xc8c19089788b4f 0x285c0b788908b93 0x15c41ab86eb04b6) (w 0x145444a87611172 0x25e43b6831f097a 0x1d7c15182550ab2 0x1a1c36085630b92)) (q (w 0x153c3b784db05f2 0x2ca26dc1010ee2 0x37408b8273017e 0x254c2e885f106ea) (w 0x184c30c86450bea 0x1374111825b0352 0xd5c4128571118a 0x231c44a835f06ba))) (q (q (w 0x184a08bc5150976 0x212c0d481c10c36 0x7ec0fc81fd1172 0xc6c3b088ab0a06) (w 0x1db428a81170ebe 0x1be434386c10abe 0xfa426d876b0976 0x192a08bc5550ede)) (q (w 0x1d843b2826f105a 0xd9c0bc831f089a 0x1b0412a84dd12f2 0x12ec17c86f90d0e) (w 0x1dac08b85c90ebe 0x4043b882a309b6 0x45e08b85c90ebe 0x11c20f6c04b03d9)))) (q (q (q (w 0x4ac16b44db82ee 0x45c47c87748c8b 0x192e28b876c822f 0x3da35bc1750d6d) (w 0x3c414d46c18032 0x2fc08c80b28e0f 0x11c205fc5eb0baa 0xf04038848d024e)) (q (w 0xa8c472411980c2 0x5432d412785f6 0x1c8e03080130022 0x856288824f0429) (w 0xb4a393c5950bd9 0x1ada395c31d049e 0x113423787fd829e 0x203e1fd880b88ee))) (q (q (w 0x18414c860509d1 0x18400a89768c0b 0x113422a80f49023 0x1841774843888a) (w 0x4ee151813a85df 0x25d2422c3070fe1 0x16fa443c061002a 0x12f435448918b8a)) (q (w 0x82c09580708d53 0x226603082d305aa 0x1c229dc0610a75 0x18440d407180c2) (w 0x136030804c9037 0x14fa2a2c0610a89 0x1842d7453f80c2 0x124e03084928b5f))))))) (q (q (q (q (q (q (w 0x4200ac0610029 0x184009401180c2 0x2e030800a8027 0x1862a5854d0021) (w 0xa7c13881b513b5 0xa7e11686b4836b 0x1c235ac2a90e99 0x248a44ec2f305e2)) (q (w 0xbec09d48a785c2 0x1cf6155873c8277 0x1cc615582a30e61 0x1c2459c2f11251) (w 0x11bc09588bb8782 0x11f423448bf88e2 0x158c2b285ba919f 0xb1c23c895c91a3))) (q (q (w 0x173c2df48df9072 0x239e28b857091c7 0x5400880130d75 0x23de15784948d77) (w 0x17b210ac3c70429 0x154c2dd48fd8c2e 0x156c2dd48ff8aa2 0x60c4b649218aba)) (q (w 0x4400a8678924b 0x13a62f984e89253 0x2342495c3230bf9 0x3b414d48d181e6) (w 0xc8c00a40ed8646 0xc8c40d494b8642 0x3ac229844b0b7e 0x255e0978330929f)))) (q (q (q (w 0x47a4a4c2a91291 0x190418a411f8236 0x25760d8827e8c83 0x1ec238bc1ad0e2d) (w 0x259e45a84310832 0x25b62a5854d0b75 0xca2494c0131251 0xbbc322497384a2)) (q (w 0xbce17980708c8b 0x25d63f788950fd1 0x11ba4bbc3fb08dd 0x22543db498390ee) (w 0x22ac3f4498f8f72 0x26660d184d6932f 0x1fda4d4c5c50961 0x16943b649ad8da2))) (q (q (w 0xe741ca8444935f 0x26c620b878e872b 0x1d8a4dbc4170f71 0x1d943b689c190be) (w 0x1b0c26949c38ed6 0x26cc3cc49d392ea 0x23c048832693b3 0xc8c190801293d3)) (q (w 0x27be2db87f493d7 0x1fc24ccc9011331 0x1fba4fbc7eb112a 0x27e636187e90a2a) (w 0x27fe18e831f0025 0x1ef2500c20d0341 0x1eb43f487e110be 0xe6c1f083649407))))) (q (q (q (q (w 0xf864d987ec8737 0x1fba503c6c30b41 0x274a449c7e91126 0x105c49f49d39202) (w 0x1f843c487bd04de 0x72506c79d0fd2 0x22543cc4a1d8022 0x2dc07b4a238f2e)) (q (w 0x4341488112944b 0x1e6c47587f48227 0x1fcc1f087de8523 0x544dc43e18fea) (w 0x53c0bb8132944f 0x27e42cf88929453 0x6451484769127 0x28ae45a87bc9453))) (q (q (w 0x260c43b8a29070d 0x28b64fc859e9453 0x23c0bb83dd08ed 0x112c35b847687bb) (w 0x1f844c0875a945f 0x21a4c0c79d0f12 0x28c60bc81770172 0x1cca519c9b10861)) (q (w 0x1ef251ac78f01aa 0x12340384a37882e 0x1e0c28b87849473 0x28f60bc85ba9477) (w 0x15a251fc2d108ed 0x9541058511078a 0xe1e1c389829483 0x52521c81b0889)))) (q (q (q (w 0x291618e831f0aaa 0x20344cc857d046d 0x123416882cd00e2 0xd2c1a8869508ee) (w 0xd942758a29070e 0x8da168c98307c6 0x15f612682471332 0x32c08982bb0229)) (q (w 0x6418c818d0b22 0x15f422283290036 0xd441ee82f1148a 0xe7c1ce83870692) (w 0xf8c1b284f509d6 0x260c2a284910916 0x1442065c2d11452 0x151406581138416))) (q (q (w 0xd2c514898305a2 0x240444940cb870e 0x63645a898e822b 0xd2423c8351088a) (w 0xd941ce80cb070e 0x1442065c98307c6 0x32c168c34b147e 0x452065ca29070e)) (q (w 0xd9427984ef0b1a 0x260c1f1847906a2 0x28a41c382d10196 0x168c43e890e8197) (w 0xa9417d8980822b 0x1e743f9875b0f12 0xb460088132854b 0x1e721cfc3010f2d)))))) (q (q (q (q (q (w 0x21fc3d643dd8602 0x13ea248c7bd0fc2 0x4a423844f38a8e 0x163618387768afb) (w 0x62a43fc9b30f09 0x172c25b889382e2 0xa6c15a8a249303 0x6824c7c1cb052a)) (q (w 0x7140d049998356 0x8161028089038b 0xcc400983931251 0x14421c9c0110c7a) (w 0x2d401e4a25849e 0x10d40a28430816b 0x28a617d8784828b 0x1f3a47ec8fd0351))) (q (q (w 0x1e9251fc7d10db6 0x1e4a522c7cf10ba 0x5d42394a4791d6 0x292e18087949493) (w 0x1dba479c8f30f3d 0x2dc01e464b8c96 0x293e4758798949b 0x1e32528c1410675)) (q (w 0x20e43cc4a538602 0x168c2cf890f0a2e 0x295e07385ba94ab 0x15a252cc2e10ec1) (w 0xa52512ca25100e 0x21c1c941d383a6 0xcd252dc0890116 0x27ba52ec783060e)))) (q (q (q (w 0x4a4f7c787060e 0xc1c3c34a019402 0x1edc4a2877a94bf 0x17da530c7b50e9a) (w 0x50c2d14a638d42 0x1b7c0094a658872 0x299e10982d88dbf 0x4a534c3070f01)) (q (w 0x281a0e7ca01039e 0x13b42794a0185b6 0xc1c3c144f389d6 0xa540f481a094d7) (w 0x146c3e84a6d838e 0xb4a538c5a114df 0xa8c3a44a738406 0x91612282368e93))) (q (q (w 0x1eca53ac4bd0fd1 0x22e43ad4a45948a 0x29e62c8876894ef 0x91253dc1150fad) (w 0x13bc1b242458496 0x13be43387888497 0x111253ec87b0ce9 0x2a062df8a7f895e)) (q (w 0x28ca541c8b50f6d 0x23ca519ca2b1072 0x9140ea4a858602 0xe741b08444848b) (w 0x2a1e4c183e306ca 0x29824d7c9af1455 0xac414a4a61916a 0x15e425c818b14c2))))) (q (q (q (q (w 0xbbc169822f048a 0x11e40658351135e 0x4bc00d839d0736 0x1234038811308ee) (w 0x2a1c43b83630d2a 0x260c1f1836509ea 0x21dc1a8811313a6 0xf8c34a848d00e2)) (q (w 0x28bc51942459306 0xd8423c8351048a 0x123443b8365073a 0x9164c183e30d2a) (w 0x9141b1c48b14f1 0x22d43da42459306 0x1c40898a2c935f 0x111434a8a2b091a))) (q (q (w 0x21dc1b2839d09d6 0xd84122847906a2 0x632089c98307c6 0x11e41a8836509d6) (w 0x11dc0a786b7089a 0xd861f183610696 0x1a541ce85cb0971 0xd84279839b06ca)) (q (w 0x11dc0a7813302e2 0x44c1c380190696 0xd8c122898307c6 0x4bc23b41139306) (w 0xe540c6414f802a 0x44c2ac862f06ca 0xf8c23c80cb06a2 0x91412582451306)))) (q (q (q (w 0x85a065c98307c6 0xbbc16a82d7049a 0x1bca089c47707be 0xf0c00a418d80de) (w 0x542dd80688497 0xd2e2a689ed00d3 0xd2a1b0c0a10899 0x28e21a5c54b11f2)) (q (w 0x95448e43638912 0xe1e008888686cb 0xe5625b83a10969 0xe6e118800b05a9) (w 0x55c1cec3df0931 0x8c416a847706c6 0x1af21e1c131102a 0xefc03844f388f2))) (q (q (w 0x1bce238846f0256 0x44e09881131029 0x24763d6836d0f79 0x26024c1ca5f0fe9) (w 0x26062e584b108b2 0x130c1db87151281 0xd162838503068a 0xe662268399088d)) (q (w 0xf2283c4c509b9 0x120c2f440e381c6 0xaac3964941890a 0x11e42e9472d8552) (w 0x5b425445d390fa 0x13742db89d387e6 0x147c11f49ed8b6a 0x141db85010a16)))))))) (q (q (q (q (q (q (q (w 0x25942c58a2f8c66 0xc0444f86270c6e 0x1d1c1d189451316 0x240423088310df2) (w 0x16d446683f3006e 0x1d1e36d85b70486 0x25160b8814b0315 0x1d1c3b54a3388b2)) (q (w 0x189c51747478eda 0x226c1ee4a2f8c6e 0xdd215fc2bd057e 0xd0e1f9843d0686) (w 0x28bc02e81ff0a39 0x191c1a1858b057e 0xdc1d185f90c4e 0x1c9215fc16d07e6))) (q (q (w 0x16d423082bf0ba6 0x212c0db81bb0372 0xe242c885b7119a 0x51c4da41b79202) (w 0x1a842db822907aa 0x169443e889b119a 0x1a0c3ad82bf8d52 0x66c2c5443d8dea)) (q (w 0x188432381c10686 0xc240b6807f0bf2 0x23342db886707e6 0x164421e43439096) (w 0x1d1c27d81b70b6a 0x10f61f889f0836f 0x51c02f8651103a 0x21f444d822907aa)))) (q (q (q (w 0x1a7c38a86a90b4a 0x1a0e09584708a3b 0x118428e85910fc1 0x6de3a381b70b6a) (w 0x14761af84831169 0x1c6426e89ed136a 0x134a4f6c6a30dba 0x16da517c35f0a5e)) (q (w 0x25f4230808513da 0x27942d149ed8d42 0x1fec2f58a39890a 0x27b43aa4a5f894e) (w 0x1d1c48085910fd2 0x102a0dbc1b70fb6 0x2324122440b810a 0x6dc2da424586a2))) (q (q (w 0x1d1e1e083e6836f 0x54422c889308e1 0x104c2d883950962 0x224e29a848b0b8e) (w 0x12a2464c545117d 0x137401b83f314be 0x1a84418816d1096 0x16dc4f6c4bb145e)) (q (w 0x2a1e230897d14c3 0xde01c803709c1 0x2a2637c8a870ee5 0x27ee29789fb02d1) (w 0x25617480950b45 0x4c41b186c90c85 0xb4c48b82d50416 0xc0419d870105b6))))) (q (q (q (q (w 0x2a2e04d809905f2 0x14dc1e0848907cd 0x264545833887cf 0x134a545c2a90136) (w 0xd7c5158a8d87b2 0x2a461778898951f 0x212a1eec2f907ba 0xf742db4a938372)) (q (w 0x2a241f38a8b150e 0x104c25d81b7048a 0x11e445f43dd89f6 0x1c445434a898b3e) (w 0x25b21eec3dd0fae 0x25b6227844701e6 0x1184543c1db14c1 0xf761ee875b0dea))) (q (q (w 0x26be1af8483135d 0x12944d786a114bd 0x1a7c36c87150f6a 0x29a42db49af83b6) (w 0x26be4d7896d14bf 0x2a2e29b80cb07cd 0xf743f089af0f9d 0x29e21eec1b709f6)) (q (w 0x22cc46448939126 0xb5a4d7c2f91496 0xbc42a5836512ae 0xf724abc8c90416) (w 0x16d40db84fb1126 0xf762428990836f 0xbce44c88b305e5 0x2042449c3eb09b9)))) (q (q (q (w 0x20e43c948118022 0x26404d83389133 0x2a5636b87929323 0x1a2254bc04703c9) (w 0x1ab416b867f08da 0x11b61b1820b101a 0x153416b812f110d 0x11bc33f83c50426)) (q (w 0xbbc23688150d92 0x221e475879a88db 0x1f52236c7d508da 0x103e236840f1516) (w 0x11b618c8317070d 0x103e0db840f09f5 0x16dc205c3090815 0x6dc20787709517))) (q (q (w 0x1fcc2e987e6881f 0x103e0db840f1533 0x1164238812f0315 0x12dc2d884b102a2) (w 0x1f5424585c70826 0x221c0db840f09f6 0xd8c45f4151836e 0x54429c87d5081f)) (q (w 0x2a660db8a99036e 0x277254dc9dd0f35 0x1e6c3f981510a26 0x221a54cc1b71532) (w 0x151429f81b70d06 0x54654c81510a82 0x6de10581b1046d 0x15063218a870d61)))))) (q (q (q (q (q (w 0x6de1768269036d 0x103a1f3c41107cd 0x209c3394a99836e 0x8dc35681a30356) (w 0x1dcc54ec8c10ce7 0x2a7e105880d08f2 0x6ae0d589370341 0x203454f88150a82)) (q (w 0x12ec230820b04d2 0x54427a8a99081e 0x10c42c28a9c8a83 0x2a66105880d08f2) (w 0x19b44cc81c714bd 0x9a44068a99102a 0x1e9c3f0835d0416 0x54427a8541081e))) (q (q (w 0x82c0d58698881f 0x63436488150f9e 0x150632280708357 0x1442322c12f1371) (w 0x15062a08a998782 0x1c4287812b08ed 0x11dc2a58644953b 0x5440d58a9d0782)) (q (w 0x6ac2a08211081e 0x53a2a0c151081e 0x19161e3854b0a9a 0x55c16b45418a82) (w 0x2a6424c41578256 0x7ac008415782ae 0x11dc1e286710786 0x1a620f5c1550256)))) (q (q (q (w 0x12641e084770262 0x55c109821103d6 0x6ac2a088bf0c8a 0x1eb20abc151081e) (w 0x2a220d5c7e1121a 0x144c29c81ab0a26 0x55e0a884f502ae 0x1e320f5c8390cb5)) (q (w 0x269c530440f9072 0x1e52207c40f06ba 0x864230840f1072 0x27440c8884a881f) (w 0x12ec1ae88270862 0x1abc37487e10f5a 0x55c10c840f0a83 0x11e40a881d709ea))) (q (q (w 0x19b43218a86881f 0x11c409680608ce3 0x16dc4258a4a80c3 0x19c410489990366) (w 0x544364846100c2 0x1e72030c40f02ae 0x55c030812d91d6 0x63c2be865a80c3)) (q (w 0x8ac2f886190352 0x12ec4fd84d702d2 0x1a34380879506ba 0x1172207c1370f1a) (w 0x23ac207445d8312 0xf9c1b180710d92 0x103e06584f503ae 0x226210ac01b0429))))) (q (q (q (q (w 0x55c030840f08f2 0x5142f8457d82a2 0x14c40d489d10c32 0xd740c78879104e) (w 0x1b5434c84bb13f6 0x1f3c3d2869b0e22 0x22662a680128ce3 0x75c33848bf8a96)) (q (w 0x22ea10ac4f5042a 0x854238846f0252 0x55c0a8840f0afa 0x4dc335412980c2) (w 0xf9c2a0807107b2 0x1c9435784fd0ada 0x1f8425d88270456 0x4a40d587d70f5a))) (q (q (w 0x32c0a884f503ae 0x52c238406180c2 0x55e1b184b70253 0x55c3d2890d0f9d) (w 0x15fc289815109ea 0x1842d785390b02 0x1c6454387da80c3 0x22c1e4415790fa)) (q (w 0x11c4237812f0496 0x55c23c8815042b 0x6c411b82070406 0xf9e037846105da) (w 0xf9c3b586f914c1 0x274a1f3c21908c2 0x1b6c46685b70486 0x1f843f48a030876)))) (q (q (q (w 0x11841f386e90e4a 0x81c101821487cf 0x1bc17681b1046e 0x25940a24207902a) (w 0x6444da83a3042b 0x9d416242378486 0x189430b82010352 0x17b44f686a1104e)) (q (w 0x1f6c3d487970bd2 0x146c2ce87190d46 0x1ea2100c485145e 0x21e438287a7057e) (w 0x806100840f8cca 0x150648081d7022a 0xc422bec21908c2 0x6441f989b5042a))) (q (q (w 0x23342db82158486 0x209c1ae889f0db6 0x1f843f487ad0f3a 0x15f435786e90e4a) (w 0x240410c826907ce 0x63c37986748433 0x8ac2f686170352 0x1a8c3d4882710f2)) (q (w 0x28bc1b188150e32 0x1c1415f87a68623 0xc4428d866510f2 0x55e2308157090a) (w 0x1f4434d8711057d 0x8da0abc1570f9e 0x209c1ae889f0a3e 0x6ac36d88cd0b6e))))))) (q (q (q (q (q (q (w 0x1c943f087e90f5a 0x75c0ab86af0dd2 0x184480815109ea 0x21e4115854082af) (w 0x8de48087a9104e 0x226c43e82290401 0x24040eb82370d52 0x227c28f82148403)) (q (w 0x23342db882706ba 0x1eb43ce81ab0db6 0x1ba439287e10fd2 0x8640ab82010d5e) (w 0x24040a884f508c2 0x103c0d5415780c2 0x54427a81570a26 0x1352030c0611202))) (q (q (w 0xc3411f851f043a 0x187c44581990382 0x5b42fc86270c6e 0x90c1f983a306d2) (w 0x55e36d88cd0b6e 0x16d20dbc539036d 0x292c2dc406180c2 0xd6c2c280828403)) (q (w 0x1c241b68390842b 0x168210cc09d012e 0x87629884d50452 0x1ada0f7c14103dd) (w 0x13c0a6844d0696 0x201c2d886c908e2 0x8de29a848b0b8e 0xbc4134820b0ce5)))) (q (q (q (w 0xafe29a86451192 0x90c1f987110951 0x16dc26e884b02da 0xdc21d8461046e) (w 0x8dc3e7430d8976 0x5c41684237861a 0x5342bd854d096e 0x16c42a582bf08e2)) (q (w 0x14d427a848b0b8e 0x1e9447487b2861b 0x12ec18684f50623 0xd2c4d785b68697) (w 0x1840a884f5046e 0xd2e24587d4846f 0xc3454a84bb057d 0x80215fc4f50976))) (q (q (w 0x1840a882bf12ae 0x22742d84201846e 0x269c0ab87d0846f 0x1e9415fc03706ba) (w 0xd6e2c8876a861b 0xc361ad830d0b69 0xc321b6c23f1115 0x240424581d708c2)) (q (w 0x1c143658342861b 0xdc0ab43438f52 0x79c3fc8a5d0432 0x5f40c5810708a6) (w 0xb3420884b70962 0x16c409782db113a 0x1644341853f08e2 0x13d41a184610b8e))))) (q (q (q (q (w 0xd744d3410783ae 0xafa0abc1570317 0x75c2308343020e 0x804186890109ea) (w 0x16d4030815109ea 0xef436f866c820f 0x227423786f3025e 0x171c2d882f10016)) (q (w 0x21e428987cf102a 0x41c3d388270346 0x184100830d1202 0x16da005c15109ea) (w 0x54427a800b14a6 0x1842c8876c820f 0x55c2da42bf8402 0x41c15f8461006e))) (q (q (w 0x54427a890103ae 0x292c2db41078402 0x2e005810702af 0x1bcc33f8a6d13dd) (w 0x16c416782cd05e2 0x171c341853f08e2 0x18440a800b02a2 0x184005834b0faa)) (q (w 0xb52005c00b110e 0x4bc16b4061849a 0x82c2a5854d1252 0x844356410786c6) (w 0x54645f89290cf2 0x2e423b81550739 0xb5c0bc82130cf2 0xb5a0aac12f05aa)))) (q (q (q (w 0xf1442a42018416 0x55445f81510cf2 0x167a083c1070c8a 0x1e7a0a8c7f70da6) (w 0x11e40a88839020e 0x5dc45f41078fee 0x19e4109891705ae 0x140a0aac8150d92)) (q (w 0x24fc26a819503fe 0x1b4c25d89ad0852 0x1eba126c7f70fd6 0x1fdc36984f510f2) (w 0x1d74015824c857f 0x17a431282bf0976 0x12ec35987290906 0x1f8c0a887f7057a))) (q (q (w 0x1b4c2d0814705ce 0x54600581510fee 0x542126c4b70fb1 0x41e005810702aa) (w 0x17441ab8371068d 0x20b413b82750776 0x25b43df8963115e 0x13d43ae86bf0f16)) (q (w 0x12ec37686b308c2 0xbfc09141518c92 0x9d40c982c50596 0x75c41381a90006) (w 0x185c0a884fb0f5e 0x17a42f687d90c0e 0x1acc3948461010a 0xb8444d87e30976)))))) (q (q (q (w 0x2774298852f0da6 0xe00587f70f3e 0x235c3fb4107820e 0xb640b9824c82a3) (w 0x22fc09785790af6 0x1b2440a86790426 0x1fdc16d889b0fd6 0x2c083800302a2)) (q (w 0xe00587750b22 0x2e4a988a30ba1 0x41e3dc89b30f79 0xd8c379881514b5) (w 0xe3a0a8c1b1035a 0x93625d8155889e 0x82c16b812f1415 0x13ba15fc2ef1522))) (q (q (w 0xabc15f89f90b3e 0x22c417780bb04fe 0xafe23c848906c6 0x81636482050725) (w 0x81c1e482650495 0x102403882050a86 0x4ac0978981081a 0xafc40a846f08e2)) (w 0x13e40a8824d020e 0xa8c00309ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9372063014658829500635),(4,15089733908562725355524),(5,117571651816631147593515012),(6,968378385838825631),(7,17946667219472375166415629777144692740),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,188186834760201105790816354310),(20,3210102794783312519188),(21,56631425884201),(22,69825095983126),(23,47834259382294),(24,106663500726279),(27,6913015815),(29,13423149193),(30,106663500767378),(31,113261375971486),(32,109414427410578),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,1035941177416278210),(47,15089778950057228369924),(48,846779546028302490),(49,423386199232077855),(50,72846304040963891955007624),(51,104465886920727),(52,8486470661089399259294),(56,13691617436),(60,572008835561701407),(63,14942214005766452543494),(64,2292105426830165765949484571869188),(65,68724980293705),(66,1024029),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,54832805004209218390840193327301165123),(74,68723637944349),(79,100616455241791),(80,126457461932231),(81,6912663593),(82,117269973957713831009583108),(88,10404224894390134603803),(90,106663500767381),(95,4382208056756622260210364262167456519399981060),(97,1243008891927830546),(101,129758010237125),(103,54832805016591036930521666209578516547),(105,11216124833512066236456),(111,1582161660512826952449269436645382),(112,873787398823288983),(113,873798943896707223),(118,1148518521434792083),(122,819742003801809042),(123,963857191877664914),(124,963870386419851410),(126,311989605208896916046913601542),(128,249),(131,9298239994716450775126),(132,117658147291287),(133,8389492781),(137,70730240963632739168567443),(138,128655343722588),(139,1564852),(140,8670983144969795371167),(143,15121510078609214046209153087049875460),(146,7248511044),(147,164713781164942721221413779886719528648708),(148,120960977215645),(150,138550948388988),(157,37783396483962196598063108),(158,47832917016605),(159,34088618950685),(162,5503483933),(164,414364153013288985),(167,8080601756871784095918),(168,345768760504155235014242972485578367426663),(170,1013428127148073058),(171,126456320483430),(178,127961291594075644193300841144209903845382),(180,7248601156),(183,7248076835),(194,1297054836638056472),(197,13422370833),(198,138553499295917),(212,1315075283132653602),(213,1135033563357347948),(218,69822679687203),(219,8892389092256921264297),(224,10846928735012546469922),(225,10847144907794660253730),(226,788223404620939427),(231,8523323606392395554974),(233,1040435979876753583),(234,1035923583082487970),(237,1024045),(238,50033617788953),(239,32989107314727),(243,1049443179064270998),(245,7158174459200237707356),(246,60755311630180695435149465),(247,752701397239825061232456826909),(256,1058449279075852442),(263,53881908715575),(266,8389238857),(268,117654656983057),(270,8389410861),(272,562984042241605677),(274,32439351566358),(275,855785096552456355),(280,104466155413658),(282,698225990808482368784529850389),(283,9445872506202152861883),(286,65289669010055924976246882),(287,1342104577746755623),(290,1049465171712974946),(294,123709488177255),(299,8117553783015782711442),(302,68727060406313),(305,307032101584110996091390001156),(309,97318457409704),(310,131954214576300),(316,163425616602532670644250787844),(328,139654621249656),(329,56630687899670),(335,59927544922157),(338,76171477256712379035877500),(345,968374537346662553),(348,1148520721666203814),(360,7600896323567142273179),(369,68727060521005),(373,113262516822174),(375,112162871140533),(377,9335110967619680190651),(378,126455112851618),(379,8523595807),(391,8523309103),(392,123159665246311),(393,8523276335),(402,860289795624386715),(408,1035941175671111782),(411,69825095983166),(418,38217495643999897842437320533487091716),(423,1058466322244468931),(425,8523538463),(426,123709488029849),(428,100065961246871),(429,16980426854),(432,1035946125419937942),(433,123709890977964),(434,129205234262191),(437,56631426146377),(438,54836699249138458365485565087070912551),(442,12027664488512367419458),(443,12027736546106405347394),(450,1035945575865442498),(451,1117005968963780728),(454,128656552321218),(458,9445782428162291474592),(460,128107534688406),(461,120409275457690),(463,1053944575909773375),(465,14462675234789779685392),(466,14462675240287337824262),(467,8560262138234951712904),(472,14497276007),(481,1135027515372822675),(494,8389091357),(496,9372081032906099441784),(513,1513254010252525640),(514,1513279301301706828),(515,7584178250),(517,2576175528250441160245465306939396),(522,1080978823360118984),(528,51682885541955),(529,51682885148691),(530,53882177216562),(533,569483248557709473859642834972),(534,5570330645),(542,12175278980096028401733),(552,10810089283462109380612),(555,18777536133840748427712663737679790084),(558,74961702828338958436671645),(566,9150512907099087233144),(570,990912328102273171),(576,68725584134173),(584,76170813101875824142565458),(585,139103322218668),(586,1040435979876753577),(596,235235811468354868127023104006),(612,58829375422499),(621,120960977461407),(628,1044962120969011358),(633,14697603147),(643,6912786499),(654,8389320781),(669,139104127639708),(671,139104396091548),(674,139103053766828),(693,2089281327771039405301756061679620),(697,2089303612203088261587729672962052),(710,837769594772381754),(714,14647012062340782800900),(715,101553901260615070033190937),(716,563009331210420253),(722,126452226678852),(723,563012079989489709),(733,113261375897751),(740,1148531167496429748),(742,14832083052),(744,14351864145614343290884),(745,14697865323),(746,14499438098204019703812),(747,1769969080590188548),(748,14647012050793696116740),(749,14794586003383372529668),(750,14942159955973048942596),(751,14794631044877875544068),(752,15089787958356128956422),(754,118761685704863),(755,3252489),(756,14315015698961427202052),(757,14499483139698522718212),(758,14610163604140780027908),(759,14794640053176776130566),(760,14942204997467551956996),(761,13825794206),(762,14351918195407746891782),(763,1582216129875072045039775274549252),(764,14610172612439680614406),(765,14646976032994008252434),(766,968378385771577503),(767,508940846780317743),(768,3252501),(770,8560329686730864517286),(771,3186971),(772,3219739),(778,3219749),(779,3252517),(781,3186983),(783,3252519),(785,3350823),(786,3186987),(787,3219755),(789,17614096474918247351157474233877225490),(791,140203907686590),(793,14499402080404331839506),(794,3187007),(795,3219787),(796,3219805),(797,3318091),(798,1135020367473262716),(799,106663500726277),(800,122106156644342787438133278),(801,106663500726289),(803,3252551),(804,3187019),(805,1080992565509988461),(807,16913473660),(813,873800593164091450),(815,3187039),(818,884741),(819,118761685901513),(821,2515296122368746694291070814126084),(823,76169189644240363620548646),(826,1053948976305422442),(827,927841590474686518),(829,1080992568866095295),(830,53881573171235),(832,960679253586696574746052657156),(834,69825095778335),(836,1062978718233223331),(837,8523096095),(839,855785096552505513),(840,8389533737),(842,138553499279557),(844,123158322757778),(846,8389492827),(848,1040431),(850,123159933067357),(852,8389484580),(854,986391685037899923),(856,1135013769598091388),(858,963862687354896441),(859,102265051635863),(860,873798394140835894),(861,963883581633183830),(862,14765744203),(864,963877533245440151),(865,131957099831405),(866,7248633924),(868,129207382008003),(870,1080966173539803194),(872,1144042956669296708),(873,1144042956669296749),(875,8523595835),(877,7181492262),(881,1053942376752324662),(883,62129655504975),(885,279255616248537126),(887,98967321780281),(889,990912327632511148),(891,986399381552087186),(893,1053963822665654466),(895,102266796671027),(897,102266662002796),(899,968378385771577491),(901,109963243298923),(903,981897980142665818),(905,13355540583),(907,70126220762172394527023240),(909,12483723391),(911,1080962875139268711),(913,927843789497942074),(915,1541626554587324408186725149491204),(917,140200350539951),(918,92369178271801),(920,100065759666233),(926,1053925883809447993),(931,71335294317890093301997764),(932,100066833408057),(1020,100067638714425),(1021,14462598659850004201478),(1022,121508518387863),(1023,2089281327771555914135819929124868),(1024,986402131136774339),(1025,127008694264009),(1026,8523309111),(1027,129207382008015),(1028,2761035),(1029,986406529451737274),(1030,1062978719374139562),(1031,986406529787281594),(1032,927837192025522216),(1033,8389353501),(1034,120960977428627),(1035,2089303614319446410256819423412228),(1036,7181254698),(1037,13356228766),(1038,8389484618),(1039,7584178218),(1040,1342104578082299938),(1041,6577414194),(1042,7248601124),(1043,6577266724),(1044,745477),(1045,56630956449871),(1046,56631426211919),(1047,6912770084),(1048,843781),(1049,824258248953872534),(1050,1040432681274646678),(1051,127008023011478),(1052,8389361723),(1053,712709),(1054,68727060881444),(1055,1040449724912705686),(1056,1884165),(1057,7933005284084074922130),(1058,1144046254264148023),(1059,1040432131384615062),(1060,1148521271623344282),(1061,843814),(1062,6912786470),(1063,56630687899686),(1064,843846),(1065,8389533788),(1067,8523489359),(1068,8389533756),(1069,8389533755),(1070,56631426211913),(1071,58830785011785),(1072,8523595831),(1073,101167351906343),(1074,1753093),(1075,1040439),(1076,128651249950725),(1077,972895730905194646),(1078,70124486727690471777525896),(1079,140203235983365),(1080,76472638732914563931914398),(1081,6174687309),(1082,70126220762173494508462216),(1083,1663173),(1084,7248560201),(1085,68727060914268),(1086,8389484636),(1087,8855256880340144021558),(1088,7584178249),(1089,140204713058494),(1090,140754602647735),(1092,14428987415),(1093,99740328162840927497895978),(1094,252215324504645640),(1095,34088618926117),(1096,140203907621054),(1097,56631426162767),(1098,7584178244),(1099,53881573171255),(1100,1085496716638314654),(1101,8389484604),(1102,139101912670395),(1103,876621),(1104,8389533741),(1106,265743168031834134),(1107,68727060914235),(1108,8634062628077853401235),(1109,7584178212),(1110,1044962120432017571),(1111,6577381426),(1112,6174728212),(1113,1139539911093215405),(1114,6174728260),(1115,6174687305),(1116,7584186409),(1118,6308945942),(1120,12684599388),(1121,56631157776457),(1122,6912663587),(1123,56631425949737),(1124,1139539913039372460),(1125,14832083003),(1126,7181492294),(1127,562999986703908890),(1128,1148544913002389655),(1129,62129655382057),(1130,68727060791356),(1132,68727060840516),(1133,1148520721598955670),(1134,8634062628077853696147),(1135,8080236888327092396082),(1136,463918595878494230),(1137,9408974521053518495934),(1138,140210792108072183817460617516317384163332),(1139,68727060914224),(1140,6912925769),(1141,1040443),(1142,6174761033),(1143,127008090284227),(1144,8523571287),(1145,1144016572148334655),(1146,6912884786),(1147,1040435979809628329),(1148,1564799),(1149,5369307206),(1150,188180185631299740482142339076),(1151,132506654589079),(1152,15705358435),(1153,68727060881481),(1154,8389533776),(1155,140754602614943),(1156,265743168031834150),(1157,32439351566374),(1159,1053944575775555645),(1160,423386199232225359),(1161,7969898738139854856261),(1162,11476541547),(1163,1058450378654703779),(1164,855787295844130979),(1165,60755311598650549368701076),(1166,9298122893429356421191),(1167,14429634631),(1168,129208119705751),(1169,68727060914236),(1170,30788271939592),(1171,69825095983174),(1172,1144027566728003710),(1173,1148536114761744543),(1174,65289410679062857581273236),(1175,123709488177350),(1176,70125667467947571359850649),(1177,1135030266232283316),(1178,88255569576313871021703172),(1179,1368167),(1180,104465954168855),(1181,7181320242),(1182,21103076649220553042591711637287256068),(1183,58830784970802),(1184,14315236402282276978692),(1185,7583957033),(1186,10805797016),(1187,968378385838825625),(1188,544997681480040489),(1189,1148531167764930743),(1190,118761685704857),(1191,9445881507353757933721),(1192,69825297080351),(1193,1751945887061426180),(1194,6107578445),(1196,2693476862731758125081),(1197,7248355364),(1198,6936804533563641110676),(1199,30789077336081),(1200,5503524884),(1201,139652339056723),(1202,1769960285570908164),(1203,119861129478212),(1204,4899520520),(1205,118207566970953),(1206,8892389113149924122807),(1207,8523538511),(1208,3505160630171020443679),(1209,1144019320927740062),(1210,1135039063197188164),(1211,14765744335),(1212,113261778682014),(1213,8389091373),(1214,68726389317673),(1215,5839044630),(1217,1144050657008746559),(1218,6308945990),(1219,6174761028),(1220,1582191376212774491127563522457604),(1221,6912548899),(1222,118210990366873),(1223,64684541936385620895318171),(1224,4161208337),(1225,200569863221943472370722406404),(1226,5839142919),(1227,1135035757280239652),(1228,779216205366214819),(1229,925713),(1230,69825364353097),(1231,1747441190875791432),(1232,68727060693040),(1233,51683221266458),(1234,8523571279),(1236,9408924968811891458256),(1237,252231819058339862),(1240,117660227100730),(1241,69827377897575),(1242,1927017100693637863179502787624964),(1243,131955757547603),(1244,1008919579249197214),(1245,1148521271623344298),(1246,37782916724511538575179780),(1247,963140926683791400864667795462),(1248,900818888702091351),(1249,1053968771004825780),(1250,8389361709),(1251,1153061703145193624),(1252,8855310942778535420013),(1253,170849024859902946555495235588),(1254,69825095983159),(1255,7248355348),(1258,68725651423282),(1259,54431328804884),(1260,8855274894738653503546),(1261,571987942693027878),(1262,8389492795),(1263,59380205330453),(1264,7584186415),(1265,118210990121110),(1266,5838970909),(1267,5839134797),(1268,139651869827258),(1269,1148531167496429731),(1272,12175256455500821782597),(1273,8389492813),(1274,1024077),(1275,1144046262451945540),(1276,138554573144173),(1277,8389451853),(1278,69823149367319),(1279,1148531167496462499),(1280,131957100355709),(1282,391843957598208031),(1283,131957099831356),(1284,1148547110146531482),(1285,139650796011678),(1286,76170960747893708599771260),(1287,56631426277455),(1288,1058450378587496602),(1289,9482775010346799030496),(1290,1148521271623278762),(1291,6577119251),(1292,8389353492),(1293,8389353532),(1294,72543150109230114912059504),(1295,6174687299),(1296,62129655242813),(1297,1080992565912174650),(1298,628946084214071732561180844234),(1299,123159128162462),(1300,1080963973643755579),(1301,1135024762163789892),(1302,1135039063197196380),(1303,8389410893),(1304,873803341943267476),(1305,1013429226660176027),(1306,7896044216645155479575),(1307,138552827412563),(1308,8389320733),(1309,8855491097757337100342),(1310,113262516879511),(1311,128658297323558),(1312,5152326321881675633140641840980141),(1313,118761685770398),(1314,1035951073960460386),(1315,15033909375),(1316,990912328102043799),(1318,106663500800151),(1319,131953878622320),(1320,418867754452779037),(1322,1080992565912641628),(1323,927842140230459543),(1324,102266662002749),(1327,126456052047974),(1329,2576059161281104684444008994357252),(1330,68725651308573),(1331,1058450378587398298),(1332,1035927978377003071),(1333,1053942376886517823),(1335,128657893859437),(1336,128657893859388),(1337,855787295844196525),(1338,138554169589859),(1339,1134999473396523116),(1340,2072800),(1341,1135035763991724124),(1342,70729318513819818398720092),(1343,1157548814125162694),(1344,9408852909018494582974),(1345,1053959967663161412),(1346,1144016572147818555),(1349,314474551788383920246786932740),(1350,53882311516228),(1351,1135024762163839053),(1353,6912598057),(1355,79791760677940109869613080),(1357,1116994970558857324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc09689b3149d 0xe5c497415182a2 0x15ba102c44f0962 0x1c543da896f137a) (w 0x11e410285250d3e 0x5443ee87e110a6 0xc2e584f70712 0xc38f877282a3)) (q (w 0x5460a8876b02a2 0x1f3c3eb89b30fa5 0x6820a8c00302a2 0x197424342078426) (w 0x1734102424b80be 0x1fdc3f885250b96 0x81600184f702a2 0x17b40ca86170351))) (q (q (w 0x1684042858b05ce 0x75c4b18a2f04cb 0x1494359872909f2 0xc3f8883d0976) (w 0x54410287f70fc6 0x1d1a0a8c1510fb2 0x6244964205881a 0x32622c82b70192)) (q (w 0xbca15fc59102a1 0x151429e848f1482 0xc0a8848b148e 0x15a41b2871a8597) (w 0xc15f82cb100e 0x23ac4338776859b 0x81444e871a859f 0xb2c15f81510196)))) (q (q (q (w 0x16b400184f7059a 0x291a065c2cd02a2 0x54451283c1113a 0xc06582cd0596) (w 0x81648a82d28197 0x1ab2165c6bd080d 0x122c3b442cd8416 0xc3615f815105e7)) (q (w 0xb2e3b782cb0ed9 0xafc00180cb061a 0x88c1f589928197 0x15c42b7885106be) (w 0xe2425d84d502d2 0x4dc3b786870df2 0xafc06585130a76 0x32e00184f702a2))) (q (q (w 0xc36151830511c9 0xafc17980cb0595 0x1daa001c00302a2 0x101a001c003057e) (w 0x16443ba40cb875a 0xc15f877482a3 0x212c11d85708007 0xb2e072803c857f)) (q (w 0xbce4a583231371 0x1ac21a1c5490005 0x4434c434783d6 0x541a3434b802a) (w 0xe641b043478022 0x1e4c53789dc86c3 0xe461a187d7071f 0xe4e00185c10b8a))))) (q (q (q (q (w 0x11da1cbc47914f5 0xd860bc817706c2 0x155c1cec3230c79 0x113c03443bb8c5e) (w 0xd8452185550aae 0x117409943bd8b7e 0x5dc4d484b70022 0x1554317857b0aae)) (q (w 0xe441de811508f2 0x11c400183430726 0xf9e1a1811508f2 0x1f843d688e90f79) (w 0xe4c1c883bd07ce 0x4a44e343bd8006 0x104c1ca89a908b2 0xa942aa83ba8253))) (q (q (w 0x13d40948479022a 0xd0c0018391077a 0xd8403442a58726 0x1a62aa862f0aae) (w 0xe462c881170c5d 0x155431785571479 0xe4415243938732 0x21f43eb42a58006)) (q (w 0xd7451543918fa2 0x162a1ddc87d0f5a 0x140a1dec4e1050e 0x146c16d82d303ee) (w 0xe4c03443e79136 0x147c0a2824a80d3 0x1ef4547835d082e 0x15544bc41ab8356)))) (q (q (q (w 0xc317831d063e 0xc6c3174393854a 0x103e1a187d0881b 0xe4c2c885d30fad) (w 0x1c9c457440f881e 0x25f45418357010a 0x13d4094875508f2 0x1e0c51788e90f52)) (q (w 0x1b7435187b70fd2 0xd0c48087db0e32 0x15e41c9859100d2 0xc152840f081a) (w 0xf54214826488bb 0x1c5410c870484cb 0x169433282648433 0x1eb2247c51b0d52))) (q (q (w 0x86424786af0356 0x11840eb84f50776 0x164403483431202 0x1a622e80030726) (w 0x1f843ad88c70f11 0x13ec094847910fa 0x16441a1890100d2 0x103c20685790726)) (q (w 0x1a622e8003054a 0x3f2094c3df08ed 0x52c16841ab82d6 0xf0c043414b82e2) (w 0x157c0014219863e 0xb464cb87ee854b 0x1e743de820f0f11 0xd0e03485ce841f)))))) (q (q (q (q (q (w 0x4521c9c37d125d 0x140448743bb88f2 0x11bc1d6840d8b42 0xeee4fc89010776) (w 0x1942207c069054a 0x6640e0845d8c46 0x2a3c203828113e2 0x25d436d881f057e)) (q (w 0x1fbc3f087e9041e 0x27e41a18393081e 0x11841f482a51202 0x1a427c81d709ee) (w 0x26dc44b8784854b 0x4400989c8881f 0x168c17086cc891f 0x123c4ee44ef8b3e))) (q (q (w 0x9940b4448f8e46 0x1e6438086cd107a 0x216c20745398976 0x14ec29c84ee8a77) (w 0x292229cc4bb1062 0x684287820906c6 0x79c07681e9007a 0xd9c1a7848f052a)) (q (w 0x212c12284dd0366 0x93429c85610976 0x13dc27c85bd03ae 0xc1a182a500d2) (w 0x1f7442d87948343 0x79c0d083ba83cf 0x5543f041a180d2 0xa54157877283d3)))) (q (q (q (w 0x49e13781268413 0x6cc09382090f11 0x16f426e84df06e2 0x1e7439286e90d5e) (w 0x1ef441687e10976 0x1a427c84f703d2 0x1f8425d80030686 0x203c2dd41a18342)) (q (w 0x9541b083991036 0x27e42e6846e83d3 0x9162af820987f6 0xe72126c371102d) (w 0x49a152c5bf04aa 0x27c21a1c37306e2 0x140414081c108ba 0x202c10782bf02de))) (q (q (w 0xfec4fc87e912ea 0x1fbc23083e90abe 0x12ec26e83671096 0x7a60f485be86c3) (w 0x9544a58323091d 0x14e40f343998b7e 0x9140f481d70732 0x1a427b81a109f2)) (q (w 0xa9410741e78006 0x12ec0f48a8f06c2 0x75c0d081e70fc2 0x1a400184f909ee) (w 0x79e26185008343 0x22a423b83df08e1 0xff440740b7816e 0x1e3c42f879683d3))))) (q (q (q (q (w 0x3d2107c7950f1a 0x2342b340f588a6 0xac407b4245811e 0xe6625d88ae86c3) (w 0x2a321cec4bb0ed5 0x56c31543bb87aa 0x56e19983350472 0x11c211cca790341)) (q (w 0xe542af85610296 0x13dc11c85c30916 0x52e0d080690006 0x1e621cac2a30f05) (w 0x101c3e943d59156 0x11bc22ec3ad0fa2 0xfec33d85be891f 0x13de24585c308de))) (q (q (w 0xc0d0814b0472 0x149454d414b80d2 0x52c03487ed0fe6 0x16440a5877080d3) (w 0x1ff423b406980d2 0x7a433d414b88de 0x2fc3fd41a18b7e 0x23141b981bf102e)) (q (w 0xd7c1ab84dd09be 0x9bc25d841709a6 0x1a60808068817f 0x1e7a11cc58f0ee9) (w 0xd743d744f993b2 0x1f4c4d987d88a73 0xfd41ed84148a77 0x15060098a1c882b)))) (q (q (q (w 0x150e3e9885b0f25 0x22e22b4c55f0549 0x22043d2457d8a2a 0x160628a876c8aff) (w 0x1e4c2d2c8eb0fb1 0x1f5c29d87ce8b5b 0x1b41ef82568a77 0x4400a86f7071a)) (q (w 0x16be0ab87e284af 0x15d22e0c8510fc1 0x181c09145cd8806 0x18ae20b87b28c47) (w 0x220a317c9010b15 0xcea2e4c5550b92 0x27c2322c0990136 0xf2c21e465d8796))) (q (q (w 0x10f615e8a848797 0x263a015c4c30055 0x199449a466d811a 0x19ce04e89bc8ce3) (w 0x115a007c665001d 0x106446744578cca 0x19ee17186808cf3 0x19fe22c84131261)) (q (w 0x1fc227cc4f90f39 0x227c1db46818a4a 0x21fc3c44683880e 0x27fc18f834a8d37) (w 0x53e1e3814e8697 0x4bc533808d0432 0x16fa35ec31f0433 0xdc428346bf863e))))))) (q (q (q (q (q (q (w 0x1b7e11882168a0f 0xfc2dd88db0ced 0x1c6e2aa863c8ddb 0x158400989ff0431) (w 0x1f442be87508433 0x29dc3f7471f8fa6 0x1d1e18d83e68e4f 0x11d23fec3570b29)) (q (w 0x11d62d5889d0782 0x1dba403c35908ed 0xc5c34745818b02 0x1f442bf87d28d1f) (w 0x11dc37d84708aff 0x202e183828a8df7 0x201a407c8670efd 0x205e22284470142))) (q (q (w 0x9aa418c0f30b75 0xb5a124c5830492 0x72c0f9406180c2 0xf422641cb84ce) (w 0x1c642fb42678082 0x11c2135c6a30dba 0x53a2c1c23106c6 0x21a0a7c08d011e)) (q (w 0x53c09783c314ce 0x1e2c34d878090ab 0x1cec4d9873e8d37 0x41e08387b490ff) (w 0x22227cc4f90f29 0x205410682030de6 0x221e28d8a6a8de7 0x1d0a451c4c30a05)))) (q (q (q (w 0xfec23b487f90fe 0x22ee47c829a9153 0x99a45fc95b0f51 0xe6a463c0150026) (w 0x4a446e439b825e 0x233e49984708253 0x4a609881291029 0x1db246bc8b10f79)) (q (w 0x22fa46dc76f0e16 0x22043d748bf8d52 0xb6246ec7f10fd6 0xc1c3c446df8dbe) (w 0x243604686de91cb 0x1eb248ac5451265 0xc7c486492d9102 0xc7c1cd490d825e))) (q (q (w 0xfec1a684e88737 0x24be302849489d3 0x289a498c5250fa5 0x42414d49338abe) (w 0x1bec03686b6926b 0x1fca35bc14b0792 0x15ba4abc7e70a36 0x101c3f449818a2a)) (q (w 0x2074487498f8fde 0x173a4c7c98f140e 0x1f824c9c5bf0a9e 0x1a7e34f87150276) (w 0x1c563de884f0f59 0x7d613481b103e9 0x1682134c5cf0341 0xac414b484f93f2))))) (q (q (q (q (w 0x1e5434f8780932f 0x1af41c3469f8fba 0x1dbc4918772934f 0x26043f749a98eda) (w 0xc7c0978230935b 0x1bce3798a148463 0x4ca4d7c31d14e5 0x1b603683bf010e)) (q (w 0x4ce1fc834d0df5 0x72a1dfc7f90ee1 0x11da3fcc2b50096 0x40c37841338266) (w 0x26f61ab801e9373 0x1a0c4c088090805 0xd5c44f87cf105a 0x1f4448087b3112a))) (q (q (w 0x93436d46838fa6 0x103c3cc424d905a 0x1f8412687889013 0x1f3c1a1877e849b) (w 0xd406f43438072 0x440098a7c81bf 0x25e441988109393 0xccc10d82c29067)) (q (w 0x26bc2a242c385ba 0x141c09345458de6 0x15fc1c48682824f 0x15842b284610876) (w 0xa541b0829a8d07 0x25fc41681aa86c3 0x1e4c1a184bb087e 0x265441d87cf0e22)))) (q (q (q (w 0x2dc14d41ab882e 0xc842f980b786c2 0x234048840f0ede 0xd0e3f287dd0986) (w 0x18ba207c5570d05 0xa1c270468384de 0xc7447149af8886 0x225e25d889691c7)) (q (w 0x123a4e8c3791085 0x155c2df85450b56 0x155c471831d0ac2 0x151620787b2891f) (w 0x16ae46688890515 0x22263c982fb0efd 0x23341b380cb10e1 0x15142b2808d0f9e))) (q (q (w 0x15843e987d1091e 0x159413445458aae 0x123c20785450f66 0x103e17088de84d3) (w 0x103a134c55704d1 0x232c238448f84de 0x9a62b082688a8b 0x9a2438c01913a1)) (q (w 0xd743d542698202 0x237e2d4846e8f57 0x1b3a284c1ff0a11 0xd601c803512fe) (w 0x17d42e880db005d 0x265e073899691c7 0xc8c4f5894b1439 0x274e0df884a93a3)))))) (q (q (q (q (q (w 0x15c42b789e70101 0x15c24ecc99b1076 0x165228cc25f0a32 0x1396272828906e2) (w 0x702117c22f042d 0x222c0fd82c11292 0x1754004861d0ca2 0x9d44c4827704ea)) (q (w 0x1722004c58b04ee 0x19cc2b741fb8b22 0x262609d87828b93 0x1b141328a171379) (w 0x21f435484bd113e 0x1f5c3bf80850a36 0xd43e8883b0e22 0xb5243ec7b314f2))) (q (q (w 0x29124f6c12f063e 0x2404157804d074e 0x67c4cb82b908b6 0x6c16c88cf070a) (w 0x1bb4486812f13da 0x173c2bc854f0aaa 0x29e4134831b0b7e 0x1f5a1c2c87d0502)) (q (w 0xe141c7887d94f2 0x233e1918996870b 0x26aa4f7ca750b15 0x17a42ec88e301b6) (w 0x9bc4f748e38bda 0x544e449ab8f3a 0x27c636d87e89393 0xb32501c269144d)))) (q (q (q (w 0x299c04388c908ea 0x16fc513814f025e 0x157c134834b04d2 0x9a4499414f870a) (w 0x53e0a7838510aa 0x157c0a7831f1405 0x2154376414f870a 0xb36140831b0abe)) (q (w 0x238c30681230585 0x9bc14580db0bb6 0xa8c0df82888247 0x1e4c44481ab04de) (w 0x11842d9814f0f9e 0xd4421841ab8efe 0xb0e364834f08f2 0x6ae1c285590355))) (q (q (w 0x17521a5c5590f9d 0xe9c3308043111a 0x22f422d87390956 0xa5406680e7053a) (w 0xb0c34c818f0536 0x20b40d9836701da 0x12ec425815909ba 0x16cc2308a270622)) (q (w 0xd2c283841700d2 0x15640a780351076 0xbcc1c282690356 0x157c3d981ab04d2) (w 0x284c2df4043870a 0xb8c4a0867a80d3 0x10e02187d4829f 0xc7c4ff801504cd))))) (q (q (q (q (w 0x243400d86fa8357 0x9a409488c7025e 0x245c13341298086 0xbc4356880d0356) (w 0x6ae464853d0416 0xa2a179c011118d 0x11c2188c77f1112 0xe0422681750b52)) (q (w 0x220c2b385bf05e6 0x236a1a5c2690086 0x11341bf834f8b22 0x159c094834b0d6e) (w 0xd2e13480431106 0x5e40bb81330899 0xe141a58992870b 0x116e021826905e6))) (q (q (w 0x1f3c23ac90109b9 0x11c222dc45b06ce 0x116c2268175072e 0xbcc1c281290696) (w 0x1564094c04304d2 0xe5e42887ce8697 0xe5a22dc0e913c5 0x14f61a5839786ce)) (q (w 0x164439886ff0621 0x14f422680cd01d2 0x10c13481ab05e6 0xe5c22641ab8252) (w 0xbcc0d580f30623 0x6ae13480430696 0x6ac03481790621 0x4a4134804305e6)))) (q (q (q (w 0x4a62b180698696 0x1a40d5c5550afd 0xc4422a86668623 0x205a188c0690086) (w 0xd64454434b88be 0xc441a5837d089a 0xc4609480690086 0xc6c2df83fb11bd)) (q (w 0x237a188c31100d2 0x4a418881a108ba 0x157c03480430aaa 0x2454356412980d2) (w 0x20540c682170226 0x1a2089c2690116 0x210c0d5418d87fa 0x23c4008113002e))) (q (q (w 0x634094869500d2 0x44e034855f0086 0xc6c2df85550b9d 0x44e09480690226) (w 0x44c02181e900d1 0x1b41e440438faa 0x4437d86f70022 0x10e080804280d3)) (q (w 0x243a036c3ad131d 0x23f2089ca071276 0x22845118483137a 0xf54151809510a6) (w 0x1b1c38087970f32 0x9cc13782710d1a 0x1dda089c9ab0226 0x105c089878913ba)))))))) (q (q (q (q (q (q (q (w 0x4ec3bd411393f2 0x1e3c3dc87bd0253 0x1bca0c6c6930e12 0x21ec491847905b6) (w 0x238c03d830c8343 0x105c45784c5098e 0x9a62ca89be8357 0x93420186530cae)) (q (w 0x141c41682a3113e 0x1fbc4d685c11102 0x240439287e90fc2 0x2804395424d9076) (w 0xf9c3c1424d849a 0x240401a824d0f12 0x170c2b285c5063a 0x6843de424d8086))) (q (q (w 0x171412687b90f6e 0x19ca126c0430b86 0x217c28b856f105a 0x1e5a186c4c31012) (w 0xc3438c87e50276 0x28ec4ee430d9076 0x283434f830d0eee 0x170c2e2824d031a)) (q (w 0x1fca0c6c5650086 0x17143f685c30342 0x2a6c0c687e70086 0x1f9c3f987ed0a2e) (w 0x10c2e185c5031a 0xd8416d89a8831b 0x171404683c31376 0x94c12783210b86)))) (q (q (q (w 0x2da126c043031a 0x94c190808d0122 0xc3628b8702816f 0x1db2188c3430f31) (w 0x2dc3b98311061a 0x17142b2818d049a 0x111205bc0430b86 0x3d6021844d01ea)) (q (w 0x6843f488cd0fc1 0xc741e180f506ce 0x170c2b2808d016e 0x23343ee418d8086) (w 0xf0c07a8367031a 0x159404680b7063a 0x63602185c50b86 0xd9c0c684750fb5))) (q (q (w 0xc742b283c301ea 0x2dc02185c3011a 0x936401892c831b 0x1f82186c7e90086) (w 0xbec151830d0b56 0x1e743c487ef04de 0x123c3c2430d8fd2 0x13cc52a43118f32)) (q (w 0x145c34f84c3081a 0x1e6451483108687 0x1c644c487968623 0x159418883430d46) (w 0x170c2e2818d061a 0x24b20c6c0b70086 0x13741b38445089e 0x1fa43f787e10986))))) (q (q (q (q (w 0x27e445c430d8086 0xb6c503830c8687 0x6342b2824f1376 0x10c2e285c3016e) (w 0xd2c03686f68697 0x63419082530e0e 0x10c2e185c5011a 0x4cc53f40b7816e)) (q (w 0x1f9a099c04308e2 0x1fcc2e287ed0342 0x2a6c02185c3016e 0x1f9c3f987ed0a2e) (w 0x10c2e285c3016e 0x21ec27981e6816f 0x9542df418d8a2e 0xd2e19085be8343))) (q (q (w 0x1eb205bc0b70341 0x9c4228439790f2 0x1abc4f78a170ce2 0xd5c53a89f90dd2) (w 0x27e445c851912ea 0x17143f787e90f12 0x10c2e187bd082e 0x29d41d6850487ab)) (q (w 0xd8c0fb847313f2 0x18f4097823105b2 0x1fa42e2831b0ac6 0x3d2118c0430b86) (w 0x4bc098863d0706 0x2dc11883d50266 0x1e22118c0430b86 0x1d6a1b1c4171356)))) (q (q (q (w 0x16f43b988f70686 0x17143f787bd06c6 0x8c412680430b86 0x17142e187ef0fd2) (w 0x19341b642318086 0x105c2c585950c52 0x130c26f837106e6 0x9141b08772849b)) (q (w 0x9343c4831b0786 0x1ba43578461057a 0x6cc28c87bd09ba 0x1fa43f084c309be) (w 0x49c00443438fde 0xdc426f83430f3a 0x1ef420b84dd06e6 0x1ba4357872508c2))) (q (q (w 0x1fbc3f487e10986 0xff4540846e8013 0x22093c31b07f6 0x17142e18231061a) (w 0x122c26d42318086 0xd0e02185bf061b 0xd86021848b12ed 0xd841b6c59112f1)) (q (w 0xd8a1b0c343016e 0x16fc31e82a5063e 0x24152c7bd0ac6 0xd8c35f871a86c7) (w 0xd8e05b823106c2 0x2834483871b0011 0x8c41b082a506c6 0xc6c1ac4009816e)))))) (q (q (q (q (q (w 0x7a4226847708a6 0xbcc40d83fb1486 0x8c400485bf070a 0x812004c0b70086) (w 0x145c2d082db0b7a 0x540098675003a 0x7a602185c50022 0x81649182db13d9)) (q (w 0x2405b839b03d1 0x1374450824c83d3 0x18fc01886750986 0x4c3768331003a) (w 0xaf435d8011002a 0x1b143fe893a8463 0xa960c28338849b 0x9941acc67311a5))) (q (q (w 0x12f445588810d8a 0x28b21b0c87b0a2e 0xd843dc43638b36 0x7a21b9c6930e12) (w 0x7dc1a2439b8ac6 0x21ec24185bd05a6 0x168416d82e91076 0xfa41cd84611142)) (q (w 0xd16004851703d2 0x20941ab800f04c9 0x1f742cd89f902d2 0x120c35386e10e3a) (w 0x2450b808506c6 0x10c2e287dd0986 0x9960b584aa801f 0x2400787470f09)))) (q (q (q (w 0x17141a287dd0986 0x17141b9839b0086 0x240f483e90086 0xd161b889ae801f) (w 0x17b40d585950b0e 0x27ca1b9c085082e 0x5ac14943c38a56 0x2142e489d91186)) (q (w 0x230c132829282d7 0x166c4fc816a84cb 0x1f9436e86a307d2 0x5ae3db80430b8a) (w 0x1f6a149c9370571 0x7a41cd800f02d6 0x204473400f8012 0x1b9c488856e82d7))) (q (q (w 0x5641e1816b03d3 0x1b1c38087231362 0x168417482e10d1a 0x233c3bb416b8a2e) (w 0xe6e39187610e66 0xb84346870106c1 0x5ac1f485170b42 0x5ae05b8009001e)) (q (w 0xd863cc82e1140d 0x3c02185c502d6 0x229c3dc416b8012 0x1714004816b0f1e) (w 0x19d20b5c00f0086 0xf5600a80110026 0x3c0b5890f140d 0x3e02185c50012))))) (q (q (q (q (w 0xd8a093c1270085 0x11bc23c80090b8a 0x4c409380f507f2 0x2dc099812f05e6) (w 0x11ba0b5c00f0086 0x5d422384af00da 0x17142cd856305e6 0x1e52036c1330086)) (q (w 0xd8428b89dd031a 0x5ac02185c500da 0x1b60078009016e 0x3d41be89030f51) (w 0xbcc2b181270fb6 0x1f940998131025e 0x213a07ac0430b8a 0x3c03680f5121e))) (q (q (w 0x166c05b80430b8a 0x9342f6400f8012 0xa8c2cc84831142 0xc400e85171392) (w 0x21bc17c84170c86 0x5400880130a9e 0x158c2df86bb0dda 0x15b4118406d8d7e)) (q (w 0x21ec23c897681eb 0x118435f806d01ea 0xdc4143844281eb 0x49e20b859509ca) (w 0x4ce29085230bd9 0x167c17384830bd9 0x4ce04281330b42 0x22bc09983450b29)))) (q (q (q (w 0x105c321863f0062 0x5400880130986 0x5ae19886bb0dda 0xdc42218285024d) (w 0x130c15181330b2a 0x26dc3ee8785127e 0x1c7437086a70f72 0x221435f816b0aaa)) (q (w 0x2400780f500da 0x28bc1b9406d816e 0x1c6436e86a31202 0xdca07ac7db0546) (w 0x1eda0b5c2a30786 0x15543f288a101ea 0x158c44287830012 0x3c05b86bf07aa))) (q (q (w 0x114c403406d80da 0x206c52183fb089a 0x221403685bf05e6 0x3c05b80430d7e) (w 0x3d62cd811280db 0x241c4a589eb00d1 0x16fc17c854f01ea 0x2dc004800f00da)) (q (w 0x1ee4483812880d3 0x1a4c38486bb0f1e 0x3c05b854f00d2 0x1e52034c00900da) (w 0x49c49f40f58d06 0x264409980f50986 0x105c151883b132a 0x1ddc37189dc81eb))))))) (q (q (q (q (q (q (w 0x3d62df82f901ea 0x1dec13782fb081d 0x95a07ac0f50f1e 0x2dc03480f5120e) (w 0x1a6004806d001e 0x120c0d5854f0fb5 0x1f9404a88390442 0x1a8c1ca813b05f6)) (q (w 0x1e0c13787190dba 0x1edc1ea8797120e 0x1b400780b700d2 0xe1417940698012) (w 0x3c05b80690b7e 0x166c2aa8208801f 0x1f9a004c00f0012 0xe1c2e287ed040a))) (q (q (w 0x10c2e187f3016e 0x1fb428b8a9b0012 0x10c2e187f30b8a 0x1fb2007c0090fce) (w 0x1fcc3f3854f114e 0x3c35f879b0686 0x1a600480b7070e 0x1f9c034893f0fbd)) (q (w 0x1e1c13787bb082e 0x3c35f879b120e 0x1a600480b7070e 0x3c03483850b7d) (w 0x3e00480b7070e 0x1a62b1818d0fbd 0x1b62b184f70085 0x15b403680690fe5)))) (q (q (q (w 0x1a600487e7001e 0x2403485550fd9 0x22840b54009801e 0x10422686bb001f) (w 0x190c31f8031003a 0x16ec00883310cee 0x86435e863d002a 0x1dda034c5610ab2)) (q (w 0x1564004406d90b6 0xf5c1ec88b4816f 0x1b9c283812301eb 0x36c2b9898501fa) (w 0xa2c0df81bd01ba 0xa8c137813d0cde 0x1ba43ce841705f6 0x1f843de87250d5e))) (q (q (w 0x3c3ca40db8f12 0x1a3436387010f1e 0x664056815a8227 0x229404a82c5058e) (w 0xb8417d82e31212 0x44a091c2a30226 0x36c036812304de 0x13a036c4fd0b66)) (q (w 0x113422784af0d92 0x1e72027c043088e 0x99a089c2a3044a 0x1c8c08c80ef1332) (w 0x6ec3a585610a1e 0xf1c066828d0366 0x3be15180430296 0x4662c3828309bd))))) (q (q (q (q (w 0x169c0dd88fd1079 0xf0c0428119051e 0x1c043ca80ef04e2 0x33408982a30d1a) (w 0x1a4230806d009e 0x89402185c50b86 0x1b402780cd0546 0x10c2e285c300d2)) (q (w 0x5d42a240ef88c2 0x4642b085ba8233 0x13c07787890eee 0x170c034846100da) (w 0x6aa077c0430b8a 0x25441c82210906 0x3bc18887ee8233 0x17140048069016e))) (q (q (w 0xb3205bc0430b86 0x9942e640ef8ac2 0x195418a807d04b6 0x17a42f586350cbe) (w 0x56445083c3010a 0x1a342d985610e46 0x3441cd407d8e02 0xbc25588bc81a3)) (q (w 0x131c32f85d101a2 0x16cc1e1858b0bd2 0x56438086c70d1a 0x141c450813d0e46) (w 0x48e155839a81a3 0x17ac04086550b99 0x161c1e1882d10ba 0x2284091813d01a2)))) (q (q (q (w 0x1e54391807d02b2 0x1c043ce878f1362 0x1564140868d0d8e 0x19c45e407d8ac2) (w 0x20b426f80fd0366 0xc8c0ac85b308c2 0x1dcc157822681a3 0x3b4161875b0d62)) (q (w 0x3440d983670372 0x1ba439284df09ba 0x10c19185c3082e 0x1f843de863d0976) (w 0x10c2e185610ab2 0x16ec01f883281db 0x1f442d80ec81fb 0x2dc2e180ef08c2))) (q (q (w 0x13a076c0430012 0x13e2b085591062 0x3b600480b701da 0x1cfa091c0150a81) (w 0x49e155876f132e 0x161c26f81df01a1 0xb8409181270732 0x1c7437087dd13a2)) (q (w 0x3b43dc87990fde 0x3bc2ac8561009e 0x170c2e28009016e 0x13e004855f0086) (w 0x25e405bc30d0085 0x3462c881a10b7e 0x3442b082cd00d1 0x113c05040ed8ada)))))) (q (q (q (q (q (w 0x3be223844d08ee 0x16fc0d080cd064a 0x15a43c480db0226 0x10c2ac85b308c2) (w 0x1b442d807c81b7 0x3b406d855908c2 0x5dc077406d81a2 0x16fc0d082f302f2)) (q (w 0x1564036807d8086 0x1a2036c009009e 0x3442b082cd0a92 0x1b42a487ee80d3) (w 0x346004804f01a2 0x28a413782a30231 0x1ee43ee87990f0a 0x152438e86e10d4e))) (q (q (w 0x1a62ac806900fa 0x158448385490245 0x36c03480d081b7 0x157c004804f00da) (w 0x15844d3404f8012 0x2fa034c04f0012 0x1c8437286ab0a4a 0x1fb445087df0fda)) (q (w 0xa843a0406d82b2 0xb8442c87ec817f 0x1a43cd87f30b8a 0x10e02780430b86) (w 0x1e6c3c3806d0fe5 0xe1c18f8323016e 0x1eec2df85610a92 0x10c004855900fa)))) (q (q (q (w 0x404004855f009e 0x10e25e88788013 0x13e0af815d0515 0x1a60d681c703e1) (w 0x1efa01ec03d01f2 0xdf41d3406d820e 0x6b44368013007a 0x105c3d8403d8036)) (q (w 0x24001407d8832 0x2de35287d68007 0x5bc11181d911f9 0xdd2068c8250ae2) (w 0x149c05240db867a 0x3b64288794814b 0x1eb2077c4110491 0x286421a80f986ba))) (q (q (w 0x1f2c28d87c4820f 0x46636987f68227 0x48e479843d0b19 0xb5c16981771415) (w 0x4a6004807c824f 0x15442dd413392c6 0x52e1f883b88277 0x1405486791346)) (q (w 0x30c05589d4800b 0x50c1eb85df0c06 0x286c2cf8431045a 0x2439441438832) (w 0xecc280415d8e1a 0x20fc07488fe82d7 0x6860608432831b 0x3a4072803d0081))))) (q (q (q (q (w 0xf622a804b056e 0x1062ac84bd07a9 0x39620984f50751 0xbe4183829b0d71) (w 0x10fc1a083b88357 0x59620f849d02ca 0x16ec01f81ab0b6d 0x6ae00a80130022)) (q (w 0x162c02084bb0661 0xee427f858a8083 0x8d419f83f10b2a 0x17a42f686070c92) (w 0x168c376822d07ae 0x2140f588390b3e 0x18fc0188a190862 0x5400980110c86))) (q (q (w 0x24a4004870f0832 0xdb435841b98356 0x5400881b9037b 0x3f435c41b98026) (w 0x6fe20c88f481fb 0x2438784190081 0x40a020c1ab1252 0x30c024818102c6)) (q (w 0x182c30185e30242 0xd742ca85db0ba2 0x119c2328139067e 0x9cc13884330862) (w 0x18fc01882bd0082 0x75c00a80130022 0x24a4004870f0832 0xe1c15181b90356)))) (q (q (q (w 0x9bc02040318202 0x4400980310cb6 0x4c00880fd002a 0x6f2018c1d7002a) (w 0x24387803108fa 0x24a400980150022 0x11f41a340318356 0xc440880a30dda)) (q (w 0x24387836d0c7a 0x219c49440418026 0x16dc49440fd8082 0x3f435c809f0082) (w 0x4c00885bb007e 0x14842cf403f802a 0x153c19840418906 0x27e0d58929007e))) (q (q (w 0xf5404f857d0039 0xcc40d589290ab2 0x4c00a8011007e 0xc8c008c0311022) (w 0x562af80108027 0xc8419185630021 0xc61bc803c803b 0xf622c804b01c9)) (q (w 0x1d5a01fc2b1128d 0x27e3ee87850146 0x42072c3d311a5 0x272a07ec5530aa2) (w 0x27743cf410384e2 0x6ae151878a82c7 0x21c04580890021 0x156c2ae8010810f))))))))) (q (q (q (q (q (q (q (q (w 0x22e26284248113 0x420dcc21305ad 0xca20dec31f063a 0x76616b82d302ee) (w 0x135a068c52901a1 0x11fc06889cb11fa 0x77e0cd84bb08f6 0x15ba0f5c3171421)) (q (w 0x153400842059126 0x15e425842098a96 0x13b449742198af6 0x31c0434227839a) (w 0x15844838010818f 0x66c27042318abe 0x1d52124c4c70b16 0x128c1e5424d8a36))) (q (q (w 0x7fc316863b00fe 0x2e4043425787e2 0x996385876e8173 0x99e2af85610021) (w 0x42141c87f0e89 0x48c2db4285863e 0x27e453a8396850f 0xa861838774851b)) (q (w 0x1fc4161c8450b6d 0x10a426942cd8f0a 0x21aa171c5850b3e 0x16dc3fb42f3889e) (w 0x15841918014861b 0xb0e1618784802b 0x1fda150c2a10ebd 0x37445e431191ca)))) (q (q (q (w 0xf4421840dd893e 0x12ca18ac41908f6 0x1154225431d82fa 0x11f43a7431f86fa) (w 0x3de00b80f6864b 0x4d200bc0170269 0x4c404340198032 0x31606280868263)) (q (w 0x5aa043c0f1010d 0x12ec10240f18986 0x34602e80d0826b 0x2862076c36701d9) (w 0x155439141438286 0x1ddc2ab85bf0646 0x8162c8876082d7 0xd0e52a83318f3a))) (q (q (w 0x11ec19c81dd0101 0x271c39981370556 0x12dc258817d08b2 0xfdc107834308f2) (w 0xc8c39183e90ac6 0x1b1c2df82f9002a 0x1e4c3bb868d0e02 0x1e6400487910876)) (q (w 0xd2c080879b02d6 0xd4c2fb40158eee 0xf0c042896f0d42 0x1d842c8879d1142) (w 0x1e7c34687010d8e 0x298a09bc0150f32 0x13b430241dd93f6 0x772107c8f7039a))))) (q (q (q (q (w 0x25bc0ed808506a6 0x1b1c191c5910f3a 0x1d843cf868d0e02 0x1045454343802a) (w 0x1042a387968083 0x16443ce896f03b6 0x1a3438086c70ec2 0x1e5400a879f026e)) (q (w 0x12140d040158686 0x17a413485ec826f 0x286c2cf822d07ae 0x4dc45a849b067a) (w 0x1c0436388bd0886 0x11f415384170d1a 0x1ec1dc41378f22 0x119c23280050242))) (q (q (w 0xeec43940058832 0x9a6261882280f7 0xa1e00482870f3d 0x1d8207bc17901ed) (w 0x11f427742a78b1e 0x242e28791067b 0x1b1c0ed840a8687 0x25bc2db868d0e02)) (q (w 0xd0c3cf43458a3a 0x1e3c3c98015068a 0x2f408140158662 0x27544b389c50286) (w 0x1b1c3c8847d1432 0xa1c042868d0e02 0x544d883310502 0x544018792802b)))) (q (q (q (w 0x3b60768444802b 0x40e3c9844f002a 0x3ec0b58a35026d 0x214c3cc81430b8a) (w 0x1c042c8879d08fa 0x1e3c153879b0d1a 0x1e4c3b080090f22 0xc8c3b041378206)) (q (w 0x1c0436381370f3e 0x1e3c00a87950d1a 0x128c17b40158206 0xd742428a648207) (w 0x1e343b085910f3a 0x276c3bb4137802a 0x1e7c0c8829d055e 0x242ec827f0e96))) (q (q (w 0x1e442f681a3003e 0x14c405d842d05b6 0x162420c841b083a 0x10c409284390b46) (w 0x4dc34687010d8e 0x1e343ce821506ba 0xac43bb4125802a 0x29c05e880b0e66)) (q (w 0x9fc2f6829d0bb2 0x8a40cb8587097e 0x16744ad84d30346 0x1a3438086c705b6) (w 0x543c6835d026e 0x11f43c880090f3e 0xe8c2da416b8176 0x101447d85b70612)))))) (q (q (q (q (q (w 0x14c402f85eb0cb2 0x1c040b585a10a4a 0x1e3410a81370d1a 0x1e44004879f002a) (w 0x5ae3ce812508fa 0x63c526840512d5 0x23f41e384710cb2 0x11bc00f805f0f2e)) (q (w 0x1494298851b09ae 0x161420d89b1083a 0x1e7c0b58435139e 0x11e423e87910012) (w 0x1b1c1ae8215024a 0x543c6868d0e02 0xa9c2c9879d026e 0x181414a4015840a))) (q (q (w 0x4de50785b4824b 0x620b5c3830889 0x5a00cca4d02ea 0x255a00cc01902ea) (w 0x934154818f8202 0xaa43278956832f 0x1eda0cbc1970eb6 0x129c03c42058a36)) (q (w 0x1c640ee87da80f3 0x1322126c51b0a62 0x11f40a1428784e2 0xbde28d87da8287) (w 0x160a191c47d11d9 0x139c14d4343825e 0x44c1a1839e868b 0x16dc4788a6f05f2)))) (q (q (q (w 0x153c08c80fd0a36 0x22ea1a1c59b0d86 0xd0c10280f309ce 0x1b0c2a7811901fa) (w 0x3cc22643478b36 0x1b0c07e8343040a 0xba42d14205868e 0x46444385b68687)) (q (w 0x166c10286c30a9e 0x93217bc2f7040b 0x240417b803710d2 0xc2c2db424d840a) (w 0xd2e2ce8430868f 0xd2406280e3021d 0x104c22c867f0756 0x932034c04b00d2))) (q (q (w 0x24040428137068e 0x452071c2f7040a 0x1554008847d0d7e 0x2408985c50aae) (w 0x1b0c2cd80e30232 0xa142df40e394de 0x46612a8a3c822b 0x8163f7881f0fd1)) (q (w 0x93624d849f0bf1 0xa1608189a50be9 0x2e217bc4f110e9 0x21c22440b9818e) (w 0x7600e88f6818f 0xb4c18c83170021 0xd8e23e883886c3 0xd9e0e98a57052d))))) (q (q (q (q (w 0x18342ec833f0469 0x101a1b6c5df0bda 0xdc62f685d9067e 0x11921b9c4c10cf9) (w 0xde61ba83ef07e6 0xa621bec235086d 0x62c38243859242 0xe1e4cd871c8317)) (q (w 0x2744d043958a8e 0x38c2cf409d8136 0xe662c88724872f 0x1bf423e830702b9) (w 0xb6c13f82b1072e 0xe6415486451322 0x12f44ef415d872a 0x26408280e3072e))) (q (q (w 0x1cc1ca826b012e 0x1dc02a807500a2 0x57437882ad00a6 0x174c38641058732) (w 0x41405d826b1432 0x1441ca85910e4a 0x154039807500ee 0x163c390410580a6)) (q (w 0x257a082c6f9020a 0x1c8408281a30552 0x3344dc41058202 0xa5414d82b102bb) (w 0x6ec37e833905f2 0x25c04c81e30366 0x154082842b0136 0x1d4029807700a2)))) (q (q (q (w 0x1c8415486f900e6 0x2741cc41058202 0x41437a80690e3a 0x27427a8386813b) (w 0x1be40c581050dea 0xaac378409d853a 0xa8c37e409d813a 0x10aa04ec711013a)) (q (w 0x41437a81cd126e 0x14c03b805100aa 0x572028c07300ea 0x26414a829b056a) (w 0x14408286f5012e 0x26c04c833905f2 0x22443944051813a 0x26419c82f9060e))) (q (q (w 0x14437e809d0136 0x155c2aa811480a3 0x1441c340538b8a 0x163c37c40518e22) (w 0x21ca028c0510e42 0x12ec01b40558906 0xd621d8034806f 0x1ce1bf84550889)) (q (w 0xe440189690d95 0x1b3c01b86d90066 0x1f1a019c6d5006a 0x3dc14a403588fa) (w 0xcc13c40378532 0x1d4c4d987568073 0x1de02887fe80eb 0x17a204bc0510ad5))))))) (q (q (q (q (q (q (w 0x1442f5409980a2 0x27602885ec8137 0x17c202fc05100bd 0x1442ef40f780a2) (w 0xcc028807e820b 0xcc02885ee80ff 0xcc02885e0822b 0x14401985f482bb)) (q (w 0xcc02885f88317 0xcc02887fa83c7 0x9e601985d084d7 0x175214cc0330bb1) (w 0xcc2ee43878066 0x144019893c872b 0xe6e01985d68733 0x25921cfc03312a5))) (q (q (w 0x1444da43a78066 0xece02885728753 0x26fa1d1c0510745 0xe921e8c0510066) (w 0x14400f43a58066 0xcc2ca401f8066 0x98e028826287a7 0xf56028803308ad)) (q (w 0x47e0198051023d 0xf6601980510815 0xf9e02880330951 0x2a125c0510495) (w 0x144040400b8066 0x14433540818066 0x37e02880de87ef 0x3e0288033001d)))) (q (q (q (w 0x27620a7c051029d 0x14447143f98066 0x14447e44058066 0xcc02889ca8817) (w 0x1440198164881b 0x29602880a482cb 0x77e019805103bd 0x95a068c05101a1)) (q (w 0x10212bc03300a2 0x772020c03300a2 0xa120eec0510066 0x50a142c03300a2) (w 0x144126414380a2 0x1441b6424d8066 0xcc1b8436d8066 0x62c04c403380a2))) (q (q (w 0xdc613c809880a3 0x110a207c29903c5 0x212c3f143bd877a 0x107618c86de8837) (w 0x42212c2ef00c1 0x8ec36d441d883a 0x41db423b8ae2 0x87c1e684630136)) (q (w 0x228c2d0859f028e 0x574328826b03ce 0x16d411d85b702da 0x437385b48003) (w 0x36606c82788003 0x4a0f3c18b133d 0x18dc13540138642 0xc6c49a8848843f))))) (q (q (q (q (w 0xc8615b895c8477 0x3860c380e10219 0xe92086c5890779 0x13d403443b78136) (w 0xef62da87cc80d3 0x1f341de86a107cd 0xef41a387cc877b 0x7c411981f2877b)) (q (w 0x5c40ba811083e3 0x7ce07b863082e3 0x62119c2a30f09 0x17c32c43cd829a) (w 0x71c10344298806 0xd7c23d88b48857 0xebc0fc8370885b 0x14042818275076a))) (q (q (w 0x4e409041f98b16 0x8c21b40a98152 0x39c0884121804e 0x1bc0774111830e) (w 0x29e053828a80df 0x1da077c2850131 0x223c4124077884e 0x23bc0634139853e)) (q (w 0x31e1bf84eb115a 0x22e213ac2ad12b1 0x792145c3330b3a 0x392010c021004a) (w 0xba452840e58a56 0x90c13a840283cb 0x19541d283ed04eb 0x9d613a818a855b)))) (q (q (q (w 0x1e8c3d8844f0965 0x9d41f58401130a 0x57c0c282ad08fa 0x183c32a833b02fa) (w 0x26404d83ff0b3a 0x11e412e89431172 0x394010859b016e 0xa2c154826103ca)) (q (w 0xa3a010c2a904c2 0x31a072c2a90376 0x57c19d40c7889e 0x13c19a415f8666) (w 0x243ae404f860a 0x9dc0fc417d8e9e 0x1fc32041858b16 0x25bc28e805083cb))) (q (q (w 0x10d40a280c280a3 0x1f8c00487c28187 0x1f2401085a283f3 0x7e212ec2e10202) (w 0xa5424a81b31096 0x9d62d9831b055e 0xa2e24289e511a9 0x1a841a9896f0315)) (q (w 0x2643b382750f9a 0x15434b874f0216 0x27743c8828b00fa 0x214a03ec5250f62) (w 0x4043e4807d0042 0x42e010840a80fb 0x8a421881450982 0x20c2d0835d10f2)))))) (q (q (q (q (q (w 0x4043e482e30d2e 0xf4c2c540838a4a 0xd2a13ac357099e 0x13442d0428b89a2) (w 0x33c2a387c2851f 0x162c0ca80ab04f2 0x146c26684350226 0x19242cd8417051e)) (q (w 0x168411586970132 0x17141de40cf8f8e 0x1f0c428836f0962 0x1e8c22784130a8e) (w 0x30c13c87b10b2e 0x11e435280ab019e 0x10c414584350b16 0x13343e3840b073e))) (q (q (w 0x264268859b0226 0x414301809b0caa 0x2212067c6970456 0xf3416941138b86) (w 0x9cc20684d28517 0x149434b8587032a 0x9c4144428f8452 0x51c14742ad82de)) (q (w 0x161c42985a109aa 0x2884144428f8a4a 0x42c41286910386 0xa3c4f0809b0c3a) (w 0xb9c1518853028e 0x4043e485250b42 0x42e42984830d2e 0x1f3444d85590f89)))) (q (q (q (w 0x9c415689db0656 0x4043e482a302de 0x14943e185710216 0x70e182826a82df) (w 0x42e0b788c50215 0x7720b7c0530f99 0x256a144c4bb026e 0x53a041c5250106)) (q (w 0x26a0a7c30f0316 0x38c43c428f8a5e 0xcae2c88766860b 0xb621a5c5910f95) (w 0xdfe1b0836f879a 0x1e441cfc0e313b9 0xf36085877c874b 0x5bc25888cb0f21))) (q (q (w 0x104c3e685c5089e 0x264056862287d7 0x89411082c7009e 0x1e4417082fb04de) (w 0x1f2c042816f13ea 0x1f2415186970b22 0x1f1c3b388670202 0x2b619587ca809f)) (q (w 0x209c43c8191019d 0x16cc09b83bc819f 0x1ec405687c707d6 0x33c425416f8976) (w 0x21425d816f0f46 0xc12067c0ad13ea 0x31c3d180ad0a8e 0x1f1c3d880cf0f86))))) (q (q (q (q (w 0x1f120b7c04f0efa 0x1f0c0b784bd0a8e 0xe92067c7c7019e 0x2b42e280530462) (w 0x13e3e3804f0efa 0x25bc0b7c3d90b6d 0x13c3e681db0443 0x1a5c067841700aa)) (q (w 0x1f41e6404f815a 0x13a03ec0ad009e 0x16443e580838106 0x2b603e88030f46) (w 0x1e443e682af0525 0x42c42d89b30efa 0x2b43e1804f0f96 0xedc4a140ad8b22))) (q (q (w 0x2142db85b50d42 0xbd2067c8a10786 0x24ac460831b122e 0x1a5c06787cd04ce) (w 0x1f1412e879100fa 0x13c3a7802110f6 0x1e8a067c1010f92 0x1f2c06788030106)) (q (w 0x1f6056807d0b22 0x1f43be810b009d 0x13e3e087670696 0xb2a00bc14d002d) (w 0x454331407d90e2 0x138c26283748107 0x180406140ad89be 0x275a061c09d081a)))) (q (q (q (w 0x3ac18f40cf8b0a 0x29a085c03f0026 0x1c44540a78156 0xd820a6c1c10332) (w 0xd9428881d907f6 0xed41d78370844b 0x8e611c87f48463 0x107212ec2a70f35)) (q (w 0x2462046c08f011a 0x272047c19f06de 0x674117429387a6 0x8be004804e833b) (w 0x1032153c1010fa9 0xbd621884330182 0xeac0a983e3092d 0x104c22c84b90962))) (q (q (w 0x54e02584f50012 0xa6a17dc2ab0e89 0x5c16c4305926e 0x27c43f0401785a6) (w 0xa6c0d985f30ac6 0x1ac00c42d98636 0xc9200cc6df042e 0x1f82010c0350042)) (q (w 0xabc3b4406b860a 0x85e029831b052e 0x6636f80190515 0xa6a145c35109a5) (w 0x1f6a129c31b04a6 0x26ec42581f70a06 0x91416c8a0705b6 0x6cc0ea821713f2)))))))) (q (q (q (q (q (q (q (w 0x94c480831b0536 0x9140298a3e83ab 0x240ea819f002e 0x5e18d829b0366) (w 0x167c01a88b90649 0x73400489f90e4e 0x153c00b831b0536 0x2dc1c84017802e)) (q (w 0xdfa01ac00900a6 0x5c18d8091049e 0x842cf40918012 0x1fb43d588d88043) (w 0x173c227828d0042 0x240444283fd088a 0x8ec0ba88d10022 0xac4157827b1092))) (q (q (w 0x23c15c803513f2 0xc6c00b80910032 0x4042c981010012 0x1cc405f8786802f) (w 0x130420240198202 0x225c3c44021897e 0x31448d40358fc2 0x11a40b380b0811f)) (q (w 0x22d4349409188ca 0x6b40e240b1804e 0x2fe08084fa816f 0x1dc20b3c1010fbd) (w 0x4043dd41758202 0x71608087f2833f 0x1fb20eac1010b25 0x4043c341f78202)))) (q (q (q (w 0x8ee08087e6842f 0x1d62122c1010d55 0x4042e5424f8202 0x9ee08082ba84a7) (w 0xf82148c1010521 0x4044c1429b8202 0xe08080028573 0x1eaa15dc10108d9)) (q (w 0x4041df42d98202 0x56e0cc815a8203 0x666075891f1199 0xeac1a880e302d1) (w 0xc025841308b2 0x6643b287691382 0x1cbc3b586ef0202 0xe3b687730556))) (q (q (w 0x63b7864b0001 0x26a40a9c5c502a5 0x1dd43b6885f0ec6 0x2964155872f11e2) (w 0x13c4788775002e 0x1dcc3b586ef0202 0x43ba41998eca 0x1dcc3b580090006)) (q (w 0x1da41aa81990eda 0x6155872f0202 0xbdc0f8826d0929 0x11dc0274003839a) (w 0xc0e5813a8013 0x13a09dc4f1106a 0x11bc027419988e6 0x12c27880028397))))) (q (q (q (q (w 0x444025813a8007 0x8ea09dc04b08b2 0x8cc0fb41f18e7a 0x9b627a87f88467) (w 0x1032012c0250815 0xac403442f7804e 0x15e02b80d080d3 0xdb2002c47d0009)) (q (w 0x161c01040238046 0x3461e0804e8043 0x13a182c3c7009d 0x1224027431f878a) (w 0xcae245804e864b 0x13a1a5c48d009d 0x4ac027412f825e 0x4c6098804e8257))) (q (q (w 0x41a027c471009d 0x161c08641078832 0x2462c48090821b 0x8202bc05900ad) (w 0x94401f40218b0a 0xe4c00842518566 0x279c18a83e686cb 0x13ac092431587da)) (q (w 0x1a1c20c818486db 0x616261822f0ec2 0x226a1b7c4c306d5 0xdc63b6877314b2) (w 0x5fc0b0823108d5 0x86c0fe858904ee 0xb241638333066a 0x142a0b0c2ff023a)))) (q (q (q (w 0xdcc13b82c10462 0xe743b58687127e 0xb7c16e822f0eda 0x1a1c0b084190ec2) (w 0x5863b0822f0eda 0x170c397894f1385 0x5fe08087690556 0xe240ba837102c2)) (q (w 0x4089876882c3 0x2252089c1750202 0x16042b788cd0716 0x7f63b6876b0ede) (w 0x7f410dc0530ed1 0xb060fd86fe8463 0x242c49f808b00ed 0x1a1c0fd875f0dfe))) (q (q (w 0x7f43b0822f0ed6 0x5843b5876d06de 0xdc40bf823106e2 0x1de1c481750462) (w 0x13740a289131301 0x253c0258129030a 0x1cbc3b7858108b2 0xaac08985c303f6)) (q (w 0x1da408080010dde 0x1db40ba876b073a 0x2ca000c0770ec6 0x109c13980a701ae) (w 0x7040ff811d05fe 0x186c312818b04f2 0x22e40d483b50c26 0x15c203881f01e2)))))) (q (q (q (q (q (w 0x212c26a8191057e 0xe74343876f0b02 0xb0203bc76d0ed6 0x86c3b0408b857a) (w 0x8bc49f80770116 0x10643b580010eda 0x86c1b8408b845e 0x8bc00080770116)) (q (w 0x1de23e88528003 0x1dbc3b9808b845e 0x16fa000c0010a92 0x1da400085c3022e) (w 0x15642be876c8003 0x156400040a78002 0x110421080d88167 0x184c30b818b049a))) (q (q (w 0x14640d440d7883e 0x7a44f0819501ae 0x160444a88ab1276 0x15b434380b30eda) (w 0x29e053822f083e 0x15b4000880304c9 0x29c3b487650eda 0x153c00040a78166)) (q (w 0x27e2000c0a70ede 0x42c885590a9e 0x44079806a814f 0x22443eb406b8026) (w 0x38c0fd85550026 0x157c03540b38a92 0x1ae05380b313f2 0x6cc292884b0fb9)))) (q (q (q (w 0x16444fc82671256 0x29c000859100d6 0x15844fc406b8166 0x2cc000806b0b22) (w 0x2ce2c887d680d7 0x2ca06cc2ab0e71 0x27a408c40b381c6 0xa52078c8f7108e)) (q (w 0xd04466410184f6 0x18dc25e88191116 0x1840ce411384d6 0xeb40e5411785ae) (w 0x111c22d807c8233 0xf7c1c6407d929a 0x63a08ec009009e 0x1c2094c1750b22))) (q (q (w 0x10c20b0c3250696 0x19f4005417585b2 0x155400985be82ff 0x4c402740138b8a) (w 0x74c41882968263 0x63e19581ca830b 0x72a0cec0d10395 0x7ee0b081d3863e)) (q (w 0x1c40fec12b009d 0x1304114802483ff 0x144210dc4d309b2 0xc0c0e1423181a2) (w 0x9960c180808387 0x1dfa031c16d00c5 0xda14ac2a70546 0xaa43ae4037838e))))) (q (q (q (q (w 0xa5e1558734838f 0x1e3a160c1690fc5 0x203c3ec42c991d6 0xcd40c0826485b3) (w 0x65401241818666 0x5ee18c817a84cb 0x822001c2b50005 0x3440cc82b5825e)) (q (w 0xc0e121841a85ff 0x17fa041c0830959 0x16443b742fd85fa 0x32e06581ca8667) (w 0x6821a0c4031285 0x26742da41a188fe 0x4c409581b88697 0x344182889d00e2))) (q (q (w 0x15da095c32b031e 0x25520c7c4030102 0x2940c7436f8832 0xdd6097804e86e3) (w 0x15742ad837f8022 0x15d21c6c32b0717 0xfe404085290852 0xe4e05283f88723)) (q (w 0x62c04080a50ae1 0xdbc2da81450942 0xd7409584191052 0x7ac00840819166) (w 0x16440408762874b 0x5417c830b0612 0x16dc1808333069e 0x16dc11c408182a2)))) (q (q (q (w 0x4412a82d2869f 0x74c178820b025e 0x4ae195812b009e 0x79a12ac65306e1) (w 0xd4c12d89e703d2 0xe2420b85710ade 0x96e3ba87650ede 0x96a125c8f10495)) (q (w 0x96e2c880810b02 0x36c20186470cad 0xbc62be824e81b7 0x225442b835f03cd) (w 0x16dc350830b0ade 0x16441c4876f0eda 0x79e2c885810102 0x15bc26e813501b5))) (q (q (w 0x27dc1af88030fc6 0x1fac3f88515097a 0xe2412d843b03ce 0xc39940db8102) (w 0x103a0f3c2cf11d6 0x97c0d4425b86ae 0x702167c57711a6 0x212c3b543718336)) (q (w 0x250c265858b06e2 0x16c0a284030ade 0x62c31086530726 0x16dc350830700fe) (w 0xe341a9841712de 0x2041c4883b11e2 0x164419980db0eca 0x2941af8168871b))))))) (q (q (q (q (q (w 0xeb6135818b0136 0x136426984c1059d 0x2940c7835f062a 0x79a0c7c18b0ca6) (w 0x1d2c024832d124a 0x16c20189430aea 0x62c2f186530726 0x1e6434684a50612)) (q (w 0x23ac1a985b50b6e 0xd02024c2c90712 0x63c02dc37100b6 0x188432984df0b16) (w 0x1fc0c584bb0c2a 0x105c3ca830704d6 0x16d42db86a112de 0xe2441d88eb06a6))) (q (q (w 0x2040248a4f0592 0x7340924049871a 0x1240a8412589e2 0xeb402e82548093) (w 0x149c1fc405d8316 0x34c19a418f8722 0x200c02440d38672 0x16c2c541e78102)) (q (w 0x212c20c805b80ba 0x16dc1838a690976 0x62c32981e30c3e 0x210435089a50206) (w 0x12ec02d884a8593 0xe242c884190ed6 0x62c32981e30c3e 0x210435089a50206)))) (q (q (q (w 0xe240f382c90502 0x36c09580810666 0x200c076405b82a2 0x204024844f11d6) (w 0xec43f1405b80b6 0x124227805b1006 0xae41a740498102 0x2064f3842880b7)) (q (w 0x1dd42c882a10b6d 0xcac1ba40db8b22 0x4ae4a2804e81db 0x12c425b8a33009d) (w 0xcac17f823683cf 0x14fa150c5350b8e 0x3f20fec32b03fa 0x17f407e40ed81da))) (q (q (w 0x23c43b242c9839a 0x3b62c880ed062b 0xd5413d85510309 0x16dc17c80ed0592) (w 0x23ac00a40ed8b22 0x12406d80ed030b 0x1d9442e876281db 0x104448081e70ed6)) (q (w 0x2fe05f806e83cf 0x7f42d881e71139 0x1242c880ed0b8e 0x8da0f3c1850656) (w 0x61419585c703fa 0xd544a284b70822 0x171c19581e7009e 0xc520f3c0db0092))))) (q (q (w 0xe1a0fec1e70b22 0xda41d1819b0156 0x1a842da85b712c2 0x1dac3b184dd1096) (w 0x1064480858b1202 0x5543b542379082 0x79c0768901046e 0x3b60a8859103fa)) (q (w 0x47c23f824d1345 0x47e1ab82f70532 0x556024854701d9 0x162c0f3c3711095) (w 0x10640eb8281073a 0x40c4d281e30c3e 0x1fd8d42 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089140),(1,8855477597407708258457),(2,449219582158053862214076055295554146762773),(4,13557252186),(5,14352008278397356883972),(6,968378385838825631),(7,37783396483986388001677316),(8,13825851550),(9,140203907621047),(10,1523770),(11,1148556459149582519),(12,12215058489),(14,1148544910854889641),(15,2804202359321729925138),(16,2008173975300007883874990888812548),(17,125239032658703183214094897747641415933970),(18,2804103279580172009500),(20,3210102794783312519188),(21,58830784684073),(22,69825095983126),(23,47834259382294),(24,574469165407708167345565540503),(25,2292177227353182250822071226613764),(26,9298194941127789527099),(27,7896035226495780937880),(28,19949416089176351397003268),(29,13423149193),(30,8892344063958369771673),(31,968378385771700377),(32,4686036003504754360324),(33,7248633929),(35,145140366901257),(36,139654957236449),(38,11275534473),(39,14765211738),(40,314474552120290205585677451268),(41,140203907621051),(42,8389279821),(43,62129319551015),(45,17047142520),(46,279805581596367378791092420612),(47,1842014031989407748),(48,103366643802266),(49,47834259251231),(50,72846304040963891955007624),(51,104465886920727),(52,72846082571938719637774489),(53,140202162446445),(54,9372081028507381710934),(55,77380144848956865694507176),(56,13691617436),(57,127008023060633),(58,8855473075662380572712),(59,8389533787),(60,69824827506719),(61,6577340493),(62,972895730502221977),(63,222656339492894),(64,26297125300478481803739140),(65,4649007395823642066974),(66,1024029),(67,968380584794800279),(68,15772475550),(69,17113784433),(70,8633918500242575319194),(71,4077244706686494667585091468992662),(72,85232664893609171287957532),(73,54832805004209218390840193327301165123),(74,68723637944349),(75,255039224581425708654999519236),(76,1747438439814627332),(77,1769956437951479812),(78,1783467236833591300),(79,1080990366621302896),(80,126457461932231),(81,6912663593),(82,1747458785141817348),(83,17114652781),(84,1270046982769172501),(86,12027741054104481890342),(88,14362050565),(89,128657894318189),(90,106663500767381),(91,815247751231381667),(92,7158151941202839290006),(95,633898146602645636570148307112),(97,203045137656841659306320478212),(98,873797844385079445),(99,8892371098751414640823),(100,8301940156211544694937),(101,120953863233626),(103,6644080660),(104,129206375243866),(105,91882494640638294527115296),(107,725460369293713861437246685188),(108,123155503849529),(109,17047724214),(110,50033617985567),(111,23576045938027306682605586),(112,557138306830746684840423358600),(113,15704498285),(114,4464575970687882436630),(118,139654957187297),(119,38386752422484754835931140),(120,9371986423225238593705),(122,7315578957),(123,1823999633479925764),(124,138551887888453),(126,16175128734),(128,7010587005708760563864),(129,8523571231),(130,1805985234970443780),(131,138551887618068),(132,117658147291287),(133,9408807862024956977305),(134,463918595073040435),(136,68010047175525681025196168),(137,32342566109337365095202846),(138,220457316237342),(139,1053945679448416410),(140,14764687435),(142,128655880831066),(143,15121733209876677868296833331605159940),(144,6174687237),(145,139650460467263),(146,1040442027190706345),(147,1144017671995965610),(148,15704457325),(149,120957084827738),(150,138550948388988),(151,102815008776282),(152,990898583200088154),(153,14362329171),(154,62129655570511),(155,69825901379663),(156,56629010038829),(157,69823768022902696591040665),(158,47832917016605),(159,34088618950685),(161,68725583839236),(162,5503483933),(164,414364153013288985),(165,12175328522440708546626),(166,54836618119500043758803862700190662695),(167,38388006967732546490843140),(168,17047724158),(169,77078319244936978246213785),(170,139654957162721),(171,126456320483430),(173,144294678647088453969743795057736569544722),(174,224855362748446),(175,32989107322911),(176,123709890592858),(177,1144016568390230124),(178,449193827980232606682378444897349695553554),(179,15436021862),(180,7248601156),(181,127008090284239),(183,4686035987561701539844),(184,7969822189595540005000),(186,109959216595026),(189,6899906530270782898326),(190,92367433187368),(191,14352008287193919873028),(192,279798025736162782765964795908),(194,1523839),(197,213860246470686),(198,1085494518219350169),(199,34155364488902455014424580),(203,1135035760232996921),(204,120959836307546),(206,129207381893210),(207,14362280022),(208,50033282228249),(212,1315075283132653602),(213,1144014369366941753),(218,69822679687203),(219,8892389092256921264297),(220,1058449279075770522),(222,140201558532283),(223,6912958514),(224,10846928735012546469922),(225,215509514051639),(226,16912449656),(227,1144006672785547321),(229,14765604954),(231,8523323606392395554974),(233,129207381909594),(234,2064564),(236,9371792768990950310058),(237,1024045),(238,314474552710730131132458958852),(239,2292167328971614389409785911066628),(241,217708537167902),(242,38084041293694983679098910),(243,10847149415793072390184),(244,508966137359908943),(245,1058448729051619482),(246,60755311630180695435149465),(247,752701397239825061232456826909),(248,128653061865529),(249,1373639670742876164),(250,72846340749793457857699976),(251,16107110512),(252,126452293746778),(253,1058469621383135322),(254,69519986946913005424402523),(255,990904080758308954),(256,1058449279075852442),(258,1135039063197188138),(259,1058448727910678691),(260,16175161502),(263,8892371076209278623913),(266,8389238857),(267,12214796342),(268,1085495618402222296),(269,3984839030880432619548),(270,8389410861),(271,181974409265182),(272,4686035992509503864836),(274,9372008968161745920170),(275,1085494516138827945),(279,2089050),(280,1062978718434410586),(281,131953610063929),(282,698225990808482368784529850389),(284,17046683768),(285,15704457322),(286,65289669010055924976246882),(287,1342104577746755623),(290,983045),(292,56630352330787),(293,314474250110380895990746152964),(295,11275272232),(296,968374537346736281),(297,141304291885296),(298,960675625517893595250708152324),(299,2576101250941131395784070798860322),(301,23576599340351717395021828),(302,12483231802),(305,37479504587904174327562244),(306,2804134806976788209692),(307,17114685598),(308,58830785044530),(309,215509513912350),(310,8892235967670164725913),(314,14647084127631670812676),(316,1751936541212688388),(321,9372081028507381202968),(322,213863535173678),(323,58829375463459),(324,38388006922677856573292548),(325,13221331042),(326,1135039063197810812),(327,14499703851815465615364),(328,17047175288),(329,22972025790621703985135620),(330,15033876537),(331,900803496478572601),(332,1787965338231652356),(333,1144052859925217400),(335,59927544922157),(336,9335137998014946697306),(338,87044946660746409988554776),(339,1835128),(342,486422848375021603),(345,968374537346662553),(346,1085496715363180634),(348,139650191523903),(349,927846539149631608),(351,62129655570479),(352,1144040757645901892),(353,1144046258962292848),(357,968380583385440407),(358,139654084345968),(359,10773407505183267921954),(360,1135039063197188132),(364,17047486646),(369,8389492819),(373,113262516822174),(375,112162871140533),(376,92367030722667),(377,1013428127551529110),(378,27808319315341636364550148),(379,310772565826306066),(381,1143997876692525113),(382,508939747201581103),(383,8892389110400473849946),(385,1144040757645533231),(386,129206240960602),(390,139654889177150),(391,8523309103),(392,1144052856032034879),(393,8523276335),(398,1013430876934635553),(399,129206509461594),(400,6936791018366443921556),(401,8389353545),(402,123709890863194),(408,12483264570),(411,69825095983166),(414,131953878605915),(417,8389361693),(418,1040440928081731734),(419,1040415),(421,8523472969),(425,8523538463),(426,123709488029849),(428,37783101313549465609904132),(429,16980426854),(432,927844889882189994),(433,8389353531),(434,1013428127148654750),(435,8523323608043005337753),(437,56631426146377),(438,8892371085555194585254),(439,745549),(440,10846928737761728200743),(441,5503410211),(442,120958829715546),(443,12027736546106405347394),(444,807164714265613851773148651586),(446,698225990808482368785201184796),(447,990905180269953114),(450,8671010147324763881630),(451,1769950939722170372),(453,1058472920790556762),(455,128657894359165),(458,1823994135250616324),(459,15704498268),(460,314460346836157933512206548996),(461,216060678782980),(463,15704498235),(465,1765463285496799278),(466,8670897558983346995354),(467,216059605172228),(468,235231579674516340720154148868),(470,279805581596250284101269159940),(473,255041944849009797557095907332),(477,6577430605),(481,8389533773),(485,1486240109874995269),(488,14351918200906983030806),(489,1787965339641208836),(490,34156139252155750778388508),(492,38388006810105460289798148),(494,8389091357),(499,3505286745255513014302),(507,307042983687591149205452980228),(513,1513254010252525640),(515,7584178250),(522,131955422748872),(529,51682885148691),(530,918837140468916378),(533,8670811988390464225443),(534,6107619405),(576,68725584134173),(584,76170813101875824142565458),(585,139103322218668),(628,1044962120767660190),(631,131953878605916),(636,9372081028507381481530),(643,6912925763),(644,6044425489279064998303697939562530),(652,7584178221),(654,8389320781),(668,139651399532613),(669,1144052859925217504),(673,131956429242493),(722,17047486523),(726,17047486650),(727,139653413290086),(736,138553901154374),(754,118761685704863),(755,3252489),(765,14646976032994008252434),(772,3219739),(779,3252517),(783,3252519),(787,3219755),(789,15034138707),(791,128658296160306),(793,14499402080404331839506),(795,3219787),(796,3219805),(803,3252551),(804,3187019),(814,1486237360290619461),(818,884741),(822,7896062248093947863195),(824,10773384958046126833704),(825,4612172451722599923716),(832,1144046255204180077),(834,69825095778335),(836,1062978718233223331),(837,8523096095),(839,842274297670394025),(840,8389533737),(845,9372081028507381448758),(846,8389492827),(848,1040431),(852,8389484580),(858,963862687354896441),(864,963877533245440151),(870,1080966173539803194),(872,1144042956669296708),(875,8523595835),(877,7181492262),(885,279255616248537126),(905,13355540583),(906,9298122893429356421158),(907,70126220762172394527023240),(911,131957100642472),(915,1135039058768003180),(918,92369178271801),(932,100066833408057),(1025,127008694264009),(1026,8523309111),(1033,8389353501),(1036,7181254698),(1038,8389484618),(1040,1342104578082299938),(1041,6577414194),(1042,7248601124),(1045,56630956449871),(1046,56631426211919),(1047,6912770084),(1051,127008023011478),(1052,8389361723),(1053,712709),(1054,68727060881444),(1056,1884165),(1058,1144046254264148023),(1059,1040432131384615062),(1061,843814),(1062,6912786470),(1064,843846),(1067,8523489359),(1069,8389533755),(1071,58830785011785),(1072,8523595831),(1073,101167351906343),(1074,1753093),(1075,1040439),(1083,1663173),(1084,7248560201),(1086,1835132),(1095,34088618926117),(1100,1085496716638314654),(1101,8389484604),(1102,139101912670395),(1103,876621),(1104,8389533741),(1111,6577381426),(1112,6174728212),(1113,1139539911093215405),(1114,6174728260),(1115,6174687305),(1116,7584186409),(1118,6308945942),(1119,1053952272356966436),(1126,7181492294),(1131,1135024762163789844),(1134,1144046262452551806),(1136,463918595878494230),(1140,6912925769),(1141,1040443),(1144,8523571287),(1147,1040435979809628329),(1148,1564799),(1152,15705358435),(1154,8389533776),(1159,1053944575775555645),(1166,9298122893429356421191),(1170,30788271939592),(1171,69825095983174),(1176,131956428742765),(1180,104465954168855),(1181,7181320242),(1183,58830784970802),(1185,7583957033),(1186,10805797016),(1187,968378385838825625),(1188,544997681480040489),(1192,69825297080351),(1206,8892389113149924122807),(1207,8523538511),(1208,3505160630171020443679),(1209,1144019320927740062),(1210,1135039063197188164),(1213,8389091373),(1214,68726389317673),(1215,5839044630),(1219,6174761028),(1221,6912548899),(1222,118210990366873),(1227,855784546662342809),(1233,51683221266458),(1234,8523571279),(1240,117660227100730),(1243,131955757547603),(1254,69825095983159),(1255,7248355348),(1257,6912663599),(1258,68725651423282),(1262,8389492795),(1264,7584186415),(1266,5838970909),(1268,139651869827258),(1276,138554573144173),(1277,8389451853),(1278,69823149367319),(1282,391843957598208031),(1283,131957099831356),(1284,1148547110146531482),(1291,6577119251),(1292,8389353492),(1293,8389353532),(1295,6174687299),(1303,8389410893),(1304,873803341943267476),(1307,138552827412563),(1308,8389320733),(1318,106663500800151),(1327,126456052047974),(1331,1058450378587398298),(1336,128657893859388),(1338,138554169589859),(1340,2072800),(1353,6912598057),(1355,79791760677940109869613080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2b422c81b30201 0x2fc10c838911e2 0x16c444e81fd00de 0x16dc17c88b30926) (w 0x78c32385350b8e 0xd6c3508103134a 0x592037c2a10b22 0x2b60168337015e)) (q (w 0x3b40aa806f0309 0x792024c04901b6 0x542031c0630606 0x16da024ca790092) (w 0xc241d6406f8572 0x69c26a40bf8616 0x10cc05489a281b7 0x12f428f80da8153))) (q (q (w 0x2a620c80a881b7 0x3b62c48a1f07a5 0x40601283f71049 0x5463298403059d) (w 0x78a0aaca1705ed 0x57c12a416584ea 0xbdc13c825f05ba 0x250c012415f86ae)) (q (w 0x5a426b85290102 0x20d3c4bb02be 0x134a000c0490b22 0x74c1bf40498736) (w 0x1064b7804083cb 0x4c60e583050261 0x1420eac00103a9 0x8ac13241fd80f2)))) (q (q (q (w 0x12ca10cc4d702d2 0x4ae22784130256 0x50a115c2b5009d 0xeca058c47d0162) (w 0x233436d85b70486 0x9ac42b8904846f 0x93635082848487 0x87a12fc54701c5)) (q (w 0x9041f883cb02da 0x81420385b50b6e 0x42b687e912ea 0x19440498386843f) (w 0xecc0ae826b124e 0x24e2c4827700f2 0x90614288130131 0x27ec0ee83990d09))) (q (q (w 0x9e64bd84bb026e 0x168a13dc2e50901 0x1fc174863103de 0x12ec09b86a10512) (w 0x2540f980d283df 0x8740f7868b0616 0x34e35089fb0976 0x7be18d866d1411)) (q (w 0xa3a0f9c31f0011 0x43ad428f8a62 0xae600084988543 0x1eb2164c0010f79) (w 0x43fb42cf8002 0xbde00087e085bb 0x1d0a181c0010fdd 0x40e243158002))))) (q (q (q (q (w 0xc7e0008788838b 0x94a195c0010fd1 0x435742538002 0xcce00089f8865b) (w 0x124219ac00112e9 0x414d43398002 0x4b6000812c8537 0x1a6a1a0c0010a75)) (q (w 0x4393434f8002 0xb4600082d086b7 0x1c521afc0010b81 0x453a437f8002) (w 0x1b6000806c871b 0x3e21c8c001146d 0x408340f98002 0xc460008310820f))) (q (q (w 0xa0a186c0010619 0x40cb42838002 0x8160008204832f 0x24721c9c00111ad) (w 0x400b43998002 0xa36000828c802f 0x13e201ac0010069 0x40a9439b8002)) (q (w 0xad40e983a48003 0x6c08e415386ea 0xcaa00dc12f011a 0xbdc16782c910be) (w 0x3cc44c8086811b 0x72c0508305089a 0x39c0bd408783a6 0x39e0f58011030e)))) (q (q (q (w 0x167c28084790231 0xf3c304837c81e7 0x466120826b07ae 0xcda006c3190019) (w 0x254208ec2c90622 0x82c0b0417b894e 0x74e34781e4830f 0x7f20a5c14b0009)) (q (w 0x6740ff42419472 0x216c12e419d82c2 0xdf635081fc83ff 0x15b4069439d810a) (w 0xe6c3ca868d0f3e 0x9e613c87d881a7 0xd5c04c82e302fd 0x8742d0816905ca))) (q (q (w 0xb9625d8a2f0976 0x87442089fb02dd 0xe960ab84bb026e 0x1fc41aa812b010d) (w 0x38c292847908fa 0x1acc3cf82e51072 0x21e2d683a50fc6 0x21c096c12d05b9)) (q (w 0xb74402831e810f 0xa22172c0870662 0x25f4072809513fa 0x1e54346877701a6) (w 0x21c17288eb0246 0xb1c0ad86ea81a7 0x285c10e889b058a 0xb841378a1b012a)))))) (q (q (q (q (q (w 0x1f8c3cf878b0976 0x21c172812301a6 0x8dc12d8092810f 0x9dc03c807b061e) (w 0x162c1b984bb105a 0x1e3c4d882408127 0x210410e86a111d6 0x2560ab80870976)) (q (w 0x121404c85070015 0xeec10e813306e6 0x1efc3cf84bb1072 0x21c04a87e30d66) (w 0x12ec1c880928017 0xbdc19882dd0592 0x2e043800b065a 0x12da043c0c5021d))) (q (q (w 0xbcc1754095928a 0x396021878c81a7 0x2c091c69d045d 0x55e005854901c6) (w 0x42c0ea415b90fa 0xc7c13788228217 0x130c198822f0026 0xbdc00585490656)) (q (w 0x50a0abc15b02ae 0xabc01b415b8d4e 0xcf4117403783aa 0x1e6211bc1570016) (w 0x9bc0df424186c6 0xcc4117810b063e 0x42e005823705ee 0x3e401a806b02d1)))) (q (q (q (w 0x6fe117841905ee 0x2c11b83310216 0x51417e811e8217 0x9dc0d3805905be) (w 0x12ec2168373115e 0x8bc1c4882b083e 0xbdc1988303065a 0x47e16481570016)) (q (w 0x218a0d3c2370216 0xbdc01a837f0562 0x75411782c9083e 0x69c16788e1019a) (w 0x8bc08582c9083e 0x8dc17b83310016 0x11fc16f81488217 0x9dc0af411b8236))) (q (q (w 0x1ac2c58169026a 0xd425d836f06e6 0x8bc20c82f7065a 0x2c11783890236) (w 0xc540ab83030662 0x2c0df82370216 0x47c005c2370662 0xe641af4035846e)) (q (w 0x2c11b82f7006a 0x734157836c8017 0x151c005403583aa 0x3f406280e08217) (w 0x12c01e871706f6 0x7542758459056e 0x38c4ee801481c3 0x150a08dc00b0a8e))))) (q (q (q (q (w 0x47e08d800b1006 0x4960ea82af0249 0x52608d88eb0fe1 0x55e08d86cd0a4a) (w 0x52608d81490f31 0x1e3c4d888a106f9 0x167c2d0814713ba 0x55c332814902c6)) (q (w 0x46c19e411f823e 0x47e08f822f0237 0x74417580c51461 0x3160ea803f0566) (w 0x12dc25884531289 0x150c02781cb082a 0x52623c822f04a6 0x1fc20abc0f103a9))) (q (q (w 0xe720afc8eb10b6 0x1e7c3c789b103b6 0x13bc0a4886502be 0x42e085822f023e) (w 0x1e320a4c5250cc9 0x46c085415f8646 0x46e42d815e8217 0x3920afc5390da1)) (q (w 0x38c2d0890f05c2 0x42e085811f01cb 0x4b208fc41703f9 0x153c1ad412d8216) (w 0x29e0ea80a7003a 0x208a0b1c01d03a9 0x9bc1178559071a 0x2c09680a7063e)))) (q (q (q (w 0x1f3a005c10b0662 0x25ec14440a784f2 0x1e4c13d80a68217 0x5dc0508008814f) (w 0xfc0758327089a 0x3640ea898d04a2 0x18ac049403f8016 0x219425d87930f66)) (q (w 0xfe01f87cf0fb2 0x21f401f8841014d 0x28615482a0807f 0x1112053c2ab0e75) (w 0x25b422781f10e26 0x8644b883e681b3 0xc04170808506d6 0x12ec1ae82150dae))) (q (q (w 0xa5c15586a10e66 0x29c21d81d701b2 0x50a06cc00b06aa 0xbec06c88410556) (w 0x366005803f06aa 0x28e4096c3530511 0x1efc47487ae82ef 0xfc03485af030a)) (q (w 0x5da0c2c1d501b2 0x2194399873712f6 0x29c17d800b0556 0x29e00580d9030a) (w 0x1a41aa839910a1 0x29c17b82ab062a 0x29e0ea803f0016 0x9ac4ee8a39051d))))))) (q (q (q (q (q (q (w 0xaa41a986a10e96 0x28441d800b12de 0x1cb40e383550d6a 0xfe005803f014e) (w 0x1dda053c2a3063d 0x36600582a311d6 0x6aa049c4bb0125 0x2c01f80d981b2)) (q (w 0x3ac41b80c4807f 0xd9a062c94713d2 0x5de14e855111f2 0x71a0c2c54701c9) (w 0xfc113872d02ee 0x7520bbc00b053a 0x5dc14a40b98172 0x61405341a78016))) (q (q (w 0x69c3a4801901c2 0xfe0058177007e 0x5ec0a7810b0fb9 0x92085c84112de) (w 0x12ec02a821d06e6 0x42c3f187f1107a 0x42a0bbc4171472 0x24c17b410b87ba)) (q (w 0xe6a049c4170216 0xb72085c03f0b4a 0x1b441d809302ee 0xfc1cd810b06aa) (w 0x2c06c815703ae 0x36615582828127 0x24c00c803f01e2 0x1d2049c1d50016)))) (q (q (q (w 0x1d5a03ac0a10552 0x53c00a40f18552 0x20ec20b896f00f2 0x71c07880a10d6a) (w 0x314005803f0126 0x1cb401f829d00ea 0x2c0498749038e 0xfe071869c802b)) (q (w 0x1d621880270285 0x542a480b30245 0x21f2049c87d03aa 0x56a049c0930a86) (w 0x407d822f00ee 0x8f2059c0150126 0x440a2840906a2 0xccc29485610186))) (q (q (w 0x162c13b822f06de 0x5fc0a840c58976 0x209415f835701ae 0xdcc41680c502d2) (w 0xb2417b84bb06de 0x2cc19683310606 0x12c00084590222 0x2c14e8389003a)) (q (w 0x8bc1aa841901f6 0x760ea8093002a 0x4e04980130029 0x54117811b02b5) (w 0x23a40b182f68167 0x4c05982cf0592 0x540498355003a 0xe3c053401381f6))))) (q (q (q (q (w 0x542a480010016 0x1dc11940018026 0x29c00a822f0002 0x392000c00b0026) (w 0x405380150a92 0x4059800b0026 0x3ec0058013014e 0x65c09180a08003)) (q (w 0x2c00080150a92 0x2c00080a1067a 0x50a000c015045e 0x48c00a40139076) (w 0x542a480e3003b 0x2c155831480ef 0x149400e40018002 0x5411780770482))) (q (q (w 0xda400f40018002 0x12ec417884d142e 0x1a9a005c35d0376 0x11e417f40158292) (w 0xb6c17785a314e2 0x4200ec1d50002 0xad416a831903e6 0x20b40b7401f8002)) (q (w 0x120c3e787b3043a 0x7400f83971202 0xd413687d91082 0xc140474035931a) (w 0xca40b9800902f2 0xadc00e806105aa 0x75400082b5006a 0xbbc29b823080c3)))) (q (q (q (w 0xad403082130372 0x1aa2030c1d50002 0xa8c18382ad004a 0x120c3bf87d103b6) (w 0x1de0718397090a 0x1f6401a81d700c2 0x7ac00e801e806b 0x10aa030c001056a)) (q (w 0x1f42047c1d5035a 0x18407187a50086 0xb5201ac0350087 0x415a801d11f2) (w 0xd43ec8077003b 0x7ec073403583ae 0x1de0ea81b7056a 0x1ea43d38195127d))) (q (q (w 0x87443c82e3004a 0x51c4808a2f09aa 0x24e07185a1072e 0x2ce0ea82b7041d) (w 0x75c03480770126 0x1de0ea8001006a 0xadc02581f50339 0xeaa049c1d509ea)) (q (w 0x12c22c84130516 0x38c070890109ea 0x24e00080350126 0x6640f280d10849) (w 0x7540db82b502c2 0x1de4149858a818b 0xd5c21780cf0452 0x86c17188bf06ba)))))) (q (q (q (q (q (w 0x33e24185a1028e 0x38c0eb8665072e 0x1dc0498001018a 0x1c4c17b4035806a) (w 0x23203bc0e1007a 0x406283550166 0x24e18885b6811b 0x3141958077011a)) (q (w 0x401a82dd10fa 0x1d620c8074806b 0xd4046c47d01f6 0x1d623e807481af) (w 0x2c2070c6b30285 0x21f2072c0fb06aa 0xc4043410b81ae 0x47443b83e50d12))) (q (q (w 0xeac03883490656 0x32401e807703ea 0x1a427a84590826 0xb7401a82b70096) (w 0x754000810b01ae 0xb2424e83388063 0x24c20c83550166 0x35c16e810b0062)) (q (w 0x2a4c0fe4031806a 0xb9c3d987cf082e 0x21044c680850ea2 0xd400d80fc806b) (w 0x6e000806114e2 0xd607e8319132d 0x234018801b05b1 0x1d416c80430fb2)))) (q (q (q (w 0x61c16b401b81f6 0xd601a81d4807b 0x5ba021c25f0b3d 0x1a63da8061826e) (w 0xd4c4bf828906ed 0xe4057806912de 0xd5c04e81950c8e 0xb8c269821d0c5e)) (q (w 0x210400082bd09aa 0x51c24180e31202 0x11e40a980e30b42 0x7a01cc2810002) (w 0xe5c16d82b503d6 0x401c801f8b46 0x19740d285088073 0x1fac36884d50056))) (q (q (w 0x12ec00082bd01c6 0x7cc073406992fa 0x19443168069056a 0x25f402f80f7105a) (w 0x1f8c04280550976 0xe43ae81330f7e 0xc41aa80351082 0x1a600083890036)) (q (w 0x27413a80610f01 0x1354269821d090a 0x38c48082e30776 0x210400084790456) (w 0xad401e822a80eb 0x168c1cb82db007b 0x1d6000807500ef 0x219c3c180410ef5))))) (q (q (q (q (w 0x11e411581db010f 0x10c059c8650002 0x552064c075031a 0xb8c25e80db050e) (w 0x35e07187eb0da2 0xc940b082ef0401 0x21406b82b50456 0x1a4064875d0f16)) (q (w 0x75400d80310002 0x3ac00680d280d3 0x75415882b3128e 0x2c607d80b08193) (w 0x1a400d80010192 0xba41448a5e81a7 0x21042d1822d0206 0x10a073c47d0b3e))) (q (q (w 0x34c07080e708fa 0x21e2021c0fb00d2 0x11e40a980e31202 0x7c00040698002) (w 0x7c0348038803f 0x1e8402087a88073 0x8a413f80bb139e 0x75416d88bf0346)) (q (w 0x11e40a980e30b42 0x7e4328001003e 0x57c218847902a5 0xd5400f85390266) (w 0xac4021801b0002 0x7e00d80e503aa 0xd341c181cf1499 0x11140278375088e)))) (q (q (q (w 0x68c05984530396 0x8ac0718075117e 0x403b800108f2 0x10c00f801b011a) (w 0x2c2a387e28037 0x1e2c3688085042a 0x6c3ae87af0a72 0x2e0188043003e)) (q (w 0xb4164401b90fa 0xac408780cd01d6 0x2084089401f83aa 0x504195833b1316) (w 0x11e42438153028e 0x18e43138001057a 0x10617b86a104d6 0x25c2fd819503c1))) (q (q (w 0xe4c45a80ab06ae 0x37a021c2c9065a 0x10c020802d015e 0x1ec2c585e3008e) (w 0x25bc03c818b03c6 0xe4416486a10976 0xa0401a80c905ee 0xe2407d8001057a)) (q (w 0x227c06d824a806b 0x423c822b0656 0xd40494041865a 0x28415082dd0036) (w 0x10200dc00b0062 0xe4416488b7028a 0x108c06f403586aa 0xcdc24e802d0612)))))))) (q (q (q (q (q (q (q (w 0x7c22982c912de 0xd408181070176 0xb3c07c80fb0502 0x6c01d887d0126) (w 0xc400582a105ba 0x6e0b0822a8017 0xaf418489a50231 0x106423e81210002)) (q (w 0x40c34e8a1b045a 0xfc117401f810a 0x21f40058549005b 0x2e005800100a6) (w 0x752018c2b703a9 0xabc0ea40358562 0x10613e81d48077 0x752021c1ad03a9))) (q (q (w 0x6bc0ea40478362 0x1de17681d480d3 0x75203dc27f03a9 0x23dc0ea409785de) (w 0x32642381d48167 0x752069c99703a9 0x2dc0ea40df8642 0x2c1178340816f)) (q (w 0x39609a835881c3 0x34a070c08d01c1 0x22419940e78632 0x1a8417381fc81d7) (w 0x42e005893081ef 0x384065838b0fa1 0x2c3e984790002 0x236046810b0b3e)))) (q (q (q (w 0x67410580770449 0x32e11785130666 0x11e018804703d9 0x1a60988069040d) (w 0x1a443380d702f9 0xb4c4b98247008e 0x25c03880110406 0x62420a83db07ea)) (q (w 0x72c1ba84b50962 0x42298479090a 0xd54117834f04a6 0x32c2cf800b011a) (w 0x11e000800b011a 0x73c1068041024d 0xe0407480110596 0x11c222844702d6))) (q (q (w 0x114c000822f06aa 0x5c45334041811a 0x1f42af8267037a 0x56a023c0310096) (w 0x10400580fb0a4a 0x12c34e80408097 0x25c05d80de8083 0x11e419281611162)) (q (w 0x4117806d03a6 0xc4020808d0016 0x3ec009806c8097 0x42009c00b0082) (w 0x4c0f7855f01ce 0x419980410096 0x1844152404b8016 0xd3c433868080d3))))) (q (q (q (q (w 0x2c2025c04b0016 0x12e025822f0082 0x1c63ee853103b9 0x1c429686a100a1) (w 0x20ec4b7808506a6 0x2c117806d0d02 0x27a009c0130082 0x12e025800b0a4a)) (q (w 0x14618d80d304cd 0x419980130096 0x3ec0ad40138016 0xba4096404b8016) (w 0x1f743dc85a105ce 0x10400587f10d4e 0x105c07b407d8026 0x4c04bc5a113ca))) (q (q (w 0x4e413288ae813f 0x7e403184bb107a 0x415e81e9013e 0x4c2d089e5082e) (w 0x8bc020806d0786 0x2042bb40638016 0x23a409a82e7065e 0x2794031809f03f2)) (q (w 0x2c036883b0b42 0x1f40eb80130082 0x4c34e4063845e 0x14602880168103) (w 0x20ec04f800f03f1 0x8bc031807d00da 0x4c34e80410016 0x5f447480e4801f)))) (q (q (q (w 0x20ec03e809f03f2 0x104005822f00da 0x3e040800f0026 0x11e40f285b702bd) (w 0xc5c18c80eb0b3e 0x2c09d80b305f2 0x4018808d045e 0x1a041618013801e)) (q (w 0xc6292800b045e 0x4c117800b0599 0x104433877a80c7 0x20641d809680fb) (w 0xf4c502407d80fa 0x86c04e83d506ae 0x12142d088a103d2 0x1acc099859f0906))) (q (q (w 0x1f40d5878b0f7e 0x8bc020803100c6 0x1a2009c01303ae 0x4141ec835304b2) (w 0x1214173896f023e 0x1ee42cf851d0b42 0x1fc43ab80f10d4e 0x8bc020800b01f6)) (q (w 0x22e43a640318026 0xc400980810082 0xe2404488dc80c7 0x9842bb81e90ce6) (w 0x5f43df86b30266 0x2c075803100c6 0x39c009822f0082 0x30a007c001001e)))))) (q (q (q (q (q (w 0x2140da8021142e 0xc428e8079053e 0x1e1442287b9136e 0x8bc07d87f10eae) (w 0x4c00788650e92 0x5f2007c0410016 0x3c29280631172 0x1494025800f8026)) (q (w 0x4c34e800e8027 0x251c17c830c801f 0x4e1178035001e 0xc2c581e705ed) (w 0x2940a280f90996 0x1a840f1818b0c3e 0xb241c8896f06a6 0xc0c19681d70026))) (q (q (w 0x8bc16e800b0502 0x134454b4003801e 0x179c052814506ba 0x25bc1a981e30316) (w 0x1a8400982c90722 0xc05082a104c2 0xcb407d822f05ba 0xe007800b0606)) (q (w 0x86007835510f9 0xb7401088f10591 0xc007800100a2 0x20940c881c08007) (w 0xa0400782f71096 0x39c1c240318006 0x40eb8031039a 0x78c30f835b006a)))) (q (q (q (w 0x25bc10f86a106a6 0x8bc16e80130592 0x3c001800b0606 0xbe449c88bc8007) (w 0x84164849d0b72 0x4001805105ba 0xb72001c035001e 0xc11780138126)) (q (w 0x3c0094021801e 0x3e422a80468063 0x162c13880c3028a 0xc7c19680fb142e) (w 0x106418185290a4e 0x3c01080310002 0xd600583330006 0x12ec020c55905ed))) (q (q (w 0x3c0188333006a 0x43201ac0030016 0x9c413980dd0766 0xcb425d89d30b16) (w 0xb2420f8003063e 0x104023c021001e 0xc1998031006a 0x4a018c00b001e)) (q (w 0x6a2009c00f0006 0xe1c30c81c3111e 0x285c1ab8271072a 0x4d441281690b16) (w 0x156414640358976 0x4c01a82f700e6 0xc7c181832d0832 0x2c0078003014e))))) (q (q (q (q (w 0x4e018802103ae 0xb4419a89e102c9 0x7a42ac8303065a 0x273417b82dd01ba) (w 0x4c1648047083e 0xc7c18180210062 0x4e005800f0006 0xaf44a4813f04c5)) (q (w 0xc0c130832d0002 0xbda010c00f0016 0x8418885590146 0xc0c19985270a52) (w 0x2c00180a7063e 0xd6c00780130542 0xe007800b0026 0x2e3da88f10fc5))) (q (q (w 0x314007c01d0fb1 0x24200ec0010027 0x27541ab80218772 0x17c08286510c1a) (w 0x10644c3808507ae 0x11f434e85a3045a 0xfa44208001057a 0xec006868f0022)) (q (w 0xc600e84fd0002 0x9c41bc84e10f01 0x132c1ab819b0c8e 0xbd404e88b713aa) (w 0x261c04280bd07ae 0x167c11681431432 0x210423e84191436 0x7621d801d0062)))) (q (q (q (w 0xc600080cb0681 0x79410880b70261 0x4018859f08f2 0x7c2db4031803a) (w 0xc423e859f0d02 0xfcc010401d803a 0x2754328860d000a 0x17c08280070492)) (q (w 0x167c05e83d70046 0x50c04282e70862 0x11f450c8a1b0016 0x210400082bd0832) (w 0x7427e80010026 0x1e23c8130800b 0x882005c001011e 0x168c34080f5045a))) (q (q (w 0x1c2009c8410b3e 0x16741a983070302 0x7e00182830d02 0x26430b867107a1) (w 0x7c2d082e7013a 0x2c1a780d5005e 0x28e4009847d0906 0xa0c03680d9082e)) (q (w 0xc00e8841000a 0x9942c5400583ae 0xb8c02a821d09aa 0x75c2cf85a1028e) (w 0x16002890101c6 0x183411a833f0295 0xf5c02f81050ca2 0xb9c0138a190b3e))))))) (q (q (q (q (q (q (w 0xaf42d1843105d2 0x2e20c847d0002 0x14009c22f09fa 0x802002c005005a) (w 0xad4007819d00ee 0x3e27e800b0002 0x11e4112850d0395 0x32c03b820b0b3e)) (q (w 0x3c0008341033a 0x1f3a007c4fd0016 0x1684173890100c2 0x1ea200ec84101c6) (w 0x2404095887901e6 0x38c001859f08f2 0x743ec401f801e 0x167c48083bb003e))) (q (q (w 0x7200fc00f01c6 0x7600787d1113e 0x7c00e803900e9 0x26c014826a803b) (w 0x120c015842f105a 0xb043f581330f7e 0x743ae87e30e8a 0xb9c0a38841003e)) (q (w 0xc396859f0b42 0x3c48080e3000a 0x7600780e30d3a 0x7e3ae88b90fe1) (w 0xc2440e82430fc9 0x16dc12683cb0616 0x264324801f0b6a 0x87426983bb0136)))) (q (q (q (w 0x281c2cf81471082 0x3c0718901003a 0xfc0098005800a 0x3f2002c005045e) (w 0x151c002400f825e 0x940c985028027 0x1aa425e82290776 0x760a380e30fa2)) (q (w 0x168433282e7010d 0xdd407e401f81c6 0x141cb84790002 0x4c1cb847d0026) (w 0x16dc092815e8027 0x3417c80110ab6 0x401d80b30d1e 0x32c4984011800a))) (q (q (w 0x11e41c540218002 0x1400080210b3e 0x8600984fd0016 0x5400e8803019d) (w 0xe5c0098a0701c6 0x75c0088021000a 0x2cc18c83848023 0x560e680010076)) (q (w 0x281c16d811700f5 0xc6436080b5002a 0x32405980370212 0x5600180010076) (w 0x7602181c9040d 0xae2011c47903c9 0x58406883050172 0x82c098800902f2))))) (q (q (q (q (w 0x168c16d81d905aa 0x3ac2ae812f0046 0x740098011002a 0x167a004c001000a) (w 0x1400e8009000e 0x1e27e800b0002 0xa40f482e707a9 0x7c3a287bf0fe2)) (q (w 0x120c171821b085e 0x54071801903ae 0x281c1cb81470022 0xc0028013000e) (w 0x261298094800f 0xfd41d084e90791 0x2425a841507b6 0x13c4a282530396))) (q (q (w 0x1c000871f06ea 0x841cb84790026 0xe5c23e8003000a 0x8401f40058042) (w 0x21f2002c005045e 0x2cc188400780a6 0x1443e400985f2 0x2f405280488017)) (q (w 0xcb407c8107028a 0x1420c8003062a 0x4e0c982568023 0x5600d80770079) (w 0x401d800d0411 0x4e423f8100801b 0xc7c188827101da 0xc541b782ab065a)))) (q (q (q (w 0xaf405640198006 0x3400c401b8002 0x542b684fd03ae 0x104c18e400d8002) (w 0x41c07f8479089e 0x106405580af0866 0x4e429981688033 0x18cc14c830706ae)) (q (w 0x34150898b0032 0x19a4328801b0592 0x5740f1826b0b16 0x12ec3508137050a) (w 0x13f4155832d057a 0x106416e81030ada 0x2c000801506de 0x360028003062a))) (q (q (w 0x14006854705ed 0x30403380fe801b 0xbe418880bf0306 0x4dc18681b300ae) (w 0xcb417b84bb1096 0x16da00cc30305ba 0x49a004c2dd0012 0x1dc105855b06c2)) (q (w 0x3400c800b033a 0x1400183150556 0x68412a40198002 0x62c13580110712) (w 0x40c20c89a506de 0x3418186a10032 0xc18a82dd065a 0x9a40a6400d800a)))))) (q (q (q (q (q (w 0x18dc43386db06e2 0x1fc310835f0746 0x1a842da85b702da 0xb7417b81370656) (w 0x66002800d071a 0x44c40c84630865 0xea411f83a70182 0x189c00c80db1316)) (q (w 0x16d42db83a302da 0xbdc1af86db026e 0xe341968001057a 0x3419586a1113e) (w 0x1416e8003062a 0x6400280088033 0x141a382dc8013 0xd441a280648037))) (q (q (w 0x4f40a282f90622 0x33440182c90722 0x30402280ff059e 0xc5415589250306) (w 0x14150800b0032 0x760018009009a 0xc4416480c7059d 0x16d42db84a50696)) (q (w 0x1416e86a10316 0x2e00d800b0032 0x36c005801d0131 0x227c19680090542) (w 0x26002800d0656 0x101c2da85190025 0xc0c1688335040a 0x3419586a10012)))) (q (q (q (w 0x1400082bd05ba 0x1400080070013 0x2e0ac8266800f 0xeb4306847f0151) (w 0xc7a006c1150106 0x4e15f89d300d6 0x4402c838900b9 0xaf40c5826b001a)) (q (w 0x8bc2d9832d0002 0x1c18180130876 0x1192006c0050012 0xfbc0dd8a1703be) (w 0xd7c425831f07e6 0xcb4006813500d6 0x106425d858b0016 0x1c18182f7045e))) (q (q (w 0x682006c0050012 0x23a40c740118832 0x3400582c91056 0xbdc1178011065a) (w 0x1c1818003062a 0xd2005c0050012 0x5c199831f1172 0xcb400082f70016)) (q (w 0xc0c004822f0832 0x242ac8005000e 0xcc11185708017 0x24ec18f819504e6) (w 0x5c19982d1066a 0x4008800b0656 0x1c1818419065a 0x14001831506de))))) (q (q (q (q (w 0xc541558009045e 0x714000c003000a 0x1600082448007 0xa9a003c00102e9) (w 0x414840098002 0xc042828e8017 0x36135869d000a 0x5411d812901e5)) (q (w 0x2400581670976 0x1a008c0030002 0x1e001847d0832 0xec2f2868f06c9) (w 0xd0c0014013889e 0xc4c0068002802b 0x85c43084a30942 0x411c80070026))) (q (q (w 0x1e00880090016 0x2a4c4be801501dd 0xc25d847d145e 0x44003824f000a) (w 0x1600081670472 0x67c11c88f10021 0xa002c001000a 0x160028549005a)) (q (w 0xe7c00140078a8e 0xb6c00782d48013 0x2412e81290b42 0xc17c8005000e) (w 0x8bc11c85b70002 0x97c00240078002 0x1a7400140058006 0x7da002c005000e)))) (q (q (q (w 0xa6a003c0050002 0xc00380010116 0x7fc0034005800a 0xa004c0010006) (w 0x12005c0070a4a 0xaec059400d8ab6 0x3403780050002 0x2600082390012)) (q (w 0x8bc005c00b0d39 0x93a004c0030012 0x1c00180090d22 0x411d40098002) (w 0x23e405940098012 0xbc400280010472 0x16c0008009000e 0xa000c22f0002))) (w 0x10016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h111 h114 h119 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z1027 u5 5),Z2017,Z3415⟩,⟨(R u71 Z301 71),Z1322,Z2339,Z3904⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1538 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3987⟩,⟨(R u32 Z745 32),Z1786,Z2897,Z4071⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1067 6),(R u57 Z2078 57),Z3505⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1381 32),Z2396,Z3928⟩,⟨(R Z601 u5 5),Z1578,Z2761,Z4009⟩,⟨(R (R Z840 u89 89) u113 113),Z1842,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1124 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3611⟩,⟨(R u42 Z434 42),Z1433,(R u57 (R u50 Z2497 50) 57),(R Z3947 u26 26)⟩,⟨(R u6 Z648 6),(R u1 Z1653 1),Z2794,Z4029⟩,⟨Z919,Z1886,Z3292,(R Z4132 u48 48)⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1181 32),Z2276,Z3752⟩,⟨Z501,(R u32 Z1485 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3971⟩,⟨(R u7 Z695 7),(R Z1742 u114 114),(R u119 Z2847 119),(R Z4049 u26 26)⟩,⟨(R (R Z975 u52 52) u148 148),(R u70 Z1944 70),Z3328,Z4156⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1037,Z2042,Z3443⟩,⟨(R u71 Z309 71),(R (R Z1344 u59 59) u155 155),Z2357,(R Z3908 u26 26)⟩,⟨Z563,(R u32 Z1543 32),(R (R Z2725 u61 61) u181 181),Z3995⟩,⟨Z778,Z1799,(R u57 Z2928 57),Z4075⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1074 6),(R u42 Z2122 42),Z3521⟩,⟨(R u1 Z373 1),(R u32 Z1393 32),(R Z2404 u48 48),Z3932⟩,⟨Z613,(R Z1585 u96 96),(R u50 Z2766 50),Z4013⟩,⟨(R Z866 u26 26),Z1850,(R u122 Z3196 122),Z4108⟩⟩,⟨⟨Z164,(R u119 (R u71 Z1146 71) 119),(R (R Z2220 u105 105) u123 123),Z3661⟩,⟨Z459,(R (R Z1452 u61 61) u157 157),(R u57 Z2506 57),Z3952⟩,⟨(R Z656 u142 142),(R u65 Z1670 65),(R u119 Z2834 119),Z4033⟩,⟨Z928,(R Z1901 u69 69),Z3307,Z4137⟩⟩,⟨⟨(R u70 Z276 70),Z1202,(R (R Z2301 u61 61) u173 173),Z3810⟩,⟨Z507,(R u32 Z1497 32),(R (R Z2644 u113 113) u123 123),Z3975⟩,⟨(R u7 Z703 7),Z1749,(R u119 Z2857 119),(R (R Z4055 u26 26) u48 48)⟩,⟨Z992,Z1958,Z3372,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1045,Z2051,Z3472⟩,⟨(R u71 Z313 71),Z1354,Z2365,Z3916⟩,⟨Z578,Z1550,(R (R Z2751 u113 113) u125 125),(R Z3999 u48 48)⟩,⟨(R u1 Z795 1),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u122 (R u121 Z2979 121) 122),Z4081⟩⟩,⟨⟨Z88,(R u70 Z1091 70),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3550⟩,⟨(R u1 Z385 1),Z1404,(R Z2482 u111 111),Z3936⟩,⟨Z625,(R u32 Z1601 32),(R u50 Z2771 50),Z4017⟩,⟨Z882,Z1863,(R Z3208 u125 125),Z4123⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1153 71),Z2255,Z3670⟩,⟨Z478,Z1468,(R u50 Z2560 50),Z3960⟩,⟨(R u70 Z673 70),Z1693,(R u119 Z2838 119),(R Z4040 u48 48)⟩,⟨Z939,(R u6 Z1918 6),Z3317,(R Z4142 u48 48)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1231 57),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3866⟩,⟨Z516,Z1516,Z2683,Z3979⟩,⟨(R u71 Z714 71),Z1760,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184),(R Z4060 u26 26)⟩,⟨Z1001,(R u7 Z1973 7),Z3378,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1057,(R u57 (R u42 Z2070 42) 57),Z3495⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1372 u89 89) u123 123),(R Z2381 u106 106),Z3922⟩,⟨Z586,Z1572,Z2757,Z4005⟩,⟨(R u1 Z804 1),Z1833,(R Z3103 u123 123),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1113 7),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3559⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1426 u96 96),(R Z2486 u111 111),Z3941⟩,⟨(R u6 Z638 6),(R (R (R u32 Z1612 32) u64 64) u160 160),Z2783,(R Z4024 u48 48)⟩,⟨Z905,(R Z1875 u5 5),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4128⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1168 32),Z2267,Z3696⟩,⟨Z487,(R (R Z1480 u89 89) u125 125),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3967⟩,⟨Z686,(R u42 Z1704 42),(R u119 Z2843 119),Z4045⟩,⟨Z952,(R u6 Z1925 6),Z3321,(R Z4146 u48 48)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1237 u26 26),Z2329,Z3898⟩,⟨Z526,Z1534,(R Z2695 u114 114),(R Z3983 u26 26)⟩,⟨(R u71 Z729 71),Z1774,(R u119 Z2890 119),Z4065⟩,⟨Z1013,(R u71 Z1997 71),Z3385,Z1013⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1032,(R Z2033 u48 48),Z3417⟩,⟨(R u71 Z302 71),Z1333,(R u42 Z2346 42),Z3905⟩,⟨(R (R Z552 u44 44) u140 140),(R u32 Z1539 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3988⟩,⟨(R u32 Z751 32),Z1789,Z2911,Z4072⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1069 6),(R u57 Z2080 57),Z3506⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1382 32),Z2398,Z3929⟩,⟨(R Z602 u5 5),Z1579,Z2762,Z4010⟩,⟨Z845,Z1847,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4104⟩⟩,⟨⟨Z141,(R u7 Z1127 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3613⟩,⟨(R Z442 u26 26),(R Z1449 u157 157),(R u57 Z2499 57),(R Z3948 u26 26)⟩,⟨(R u6 Z650 6),(R u1 Z1655 1),(R Z2800 u114 114),Z4030⟩,⟨Z921,Z1889,Z3293,Z4134⟩⟩,⟨⟨(R u70 Z273 70),Z1186,Z2278,Z3754⟩,⟨Z503,Z1490,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z3972⟩,⟨(R u7 Z697 7),(R (R Z1744 u106 106) u114 114),(R u119 Z2849 119),(R Z4051 u26 26)⟩,⟨(R (R Z976 u52 52) u148 148),(R u70 Z1949 70),Z3351,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1039,Z2045,Z3445⟩,⟨(R u71 Z310 71),(R (R Z1345 u59 59) u155 155),Z2358,Z3910⟩,⟨Z574,(R u32 Z1544 32),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3996⟩,⟨(R Z786 u96 96),Z1800,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4076⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1076 6),(R u42 Z2124 42),Z3522⟩,⟨(R u1 Z376 1),(R u32 Z1394 32),(R Z2406 u48 48),Z3933⟩,⟨Z616,(R u32 Z1589 32),Z2767,Z4014⟩,⟨Z872,Z1851,Z3200,Z4110⟩⟩,⟨⟨Z187,(R u71 Z1148 71),(R (R Z2221 u111 111) u123 123),Z3663⟩,⟨(R Z472 u106 106),(R (R Z1453 u61 61) u157 157),(R u50 Z2547 50),Z3955⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),(R u119 Z2835 119),Z4034⟩,⟨Z929,(R u6 Z1912 6),(R Z3312 u96 96),Z4138⟩⟩,⟨⟨(R u70 Z277 70),(R Z1210 u96 96),(R (R Z2302 u61 61) u173 173),Z3817⟩,⟨Z510,(R Z1506 u26 26),Z2679,Z3976⟩,⟨(R u7 Z704 7),Z1752,(R u119 Z2858 119),(R Z4057 u26 26)⟩,⟨Z994,(R u7 Z1965 7),Z3373,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1048,Z2054,Z3488⟩,⟨(R u71 (R Z314 u69 69) 71),Z1365,Z2369,Z3919⟩,⟨Z579,Z1552,Z2753,(R Z4000 u48 48)⟩,⟨(R u1 Z798 1),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R Z4082 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1095 70),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3553⟩,⟨(R Z391 u137 137),Z1405,(R Z2483 u111 111),Z3937⟩,⟨(R Z627 u69 69),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2777,Z4018⟩,⟨Z898,Z1866,Z3211,(R Z4124 u48 48)⟩⟩,⟨⟨(R u6 Z256 6),(R u119 (R u71 Z1155 71) 119),Z2256,Z3689⟩,⟨Z481,(R (R Z1476 u89 89) u125 125),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3962⟩,⟨(R u70 Z674 70),(R u50 Z1696 50),(R u119 Z2839 119),Z4042⟩,⟨Z942,(R u6 Z1920 6),Z3318,(R Z4143 u48 48)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1232 57),(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨Z519,Z1517,Z2690,Z3980⟩,⟨(R u71 Z720 71),Z1763,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4061 u26 26)⟩,⟨Z1002,(R u7 Z1976 7),Z3380,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1060 6),(R u57 (R u42 Z2072 42) 57),Z3498⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1374 u89 89) u123 123),Z2393,(R Z3923 u48 48)⟩,⟨Z590,Z1573,(R u50 Z2758 50),Z4006⟩,⟨(R u1 Z806 1),Z1837,Z3158,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1116 7),Z2170,Z3560⟩,⟨Z421,(R Z1427 u96 96),(R u57 (R u50 Z2490 50) 57),Z3942⟩,⟨(R u6 Z642 6),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2787,Z4026⟩,⟨Z907,(R Z1876 u5 5),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),Z4129⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1172 32),(R Z2272 u106 106),Z3743⟩,⟨Z490,Z1481,Z2594,Z3968⟩,⟨(R u7 Z688 7),(R u50 Z1705 50),(R u119 Z2844 119),Z4046⟩,⟨Z954,(R u70 Z1935 70),Z3323,Z4153⟩⟩,⟨⟨(R u7 Z296 7),(R u122 Z1308 122),(R u42 Z2334 42),Z3900⟩,⟨Z527,(R u32 Z1535 32),(R Z2697 u114 114),(R Z3984 u26 26)⟩,⟨(R Z735 u111 111),Z1775,(R u119 Z2891 119),Z4067⟩,⟨Z1019,(R u119 (R u71 Z2000 71) 119),Z3386,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1034,(R Z2035 u48 48),Z3427⟩,⟨(R u71 Z303 71),Z1334,(R u42 Z2348 42),Z3906⟩,⟨(R (R Z553 u44 44) u140 140),(R u32 Z1540 32),(R (R Z2723 u55 55) u181 181),Z3991⟩,⟨(R Z761 u48 48),Z1795,(R u57 Z2926 57),Z4073⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1071 6),(R u57 Z2081 57),Z3517⟩,⟨(R u71 (R u70 Z345 70) 71),Z1384,Z2399,Z3930⟩,⟨(R Z605 u5 5),(R Z1581 u96 96),(R u50 Z2764 50),Z4011⟩,⟨(R u50 Z849 50),Z1848,(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z4105 u48 48)⟩⟩,⟨⟨Z161,(R u71 Z1142 71),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3642⟩,⟨Z450,(R (R Z1450 u61 61) u157 157),(R u57 Z2502 57),Z3950⟩,⟨(R u6 Z651 6),(R u1 Z1659 1),(R Z2801 u114 114),Z4031⟩,⟨Z925,Z1892,Z3298,Z4135⟩⟩,⟨⟨(R u70 Z274 70),Z1190,(R (R Z2297 u61 61) u173 173),Z3756⟩,⟨Z504,Z1491,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3973⟩,⟨(R u7 Z700 7),(R (R Z1745 u106 106) u114 114),(R u119 Z2850 119),(R Z4053 u26 26)⟩,⟨(R (R Z977 u52 52) u148 148),(R u70 Z1950 70),Z3352,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1041,Z2048,Z3446⟩,⟨(R u71 Z311 71),(R (R Z1346 u59 59) u155 155),Z2359,Z3911⟩,⟨Z575,Z1547,(R u119 Z2729 119),Z3997⟩,⟨(R Z789 u96 96),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u122 (R u121 Z2973 121) 122),Z4078⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1077 6),(R u42 Z2126 42),Z3524⟩,⟨(R u1 Z379 1),Z1395,(R Z2407 u48 48),Z3934⟩,⟨Z619,(R u32 Z1592 32),Z2768,Z4015⟩,⟨Z873,Z1852,(R u122 Z3202 122),Z4111⟩⟩,⟨⟨Z188,(R u71 Z1150 71),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3665⟩,⟨Z474,Z1457,(R u50 Z2548 50),Z3956⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),(R u119 Z2836 119),Z4038⟩,⟨Z933,(R u6 Z1914 6),(R Z3313 u96 96),Z4139⟩⟩,⟨⟨(R u70 Z278 70),(R Z1213 u96 96),Z2311,Z3823⟩,⟨Z512,Z1512,Z2680,Z3977⟩,⟨(R u7 Z706 7),Z1754,Z2859,(R Z4058 u26 26)⟩,⟨Z998,(R u7 Z1967 7),Z3375,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1051 u69 69),Z2060,Z3489⟩,⟨Z315,(R (R Z1370 u89 89) u123 123),Z2371,Z3920⟩,⟨Z580,Z1560,(R u50 Z2754 50),Z4003⟩,⟨(R u1 Z800 1),Z1828,Z3052,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1100 70),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3555⟩,⟨(R u65 Z396 65),Z1409,(R Z2484 u111 111),Z3938⟩,⟨(R Z628 u69 69),(R (R (R u32 Z1610 32) u64 64) u160 160),Z2781,Z4020⟩,⟨Z900,Z1869,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z4126⟩⟩,⟨⟨(R u6 Z257 6),(R u119 (R u71 Z1156 71) 119),Z2258,Z3690⟩,⟨Z484,(R (R Z1477 u89 89) u125 125),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z3963 u48 48)⟩,⟨(R u70 Z677 70),(R u42 Z1698 42),(R u119 Z2840 119),Z4043⟩,⟨Z947,(R u6 Z1923 6),Z3319,(R Z4144 u48 48)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1234 57),(R (R Z2327 u105 105) u125 125),Z3896⟩,⟨Z521,(R Z1531 u96 96),Z2692,Z3981⟩,⟨(R u71 Z723 71),Z1768,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),(R Z4062 u26 26)⟩,⟨Z1003,(R u71 Z1988 71),Z3382,Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u6 Z1063 6),(R u57 (R u42 Z2074 42) 57),Z3500⟩,⟨(R u7 (R u6 Z319 6) 7),Z1375,Z2394,(R Z3924 u48 48)⟩,⟨Z596,Z1575,(R u50 Z2759 50),Z4007⟩,⟨(R u65 Z824 65),Z1839,Z3178,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1118 7),Z2181,Z3602⟩,⟨(R u42 Z425 42),Z1428,(R u57 (R u50 Z2493 50) 57),Z3944⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),Z2788,Z4027⟩,⟨Z913,Z1880,(R u119 Z3246 119),Z4130⟩⟩,⟨⟨(R u6 Z263 6),Z1176,(R Z2273 u106 106),Z3749⟩,⟨Z493,(R u32 Z1483 32),(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3969⟩,⟨(R u7 Z691 7),(R u50 (R u42 Z1707 42) 50),(R u119 Z2845 119),Z4047⟩,⟨Z957,(R u70 Z1938 70),Z3325,Z4154⟩⟩,⟨⟨(R u7 Z297 7),(R u122 Z1313 122),(R u42 Z2335 42),Z3901⟩,⟨Z528,(R u32 Z1536 32),Z2700,Z3985⟩,⟨Z739,Z1777,(R u119 Z2892 119),Z4068⟩,⟨Z1022,(R u119 (R u71 Z2003 71) 119),Z3388,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1035,(R Z2037 u48 48),Z3441⟩,⟨(R u71 Z308 71),Z1336,(R Z2353 u48 48),(R Z3907 u26 26)⟩,⟨Z560,(R u32 Z1541 32),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3992⟩,⟨Z772,Z1798,(R u57 Z2927 57),Z4074⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1073 6),(R u57 Z2083 57),Z3519⟩,⟨(R u1 Z370 1),Z1385,Z2401,Z3931⟩,⟨Z610,(R Z1584 u96 96),(R u50 Z2765 50),Z4012⟩,⟨(R u50 Z858 50),Z1849,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4107⟩⟩,⟨⟨Z163,(R u71 Z1144 71),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3645⟩,⟨Z453,(R (R Z1451 u61 61) u157 157),(R u57 Z2503 57),Z3951⟩,⟨(R u6 Z653 6),(R Z1661 u161 161),(R u119 Z2833 119),(R Z4032 u26 26)⟩,⟨Z926,Z1895,Z3304,Z4136⟩⟩,⟨⟨(R u70 Z275 70),Z1196,(R (R Z2299 u61 61) u173 173),Z3757⟩,⟨Z506,(R u32 Z1496 32),(R u119 Z2639 119),Z3974⟩,⟨(R u7 Z701 7),Z1746,(R u119 Z2855 119),(R Z4054 u26 26)⟩,⟨Z986,Z1952,Z3353,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1043,Z2049,Z3470⟩,⟨(R u71 Z312 71),(R (R Z1347 u59 59) u155 155),Z2363,Z3912⟩,⟨Z577,Z1549,(R u119 Z2742 119),Z3998⟩,⟨Z792,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u122 (R u121 Z2976 121) 122),Z4080⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1089 70),(R u42 Z2135 42),Z3546⟩,⟨(R u1 Z382 1),Z1403,Z2473,Z3935⟩,⟨Z622,(R u32 Z1598 32),(R u50 Z2770 50),(R Z4016 u26 26)⟩,⟨Z876,Z1860,(R u122 Z3203 122),Z4112⟩⟩,⟨⟨Z190,(R u119 (R u71 Z1152 71) 119),Z2254,Z3668⟩,⟨Z477,Z1462,(R u50 Z2551 50),Z3959⟩,⟨(R u70 Z668 70),(R (R Z1687 u105 105) u113 113),(R u119 Z2837 119),Z4039⟩,⟨Z937,(R u6 Z1915 6),(R Z3316 u96 96),(R Z4141 u48 48)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1229 57),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3854⟩,⟨Z513,Z1513,Z2681,Z3978⟩,⟨(R Z709 u143 143),Z1758,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184),(R Z4059 u26 26)⟩,⟨Z1000,(R u7 Z1971 7),Z3376,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1053 u69 69),(R u57 (R u42 Z2067 42) 57),Z3491⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1371 u89 89) u123 123),(R Z2380 u106 106),Z3921⟩,⟨Z581,Z1571,Z2755,Z4004⟩,⟨(R u1 Z802 1),Z1831,(R u122 Z3094 122),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1105,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3557⟩,⟨(R u65 Z405 65),Z1415,(R Z2485 u111 111),Z3940⟩,⟨Z633,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2782,Z4022⟩,⟨Z902,(R Z1874 u5 5),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),Z4127⟩⟩,⟨⟨(R u6 Z259 6),Z1163,Z2266,Z3691⟩,⟨Z486,(R (R Z1479 u89 89) u125 125),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3964 u48 48)⟩,⟨(R u70 Z679 70),(R u50 (R u42 Z1701 42) 50),(R u119 Z2841 119),Z4044⟩,⟨Z951,(R u6 Z1924 6),Z3320,(R Z4145 u48 48)⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1235 57),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3897⟩,⟨Z522,(R Z1533 u96 96),(R Z2694 u114 114),Z3982⟩,⟨(R u71 Z726 71),Z1769,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩,⟨Z1004,(R u119 (R u71 Z1994 71) 119),Z3384,Z4167⟩⟩⟩,⟨⟨⟨Z35,(R u6 Z1065 6),(R u57 Z2076 57),Z3501⟩,⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1380 32),Z2395,Z3927⟩,⟨Z599,Z1576,(R u50 Z2760 50),Z4008⟩,⟨(R u65 Z830 65),Z1841,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1122 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3606⟩,⟨(R u42 Z428 42),Z1429,(R u57 (R u50 Z2496 50) 57),Z3946⟩,⟨(R u6 Z647 6),(R u1 Z1647 1),Z2793,Z4028⟩,⟨Z916,Z1883,(R (R (R Z3260 u111 111) u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1178 32),(R Z2275 u106 106),Z3750⟩,⟨Z495,(R u32 Z1484 32),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3970⟩,⟨(R u7 Z694 7),(R u50 (R u42 Z1710 42) 50),(R u119 Z2846 119),(R Z4048 u26 26)⟩,⟨Z963,(R u70 Z1940 70),Z3327,Z4155⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1316 u89 89),(R u42 Z2336 42),Z3902⟩,⟨(R (R Z550 u44 44) u140 140),(R u32 Z1537 32),Z2706,Z3986⟩,⟨(R u32 Z742 32),Z1780,Z2896,(R Z4069 u48 48)⟩,⟨(R Z1025 u5 5),Z2011,Z3390,(R Z1025 u5 5)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
